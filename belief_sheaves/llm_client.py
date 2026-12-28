"""Provider-agnostic black-box LLM client interface, JSON Schema payload, and TokenLedger.

Supports:
- Strict all-in API token accounting (Section 5.1)
- OpenAI / OpenAI-compatible (DeepSeek, Qwen, vLLM), Anthropic Claude, Google Gemini
- Deterministic stochastic MockAgentBackend for reproducible offline testing & dry-runs
"""

from __future__ import annotations

import json
import os
import re
import time
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Literal, Optional, Sequence, Tuple

import numpy as np

DEFAULT_KILO_BASE_URL = "https://ai-gateway.kilo.ai/api/v1"

# Default cheap heterogeneous model pool (verify/override via discover_kilo_cheap_models())
DEFAULT_CHEAP_MODEL_POOL: Dict[str, str] = {
    "qwen": "qwen/qwen3-30b-a3b",
    "deepseek": "deepseek/deepseek-chat",
    "glm": "z-ai/glm-4.5-air",
}

TokenCategory = Literal["round0", "graph_nli", "tier2_resample", "sync_debate", "synthesis"]


def _coerce_float(val: Any, default: float = 0.0) -> float:
    """Defensively convert LLM JSON belief values (booleans, numeric strings, nulls) to float."""
    if isinstance(val, bool):
        return 3.5 if val else -3.5
    if isinstance(val, (int, float, np.number)):
        f = float(val)
        return f if np.isfinite(f) else default
    if isinstance(val, str):
        s = val.strip().lower()
        if s in ("true", "yes", "entail", "entailment", "entailed", "supported"):
            return 3.5
        if s in ("false", "no", "contradict", "contradiction", "contradicted", "refuted"):
            return -3.5
        try:
            f = float(s)
            return f if np.isfinite(f) else default
        except ValueError:
            return default
    return default


def extract_json_object(text: str) -> Dict[str, Any]:
    """Robustly extract a JSON object from raw LLM text.

    Handles `<think>...</think>` reasoning blocks (Qwen/DeepSeek/GLM), markdown
    code fences, leading/trailing prose, and trailing commas. Falls back to `{}`
    rather than crashing long live batches.
    """
    if not text:
        return {}
    cleaned = re.sub(r"<think>.*?</think>", "", text, flags=re.IGNORECASE | re.DOTALL).strip()
    # Unwrap fenced code blocks if present
    fence_match = re.search(r"```(?:json)?\s*(.*?)\s*```", cleaned, flags=re.IGNORECASE | re.DOTALL)
    if fence_match:
        cleaned = fence_match.group(1).strip()

    for candidate in (cleaned,):
        try:
            obj = json.loads(candidate)
            if isinstance(obj, dict):
                return obj
        except Exception:
            pass

    start = cleaned.find("{")
    end = cleaned.rfind("}")
    if start != -1 and end != -1 and end > start:
        snippet = cleaned[start : end + 1]
        for attempt in (snippet, re.sub(r",\s*([}\]])", r"\1", snippet)):
            try:
                obj = json.loads(attempt)
                if isinstance(obj, dict):
                    return obj
            except Exception:
                pass
    return {}


@dataclass
class TokenLedger:
    """Strict all-in API token accounting (Section 5.1)."""

    round0: int = 0
    graph_nli: int = 0
    tier2_resample: int = 0
    sync_debate: int = 0
    synthesis: int = 0

    def add(self, category: TokenCategory, prompt_tokens: int, completion_tokens: int) -> None:
        total = int(prompt_tokens) + int(completion_tokens)
        setattr(self, category, getattr(self, category) + total)

    @property
    def total(self) -> int:
        return (
            self.round0
            + self.graph_nli
            + self.tier2_resample
            + self.sync_debate
            + self.synthesis
        )

    def copy(self) -> "TokenLedger":
        """Return an independent shallow copy so callers never mutate shared ledgers."""
        return TokenLedger(
            round0=self.round0,
            graph_nli=self.graph_nli,
            tier2_resample=self.tier2_resample,
            sync_debate=self.sync_debate,
            synthesis=self.synthesis,
        )

    def as_dict(self) -> Dict[str, int]:
        return {
            "round0": self.round0,
            "graph_nli": self.graph_nli,
            "tier2_resample": self.tier2_resample,
            "sync_debate": self.sync_debate,
            "synthesis": self.synthesis,
            "all_in_total": self.total,
        }


@dataclass
class AgentPayload:
    """Provider-agnostic structured belief payload (Appendix E, Listing 1)."""

    agent_id: str
    model_family: str
    belief_vector: np.ndarray
    confidence_band: str | Dict[str, str]
    evidence_spans: List[Dict[str, str]] = field(default_factory=list)
    rationale: str = ""
    prompt_tokens: int = 0
    completion_tokens: int = 0


def build_json_schema_prompt(
    agent_id: str,
    field_names: Sequence[str],
    private_context: str,
    task_instruction: str,
    interface_diff: Optional[str] = None,
    pinned_citations: Optional[str] = None,
) -> str:
    """Construct provider-agnostic structured JSON extraction / re-prompting message."""
    fields_str = ", ".join(field_names)
    parts = [
        f"You are agent '{agent_id}'. Extract numerical/log-odds beliefs strictly as JSON.",
        f"Required belief_vector fields: [{fields_str}].",
        "For boolean claims, output scalar log-odds (+3.5 strong true, -3.5 strong false, 0 uncertain).",
        f"Task: {task_instruction}",
        f"Private Context:\n{private_context}",
    ]
    if pinned_citations:
        parts.append(f"Verified Ground-Truth Boundary Citations (authoritative):\n{pinned_citations}")
    if interface_diff:
        parts.append(
            "Interface Discrepancies (revise ONLY if warranted by your context or verified citations):\n"
            f"{interface_diff}"
        )
    parts.append(
        'Return strictly valid JSON with keys: "belief_vector" (object of float), '
        '"confidence_band" (object mapping each field to "high"|"medium"|"low"), '
        '"evidence_spans" (list of {field, doc_id, span}), and "rationale" (1-2 sentences).'
    )
    return "\n\n".join(parts)


class BaseLLMClient:
    """Abstract provider-agnostic black-box LLM interface (no logprobs required)."""

    model_family: str = "generic"

    def complete_json(self, prompt: str, *, temperature: float = 0.2) -> Tuple[Dict[str, Any], int, int]:
        """Return (parsed_json_dict, prompt_tokens, completion_tokens)."""
        raise NotImplementedError

    def complete_text(self, prompt: str, *, temperature: float = 0.2) -> Tuple[str, int, int]:
        """Return (text_response, prompt_tokens, completion_tokens)."""
        raise NotImplementedError


class OpenAICompatibleClient(BaseLLMClient):
    """Adapter for OpenAI GPT, DeepSeek, Qwen, GLM, or any OpenAI-compatible HTTP endpoint."""

    def __init__(
        self,
        model: str,
        *,
        api_key: Optional[str] = None,
        base_url: Optional[str] = None,
        model_family: Optional[str] = None,
        max_retries: int = 4,
        timeout: float = 90.0,
        use_json_mode: bool = True,
        extra_headers: Optional[Dict[str, str]] = None,
    ) -> None:
        from openai import OpenAI  # type: ignore

        self.model = model
        self.model_family = model_family or model
        self.max_retries = max_retries
        self.timeout = timeout
        self.use_json_mode = use_json_mode
        client_kwargs: Dict[str, Any] = {
            "api_key": api_key or os.environ.get("OPENAI_API_KEY"),
            "base_url": base_url,
            "timeout": timeout,
        }
        if extra_headers:
            client_kwargs["default_headers"] = dict(extra_headers)
        self.client = OpenAI(**client_kwargs)

    @staticmethod
    def _is_transient_error(exc: Exception) -> bool:
        status = getattr(exc, "status_code", None)
        if status in (429, 500, 502, 503, 504):
            return True
        name = type(exc).__name__.lower()
        msg = str(exc).lower()
        return any(tok in name or tok in msg for tok in ("rate limit", "ratelimit", "429", "timeout", "timed out", "temporarily unavailable", "connection error", "apiconnection", "overloaded", "bad gateway", "service unavailable"))

    @staticmethod
    def _is_json_mode_unsupported(exc: Exception) -> bool:
        status = getattr(exc, "status_code", None)
        msg = str(exc).lower()
        if status in (400, 422):
            return any(tok in msg for tok in ("response_format", "json_object", "json mode", "unsupported", "not supported", "invalid parameter"))
        return "response_format" in msg and ("not supported" in msg or "unsupported" in msg)

    def _call_with_retry(self, fn: Callable[[], Any]) -> Any:
        delays = (1.5, 3.0, 6.0, 12.0)
        last_exc: Optional[Exception] = None
        for attempt in range(max(1, self.max_retries)):
            try:
                return fn()
            except Exception as exc:
                last_exc = exc
                if not self._is_transient_error(exc) or attempt >= self.max_retries - 1:
                    raise
                time.sleep(delays[min(attempt, len(delays) - 1)])
        assert last_exc is not None
        raise last_exc

    @staticmethod
    def _extract_message_text(resp: Any) -> str:
        msg = resp.choices[0].message
        content = getattr(msg, "content", None)
        if isinstance(content, str) and content.strip():
            return content
        reasoning = getattr(msg, "reasoning_content", None)
        if isinstance(reasoning, str) and reasoning.strip():
            return reasoning
        return ""

    def complete_json(self, prompt: str, *, temperature: float = 0.2) -> Tuple[Dict[str, Any], int, int]:
        def _invoke(use_fmt: bool) -> Any:
            kwargs: Dict[str, Any] = {
                "model": self.model,
                "temperature": temperature,
                "messages": [{"role": "user", "content": prompt}],
            }
            if use_fmt:
                kwargs["response_format"] = {"type": "json_object"}
            return self.client.chat.completions.create(**kwargs)

        try:
            resp = self._call_with_retry(lambda: _invoke(self.use_json_mode))
        except Exception as exc:
            if self.use_json_mode and self._is_json_mode_unsupported(exc):
                # Disable JSON mode on this endpoint and immediately retry with prompt-enforced JSON
                self.use_json_mode = False
                resp = self._call_with_retry(lambda: _invoke(False))
            else:
                raise

        text = self._extract_message_text(resp)
        usage = getattr(resp, "usage", None)
        p_tok = int(usage.prompt_tokens) if usage and usage.prompt_tokens is not None else len(prompt) // 4
        c_tok = int(usage.completion_tokens) if usage and usage.completion_tokens is not None else len(text) // 4
        return extract_json_object(text), p_tok, c_tok

    def complete_text(self, prompt: str, *, temperature: float = 0.2) -> Tuple[str, int, int]:
        resp = self._call_with_retry(
            lambda: self.client.chat.completions.create(
                model=self.model,
                temperature=temperature,
                messages=[{"role": "user", "content": prompt}],
            )
        )
        text = self._extract_message_text(resp)
        usage = getattr(resp, "usage", None)
        p_tok = int(usage.prompt_tokens) if usage and usage.prompt_tokens is not None else len(prompt) // 4
        c_tok = int(usage.completion_tokens) if usage and usage.completion_tokens is not None else len(text) // 4
        return text, p_tok, c_tok


class KiloGatewayClient(OpenAICompatibleClient):
    """OpenAI-compatible client preconfigured for the Kilo Pass AI Gateway."""

    def __init__(
        self,
        model: str,
        *,
        api_key: Optional[str] = None,
        base_url: Optional[str] = None,
        model_family: Optional[str] = None,
        max_retries: int = 4,
        timeout: float = 90.0,
        use_json_mode: bool = True,
        extra_headers: Optional[Dict[str, str]] = None,
    ) -> None:
        super().__init__(
            model=model,
            api_key=api_key or os.environ.get("LLM_API_KEY"),
            base_url=base_url or os.environ.get("KILO_BASE_URL", DEFAULT_KILO_BASE_URL),
            model_family=model_family or model.split("/")[0],
            max_retries=max_retries,
            timeout=timeout,
            use_json_mode=use_json_mode,
            extra_headers=extra_headers,
        )


def discover_kilo_cheap_models(
    api_key: str,
    base_url: str = DEFAULT_KILO_BASE_URL,
) -> Dict[str, Any]:
    """Query the Kilo Pass AI Gateway /models catalog and rank cheap Qwen/DeepSeek/GLM IDs."""
    from openai import OpenAI  # type: ignore

    client = OpenAI(api_key=api_key, base_url=base_url, timeout=30.0)
    resp = client.models.list()
    all_ids = sorted({str(m.id) for m in getattr(resp, "data", []) if getattr(m, "id", None)})

    def _cheap_sort_key(mid: str) -> Tuple[int, str]:
        low = mid.lower()
        score = 50
        for bonus, kw in (
            (-20, "free"),
            (-15, "flash"),
            (-14, "air"),
            (-12, "mini"),
            (-10, "lite"),
            (-8, "30b"),
            (-8, "32b"),
            (-6, "chat"),
            (-4, "v3"),
            (+10, "max"),
            (+12, "pro"),
            (+15, "opus"),
            (+8, "thinking"),
        ):
            if kw in low:
                score += bonus
        return (score, mid)

    grouped: Dict[str, Any] = {"qwen": [], "deepseek": [], "glm": [], "all_count": len(all_ids)}
    for mid in all_ids:
        low = mid.lower()
        if "qwen" in low:
            grouped["qwen"].append(mid)
        if "deepseek" in low:
            grouped["deepseek"].append(mid)
        if "glm" in low:
            grouped["glm"].append(mid)

    for fam in ("qwen", "deepseek", "glm"):
        grouped[fam] = sorted(grouped[fam], key=_cheap_sort_key)
    return grouped


class AnthropicClient(BaseLLMClient):
    """Adapter for Anthropic Claude black-box API."""

    def __init__(
        self,
        model: str = "claude-sonnet-4-20250514",
        *,
        api_key: Optional[str] = None,
        model_family: str = "claude",
    ) -> None:
        import anthropic  # type: ignore

        self.model = model
        self.model_family = model_family
        self.client = anthropic.Anthropic(api_key=api_key or os.environ.get("ANTHROPIC_API_KEY"))

    def complete_json(self, prompt: str, *, temperature: float = 0.2) -> Tuple[Dict[str, Any], int, int]:
        text, p_tok, c_tok = self.complete_text(prompt, temperature=temperature)
        start = text.find("{")
        end = text.rfind("}")
        parsed = json.loads(text[start : end + 1]) if start != -1 and end != -1 else {}
        return parsed, p_tok, c_tok

    def complete_text(self, prompt: str, *, temperature: float = 0.2) -> Tuple[str, int, int]:
        resp = self.client.messages.create(
            model=self.model,
            max_tokens=1024,
            temperature=temperature,
            messages=[{"role": "user", "content": prompt}],
        )
        text = "".join(block.text for block in resp.content if getattr(block, "type", "") == "text")
        return text, int(resp.usage.input_tokens), int(resp.usage.output_tokens)


class GeminiClient(BaseLLMClient):
    """Adapter for Google Gemini black-box API."""

    def __init__(
        self,
        model: str = "gemini-2.5-flash",
        *,
        api_key: Optional[str] = None,
        model_family: str = "gemini",
    ) -> None:
        from google import genai  # type: ignore

        self.model = model
        self.model_family = model_family
        self.client = genai.Client(api_key=api_key or os.environ.get("GEMINI_API_KEY"))

    def complete_json(self, prompt: str, *, temperature: float = 0.2) -> Tuple[Dict[str, Any], int, int]:
        from google.genai import types  # type: ignore

        resp = self.client.models.generate_content(
            model=self.model,
            contents=prompt,
            config=types.GenerateContentConfig(
                temperature=temperature,
                response_mime_type="application/json",
            ),
        )
        text = resp.text or "{}"
        meta = getattr(resp, "usage_metadata", None)
        p_tok = int(getattr(meta, "prompt_token_count", len(prompt) // 4) or 0)
        c_tok = int(getattr(meta, "candidates_token_count", len(text) // 4) or 0)
        return json.loads(text), p_tok, c_tok

    def complete_text(self, prompt: str, *, temperature: float = 0.2) -> Tuple[str, int, int]:
        from google.genai import types  # type: ignore

        resp = self.client.models.generate_content(
            model=self.model,
            contents=prompt,
            config=types.GenerateContentConfig(temperature=temperature),
        )
        text = resp.text or ""
        meta = getattr(resp, "usage_metadata", None)
        p_tok = int(getattr(meta, "prompt_token_count", len(prompt) // 4) or 0)
        c_tok = int(getattr(meta, "candidates_token_count", len(text) // 4) or 0)
        return text, p_tok, c_tok


class AgentInterface:
    """High-level interface for an interior LLM agent v in I."""

    def extract(self, n_samples: int = 1) -> Tuple[AgentPayload, int, int]:
        """Run Round-0 (or Tier-2 m-sample) structured JSON extraction."""
        raise NotImplementedError

    def reprompt_diff(
        self,
        target_x_v: np.ndarray,
        interface_diff: str,
        pinned_citations: str,
    ) -> Tuple[AgentPayload, int, int]:
        """Case B selective re-prompt with compact interface diffs & pinned citations only."""
        raise NotImplementedError


class LiveLLMAgent(AgentInterface):
    """Wraps a real BaseLLMClient for a specific interior vertex v in I."""

    def __init__(
        self,
        agent_id: str,
        client: BaseLLMClient,
        field_names: Sequence[str],
        private_context: str,
        task_instruction: str,
    ) -> None:
        self.agent_id = agent_id
        self.client = client
        self.field_names = tuple(field_names)
        self.private_context = private_context
        self.task_instruction = task_instruction

    def _parse(self, data: Dict[str, Any], p_tok: int, c_tok: int) -> AgentPayload:
        bv = data.get("belief_vector", {})
        if not isinstance(bv, dict):
            bv = {}
        vec = np.array([_coerce_float(bv.get(f, 0.0)) for f in self.field_names], dtype=float)
        cb = data.get("confidence_band", "medium")
        if not isinstance(cb, (str, dict)):
            cb = "medium"
        raw_spans = data.get("evidence_spans", [])
        spans = raw_spans if isinstance(raw_spans, list) else []
        rationale = str(data.get("rationale", ""))
        return AgentPayload(
            agent_id=self.agent_id,
            model_family=self.client.model_family,
            belief_vector=vec,
            confidence_band=cb,
            evidence_spans=spans,
            rationale=rationale,
            prompt_tokens=p_tok,
            completion_tokens=c_tok,
        )

    def extract(self, n_samples: int = 1) -> Tuple[AgentPayload, int, int]:
        prompt = build_json_schema_prompt(
            agent_id=self.agent_id,
            field_names=self.field_names,
            private_context=self.private_context,
            task_instruction=self.task_instruction,
        )
        vecs = []
        tot_p, tot_c = 0, 0
        last_payload: Optional[AgentPayload] = None
        for _ in range(max(1, n_samples)):
            temp = 0.1 if n_samples == 1 else 0.4
            data, p_tok, c_tok = self.client.complete_json(prompt, temperature=temp)
            last_payload = self._parse(data, p_tok, c_tok)
            vecs.append(last_payload.belief_vector)
            tot_p += p_tok
            tot_c += c_tok
        assert last_payload is not None
        last_payload.belief_vector = np.mean(vecs, axis=0)
        last_payload.prompt_tokens = tot_p
        last_payload.completion_tokens = tot_c
        return last_payload, tot_p, tot_c

    def reprompt_diff(
        self,
        target_x_v: np.ndarray,
        interface_diff: str,
        pinned_citations: str,
    ) -> Tuple[AgentPayload, int, int]:
        prompt = build_json_schema_prompt(
            agent_id=self.agent_id,
            field_names=self.field_names,
            private_context=self.private_context,
            task_instruction=self.task_instruction,
            interface_diff=interface_diff,
            pinned_citations=pinned_citations,
        )
        data, p_tok, c_tok = self.client.complete_json(prompt, temperature=0.1)
        return self._parse(data, p_tok, c_tok), p_tok, c_tok


class MockStochasticAgent(AgentInterface):
    """Stochastic black-box agent simulator for reproducible offline testing & dry-runs.

    Models:
    - True private context state x_true (possibly corrupted when simulating a hallucinating agent)
    - Calibrated Gaussian/heavy-tailed extraction noise with covariance true_cov
    - Realistic prompt/completion token counts proportional to context & diff length
    - Partial contraction toward x_v^* upon Case B targeted re-prompting
    """

    def __init__(
        self,
        agent_id: str,
        model_family: str,
        mean_belief: np.ndarray,
        noise_cov: np.ndarray,
        rng: np.random.Generator,
        *,
        confidence_band: str = "medium",
        context_tokens: int = 420,
        completion_tokens: int = 130,
        reprompt_step: float = 0.72,
        sycophancy_bias: Optional[np.ndarray] = None,
    ) -> None:
        self.agent_id = agent_id
        self.model_family = model_family
        self.mean_belief = np.asarray(mean_belief, dtype=float).copy()
        self.noise_cov = np.atleast_2d(np.asarray(noise_cov, dtype=float))
        self.rng = rng
        self.confidence_band = confidence_band
        self.context_tokens = context_tokens
        self.completion_tokens = completion_tokens
        self.reprompt_step = reprompt_step
        self.sycophancy_bias = (
            np.zeros_like(self.mean_belief)
            if sycophancy_bias is None
            else np.asarray(sycophancy_bias, dtype=float).copy()
        )
        self._last_vec: Optional[np.ndarray] = None

    def reset_state(self, vec: Optional[np.ndarray] = None) -> None:
        """Reset mutable inter-round state before paired ablation runs."""
        self._last_vec = vec.copy() if vec is not None else None

    def extract(self, n_samples: int = 1) -> Tuple[AgentPayload, int, int]:
        samples = self.rng.multivariate_normal(self.mean_belief, self.noise_cov, size=max(1, n_samples))
        vec = np.mean(samples, axis=0)
        self._last_vec = vec.copy()
        p_tok = self.context_tokens * max(1, n_samples)
        c_tok = self.completion_tokens * max(1, n_samples)
        payload = AgentPayload(
            agent_id=self.agent_id,
            model_family=self.model_family,
            belief_vector=vec,
            confidence_band=self.confidence_band,
            rationale=f"Agent {self.agent_id} extracted beliefs from private slice.",
            prompt_tokens=p_tok,
            completion_tokens=c_tok,
        )
        return payload, p_tok, c_tok

    def reprompt_diff(
        self,
        target_x_v: np.ndarray,
        interface_diff: str,
        pinned_citations: str,
    ) -> Tuple[AgentPayload, int, int]:
        curr = self._last_vec if self._last_vec is not None else self.mean_belief
        noise = self.rng.multivariate_normal(np.zeros_like(curr), 0.35 * self.noise_cov)
        updated = curr + self.reprompt_step * (target_x_v - curr) + self.sycophancy_bias + noise
        self._last_vec = updated.copy()
        diff_tokens = max(80, (len(interface_diff) + len(pinned_citations)) // 4)
        p_tok = self.context_tokens + diff_tokens
        c_tok = self.completion_tokens
        payload = AgentPayload(
            agent_id=self.agent_id,
            model_family=self.model_family,
            belief_vector=updated,
            confidence_band=self.confidence_band,
            rationale=f"Agent {self.agent_id} reconciled conflicting interface fields.",
            prompt_tokens=p_tok,
            completion_tokens=c_tok,
        )
        return payload, p_tok, c_tok
