"""Core data structures for Augmented Dirichlet-Pinned Cellular Sheaves.

Implements Section 3.1 of the paper:
- Vertex partition V = I (interior LLM agents) disjoint-union B (hard Dirichlet boundaries)
- Heterogeneous vertex stalks R^{d_v} and edge stalks R^{d_e}
- Linear restriction maps F_{u <= e}, F_{v <= e} with optional affine offsets b_e
- Support for equality constraints (E_eq) and one-sided directional inequalities (E_ineq)
- Augmented observation-boundary assembly (delta_tilde_I, c_tilde, Sigma_tilde)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Literal, Optional, Sequence, Tuple

import numpy as np


@dataclass(frozen=True)
class VertexSpec:
    """Specification of a vertex in the coordination graph G = (I U B, E)."""

    id: str
    dim: int
    is_boundary: bool = False
    field_names: Tuple[str, ...] = ()
    model_family: str = "default"
    verify_cost: float = 1.0

    def __post_init__(self) -> None:
        if self.dim <= 0:
            raise ValueError(f"Vertex '{self.id}' stalk dimension must be positive, got {self.dim}.")
        if self.field_names and len(self.field_names) != self.dim:
            raise ValueError(
                f"Vertex '{self.id}' field_names length ({len(self.field_names)}) "
                f"must equal dim ({self.dim})."
            )
        if self.verify_cost <= 0:
            raise ValueError(f"Vertex '{self.id}' verify_cost must be positive.")


@dataclass
class EdgeSpec:
    """Oriented constraint edge e = (source -> target) in E = E_eq U E_ineq.

    Conventions (Section 3.1):
    - Equality edge ('equality'): enforces F_target x_target - F_source x_source = offset.
    - Inequality edge ('inequality'): enforces F_source x_source - F_target x_target <= offset,
      requiring diagonal covariance (Sigma_e > 0) for strict convexity of Eq. (6).
    """

    id: str
    source: str
    target: str
    F_source: np.ndarray
    F_target: np.ndarray
    offset: Optional[np.ndarray] = None
    covariance: Optional[np.ndarray] = None
    kind: Literal["equality", "inequality"] = "equality"
    verify_cost: float = 1.0
    description: str = ""

    def __post_init__(self) -> None:
        self.F_source = np.atleast_2d(np.asarray(self.F_source, dtype=float))
        self.F_target = np.atleast_2d(np.asarray(self.F_target, dtype=float))
        if self.F_source.shape[0] != self.F_target.shape[0]:
            raise ValueError(
                f"Edge '{self.id}': F_source rows ({self.F_source.shape[0]}) "
                f"!= F_target rows ({self.F_target.shape[0]})."
            )
        d_e = self.F_source.shape[0]
        if self.offset is None:
            self.offset = np.zeros(d_e, dtype=float)
        else:
            self.offset = np.asarray(self.offset, dtype=float).reshape(d_e)

        if self.covariance is None:
            self.covariance = np.eye(d_e, dtype=float)
        else:
            cov = np.asarray(self.covariance, dtype=float)
            if cov.ndim == 0:
                cov = float(cov) * np.eye(d_e, dtype=float)
            elif cov.ndim == 1:
                cov = np.diag(cov)
            if cov.shape != (d_e, d_e):
                raise ValueError(f"Edge '{self.id}': covariance shape {cov.shape} != ({d_e}, {d_e}).")
            self.covariance = 0.5 * (cov + cov.T)

        if self.kind == "inequality":
            off_diag = self.covariance - np.diag(np.diag(self.covariance))
            if not np.allclose(off_diag, 0.0, atol=1e-12):
                raise ValueError(
                    f"Inequality edge '{self.id}' requires diagonal covariance Sigma_e > 0 "
                    "to guarantee strict convexity (Eq. 6)."
                )
            if np.any(np.diag(self.covariance) <= 0.0):
                raise ValueError(f"Inequality edge '{self.id}' diagonal variances must be > 0.")

        if self.verify_cost <= 0:
            raise ValueError(f"Edge '{self.id}' verify_cost must be positive.")

    @property
    def dim(self) -> int:
        return int(self.F_source.shape[0])


@dataclass
class AssembledSystem:
    """Matrix representation of the assembled relative and augmented sheaf."""

    delta_I: np.ndarray
    delta_B: np.ndarray
    b: np.ndarray
    c: np.ndarray
    Sigma: np.ndarray
    Omega: np.ndarray
    delta_tilde_I: np.ndarray
    c_tilde: np.ndarray
    Sigma_tilde: np.ndarray
    eq_edge_slices: Dict[str, slice]
    obs_edge_slices: Dict[str, slice]
    interior_slices: Dict[str, slice]
    # Directional inequality coordinates a_j^T x_I - beta_j <= 0 (variance sigma_j^2)
    ineq_A: np.ndarray
    ineq_beta: np.ndarray
    ineq_var: np.ndarray
    ineq_edge_ids: List[str]
    ineq_edge_slices: Dict[str, slice]


class CellularSheaf:
    """Dirichlet-pinned cellular sheaf on an oriented coordination graph G = (I U B, E)."""

    def __init__(
        self,
        vertices: Sequence[VertexSpec],
        edges: Sequence[EdgeSpec],
    ) -> None:
        self.vertices: Dict[str, VertexSpec] = {}
        self.interior_ids: List[str] = []
        self.boundary_ids: List[str] = []

        for v in vertices:
            if v.id in self.vertices:
                raise ValueError(f"Duplicate vertex id '{v.id}'.")
            self.vertices[v.id] = v
            if v.is_boundary:
                self.boundary_ids.append(v.id)
            else:
                self.interior_ids.append(v.id)

        self.edges: Dict[str, EdgeSpec] = {}
        self.eq_edge_ids: List[str] = []
        self.ineq_edge_ids: List[str] = []

        for e in edges:
            if e.id in self.edges:
                raise ValueError(f"Duplicate edge id '{e.id}'.")
            if e.source not in self.vertices or e.target not in self.vertices:
                raise ValueError(f"Edge '{e.id}' references unknown vertex ({e.source} -> {e.target}).")
            u_spec = self.vertices[e.source]
            v_spec = self.vertices[e.target]
            if u_spec.is_boundary and v_spec.is_boundary:
                raise ValueError(
                    f"Edge '{e.id}' connects two boundary vertices ({e.source}, {e.target}); "
                    "direct B-B consistency should be verified prior to sheaf inference."
                )
            if e.F_source.shape[1] != u_spec.dim:
                raise ValueError(
                    f"Edge '{e.id}': F_source cols ({e.F_source.shape[1]}) != dim({e.source}) ({u_spec.dim})."
                )
            if e.F_target.shape[1] != v_spec.dim:
                raise ValueError(
                    f"Edge '{e.id}': F_target cols ({e.F_target.shape[1]}) != dim({e.target}) ({v_spec.dim})."
                )
            self.edges[e.id] = e
            if e.kind == "equality":
                self.eq_edge_ids.append(e.id)
            else:
                self.ineq_edge_ids.append(e.id)

        # Precompute index slices for I and B
        self.interior_slices: Dict[str, slice] = {}
        offset = 0
        for vid in self.interior_ids:
            d = self.vertices[vid].dim
            self.interior_slices[vid] = slice(offset, offset + d)
            offset += d
        self.n_I = offset

        self.boundary_slices: Dict[str, slice] = {}
        offset = 0
        for wid in self.boundary_ids:
            d = self.vertices[wid].dim
            self.boundary_slices[wid] = slice(offset, offset + d)
            offset += d
        self.n_B = offset

        self.m_E_eq = sum(self.edges[eid].dim for eid in self.eq_edge_ids)
        self.m_E_ineq = sum(self.edges[eid].dim for eid in self.ineq_edge_ids)

    def pack_interior(self, values: Dict[str, np.ndarray]) -> np.ndarray:
        """Stack per-agent belief vectors into x_I in R^{n_I}."""
        vec = np.zeros(self.n_I, dtype=float)
        for vid in self.interior_ids:
            arr = np.asarray(values[vid], dtype=float).reshape(self.vertices[vid].dim)
            vec[self.interior_slices[vid]] = arr
        return vec

    def unpack_interior(self, x_I: np.ndarray) -> Dict[str, np.ndarray]:
        """Split x_I in R^{n_I} back into per-agent belief vectors."""
        x_I = np.asarray(x_I, dtype=float).reshape(self.n_I)
        return {vid: x_I[self.interior_slices[vid]].copy() for vid in self.interior_ids}

    def pack_boundary(self, y_B_dict: Optional[Dict[str, np.ndarray]] = None) -> np.ndarray:
        """Stack pinned boundary vectors into y_B in R^{n_B}."""
        vec = np.zeros(self.n_B, dtype=float)
        if not self.boundary_ids:
            return vec
        if y_B_dict is None:
            raise ValueError("y_B_dict must be provided when boundary set B is non-empty.")
        for wid in self.boundary_ids:
            arr = np.asarray(y_B_dict[wid], dtype=float).reshape(self.vertices[wid].dim)
            vec[self.boundary_slices[wid]] = arr
        return vec

    def assemble(
        self,
        x_hat_I: Dict[str, np.ndarray],
        Omega_dict: Dict[str, np.ndarray],
        y_B_dict: Optional[Dict[str, np.ndarray]] = None,
    ) -> AssembledSystem:
        """Assemble the relative coboundary and augmented observation-boundary system (Eq. 2)."""
        x_hat_vec = self.pack_interior(x_hat_I)
        y_B_vec = self.pack_boundary(y_B_dict)

        # Build Omega = blkdiag(Omega_v)_{v in I}
        Omega = np.zeros((self.n_I, self.n_I), dtype=float)
        for vid in self.interior_ids:
            d = self.vertices[vid].dim
            sl = self.interior_slices[vid]
            cov = np.asarray(Omega_dict[vid], dtype=float)
            if cov.ndim == 0:
                cov = float(cov) * np.eye(d, dtype=float)
            elif cov.ndim == 1:
                cov = np.diag(cov)
            if cov.shape != (d, d):
                raise ValueError(f"Omega['{vid}'] shape {cov.shape} != ({d}, {d}).")
            Omega[sl, sl] = 0.5 * (cov + cov.T)

        # Build equality blocks (delta_I, delta_B, b, Sigma)
        delta_I = np.zeros((self.m_E_eq, self.n_I), dtype=float)
        delta_B = np.zeros((self.m_E_eq, self.n_B), dtype=float)
        b_vec = np.zeros(self.m_E_eq, dtype=float)
        Sigma = np.zeros((self.m_E_eq, self.m_E_eq), dtype=float)

        eq_edge_slices: Dict[str, slice] = {}
        row = 0
        for eid in self.eq_edge_ids:
            e = self.edges[eid]
            sl = slice(row, row + e.dim)
            eq_edge_slices[eid] = sl
            u_spec = self.vertices[e.source]
            v_spec = self.vertices[e.target]
            # (delta_F x)_e = F_target x_target - F_source x_source
            if v_spec.is_boundary:
                delta_B[sl, self.boundary_slices[e.target]] += e.F_target
            else:
                delta_I[sl, self.interior_slices[e.target]] += e.F_target

            if u_spec.is_boundary:
                delta_B[sl, self.boundary_slices[e.source]] -= e.F_source
            else:
                delta_I[sl, self.interior_slices[e.source]] -= e.F_source

            b_vec[sl] = e.offset
            Sigma[sl, sl] = e.covariance
            row += e.dim

        c_vec = b_vec - (delta_B @ y_B_vec if self.n_B > 0 else 0.0)

        # Stack augmented system (Eq. 2)
        delta_tilde_I = np.vstack([delta_I, np.eye(self.n_I, dtype=float)])
        c_tilde = np.concatenate([c_vec, x_hat_vec])
        Sigma_tilde = np.zeros((self.m_E_eq + self.n_I, self.m_E_eq + self.n_I), dtype=float)
        if self.m_E_eq > 0:
            Sigma_tilde[: self.m_E_eq, : self.m_E_eq] = Sigma
        Sigma_tilde[self.m_E_eq :, self.m_E_eq :] = Omega

        obs_edge_slices: Dict[str, slice] = {}
        for vid in self.interior_ids:
            isl = self.interior_slices[vid]
            obs_edge_slices[vid] = slice(self.m_E_eq + isl.start, self.m_E_eq + isl.stop)

        # Build inequality rows: a_j^T x_I - beta_j <= 0 (Section 3.1 Eq. 6 & Appendix C)
        ineq_A = np.zeros((self.m_E_ineq, self.n_I), dtype=float)
        ineq_beta = np.zeros(self.m_E_ineq, dtype=float)
        ineq_var = np.zeros(self.m_E_ineq, dtype=float)
        ineq_edge_slices: Dict[str, slice] = {}

        row = 0
        for eid in self.ineq_edge_ids:
            e = self.edges[eid]
            sl = slice(row, row + e.dim)
            ineq_edge_slices[eid] = sl
            u_spec = self.vertices[e.source]
            v_spec = self.vertices[e.target]
            # F_source x_source - F_target x_target <= offset
            rhs = e.offset.copy()
            if u_spec.is_boundary:
                rhs = rhs - e.F_source @ y_B_vec[self.boundary_slices[e.source]]
            else:
                ineq_A[sl, self.interior_slices[e.source]] += e.F_source

            if v_spec.is_boundary:
                rhs = rhs + e.F_target @ y_B_vec[self.boundary_slices[e.target]]
            else:
                ineq_A[sl, self.interior_slices[e.target]] -= e.F_target

            ineq_beta[sl] = rhs
            ineq_var[sl] = np.diag(e.covariance)
            row += e.dim

        return AssembledSystem(
            delta_I=delta_I,
            delta_B=delta_B,
            b=b_vec,
            c=c_vec,
            Sigma=Sigma,
            Omega=Omega,
            delta_tilde_I=delta_tilde_I,
            c_tilde=c_tilde,
            Sigma_tilde=Sigma_tilde,
            eq_edge_slices=eq_edge_slices,
            obs_edge_slices=obs_edge_slices,
            interior_slices=dict(self.interior_slices),
            ineq_A=ineq_A,
            ineq_beta=ineq_beta,
            ineq_var=ineq_var,
            ineq_edge_ids=list(self.ineq_edge_ids),
            ineq_edge_slices=ineq_edge_slices,
        )

    def with_pinned_vertex(
        self,
        vertex_id: str,
        y_value: np.ndarray,
        existing_y_B: Optional[Dict[str, np.ndarray]] = None,
    ) -> Tuple["CellularSheaf", Dict[str, np.ndarray]]:
        """Pin a verified interior agent into the hard boundary set B.

        Any edge connecting the newly pinned vertex to another existing boundary vertex is
        dropped (B-B compatibility is checked directly).
        """
        if vertex_id not in self.vertices:
            raise KeyError(f"Unknown vertex '{vertex_id}'.")
        new_vertices: List[VertexSpec] = []
        for v in self.vertices.values():
            if v.id == vertex_id:
                new_vertices.append(
                    VertexSpec(
                        id=v.id,
                        dim=v.dim,
                        is_boundary=True,
                        field_names=v.field_names,
                        model_family=v.model_family,
                        verify_cost=v.verify_cost,
                    )
                )
            else:
                new_vertices.append(v)

        boundary_set = set(self.boundary_ids) | {vertex_id}
        new_edges = [
            e
            for e in self.edges.values()
            if not (e.source in boundary_set and e.target in boundary_set)
        ]
        new_y_B = dict(existing_y_B or {})
        new_y_B[vertex_id] = np.asarray(y_value, dtype=float).reshape(self.vertices[vertex_id].dim)
        return CellularSheaf(new_vertices, new_edges), new_y_B

    def without_edge(self, edge_id: str) -> "CellularSheaf":
        """Return a copy of the sheaf with a single constraint edge excised."""
        if edge_id not in self.edges:
            raise KeyError(f"Unknown edge '{edge_id}'.")
        new_edges = [e for eid, e in self.edges.items() if eid != edge_id]
        return CellularSheaf(list(self.vertices.values()), new_edges)

    def with_updated_edge(
        self,
        edge_id: str,
        *,
        offset: Optional[np.ndarray] = None,
        covariance: Optional[np.ndarray] = None,
        F_source: Optional[np.ndarray] = None,
        F_target: Optional[np.ndarray] = None,
    ) -> "CellularSheaf":
        """Return a copy of the sheaf with a verified/repaired constraint edge."""
        if edge_id not in self.edges:
            raise KeyError(f"Unknown edge '{edge_id}'.")
        new_edges: List[EdgeSpec] = []
        for eid, e in self.edges.items():
            if eid == edge_id:
                new_edges.append(
                    EdgeSpec(
                        id=e.id,
                        source=e.source,
                        target=e.target,
                        F_source=e.F_source if F_source is None else F_source,
                        F_target=e.F_target if F_target is None else F_target,
                        offset=e.offset if offset is None else offset,
                        covariance=e.covariance if covariance is None else covariance,
                        kind=e.kind,
                        verify_cost=e.verify_cost,
                        description=e.description,
                    )
                )
            else:
                new_edges.append(e)
        return CellularSheaf(list(self.vertices.values()), new_edges)
