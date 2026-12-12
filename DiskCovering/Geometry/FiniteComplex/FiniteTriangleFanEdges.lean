module

public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
meta import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan

@[expose] public section

/-! The triangle-state convention agrees with an actual oriented edge set,
including every possible cyclic ordering of the same three labels. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan

def frameEdges {n : ℕ} (p q r : Fin n) : Finset (Fin n × Fin n) :=
  {(p,q), (q,r), (r,p)}

def frameState {n : ℕ} (t : Triangle n) (p q r : Fin n) : Fin 3 :=
  if (t.1, t.2.1) ∈ frameEdges p q r then 1 else 2

def frameEdgeMatch {n : ℕ} (t : Triangle n) (p q r u v : Fin n) : Prop :=
  p ≠ q → p ≠ r → q ≠ r → vertices t = {p,q,r} →
    orientation (frameState t p q r) * edgeSign t u v =
      (if (u,v) ∈ frameEdges p q r then (1 : ℤ) else 0) -
        (if (v,u) ∈ frameEdges p q r then 1 else 0)

instance {n : ℕ} (t : Triangle n) (p q r u v : Fin n) :
    Decidable (frameEdgeMatch t p q r u v) := by
  unfold frameEdgeMatch
  infer_instance

/-- Reordering an actual four-site face preserves its directed edge weight. -/
theorem triangles4_frame_edge_match : ∀ (j : Fin 4) (p q r u v : Fin 4),
    frameEdgeMatch (triangles4 j) p q r u v := by
  native_decide

/-- Reordering an actual five-site face preserves its directed edge weight. -/
theorem triangles5_frame_edge_match : ∀ (j : Fin 10) (p q r u v : Fin 5),
    frameEdgeMatch (triangles5 j) p q r u v := by
  native_decide

end DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
