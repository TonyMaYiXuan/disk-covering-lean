module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.TwoCoreAux
public import DiskCovering.N16.Lower.Classification.CaseRealization

@[expose] public section

/-! Generic transport of actual source rods to an original case model. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16
open DiskCovering.N16.Classification.Model
open DiskCovering.N16.Classification

noncomputable section

/-- Once the original case's node permutation, angular domain and anchor
    normalization are established, its witnesses and rods are transported
    from the same actual two-core input through a distance-preserving map. -/
theorem twoCore_case_of_node_transport (ρ : ℝ) (s : TwoCoreInput ρ)
    (k : Fin 176) (u : Fin 16 → ℝ) (sourceNode : ℕ → ℕ) (T : Point → Point)
    (hangular : CaseAngularDomain k u)
    (hisometry : ∀ p q, length (vsub (T p) (T q)) = length (vsub p q))
    (hanchor : ∀ i : Fin 16, i.val < Classification.Input.caseBoundary k →
      T (twoCoreNode ρ s (sourceNode i.val)) =
        (Real.cos (2*Real.pi*u i), Real.sin (2*Real.pi*u i)))
    (hedges : ∀ e ∈ auxiliary (Classification.Input.caseBoundary k) (Classification.Input.caseFaces k),
      (sourceNode e.1, sourceNode e.2) ∈ auxiliary s.B s.faces ∨
      (sourceNode e.2, sourceNode e.1) ∈ auxiliary s.B s.faces) :
    CaseRealization k u (fun i => T (twoCoreNode ρ s (sourceNode i))) ρ := by
  refine ⟨s.radius_nonneg, hangular, hanchor, ?_⟩
  intro e he
  rw [hisometry]
  rcases hedges e he with hforward | hreverse
  · exact twoCoreAuxiliary_rods ρ s _ hforward
  · rw [length_vsub_swap]
    exact twoCoreAuxiliary_rods ρ s _ hreverse

end
end DiskCovering.N16.Classification
