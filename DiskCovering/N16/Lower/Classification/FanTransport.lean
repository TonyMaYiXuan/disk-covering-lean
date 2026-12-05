module

public import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.FanRodMap
public import DiskCovering.N16.Lower.Classification.TwoCoreTransport

@[expose] public section

/-! Compose a checked fan-model rod map with actual two-core witnesses. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16
open DiskCovering.N16.Classification.Model
open DiskCovering.N16.Classification

noncomputable section

/-- A checked original-model map transports actual source-face witnesses and
    anchor rods.  The source fan labeling and angular domain are supplied by
    the geometric parameter-extraction step. -/
theorem twoCore_case_of_fan_map (ρ : ℝ) (s : TwoCoreInput ρ)
    (key : FanKey) (m : FanMap) (hi : m.caseIndex < 176)
    (hmap : fanRodMapCheck key m = true)
    (fanSourceNode : ℕ → ℕ) (T : Point → Point) (u : Fin 16 → ℝ)
    (hangular : CaseAngularDomain ⟨m.caseIndex, hi⟩ u)
    (hisometry : ∀ p q, length (vsub (T p) (T q)) = length (vsub p q))
    (hanchor : ∀ i : Fin 16, i.val < Classification.Input.caseBoundary ⟨m.caseIndex, hi⟩ →
      T (twoCoreNode ρ s (fanSourceNode (fanInverseNode key m i.val))) =
        (Real.cos (2*Real.pi*u i), Real.sin (2*Real.pi*u i)))
    (hsource : ∀ e ∈ auxiliary key.boundary (fanFaces key),
      (fanSourceNode e.1, fanSourceNode e.2) ∈ auxiliary s.B s.faces ∨
      (fanSourceNode e.2, fanSourceNode e.1) ∈ auxiliary s.B s.faces) :
    CaseRealization ⟨m.caseIndex, hi⟩ u
      (fun i => T (twoCoreNode ρ s (fanSourceNode (fanInverseNode key m i)))) ρ := by
  apply twoCore_case_of_node_transport ρ s ⟨m.caseIndex, hi⟩ u
    (fun i => fanSourceNode (fanInverseNode key m i)) T hangular hisometry hanchor
  intro e he
  rcases fanRodMapCheck_sound key m hi hmap e he with hforward | hreverse
  · exact hsource _ hforward
  · rcases hsource _ hreverse with h₁ | h₂
    · exact Or.inr h₁
    · exact Or.inl h₂

end
end DiskCovering.N16.Classification
