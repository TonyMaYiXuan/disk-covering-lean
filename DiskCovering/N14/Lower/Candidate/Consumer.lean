module

public import DiskCovering.N14.Lower.Candidate.Minimum
public import DiskCovering.N14.Lower.Classification.ModelRealization
public import DiskCovering.N14.Lower.Classification.ModelInput

@[expose] public section

/-! Real consumer of the complete classified candidate. The original
40-node full realization is transported once to root labels, and its eight
active face witnesses are pulled back by the checked 32-node injection. -/
namespace DiskCovering.N14.Candidate.Consumer
open scoped BigOperators
open Classification Classification.ModelTransport Classification.ModelInput Response

attribute [local irreducible] Response.edges

theorem root_model_impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D rootModel) (hρ : ρ < radius) : False := by
  let g : Anchor → ℝ := fun i => R.turn (i.val+1)-R.turn i.val
  let x := AngleSimplex.ofGaps g
  have hx : AngleSimplex.Simplex x := AngleSimplex.ofGaps_mem g
    (fun i => by simpa only [g,responsibilityCap,responsibilityCapRat,AngleSimplex.cap]
      using (R.gap_domain i).2)
    (AngleSimplex.lifted_gaps_sum R.turn R.turn_period)
  let z : Vertex → Point := fun v => R.point (ModelTransport.labelAt activeIntoFull v.val)
  have ha (i : Anchor) : z (anchorIndex i)=
      (Real.cos (AngleSimplex.angle x i),Real.sin (AngleSimplex.angle x i)) := by
    have hid : ModelTransport.labelAt activeIntoFull (anchorIndex i).val=i.val := by
      have hf : ∀ i : Anchor, ModelTransport.labelAt activeIntoFull (anchorIndex i).val=i.val := by
        decide +kernel
      exact hf i
    change R.point (ModelTransport.labelAt activeIntoFull (anchorIndex i).val)=_
    rw [hid,R.anchor_phase i]
    have ht := AngleSimplex.lifted_angle R.turn R.turn_zero i
    change AngleSimplex.angle x i=2*Real.pi*R.turn i.val at ht
    simp only [ht,UnitDiskVoronoi.boundaryPoint]
  have he (e : Edge) : length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ :=
    ModelInput.active_rods R.point ρ R.rods ((edges e).1.val,(edges e).2.val) (Response.edge_mem e)
  exact Minimum.strict_realization_impossible z ρ hρ x hx ha he

theorem candidate_impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model555433) (hρ : ρ < radius) : False :=
  root_model_impossible (R.transport modelToRoot candidate_model_check) hρ

end DiskCovering.N14.Candidate.Consumer
