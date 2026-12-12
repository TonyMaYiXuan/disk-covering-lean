module

public import DiskCovering.N14.Lower.Candidate.Minimum
public import DiskCovering.N14.Lower.Classification.ModelRealization
public import DiskCovering.N14.Lower.Classification.ModelInput

@[expose] public section

/-! Real consumer of the complete classified candidate. The original
40-node full realization is transported once to root labels, and its eight
active face witnesses are pulled back by the checked 32-node injection. -/
namespace DiskCovering.N14.Lower.Candidate.Consumer
open Geometry.Basic (length vsub)
open scoped BigOperators
open DiskCovering.N14.Lower.Classification Classification.ModelTransport Classification.ModelInput DiskCovering.N14.Lower.Candidate.Response

attribute [local irreducible] DiskCovering.N14.Lower.Candidate.Response.edges

theorem root_model_impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D rootModel) (hρ : ρ < radius) : False := by
  let g : Anchor → ℝ := fun i => R.turn (i.val+1)-R.turn i.val
  let x := DiskCovering.N14.Lower.Candidate.AngleSimplex.ofGaps g
  have hx : DiskCovering.N14.Lower.Candidate.AngleSimplex.Simplex x := DiskCovering.N14.Lower.Candidate.AngleSimplex.ofGaps_mem g
    (fun i => by simpa only [g,responsibilityCap,responsibilityCapRat,DiskCovering.N14.Lower.Candidate.AngleSimplex.cap]
      using (R.gap_domain i).2)
    (DiskCovering.N14.Lower.Candidate.AngleSimplex.lifted_gaps_sum R.turn R.turn_period)
  let z : Vertex → Point := fun v => R.point (Classification.ModelTransport.labelAt activeIntoFull v.val)
  have ha (i : Anchor) : z (anchorIndex i)=
      (Real.cos (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x i),Real.sin (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x i)) := by
    have hid : Classification.ModelTransport.labelAt activeIntoFull (anchorIndex i).val=i.val := by
      have hf : ∀ i : Anchor, Classification.ModelTransport.labelAt activeIntoFull (anchorIndex i).val=i.val := by
        decide +kernel
      exact hf i
    change R.point (Classification.ModelTransport.labelAt activeIntoFull (anchorIndex i).val)=_
    rw [hid,R.anchor_phase i]
    have ht := DiskCovering.N14.Lower.Candidate.AngleSimplex.lifted_angle R.turn R.turn_zero i
    change DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x i=2*Real.pi*R.turn i.val at ht
    simp only [ht,Geometry.UnitDiskVoronoi.boundaryPoint]
  have he (e : Edge) : length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ :=
    Classification.ModelInput.active_rods R.point ρ R.rods ((edges e).1.val,(edges e).2.val) (DiskCovering.N14.Lower.Candidate.Response.edge_mem e)
  exact DiskCovering.N14.Lower.Candidate.Minimum.strict_realization_impossible z ρ hρ x hx ha he

theorem candidate_impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model555433) (hρ : ρ < radius) : False :=
  root_model_impossible (R.transport modelToRoot candidate_model_check) hρ

end DiskCovering.N14.Lower.Candidate.Consumer
