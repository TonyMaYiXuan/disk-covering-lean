module

public import DiskCovering.N22.Lower.Residual.ActualScalarExclusion
public import DiskCovering.N22.Lower.Classification.D3AnnulusResources
public import DiskCovering.N22.Lower.Residual.D3AnnulusRealization
public import DiskCovering.N22.Lower.Residual.D3CandidateRealization
public import DiskCovering.N22.Lower.Residual.D3DefectNetwork
public import DiskCovering.N22.Lower.Residual.D3EarFanNetwork

@[expose] public section

/-!
The complete actual D3 lower branch.  The true inner-ear gate first forces
a full seven-wheel.  Its actual annulus has zero or one exterior ear, and
all core gaps lie in {0,1,2}.  The finite network alternatives below retain
the same physical sites, face witnesses, owner arcs and boundary pins.

This is a source-level complete proof, authored without running Lean.
-/

namespace DiskCovering.N22.Residual.D3Lower

open Classification UnitDiskVoronoi FiniteDirectedCycles
open Certificates.CombinatorialCoverage D3Shape
open scoped BigOperators Classical
noncomputable section

theorem actual_annulus_excludes {D : StrictVoronoiCover} (C : D.ActualAngularCycle)
    (hB : D.B=14) (hk : C.cycle.length=7) (A : C.D3Annulus) : False := by
  let E := A.physical hB hk
  by_cases hmany : 2≤(gapTwos E.gap).card
  · obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1<(gapTwos E.gap).card by omega)
    exact D3TwoFanNetwork.excludes_two_gaps E i j hij
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  by_cases hzero : (gapTwos E.gap).card=0
  · cases he : E.ear with
    | none =>
        have hsum : (∑ i,(E.gap i).val)=7 := by
          simpa [midCount,he] using E.valid.1
        exact E.candidate_excludes
          (no_twos_no_outer_ear E.gap hsum hzero) he
    | some e =>
        exact D3DefectNetwork.ear_no_twos_excludes E
          (by rw [he]; simp) hzero
  have hone : (gapTwos E.gap).card=1 := by omega
  cases he : E.ear with
  | none => exact D3DefectNetwork.one_transfer_excludes E he hone
  | some e =>
      have hex : ∃ i,E.gap i=2 := by
        obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(gapTwos E.gap).card by omega)
        exact ⟨i,(Finset.mem_filter.mp hi).2⟩
      apply D3EarFanNetwork.excludes_adjacent E e he hex
      intro i hi
      have hear : A.shapeEar hk=some e := he
      obtain ⟨o,ho,hge,hprev,hnext⟩ := A.earFan_spec ((A.shapeEar_some hk e).mp hear)
      have hgap : A.gap (A.shapeIndex hk i)=2 := by
        have hv := congrArg Fin.val hi
        exact hv
      rcases A.ear_adjacent_two hB hk o ho (A.shapeIndex hk e)
        hge hprev hnext (A.shapeIndex hk i) hgap with hnext | hprevious
      · left
        apply (finCongr hk.symm).injective
        exact hnext.trans (A.shapeIndex_next hk e).symm
      · right
        apply (finCongr hk.symm).injective
        exact hprevious.trans (A.shapeIndex_previous hk e).symm

/-- Every strict competitor in the complete D3 parent domain is excluded.
The annulus is constructed from its own true Voronoi diagram here. -/
theorem excluded (D : StrictVoronoiCover) (C : D.ActualAngularCycle)
    (h : C.parentCase .d3) : False := by
  obtain ⟨hB,_,hk,_,_⟩ := h
  let A : C.D3Annulus := Classical.choice (C.fourteen_seven_actual_annulus hB hk)
  exact actual_annulus_excludes C hB hk A

end
end DiskCovering.N22.Residual.D3Lower
