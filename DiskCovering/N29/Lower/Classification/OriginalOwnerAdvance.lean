module

public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation

@[expose] public section

/-! Positive radial advance at each actual ordered switch, including ties of
four other centers. The true squared radial wall gives the strict sign. -/
namespace DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance
open Geometry.Basic (cross dot no_bisector_tangent_to_unit_boundary sqDist_pos sqNorm sqNorm_nonneg unitDisk_iff)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open Set Filter
open scoped Topology

theorem switch_sign {M n b : Nat} {d : Fin n→Point} {r : ℝ} {o : Fin b→Fin n} {t : TurnBox b}
    (L : CappedMinimum M n r d) (H : StrictArcFamily o d t) {i : Fin b} (different : o i≠o (cycleNext i)) :
    cross (Geometry.Basic.vsub (d (o (cycleNext i))) (d (o i))) (switchPoint t i)<0 := by
  let a := o i
  let b := o (cycleNext i)
  let u := (t i.succ).val
  let s := (t i.castSucc).val
  obtain ⟨_,tie,_⟩ := H.closed_arcs.switch_incidence L.covering i
  have ht : boundaryDistanceDifference d a b u=0 := sub_eq_zero.mpr tie
  have inDisk (j : Fin n) : inUnitDisk (d j) := (unitDisk_iff _).mpr
    (by nlinarith only [L.radial_wall j,sq_nonneg r])
  have nz : cross (Geometry.Basic.vsub (d b) (d a)) (boundaryPoint u)≠0 := fun hz =>
    no_bisector_tangent_to_unit_boundary (inDisk a) (inDisk b) (L.distinct.ne different)
      (boundaryPoint_sqNorm u) hz tie
  change cross (Geometry.Basic.vsub (d b) (d a)) (boundaryPoint u)<0
  by_contra fail
  have pos : 0<cross (Geometry.Basic.vsub (d b) (d a)) (boundaryPoint u) := lt_of_le_of_ne (le_of_not_gt fail) nz.symm
  have derivNeg : deriv (boundaryDistanceDifference d a b) u<0 := by
    rw [(hasDerivAt_boundaryDistanceDifference d a b u).deriv]
    exact mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) pos
  have sign := eventually_nhdsWithin_sign_eq_of_deriv_neg derivNeg ht
  have us : s<u := by exact sub_pos.mp (H.gap_positive i)
  have left : ∀ᶠ v in nhdsWithin u (Set.Iio u),s<v :=
    (show ∀ᶠ v in nhds u,s<v from Ioi_mem_nhds us).filter_mono nhdsWithin_le_nhds
  have near : ∀ᶠ v in nhdsWithin u (Set.Iio u),
      SignType.sign (boundaryDistanceDifference d a b v)=SignType.sign (u-v) ∧ s<v ∧ v<u := by
    filter_upwards [sign.filter_mono nhdsWithin_le_nhds,left,self_mem_nhdsWithin] with v h l r
    exact ⟨h,l,r⟩
  obtain ⟨v,yes,lv,vu⟩ := near.exists
  have positive : 0<boundaryDistanceDifference d a b v := by
    apply sign_eq_one_iff.mp
    exact yes.trans (sign_eq_one_iff.mpr (sub_pos.mpr vu))
  have no := (H.closed_arcs.cell_at i ⟨lv.le,vu.le⟩).2 b
  exact (not_lt_of_ge (sub_nonpos.mpr no)) positive

theorem actual_cross {M n b : Nat} {d : Fin n→Point} {r : ℝ} {o : Fin b→Fin n} {t : TurnBox b}
    (L : CappedMinimum M n r d) (H : StrictArcFamily o d t) {i : Fin b} (different : o i≠o (cycleNext i)) :
    0<cross (d (o i)) (d (o (cycleNext i))) := by
  let a := d (o i)
  let b := d (o (cycleNext i))
  let z := switchPoint t i
  let m : Point := ((a.1+b.1)/2,(a.2+b.2)/2)
  let v := Geometry.Basic.vsub z m
  let D := Geometry.Basic.vsub b a
  have zz : sqNorm z=1 := boundaryPoint_sqNorm _
  have sg : cross D z<0 := switch_sign L H different
  obtain ⟨_,tie,da⟩ := H.closed_arcs.switch_incidence L.covering i
  have dist : 0<sqDist a b := sqDist_pos (L.distinct.ne different)
  have wa : sqNorm a≤1-r^2 := L.radial_wall _
  have wb : sqNorm b≤1-r^2 := L.radial_wall _
  change sqDist z a=sqDist z b at tie
  change sqDist z a≤r^2 at da
  have equal : dot D v=0 := by
    dsimp only [D,v,m,sqDist,Geometry.Basic.vsub,dot] at tie ⊢
    nlinarith only [tie]
  have inward : 0<dot m v := by
    dsimp only [v,m,Geometry.Basic.vsub,sqNorm,sqDist,dot] at zz tie da dist wa wb ⊢
    nlinarith only [zz,tie,da,dist,wa,wb]
  have inward' : 0<dot z v := by
    have eq : dot z v=dot m v+sqNorm v := by dsimp only [dot,v,Geometry.Basic.vsub,sqNorm];ring
    rw [eq];exact add_pos_of_pos_of_nonneg inward (sqNorm_nonneg _)
  have algebra : cross a b*(dot z v)+cross D z*(dot m v)=cross m z*(dot D v) := by
    dsimp only [m,D,cross,dot,Geometry.Basic.vsub];ring
  rw [equal,mul_zero] at algebra
  have pos : 0<cross a b*(dot z v) := by linarith only [algebra,mul_neg_of_neg_of_pos sg inward]
  exact (mul_pos_iff_of_pos_right inward').mp pos

end DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance
