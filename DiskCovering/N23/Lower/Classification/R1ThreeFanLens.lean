module

public import DiskCovering.N23.Lower.Classification.R1TwoThreeFanResource
public import DiskCovering.N23.Lower.Classification.B15CapShallowLens
public import DiskCovering.N23.Lower.Geometry.CapShallowRadiusInput

@[expose] public section

/-! The complete original four-owner arc of a cap-free length-three
fan has two extreme unit-circle anchors within three radii of the SAME
original shallow site.  The exact two-cluster price therefore forces an
actual shallow site outside the disk of radius 2 U.  This is a necessary
condition on the remaining R1 domain, not an exclusion of that domain.
The old two-anchor cosine certificate is reused without a new record.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_triangle vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem b14_ownerArcChart_index (hB : D.B=14) (a : Fin D.B) (k : ℕ) :
    D.ownerArcChart.index ((a.val+k : ℕ) : ℤ)=advance a k := by
  apply Fin.ext
  have hh := D.ownerArcChart.index_val ((a.val+k : ℕ) : ℤ)
  change _=((finRotate D.B)^[k] a).val
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  simp only [hB] at hh ⊢
  omega

private theorem b14_ownerArcChart_gap (hB : D.B=14) (a : Fin D.B) (k : ℕ) :
    D.ownerArcChart.lift ((a.val+(k+1) : ℕ) : ℤ)-
      D.ownerArcChart.lift ((a.val+k : ℕ) : ℤ)=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (advance a k) := by
  have hi : ((a.val+(k+1) : ℕ) : ℤ)=((a.val+k : ℕ) : ℤ)+1 := by
    push_cast
    ring
  rw [hi,D.ownerArcChart.gap_eq,D.b14_ownerArcChart_index hB]
  dsimp only [ownerArcChart,Energy.Analytic.RadialStrictVoronoiCover.arc]
  ring

def fanLiftStart (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : ℝ :=
  D.ownerArcChart.lift ((D.fanOwner hq i 0).val : ℤ)

def fanLiftEnd (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : ℝ :=
  D.ownerArcChart.lift (((D.fanOwner hq i 0).val+(D.fanLength i+1) : ℕ) : ℤ)

def fanShallowChartPoint (i : Fin D.centralBoundary.size) : Point :=
  D.ownerArcPoint (D.center (D.centralBoundary.vertex i))

/-- Telescoping uses every original owner of this fan, including both
end owners.  Neither the span nor the shallow site is chosen afresh. -/
theorem b14_fan_lift_span (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size) :
    D.fanLiftEnd hq i-D.fanLiftStart hq i=D.threeFanArc hq i := by
  let a := D.fanOwner hq i 0
  let u : ℕ→ℝ := fun k=>D.ownerArcChart.lift ((a.val+k : ℕ) : ℤ)
  have he (k : Fin (D.fanLength i+1)) :
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.fanOwner hq i k)=u (k.val+1)-u k.val := by
    rw [D.fanOwner_iterate hq hc]
    exact (D.b14_ownerArcChart_gap hB a k.val).symm
  have hsum : D.threeFanArc hq i=
      ∑ k : Fin (D.fanLength i+1),(u (k.val+1)-u k.val) := by
    rw [threeFanArc,fanOwners,Finset.sum_image
      (fun _ _ _ _ h=>D.fanOwner_injective hq i h)]
    exact Finset.sum_congr rfl (fun k _=>he k)
  let g : ℕ→ℝ := fun k => u (k+1)-u k
  change D.threeFanArc hq i=∑ k : Fin (D.fanLength i+1),g k.val at hsum
  rw [Fin.sum_univ_eq_sum_range] at hsum
  dsimp only [g] at hsum
  rw [Finset.sum_range_sub] at hsum
  simpa only [fanLiftEnd,fanLiftStart,u,a,Nat.add_zero] using hsum.symm

theorem fan_lift_left_anchor (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) :
    boundaryPoint (D.fanLiftStart hq i)=D.ownerArcChart.point (D.fanOwner hq i 0) := by
  dsimp only [fanLiftStart]
  rw [←D.ownerArcChart.anchors,D.ownerArcChart.index_fin]

theorem b14_fan_lift_right_anchor (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size) :
    boundaryPoint (D.fanLiftEnd hq i)=
      D.ownerArcChart.point (finRotate D.B (D.fanOwner hq i (Fin.last (D.fanLength i)))) := by
  have hl := D.fanOwner_iterate hq hc i (Fin.last (D.fanLength i))
  simp only [Fin.val_last] at hl
  dsimp only [fanLiftEnd]
  rw [←D.ownerArcChart.anchors,D.b14_ownerArcChart_index hB]
  change D.ownerArcChart.point
    ((finRotate D.B)^[D.fanLength i+1] (D.fanOwner hq i 0))=_
  rw [Function.iterate_succ_apply',←hl]

theorem threeFanArc_nonneg (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : 0≤D.threeFanArc hq i :=
  Finset.sum_nonneg (fun o _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o).le)

theorem threeFanArc_lt_half (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=3) :
    D.threeFanArc hq i<1/2 := by
  have hsum : D.threeFanArc hq i≤4*(gapCap : ℝ) := by
    calc
      _≤∑ _o∈D.fanOwners hq i,(gapCap : ℝ) :=
        Finset.sum_le_sum (fun o _=>(D.arc_lt_gapCap o).le)
      _=4*(gapCap : ℝ) := by
        rw [Finset.sum_const,nsmul_eq_mul,D.fanOwners_card,hi]
        norm_num
  have hcap : 4*(gapCap : ℝ)<1/2 := by norm_num [gapCap]
  exact hsum.trans_lt hcap

/-- The first anchor is attached to the first original outer owner;
the last anchor is the right switch of the last original outer owner.
Both outer centers are adjacent to the same physical shallow center. -/
theorem b14_fan_shallow_anchor_rods (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size) :
    length (vsub (boundaryPoint (D.fanLiftStart hq i)) (D.fanShallowChartPoint i))≤3*D.rho ∧
      length (vsub (boundaryPoint (D.fanLiftEnd hq i)) (D.fanShallowChartPoint i))≤3*D.rho := by
  let a := D.fanOwner hq i 0
  let b := D.fanOwner hq i (Fin.last (D.fanLength i))
  have ha : a∈D.fanOwners hq i :=
    Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have hb : b∈D.fanOwners hq i :=
    Finset.mem_image.mpr ⟨Fin.last (D.fanLength i),Finset.mem_univ _,rfl⟩
  have hlAnchor : length (vsub (boundaryPoint (D.fanLiftStart hq i))
      (D.ownerArcPoint (D.center (D.boundary.owner a))))≤D.rho := by
    rw [D.fan_lift_left_anchor,D.ownerArcChart_point,D.ownerArcPoint_distance]
    exact length_le_of_sq_le D.radius_nonneg (D.anchor_rods a).1
  have hrAnchor : length (vsub (boundaryPoint (D.fanLiftEnd hq i))
      (D.ownerArcPoint (D.center (D.boundary.owner b))))≤D.rho := by
    rw [D.b14_fan_lift_right_anchor hB hq hc,D.ownerArcChart_point_next,
      D.ownerArcPoint_distance]
    exact length_le_of_sq_le D.radius_nonneg (cell_distance_le D.covering
      (D.boundary.switch_cells b).1)
  have hlEdge : length (vsub (D.ownerArcPoint (D.center (D.boundary.owner a)))
      (D.fanShallowChartPoint i))≤2*D.rho := by
    rw [fanShallowChartPoint,D.ownerArcPoint_distance]
    exact D.fanOwners_close hq i a ha
  have hrEdge : length (vsub (D.ownerArcPoint (D.center (D.boundary.owner b)))
      (D.fanShallowChartPoint i))≤2*D.rho := by
    rw [fanShallowChartPoint,D.ownerArcPoint_distance]
    exact D.fanOwners_close hq i b hb
  have hlt := length_vsub_triangle (boundaryPoint (D.fanLiftStart hq i))
    (D.ownerArcPoint (D.center (D.boundary.owner a))) (D.fanShallowChartPoint i)
  have hrt := length_vsub_triangle (boundaryPoint (D.fanLiftEnd hq i))
    (D.ownerArcPoint (D.center (D.boundary.owner b))) (D.fanShallowChartPoint i)
  constructor <;> linarith only [hlAnchor,hrAnchor,hlEdge,hrEdge,hlt,hrt]

/-- This radial quadratic is about the original shallow center in the
original unit-disk coordinates.  The temporary chart rotation preserves
its norm and both rods. -/
theorem b14_three_fan_shallow_quadratic (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=3) :
    1+(length (D.center (D.centralBoundary.vertex i)))^2-
      2*length (D.center (D.centralBoundary.vertex i))*
        Real.cos (Real.pi*D.threeFanArc hq i)≤(3*U)^2 := by
  have hrods := D.b14_fan_shallow_anchor_rods hB hq hc i
  have hspan : D.fanLiftEnd hq i-D.fanLiftStart hq i∈Set.Icc (0 : ℝ) (1/2) := by
    rw [D.b14_fan_lift_span hB hq hc]
    exact ⟨D.threeFanArc_nonneg hq i,(D.threeFanArc_lt_half hq i hi).le⟩
  have hr0 : 0≤3*D.rho := mul_nonneg (by norm_num) D.radius_nonneg
  have h := DiskCovering.N23.Lower.Geometry.TwoAnchorRadial.two_anchor_quadratic_of_rods
    hr0 hspan hrods.1 hrods.2
  rw [D.b14_fan_lift_span hB hq hc,fanShallowChartPoint,D.ownerArcPoint_length] at h
  have hu0 : 0≤3*U := mul_nonneg (by norm_num) U_pos.le
  have hrU : 3*D.rho≤3*U := mul_le_mul_of_nonneg_left D.rho_lt.le (by norm_num)
  exact h.trans ((sq_le_sq₀ hr0 hu0).mpr hrU)

theorem b14_large_three_fan_shallow_gt_twice (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=3)
    (hlarge : (13/50 : ℝ)≤D.threeFanArc hq i) :
    2*U<length (D.center (D.centralBoundary.vertex i)) :=
  DiskCovering.N23.Lower.Geometry.CapShallowRadiusInput.radius_gt_twice
    (D.b14_three_fan_shallow_quadratic hB hq hc i hi) hlarge
    (D.threeFanArc_lt_half hq i hi).le

/-- Actual consequence of the exact two-cluster certificate.  The
witness is one of the original two shallow fan vertices, not a fresh
point merely realizing the scalar arc data. -/
theorem r1_two_three_fans_far_shallow (S : OriginStar D)
    (hB : D.B=14) (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0) (hd : D.rootDegree=8)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    ∃ k : Fin D.centralBoundary.size,
      (k=i ∨ k=j) ∧ D.fanLength k=3 ∧ (13/50 : ℝ)<D.threeFanArc hq k ∧
        2*U<length (D.center (D.centralBoundary.vertex k)) := by
  have h := D.r1_two_three_fans_large_total S hB hs hz hq hc hd hpos i j hne hi hj
  rcases h.2 with hi' | hj'
  · exact ⟨i,Or.inl rfl,hi,hi',D.b14_large_three_fan_shallow_gt_twice hB hq hc i hi hi'.le⟩
  · exact ⟨j,Or.inr rfl,hj,hj',D.b14_large_three_fan_shallow_gt_twice hB hq hc j hj hj'.le⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
