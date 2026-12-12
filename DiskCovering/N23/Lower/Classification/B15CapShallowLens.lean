module

public import DiskCovering.N23.Lower.Classification.B15UnselectedCapFiveArcs
public import DiskCovering.N23.Lower.Geometry.TwoAnchorRadial

@[expose] public section

/-! The original five-arc window has two unit-circle extreme anchors
within 3 rho of the SAME cap-base shallow site. Keeping the two rods
separately retains a lens constraint that is lost by using only their
six-radius endpoint path. The original cap tip and its whole arc remain
between these anchors. A common rotation is used only for the existing
ownerArcChart, with every distance and the shallow norm preserved. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem ownerArcPoint_length (p : Point) : length (D.ownerArcPoint p)=length p := by
  change Real.sqrt (sqNorm (rotatePoint (-D.boundary.turns 0) p))=Real.sqrt (sqNorm p)
  rw [sqNorm_rotatePoint]

namespace B15Ear
variable {D} (P : D.B15Ear)

def capLiftStart : ℝ := D.ownerArcChart.lift ((P.index 14).val : ℤ)
def capLiftEnd : ℝ := D.ownerArcChart.lift (((P.index 14).val+5 : ℕ) : ℤ)
def capFiveArc : ℝ :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3)
def capShallowChartPoint : Point := D.ownerArcPoint (D.center (P.third 0))

private theorem index_rotate_iterate (j : Fin 15) (n : ℕ) :
    P.index ((finRotate 15)^[n] j)=(finRotate D.B)^[n] (P.index j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',P.index_next,ih]

private theorem advance14_zero : advance (P.index 14) 0=P.index 14 := rfl
private theorem advance14_one : advance (P.index 14) 1=P.index 0 := by
  rw [advance,←P.index_rotate_iterate]
  rfl
private theorem advance14_two : advance (P.index 14) 2=P.index 1 := by
  rw [advance,←P.index_rotate_iterate]
  rfl
private theorem advance14_three : advance (P.index 14) 3=P.index 2 := by
  rw [advance,←P.index_rotate_iterate]
  rfl
private theorem advance14_four : advance (P.index 14) 4=P.index 3 := by
  rw [advance,←P.index_rotate_iterate]
  rfl
private theorem advance14_five : advance (P.index 14) 5=finRotate D.B (P.index 3) := by
  have h : advance (P.index 14) 5=finRotate D.B (advance (P.index 14) 4) := by
    dsimp only [advance]
    exact Function.iterate_succ_apply' (finRotate D.B) 4 (P.index 14)
  rw [P.advance14_four] at h
  exact h

/-- This is the full original lifted interval 14,0,1,2,3. Its endpoint
is the right switch of owner 3, not an arbitrarily selected short arc. -/
theorem cap_lift_span : P.capLiftEnd-P.capLiftStart=P.capFiveArc := by
  have h0:=D.ownerArcChart_gap P.boundary (P.index 14) 0
  have h1:=D.ownerArcChart_gap P.boundary (P.index 14) 1
  have h2:=D.ownerArcChart_gap P.boundary (P.index 14) 2
  have h3:=D.ownerArcChart_gap P.boundary (P.index 14) 3
  have h4:=D.ownerArcChart_gap P.boundary (P.index 14) 4
  simp only [P.advance14_zero,P.advance14_one,P.advance14_two,P.advance14_three,
    P.advance14_four,Nat.add_zero,Nat.reduceAdd] at h0 h1 h2 h3 h4
  have hcap : (∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 0)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 1)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 2) := by
    simp [capOwners,P.index_injective.ne (by decide : (0 : Fin 15)≠1),
      P.index_injective.ne (by decide : (0 : Fin 15)≠2),
      P.index_injective.ne (by decide : (1 : Fin 15)≠2),add_assoc]
  unfold capLiftEnd capLiftStart capFiveArc
  rw [hcap]
  linarith only [h0,h1,h2,h3,h4]

theorem cap_lift_left_anchor :
    boundaryPoint P.capLiftStart=D.ownerArcChart.point (P.index 14) := by
  dsimp only [capLiftStart]
  rw [←D.ownerArcChart.anchors,D.ownerArcChart.index_fin]

theorem cap_lift_right_anchor :
    boundaryPoint P.capLiftEnd=D.ownerArcChart.point (finRotate D.B (P.index 3)) := by
  dsimp only [capLiftEnd]
  rw [←D.ownerArcChart.anchors,D.ownerArcChart_index P.boundary,P.advance14_five]

theorem capFiveArc_pos : 0<P.capFiveArc := by
  have hc : 0≤∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o :=
    Finset.sum_nonneg (fun o _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o).le)
  have hl:=(Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (P.index 14)
  have hr:=(Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (P.index 3)
  dsimp only [capFiveArc]
  linarith only [hc,hl,hr]

/-- The other ten original responsibility arcs have total at most
10 gapCap. This bound is independent of any selected-charge model. -/
theorem capFiveArc_lower : 1-10*(gapCap : ℝ)≤P.capFiveArc := by
  let K : Finset (Fin D.B):=
    {P.index 14,P.index 0,P.index 1,P.index 2,P.index 3}
  have hKcard : K.card=5 := by simp [K,P.index_injective.eq_iff]
  have hKsum : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=P.capFiveArc := by
    simp [K,capFiveArc,capOwners,P.index_injective.eq_iff,add_assoc]
  have h:=Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun o : Fin D.B=>(gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)
    (Finset.subset_univ K)
    (fun o _ _=>sub_nonneg.mpr (D.arc_lt_gapCap o).le)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin,hKcard,hKsum,P.boundary,(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D),
    Nat.cast_ofNat] at h
  linarith only [h]

theorem cap_shallow_chart_length :
    length P.capShallowChartPoint=length (D.center (P.third 0)) :=
  D.ownerArcPoint_length _

/-- Both original extreme owners have genuine Voronoi edges to the
same shallow vertex of the original centered three-fan. -/
theorem unselected_full_charge_shallow_outer_neighbors (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    VoronoiAdjacent D.center (P.third 0) (D.boundary.owner (P.index 14)) ∧
      VoronoiAdjacent D.center (P.third 0) (D.boundary.owner (P.index 3)) := by
  let hq:=(D.fifteen_owner_central_counts P.boundary).2.2
  obtain ⟨i,k,hlen,hk,hbase⟩:=P.unselected_full_charge_centered_three_fan S hz hfull hdis
  have h:=P.centered_three_fan_owners_and_thirds hq i k hlen hk hbase
  have hl:=(Finset.mem_filter.mp (D.fanOwner_neighbor hq i 0)).2
  have hr:=(Finset.mem_filter.mp
    (D.fanOwner_neighbor hq i (Fin.last (D.fanLength i)))).2
  rw [h.1,←h.2.2.2.1] at hl
  rw [h.2.1,←h.2.2.2.1] at hr
  exact ⟨hl,hr⟩

/-- The two short rods have one actual endpoint in common. This is
stronger information than the six-radius distance between anchors. -/
theorem unselected_full_charge_shallow_anchor_rods (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    length (vsub (boundaryPoint P.capLiftStart) P.capShallowChartPoint)≤3*D.rho ∧
      length (vsub (boundaryPoint P.capLiftEnd) P.capShallowChartPoint)≤3*D.rho := by
  obtain ⟨hl,hr⟩:=P.unselected_full_charge_shallow_outer_neighbors S hz hfull hdis
  have hlAnchor : length (vsub (boundaryPoint P.capLiftStart)
      (D.ownerArcPoint (D.center (D.boundary.owner (P.index 14)))))≤D.rho := by
    rw [P.cap_lift_left_anchor,D.ownerArcChart_point,D.ownerArcPoint_distance]
    exact length_le_of_sq_le D.radius_nonneg (D.anchor_rods (P.index 14)).1
  have hrAnchor : length (vsub (boundaryPoint P.capLiftEnd)
      (D.ownerArcPoint (D.center (D.boundary.owner (P.index 3)))))≤D.rho := by
    rw [P.cap_lift_right_anchor,D.ownerArcChart_point_next,D.ownerArcPoint_distance]
    exact length_le_of_sq_le D.radius_nonneg (cell_distance_le D.covering
      (D.boundary.switch_cells (P.index 3)).1)
  have hlEdge : length (vsub (D.ownerArcPoint (D.center (D.boundary.owner (P.index 14))))
      P.capShallowChartPoint)≤2*D.rho := by
    rw [capShallowChartPoint,D.ownerArcPoint_distance]
    exact DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering (voronoiDualGraph_symmetric D.center hl)
  have hrEdge : length (vsub (D.ownerArcPoint (D.center (D.boundary.owner (P.index 3))))
      P.capShallowChartPoint)≤2*D.rho := by
    rw [capShallowChartPoint,D.ownerArcPoint_distance]
    exact DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering (voronoiDualGraph_symmetric D.center hr)
  have hlt:=length_vsub_triangle (boundaryPoint P.capLiftStart)
    (D.ownerArcPoint (D.center (D.boundary.owner (P.index 14)))) P.capShallowChartPoint
  have hrt:=length_vsub_triangle (boundaryPoint P.capLiftEnd)
    (D.ownerArcPoint (D.center (D.boundary.owner (P.index 3)))) P.capShallowChartPoint
  constructor <;> linarith only [hlAnchor,hrAnchor,hlEdge,hrEdge,hlt,hrt]

/-- A complete geometric input for a two-anchor lens theorem. The
shallow point remains the original P.third 0, in the same rotated chart
as the two original boundary anchors. -/
theorem unselected_full_charge_shallow_lens_data (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    P.capLiftEnd-P.capLiftStart=P.capFiveArc ∧
      0<P.capFiveArc ∧ P.capFiveArc<1/2 ∧
      sqNorm (boundaryPoint P.capLiftStart)=1 ∧
      sqNorm (boundaryPoint P.capLiftEnd)=1 ∧
      length (vsub (boundaryPoint P.capLiftStart) P.capShallowChartPoint)≤3*D.rho ∧
      length (vsub (boundaryPoint P.capLiftEnd) P.capShallowChartPoint)≤3*D.rho ∧
      length P.capShallowChartPoint=length (D.center (P.third 0)) := by
  have hsmall:=P.unselected_full_charge_five_arc_bound S hz hfull hdis
  change P.capFiveArc<27/100 at hsmall
  have hrods:=P.unselected_full_charge_shallow_anchor_rods S hz hfull hdis
  exact ⟨P.cap_lift_span,P.capFiveArc_pos,by linarith only [hsmall],
    boundaryPoint_sqNorm _,boundaryPoint_sqNorm _,hrods.1,hrods.2,
    P.cap_shallow_chart_length⟩

/-- Necessary radial quadratic for the original cap-base shallow point.
It retains the full five-arc span; a later fixed cosine gate may consume
it without introducing a square-root branch or surrogate shallow site. -/
theorem unselected_full_charge_shallow_quadratic (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    1+(length (D.center (P.third 0)))^2-
      2*length (D.center (P.third 0))*Real.cos (Real.pi*P.capFiveArc)≤(3*U)^2 := by
  have hrods:=P.unselected_full_charge_shallow_anchor_rods S hz hfull hdis
  have hsmall:=P.unselected_full_charge_five_arc_bound S hz hfull hdis
  change P.capFiveArc<27/100 at hsmall
  have hspan : P.capLiftEnd-P.capLiftStart∈Set.Icc (0 : ℝ) (1/2) := by
    rw [P.cap_lift_span]
    exact ⟨P.capFiveArc_pos.le,by linarith only [hsmall]⟩
  have hr0 : 0≤3*D.rho:=mul_nonneg (by norm_num) D.radius_nonneg
  have h:=DiskCovering.N23.Lower.Geometry.TwoAnchorRadial.two_anchor_quadratic_of_rods
    hr0 hspan hrods.1 hrods.2
  rw [P.cap_lift_span,P.cap_shallow_chart_length] at h
  have hu0 : 0≤3*U:=mul_nonneg (by norm_num) U_pos.le
  have hrU : 3*D.rho≤3*U:=mul_le_mul_of_nonneg_left D.rho_lt.le (by norm_num)
  exact h.trans ((sq_le_sq₀ hr0 hu0).mpr hrU)

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

