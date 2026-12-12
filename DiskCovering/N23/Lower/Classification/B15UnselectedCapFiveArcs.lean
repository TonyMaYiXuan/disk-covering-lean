module

public import DiskCovering.N23.Lower.Classification.B15UnselectedCapThreeFan
public import DiskCovering.N23.Lower.Classification.B15ArcBlocks

@[expose] public section

/-! The centered three-fan forces a short interval of five ORIGINAL
responsibility arcs, in order 14,0,1,2,3 around the actual single cap.
Only its two extreme owner centers are joined through the same shallow
site. The original tip remains in the interval and the cap witness.
The two extreme owners are selected, so the five-arc bound is a joint
constraint and is not an additional disjoint-deficit subtraction.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem five_window_injective (hB : D.B=15) (a : Fin D.B) :
    Function.Injective (fun k : Fin 5=>advance a k.val) := by
  intro i j hij
  apply Fin.ext
  have hh := congrArg Fin.val hij
  simp only [advance,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hB] at hh
  have hi := i.isLt
  have hj := j.isLt
  have ha := a.isLt
  omega

private theorem five_window_sum (hB : D.B=15) (a : Fin D.B) :
    (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 5,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=
      D.ownerArcChart.lift ((a.val+5 : ℕ) : ℤ)-D.ownerArcChart.lift (a.val : ℤ) := by
  rw [DiskCovering.N23.Lower.Classification.B15ArcBlocks.window,Finset.sum_image
    (fun _ _ _ _ he=>five_window_injective D hB a he)]
  let u : ℕ→ℝ := fun k=>D.ownerArcChart.lift ((a.val+k : ℕ) : ℤ)
  have he (k : ℕ) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) (advance a k)=u (k+1)-u k :=
    (D.ownerArcChart_gap hB a k).symm
  simp_rw [he]
  change (∑ k : Fin 5,(u (k.val+1)-u k.val))=u 5-u 0
  rw [Fin.sum_univ_eq_sum_range (fun k => u (k+1)-u k) 5,Finset.sum_range_sub]

private theorem five_window_card (hB : D.B=15) (a : Fin D.B) :
    (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 5).card=5 := by
  rw [DiskCovering.N23.Lower.Classification.B15ArcBlocks.window,Finset.card_image_of_injective _
    (five_window_injective D hB a),Finset.card_univ,Fintype.card_fin]

/-- The lifted five-arc interval is already below one half turn by its
five individual arc caps. Its extreme anchors have a six-radius path
through two true Voronoi edges at one and the same site. -/
private theorem five_window_two_edges_short (hB : D.B=15) (a : Fin D.B)
    {s : Fin D.m}
    (ha : VoronoiAdjacent D.center s (D.boundary.owner a))
    (hb : VoronoiAdjacent D.center s (D.boundary.owner (advance a 4))) :
    (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 5,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<27/100 := by
  let u := D.ownerArcChart.lift (a.val : ℤ)
  let v := D.ownerArcChart.lift ((a.val+5 : ℕ) : ℤ)
  let b := advance a 4
  have hsum : (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 5,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=v-u := five_window_sum D hB a
  have hδ0 : 0≤v-u := by
    rw [←hsum]
    exact Finset.sum_nonneg (fun j _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j).le)
  have hδcap : v-u≤5*(gapCap : ℝ) := by
    rw [←hsum]
    calc
      _≤∑ _j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 5,(gapCap : ℝ) :=
        Finset.sum_le_sum (fun j _=>(D.arc_lt_gapCap j).le)
      _=5*(gapCap : ℝ) := by simp [five_window_card D hB a]
  have hδhalf : v-u<1/2 := by
    norm_num [gapCap] at hδcap
    linarith
  have hu : boundaryPoint u=D.ownerArcChart.point a := by
    dsimp only [u]
    rw [←D.ownerArcChart.anchors,D.ownerArcChart.index_fin]
  have hv : boundaryPoint v=D.ownerArcChart.point (finRotate D.B b) := by
    dsimp only [v]
    rw [←D.ownerArcChart.anchors,D.ownerArcChart_index hB]
    have he : advance a 5=finRotate D.B b := by
      dsimp only [b,advance]
      exact Function.iterate_succ_apply' (finRotate D.B) 4 a
    rw [he]
  have hleft : length (vsub (boundaryPoint u)
      (D.ownerArcPoint (D.center (D.boundary.owner a))))≤D.rho := by
    rw [hu,D.ownerArcChart_point,D.ownerArcPoint_distance]
    exact length_le_of_sq_le D.radius_nonneg (D.anchor_rods a).1
  have hright : length (vsub (boundaryPoint v)
      (D.ownerArcPoint (D.center (D.boundary.owner b))))≤D.rho := by
    rw [hv,D.ownerArcChart_point_next,D.ownerArcPoint_distance]
    exact length_le_of_sq_le D.radius_nonneg (cell_distance_le D.covering
      (D.boundary.switch_cells b).1)
  have hmidleft : length (vsub (D.ownerArcPoint (D.center (D.boundary.owner a)))
      (D.ownerArcPoint (D.center s)))≤2*D.rho := by
    rw [D.ownerArcPoint_distance]
    exact DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering (voronoiDualGraph_symmetric D.center ha)
  have hmidright : length (vsub (D.ownerArcPoint (D.center s))
      (D.ownerArcPoint (D.center (D.boundary.owner b))))≤2*D.rho := by
    rw [D.ownerArcPoint_distance]
    exact DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering hb
  have hrod : length (vsub (boundaryPoint u) (boundaryPoint v))≤6*D.rho := by
    have h₁ := length_vsub_triangle (boundaryPoint u)
      (D.ownerArcPoint (D.center (D.boundary.owner a))) (boundaryPoint v)
    have h₂ := length_vsub_triangle (D.ownerArcPoint (D.center (D.boundary.owner a)))
      (D.ownerArcPoint (D.center s)) (boundaryPoint v)
    have h₃ := length_vsub_triangle (D.ownerArcPoint (D.center s))
      (D.ownerArcPoint (D.center (D.boundary.owner b))) (boundaryPoint v)
    rw [length_vsub_swap (D.ownerArcPoint (D.center (D.boundary.owner b)))
      (boundaryPoint v)] at h₃
    linarith
  rw [hsum]
  apply DiskCovering.Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 6 U (27/100) D.rho u v
    (by norm_num) (by norm_num) D.rho_lt.le hδ0 (by linarith)
    (by linarith) (by simpa using hrod)
  have hs := six_rod_window_sine
  rw [show (2*Real.pi*(27/100))/2=Real.pi*(27/100) by ring] at hs
  nlinarith only [hs]

namespace B15Ear
variable {D} (P : D.B15Ear)

private theorem index_rotate_iterate (j : Fin 15) (n : ℕ) :
    P.index ((finRotate 15)^[n] j)=(finRotate D.B)^[n] (P.index j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',P.index_next,ih]

private theorem index14_advance_four : advance (P.index 14) 4=P.index 3 := by
  rw [advance,←P.index_rotate_iterate]
  rfl

/-- The five-arc window is expressed in the original owner indices. -/
theorem original_five_arc_window :
    (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window (P.index 14) 5,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(∑ j∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3) := by
  have h0 : advance (P.index 14) 0=P.index 14 := rfl
  have h1 : advance (P.index 14) 1=P.index 0 := by
    rw [advance,←P.index_rotate_iterate]
    rfl
  have h2 : advance (P.index 14) 2=P.index 1 := by
    rw [advance,←P.index_rotate_iterate]
    rfl
  have h3 : advance (P.index 14) 3=P.index 2 := by
    rw [advance,←P.index_rotate_iterate]
    rfl
  have h4 := P.index14_advance_four
  have hcap : (∑ j∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 0)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 1)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 2) := by
    simp [capOwners,P.index_injective.ne (by decide : (0 : Fin 15)≠1),
      P.index_injective.ne (by decide : (0 : Fin 15)≠2),
      P.index_injective.ne (by decide : (1 : Fin 15)≠2),add_assoc]
  rw [DiskCovering.N23.Lower.Classification.B15ArcBlocks.window,Finset.sum_image
    (fun _ _ _ _ he=>five_window_injective D P.boundary (P.index 14) he),hcap]
  simp [Fin.sum_univ_succ,h0,h1,h2,h3,h4,add_assoc]

/-- Both ends use the same shallow vertex of the original centered
three-fan; the cap tip's whole original arc is between the endpoints. -/
theorem unselected_full_charge_five_arc_bound (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(∑ j∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3)<27/100 := by
  let hq := (D.fifteen_owner_central_counts P.boundary).2.2
  obtain ⟨i,k,hlen,hk,hbase⟩ := P.unselected_full_charge_centered_three_fan S hz hfull hdis
  have h := P.centered_three_fan_owners_and_thirds hq i k hlen hk hbase
  have ha := (Finset.mem_filter.mp (D.fanOwner_neighbor hq i 0)).2
  have hb := (Finset.mem_filter.mp
    (D.fanOwner_neighbor hq i (Fin.last (D.fanLength i)))).2
  rw [h.1] at ha
  rw [h.2.1,←P.index14_advance_four] at hb
  have hs := five_window_two_edges_short D P.boundary (P.index 14) ha hb
  rw [P.original_five_arc_window] at hs
  exact hs

/-- A reusable scalar combination for future joint endpoint pricing.
It uses the cap bound and the five-arc bound once each, with nonnegative
weights. It is not a subtraction of a five-owner omitted set. -/
theorem unselected_full_charge_joint_arc_price (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    {q arcPrice : ℝ} (hprice : 0≤arcPrice) (hprice_le : arcPrice≤q) :
    q*(∑ j∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)+arcPrice*((Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3))≤
      (q-arcPrice)/6+arcPrice*(27/100) := by
  have hcap := mul_le_mul_of_nonneg_left P.capOwners_arc.le (sub_nonneg.mpr hprice_le)
  have hfive := mul_le_mul_of_nonneg_left
    (P.unselected_full_charge_five_arc_bound S hz hfull hdis).le hprice
  nlinarith only [hcap,hfive]

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
