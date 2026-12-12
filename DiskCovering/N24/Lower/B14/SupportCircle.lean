module

public import DiskCovering.N24.Lower.B14.OrientedSectorCover
public import DiskCovering.N24.Lower.B14.CentralDomain
public import DiskCovering.N24.Lower.Minimality.SupportPrices
public import DiskCovering.Energy.SupportCapacity.PolygonRayCover
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (length sqNorm vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

theorem CentralGeometry.winding {R : ℝ} {D : RadialStrictVoronoiCover 24 R}
    (C : CentralGeometry D) (hρ : D.rho ≤ comparisonRadius) :
    (∑ i : Fin C.rim.size,DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (C.rim.vertex i))
      (D.center (C.rim.vertex (finRotate C.rim.size i)))) = 1 := by
  have hu := hρ.trans_lt comparison_lt_quarter
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one D.normalizedCover D.rho_half
      D.boundary (originalBlock_subset C.root) C.rim
  intro f hf i hi
  by_cases ho : i∈unitBoundaryCells D.center
  · linarith [boundary_center_far D.covering ho]
  by_cases hs : i∈shellSites D.center
  · linarith [shell_far D.covering hs]
  have hv : i∈deepSites D.center := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr ho,hs⟩
  exact False.elim ((Finset.mem_filter.mp hf).2
    (DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover C.root (C.allDeep hv) hs f hi))

namespace SupportCircle
open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry Minimality.SupportPrices Energy.SupportCapacity.AngleIncrement DiskCovering.Geometry.Basic.AngleIncrement
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)}
  (S : Data D.center Q)

def owner (i : Fin S.size) : Fin D.B := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨S.support i,S.support_outer i⟩

def used : Finset (Fin D.B) := Finset.univ.image (owner D S)

def hits (j : Fin D.B) : Finset (Fin S.size) := Finset.univ.filter (fun i => owner D S i = j)

theorem hasEdge (j : ↥(used D S)) : ∃ i, owner D S i=j.val := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp j.property
  exact ⟨i,hi⟩

def oneEdge (j : ↥(used D S)) : Fin S.size :=
  Classical.choose (hasEdge D S j)

theorem chosen_owner (j : ↥(used D S)) : owner D S (oneEdge D S j) = j.val :=
  Classical.choose_spec (hasEdge D S j)

private def diskPoint (j : ↥(used D S)) : Point :=
  if (hits D S j).card=1 then (S.outsideFace (oneEdge D S j)).witness
  else D.center (D.boundary.owner j)

private def diskRadius (j : ↥(used D S)) : ℝ :=
  if (hits D S j).card=1 then (rQ:ℝ) else 2*(rQ:ℝ)

private theorem radius_nn (j : ↥(used D S)) : 0 ≤ diskRadius D S j := by
  unfold diskRadius
  split <;> norm_num [rQ]

private theorem physical_width (hρ : D.rho ≤ comparisonRadius) (j : ↥(used D S)) :
    diskRadius D S j < length (diskPoint D S j) ∧
    DiskCovering.Geometry.CentralPatch.DiskRayCone.width (diskPoint D S j) (diskRadius D S j) ≤
      if (hits D S j).card=1 then F (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j) else G (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j) := by
  let r : ℝ := rQ
  have hr : 0<r := by norm_num [r,rQ]
  have hc := DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering
    (hρ.trans (show comparisonRadius≤r by norm_num [r,rQ,comparisonRadius,comparisonQ]))
  have ha := actual_arc_domain D hρ j
  have ht := (Energy.SupportCapacity.ThirdRadius.radial_bounds hr (show r<1/3 by norm_num [r,rQ]) ha).2.2.2.2
  let T := radialT r ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j)
  change 2<T at ht
  obtain ⟨hp,hm⟩ := boundary_arc_endpoint_bounds D.boundary hc j
  have hem : sqNorm (arcMidpoint D.boundary j) = 1 := boundaryPoint_sqNorm _
  by_cases hs : (hits D S j).card=1
  · simp only [diskRadius, diskPoint, ite_eq_left hs]
    let i := oneEdge D S j
    have ho : D.boundary.owner j = S.support i := by
      rw [←chosen_owner D S j]
      exact (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _
    have hf : D.boundary.owner j ∈ (S.outsideFace i).val := by rw [ho,S.outside_vertices]; simp
    have hc' := cell_distance_le hc ((S.outsideFace i).witness_mem D.normalizedCover.no_three_collinear _ hf)
    have hw := DiskCovering.N24.Lower.Geometry.SupportCapacityWitness.witness_lower hem hr hp hm hc'
    change r*(T-1) ≤ length (S.outsideFace i).witness at hw
    have hsep : r < length (S.outsideFace i).witness := by
      nlinarith only [hw,mul_pos hr (sub_pos.mpr ht)]
    refine ⟨hsep,?_⟩
    simp only [DiskCovering.Geometry.CentralPatch.DiskRayCone.width, DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture, basicCapacity, profile,
      Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, Nat.cast_one]
    change Real.arcsin (r/length (S.outsideFace i).witness)/Real.pi ≤ Real.arcsin (1/(T-1))/Real.pi
    exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin
      (DiskCovering.N24.Lower.Geometry.SupportCapacityWitness.ratio_le hr (by linarith : 1<T) hw)) Real.pi_pos.le
  · simp only [diskRadius,diskPoint,ite_eq_right hs]
    have hw := arc_center_norm hem hp hm
    have he : outerRadius r ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j) = r*T := by
      unfold T radialT
      field_simp [hr.ne']
    change outerRadius r ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j) ≤ length (D.center (D.boundary.owner j)) at hw
    rw [he] at hw
    have sep : 2*r < length (D.center (D.boundary.owner j)) := by
      nlinarith only [hw,mul_pos hr (sub_pos.mpr ht)]
    refine ⟨sep,?_⟩
    have hrat : (2*r)/length (D.center (D.boundary.owner j)) ≤ 2/T := by
      apply (div_le_div_iff₀ (show 0<length (D.center (D.boundary.owner j)) by linarith) (by linarith : 0<T)).mpr
      nlinarith only [hw]
    simp only [DiskCovering.Geometry.CentralPatch.DiskRayCone.width, DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture, basicCapacity, profile,
      Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, Nat.cast_zero, Nat.cast_ofNat, sub_zero]
    change Real.arcsin ((2*r)/length (D.center (D.boundary.owner j)))/Real.pi ≤
      Real.arcsin (2/T)/Real.pi
    exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hrat) Real.pi_pos.le

private def source (i : Fin S.size) : ↥(used D S) :=
  ⟨owner D S i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

private theorem pin (hρ : D.rho ≤ comparisonRadius) (i : Fin S.size)
    (v : Fin D.m) (hv : v ∈ (S.outsideFace i).val) :
    sqDist (D.center v) (diskPoint D S (source D S i)) ≤ (diskRadius D S (source D S i))^2 := by
  let j := source D S i
  let r : ℝ := rQ
  have hr : 0<r := by norm_num [r,rQ]
  have hc := DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering
    (hρ.trans (show comparisonRadius≤r by norm_num [r,rQ,comparisonRadius,comparisonQ]))
  have hv' := cell_distance_le hc ((S.outsideFace i).witness_mem D.normalizedCover.no_three_collinear _ hv)
  by_cases h : (hits D S j).card=1
  · have mem (v : Fin S.size) (hv : owner D S v = j.val) : v ∈ hits D S j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
    have eq : oneEdge D S j = i := Finset.card_le_one.mp h.le _ (mem _ (chosen_owner D S j)) _ (mem i rfl)
    change sqDist _ (diskPoint D S j) ≤ (diskRadius D S j)^2
    simp only [diskPoint,diskRadius,ite_eq_left h,eq]
    rwa [sqDist_swap]
  · have ho : D.boundary.owner j = S.support i := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _
    have hh : D.boundary.owner j ∈ (S.outsideFace i).val := by rw [ho,S.outside_vertices]; simp
    have hw := cell_distance_le hc ((S.outsideFace i).witness_mem D.normalizedCover.no_three_collinear _ hh)
    change sqDist _ (diskPoint D S j) ≤ (diskRadius D S j)^2
    simp only [diskPoint,diskRadius,ite_eq_right h]
    have hdist := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance
      (p:=D.center v) (q:=D.center (D.boundary.owner j)) (c:=(S.outsideFace i).witness)
      (by rw [sqDist_swap]; exact hv') (by rw [sqDist_swap]; exact hw)
    nlinarith only [hdist]

/-- Directional resources with their original signs: a singleton guard pays
exactly its forward angular increment, clipped at zero. Repeated uses of
one guard share its physical disk regardless of their order around the rim. -/
theorem mixed_positive_widths (hρ : D.rho ≤ comparisonRadius)
    (hwind : (∑ i : Fin S.size,DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (S.vertex i))
      (D.center (S.vertex (finRotate S.size i)))) = 1) :
    1 ≤ ∑ j : ↥(used D S),if (hits D S j).card=1 then
      max 0 (DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (S.vertex (oneEdge D S j)))
        (D.center (S.vertex (finRotate S.size (oneEdge D S j))))) else G (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j) := by
  let idx (t : ℕ) : Fin S.size := ⟨t%S.size,Nat.mod_lt _ (by have := S.size_ge_three; omega)⟩
  let p (i : Fin S.size) := D.center (S.vertex i)
  let pt (t : ℕ) := p (idx t)
  let τ : ℝ := 2*Real.pi
  have τpos : 0<τ := by dsimp [τ]; positivity
  have next (i : Fin S.size) : idx (i.val+1) = finRotate S.size i :=
    Fin.ext (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  have ati (i : Fin S.size) : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have left (i : Fin S.size) := pin D S hρ i _ (show S.vertex i∈(S.outsideFace i).val by rw [S.outside_vertices]; simp)
  have right (i : Fin S.size) := pin D S hρ i _ (show S.vertex (finRotate S.size i)∈(S.outsideFace i).val by rw [S.outside_vertices]; simp)
  have sep (j : ↥(used D S)) := (physical_width D S hρ j).1
  have hp (i : Fin S.size) : 0<length (p i) :=
    DiskCovering.Geometry.Rod.AngularWitness.endpoint_length_pos (radius_nn D S _) (sep _) (left i)
  let lift := Energy.SupportCapacity.PolygonRayCover.lift pt (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (pt 0))
  let v (k : ℕ) := lift k/τ
  let t (i : Fin S.size) := DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (finRotate S.size i))
  have advance (i : Fin S.size) : v (i.val+1)-v i.val=t i := by
    dsimp only [v,lift,t,DiskCovering.Geometry.Basic.SignedAngle.turn]
    rw [Energy.SupportCapacity.PolygonRayCover.lift_succ,←sub_div]
    simp only [pt,ati,next,τ,add_sub_cancel_left,
      ←signed_value_eq_increment (hp i) (hp (finRotate S.size i))]
  have full : v 0+1≤v S.size := by
    have e : ∑ i : Fin S.size,(v (i.val+1)-v i.val)=1 := by
      simp only [advance]; exact hwind
    rw [Fin.sum_univ_eq_sum_range (fun k=>v (k+1)-v k) S.size,Finset.sum_range_sub] at e
    linarith
  have short (i : Fin S.size) : t i < 1/2 := by
    let j := source D S i
    have ha := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle (radius_nn D S j) (sep j) (left i) (right i)
    have hr := (div_lt_one ((radius_nn D S j).trans_lt (sep j))).mpr (sep j)
    have ht := (le_abs_self (DiskCovering.Geometry.Basic.SignedAngle.value (p i) (p (finRotate S.size i)))).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _)
    apply (div_lt_iff₀ τpos).mpr
    dsimp [τ]
    linarith only [ha,ht,Real.arcsin_lt_pi_div_two.mpr hr]
  let c (j : ↥(used D S)) := if (hits D S j).card=1 then
    (v (oneEdge D S j).val+v ((oneEdge D S j).val+1))/2 else DiskCovering.Geometry.CentralPatch.DiskRayCone.center (diskPoint D S j)
  let w (j : ↥(used D S)) := if (hits D S j).card=1 then
    max 0 (t (oneEdge D S j)) else DiskCovering.Geometry.CentralPatch.DiskRayCone.width (diskPoint D S j) (diskRadius D S j)
  have ww (j : ↥(used D S)) : w j∈Set.Icc (0:ℝ) (1/2) := by
    dsimp only [w]; split_ifs
    · exact ⟨le_max_left _ _,max_le (by norm_num) (short _).le⟩
    · exact ⟨(DiskCovering.Geometry.CentralPatch.DiskRayCone.width_mem (radius_nn D S _) (sep _)).1,DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture_le_half _ _⟩
  have polar (k : ℕ) : pt k = vsmul (length (pt k)) (boundaryPoint (v k)) := by
    have h := Energy.SupportCapacity.PolygonRayCover.lift_rep pt (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (pt 0)) k (fun m _ => hp (idx m))
      (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep (pt 0) (hp _)) k le_rfl
    have id : 2*Real.pi*v k=lift k := by dsimp only [v,τ]; field_simp [Real.pi_ne_zero]
    change pt k=DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (pt k)) (2*Real.pi*v k)
    rw [id]; exact h
  have cap := DiskCovering.N24.Lower.B14.OrientedSectorCover.one_le_sum v (source D S) c w full ww
    (fun i => (advance i).trans_lt (short i)) (by
      intro i pos
      let j := source D S i
      by_cases once : (hits D S j).card=1
      · have mem (k : Fin S.size) (eq : owner D S k=j.val) : k∈hits D S j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
        have ei : oneEdge D S j=i := Finset.card_le_one.mp once.le _
          (mem _ (chosen_owner D S j)) _ (mem i rfl)
        change DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (c j) (w j) _ ∧ DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (c j) (w j) _
        simp only [c,w,ite_eq_left once,ei,←advance i,max_eq_right (sub_nonneg.mpr pos.le)]
        constructor <;> refine ⟨0,?_⟩ <;> rw [Int.cast_zero,sub_zero] <;>
          apply abs_le.mpr <;> constructor <;> linarith
      · change DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (c j) (w j) _ ∧ DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (c j) (w j) _
        simp only [c,w,ite_eq_right once]
        have a := DiskCovering.Geometry.CentralPatch.DiskRayCone.ray_mem_of_rep (radius_nn D S j) (sep j) (hp (idx i.val)) (polar i.val)
          (show sqDist (pt i.val) (diskPoint D S j)≤_ by simpa only [pt,ati] using left i)
        have b := DiskCovering.Geometry.CentralPatch.DiskRayCone.ray_mem_of_rep (radius_nn D S j) (sep j) (hp (idx (i.val+1))) (polar (i.val+1))
          (show sqDist (pt (i.val+1)) (diskPoint D S j)≤_ by simpa only [pt,next] using right i)
        exact ⟨a,b⟩)
  refine cap.trans (Finset.sum_le_sum ?_)
  intro j _
  dsimp only [w,t,p]
  split_ifs with once
  · exact le_rfl
  · simpa only [ite_eq_right once] using (physical_width D S hρ j).2

theorem mixed_widths (hρ : D.rho ≤ comparisonRadius)
    (hwind : (∑ i : Fin S.size,DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (S.vertex i))
      (D.center (S.vertex (finRotate S.size i)))) = 1) :
    1 ≤ ∑ j ∈ used D S,if (hits D S j).card=1 then
      F (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j) else G (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j) := by
  classical
  let idx (t : ℕ) : Fin S.size := ⟨t%S.size,Nat.mod_lt _ (by have := S.size_ge_three; omega)⟩
  let pts (i : Fin S.size) := D.center (S.vertex i)
  have next (i : Fin S.size) : idx (i.val+1) = finRotate S.size i :=
    Fin.ext (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  have atIdx (i : Fin S.size) : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have left (i : Fin S.size) := pin D S hρ i _ (show S.vertex i ∈ (S.outsideFace i).val by rw [S.outside_vertices]; simp)
  have right (i : Fin S.size) := pin D S hρ i _ (show S.vertex (finRotate S.size i) ∈ (S.outsideFace i).val by rw [S.outside_vertices]; simp)
  have sep (j : ↥(used D S)) := (physical_width D S hρ j).1
  have hp (i : Fin S.size) : 0 < length (pts i) :=
    DiskCovering.Geometry.Rod.AngularWitness.endpoint_length_pos (radius_nn D S _) (sep _) (left i)
  have hshort (i : Fin S.size) : signedIncrement (pts i) (pts (finRotate S.size i)) < Real.pi := by
    let j := source D S i
    have ha := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle (radius_nn D S j) (sep j) (left i) (right i)
    have hr : diskRadius D S j / length (diskPoint D S j) < 1 :=
      (div_lt_one ((radius_nn D S j).trans_lt (sep j))).mpr (sep j)
    exact (signedIncrement_le_angle (hp _) (hp _)).trans_lt (by linarith [Real.arcsin_lt_pi_div_two.mpr hr])
  have hsum : 2*Real.pi ≤ ∑ i ∈ Finset.range S.size, signedIncrement (pts (idx i)) (pts (idx (i+1))) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => signedIncrement (pts (idx t)) (pts (idx (t+1)))) S.size]
    simp only [atIdx,next]
    have hval (i : Fin S.size) : signedIncrement (pts i) (pts (finRotate S.size i)) =
        (2*Real.pi)*DiskCovering.Geometry.Basic.SignedAngle.turn (pts i) (pts (finRotate S.size i)) := by
      rw [←signed_value_eq_increment (hp _) (hp _),DiskCovering.Geometry.Basic.SignedAngle.turn]
      field_simp [Real.pi_ne_zero]
    simp only [hval,←Finset.mul_sum]
    change _ ≤ (2*Real.pi)*(∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (S.vertex i)) (D.center (S.vertex (finRotate S.size i))))
    rw [hwind,mul_one]
  have cover := Energy.SupportCapacity.PolygonRayCover.one_le_sum_widths (fun i => pts (idx i))
    (fun i => source D S (idx i)) (diskPoint D S) (diskRadius D S) S.size
    (by have := S.size_ge_three; omega) (fun i _ => hp _) hsum
    (fun i hi => by
      let t : Fin S.size := ⟨i,hi⟩
      change signedIncrement (pts (idx t.val)) (pts (idx (t.val+1))) < Real.pi
      rw [atIdx,next]
      exact hshort t)
    (radius_nn D S) sep (fun i _ => left _) (fun i hi => by
      let t : Fin S.size := ⟨i,hi⟩
      change sqDist (pts (idx (t.val+1))) (diskPoint D S (source D S (idx t.val))) ≤
        (diskRadius D S (source D S (idx t.val)))^2
      rw [atIdx,next]
      exact right t)
  apply cover.trans
  rw [←Finset.sum_coe_sort (used D S) (fun j => if (hits D S j).card=1 then F (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j) else G (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j))]
  exact Finset.sum_le_sum (fun j _ => (physical_width D S hρ j).2)

end SupportCircle
end
end DiskCovering.N24.Lower.B14
