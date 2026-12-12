module

public import DiskCovering.N26.Lower.Minimality.InnerLedger

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open scoped BigOperators Classical
noncomputable section

private theorem rim_inner_angle {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (i : Fin C.count)
    {z : Fin n} (hz : z ∉ unitBoundaryCells c) (hzf : z ∈ (outerFace C h workingUpper_lt_half i).val) :
    innerAngles (outerFace C h workingUpper_lt_half i) = corner z (outerFace C h workingUpper_lt_half i) := by
  let f := outerFace C h workingUpper_lt_half i
  have hrim := edge_in_outerFace C h workingUpper_lt_half i
  obtain ⟨_,_,ha,hb,hab,_,_,_⟩ := directed_edge_owners h f hrim
  have ho (k : Fin C.count) : C.owner k ∈ unitBoundaryCells c := (C.owner_range _).2 ⟨k,rfl⟩
  have hne (k : Fin C.count) : z ≠ C.owner k := fun e => hz (e.symm ▸ ho k)
  have hshape := face_vertices_of_three h f (hne i) (hne (C.next i)) hab hzf ha hb
  apply Finset.sum_eq_single z
  · intro y hy hyz
    have hnot : y ∉ f.val := by
      intro hyf
      rw [hshape] at hyf
      simp only [Finset.mem_insert,Finset.mem_singleton] at hyf
      rcases hyf with hh|hh|hh
      · exact hyz hh
      · exact Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hy (hh.symm ▸ ho i)
      · exact Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hy (hh.symm ▸ ho (C.next i))
    change corner y f = 0
    simp only [corner,dite_eq_right hnot]
  · intro hh
    exact False.elim (hh (Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr hz))

theorem normalized_shoelace {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) :
    (∑ i, cross (c (C.owner i)) (c (C.owner (C.next i)))/(2*workingUpper^2)) =
      ∑ f : VoronoiFace c,area f/workingUpper^2 := by
  have hh := owner_shoelace_eq_faces C h workingUpper_lt_half
  rw [Geometry.Radial.BoundaryFaceOrientation.outerEdges,Finset.sum_image] at hh
  · rw [←Finset.sum_div,←Finset.sum_div]
    rw [←Finset.sum_div] at hh
    rw [←hh]
    ring
  · intro i _ j _ hij
    exact C.owner_injective (congrArg Prod.fst hij)

/-- Summed original area and angle inequality before using either of the two
boundary counts. This statement includes every ordinary non-rim face, even
when it has two original owners joined by a chord. -/
theorem no_owner_triangle_budget {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper}
    (h : NormalizedCover D.center workingUpper) (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))
    (hk : 4 ≤ C.cycle.length)
    (hinner : ∀ f : D.Face, ∃ z ∈ f.val, z ∉ D.boundaryOwners) :
    (D.B:ℝ)*(-2176/1000) + (7792/1000+1/2)*(2*Real.pi) +
      (C.cycle.length:ℝ)*(4920/10000) ≤
      ((Fintype.card D.Face-D.B : ℕ):ℝ)*A := by
  let B := D.boundary
  let select := outerFace B h workingUpper_lt_half
  let rim := originalRimFaces B h workingUpper_lt_half
  let rem := Finset.univ \ rim
  let W := fun i : Fin D.B => cross (D.center (B.owner i)) (D.center (B.owner (B.next i)))/(2*workingUpper^2)
  let θ := fun i : Fin D.B => Geometry.Basic.SignedAngle.value (D.center (B.owner i)) (D.center (B.owner (B.next i)))
  let d := fun f : D.Face => area f/workingUpper^2
  have card : rim.card=D.B := originalRimFaces_card B h workingUpper_lt_half hinner
  have card' : rem.card=Fintype.card D.Face-D.B := by
    dsimp only [rem]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ rim),Finset.card_univ,card]
  have rwR (fn : D.Face → ℝ) : (∑ f ∈ rim,fn f) = ∑ i,fn (select i) := by
    exact Finset.sum_image (outerFace_injective B h workingUpper_lt_half hinner).injOn
  have row (i : Fin D.B) : -2176/1000+(7792/1000)*θ i ≤ W i-d (select i)-innerAngles (select i)/2 := by
    obtain ⟨z,hz,hzf,hh⟩ := original_edge_debit B h i hinner
    simpa only [select,W,d,θ,rim_inner_angle B h i hz hzf] using hh
  have hrow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_sub_distrib,←Finset.sum_div] at hrow
  have ht : (∑ i, θ i)=2*Real.pi := sum_actual_angles B h
  have hw : (∑ i, W i)=∑ f,d f := normalized_shoelace B h
  rw [ht,hw,←rwR d,←rwR innerAngles] at hrow
  have harea := Finset.sum_sdiff (f := d) (Finset.subset_univ rim)
  have hcomp (f : D.Face) : Real.pi-innerAngles f=ownerAngles f := by linarith only [owner_inner_angles h f]
  have hπ : (∑ f ∈ rim,innerAngles f)-(∑ f ∈ rem,ownerAngles f)=2*Real.pi := by
    have hh := rim_angle_gap B h workingUpper_lt_half rim card
    change (∑ f ∈ rim,innerAngles f)-(∑ f ∈ rem, (Real.pi-innerAngles f))=2*Real.pi at hh
    simpa only [hcomp] using hh
  have reserve := original_inner_reserve C h hk
  change (C.cycle.length:ℝ)*(4920/10000) ≤ ∑ f ∈ rem, ((A-d f)+ownerAngles f/2) at reserve
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,card'] at reserve
  rw [← Finset.sum_div rem ownerAngles (2 : ℝ)] at reserve
  change (∑ f ∈ rem,d f)+(∑ f ∈ rim,d f)=∑ f,d f at harea
  linarith only [harea,hπ,reserve,hrow]

/-- Any actual fixed-wall competitor on at most 25 sites with 15 or 16
owners must have a triangle consisting of three original boundary owners. -/
theorem owner_triangle_forced {n : ℕ} (D : RadialStrictVoronoiCover n workingUpper)
    (h : NormalizedCover D.center workingUpper) (hm : D.m ≤ 25) (hb : D.B=15 ∨ D.B=16) :
    ∃ f : D.Face, ∀ z ∈ f.val,z ∈ D.boundaryOwners := by
  by_contra! hn
  obtain ⟨C⟩ := (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.actual_angular_cycle_exists_of_third D) (D.rho_lt.trans (by norm_num [workingUpper]))
  have hk := DiskCovering.N26.Lower.Classification.cycle_eight_of_B15_or_B16 C hm hb
  have hh := no_owner_triangle_budget h C (by omega) hn
  have hF := face_count_eq D.boundary h
  change Fintype.card D.Face + D.B + 2 = 2*D.m at hF
  have hkr : (8:ℝ) ≤ C.cycle.length := by exact_mod_cast hk
  rcases hb with h15|h16
  · have hFr : ((Fintype.card D.Face-D.B : ℕ):ℝ) ≤ 18 := by
      exact_mod_cast (show Fintype.card D.Face-D.B ≤ 18 by omega)
    rw [h15] at hh
    rw [h15] at hFr
    norm_num only [Nat.cast_ofNat] at hh
    nlinarith only [hh,hkr,mul_le_mul_of_nonneg_right hFr area_bounds.1,fifteen_area_margins.1]
  · have hFr : ((Fintype.card D.Face-D.B : ℕ):ℝ) ≤ 16 := by
      exact_mod_cast (show Fintype.card D.Face-D.B ≤ 16 by omega)
    rw [h16] at hh
    rw [h16] at hFr
    norm_num only [Nat.cast_ofNat] at hh
    nlinarith only [hh,hkr,mul_le_mul_of_nonneg_right hFr area_bounds.1,area_bounds.2,Real.pi_gt_d20]

/-- Raw strict covers of cardinality at most 25 can only survive the preceding
geometric inequalities in one of the two remaining original owner-triangle cases. -/
theorem strict_cover_forces_owner_triangle {n : ℕ} {c : Fin n → Point} {r : ℝ} (hn : n ≤ 25)
    (hc : covers n c r) (hr : r < workingUpper) :
    ∃ D : RadialStrictVoronoiCover n workingUpper, NormalizedCover D.center workingUpper ∧
      D.m=25 ∧ (D.B=15 ∨ D.B=16) ∧ ∃ f : D.Face, ∀ z∈f.val,z∈D.boundaryOwners := by
  obtain ⟨D,_,h⟩ := strict_competitor_fixed_diagram hc hr
  have lower : 25 ≤ D.m := by
    by_contra! hl
    exact noStrictCover_at_most_twenty_four (by omega : D.m≤24) D.center D.rho D.covering D.rho_lt
  have m25 : D.m=25 := by have := D.within_budget; omega
  have high := nine_le_interior_count D.covering D.rho_lt
  have low : 14 ≤ D.B := owner_bound_fixed D.boundary h
  have sites : D.B + D.interiorSites.card = D.m := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change 9 ≤ D.interiorSites.card at high
  have B : D.B=15 ∨ D.B=16 := by
    have hn14 : D.B ≠ 14 := fun hb => exclude_fourteen_at_25 D.boundary h m25.le hb
    omega
  exact ⟨D,h,m25,B,owner_triangle_forced D h m25.le B⟩

end
end DiskCovering.N26.Lower.Minimality
