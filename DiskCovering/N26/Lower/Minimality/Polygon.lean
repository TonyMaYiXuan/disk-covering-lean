module

public import DiskCovering.Geometry.Radial.CapRadialTransport
public import DiskCovering.N26.Lower.Minimality.Central
public import DiskCovering.N26.Lower.Minimality.OrdinaryEdge
public import DiskCovering.N26.Lower.Minimality.FaceAngles

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper_pos workingUpper)
open Geometry.Basic (cross length length_nonneg)
open DiskCovering.Proof (NoStrictCover)

open DiskCovering.N26.Lower.Minimality.EndpointPrices Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped BigOperators Classical
noncomputable section

theorem polygon_row {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (i : Fin C.count) {price L : ℚ}
    (hL : L ≤ 0)
    (endpt : ∀ {y z : ℝ}, y∈Set.Icc (0:ℝ) (27/20) → z∈Set.Icc (0:ℝ) (27/20) →
      (L:ℝ) ≤ phiAt price y+phiAt price z-Real.sin (y+z)/2) :
    (L:ℝ)+(price:ℝ)*Geometry.Basic.SignedAngle.value (c (C.owner i)) (c (C.owner (C.next i))) ≤
      cross (c (C.owner i)) (c (C.owner (C.next i)))/(2*workingUpper^2) := by
  let p := c (C.owner i)
  let w := c (C.owner (C.next i))
  let u := length p/workingUpper
  let v := length w/workingUpper
  let δ := Geometry.Basic.SignedAngle.value p w
  obtain ⟨y,hy,hya,hyc,hys⟩ := owner_footprint_parameter C h i
  obtain ⟨z,hz,hza,hzc,hzs⟩ := owner_footprint_parameter C h (C.next i)
  let s := footprint y+footprint z
  have hs : δ∈Set.Icc (0:ℝ) s ∧ s ≤ Real.pi/2 := by
    simpa only [s,hya,hza,δ,p,w] using owner_angular_range C h i
  have he := (touching_endpoint_identities hyc hys hzc hzs).1
  change u*v*Real.sin s/2 = _ at he
  have hE := endpt hy hz
  unfold phiAt at hE
  have ha : 0 ≤ u*v/2 :=
    div_nonneg (mul_nonneg (div_nonneg (length_nonneg _) workingUpper_pos.le)
      (div_nonneg (length_nonneg _) workingUpper_pos.le)) (by norm_num)
  have hLR : (L:ℝ) ≤ 0 := by exact_mod_cast hL
  have hh := trig_price_between (a := u*v/2) (b := 0) (t := (price:ℝ))
    (d := 0) (floor := (L:ℝ)) ha (by norm_num) hs.2 hs.1
    (by simpa using hLR) (by dsimp only [s] at he ⊢; linarith only [he,hE])
  change (L:ℝ)+(price:ℝ)*δ ≤ cross p w/(2*workingUpper^2)
  have hw : cross p w/(2*workingUpper^2)=u*v*Real.sin δ/2 := by
    rw [Geometry.Basic.SignedAngle.cross_value]
    dsimp [u,v,δ]
    field_simp [workingUpper_pos.ne']
  rw [hw]
  linarith only [hh]

theorem face_le_equilateral {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) :
    area f ≤ r^2*A := by
  let ff : IncidentFace c (f.labels 0) := ⟨f,f.labels_mem 0⟩
  let x := faceAngle ff
  have hx := Geometry.Basic.VectorAngle.angle_mem_Icc (ray₀ ff) (ray₁ ff)
  have hsupport := supporting (a := Real.pi/3) ⟨by linarith [Real.pi_pos],le_rfl⟩ hx
  change height x ≤ _ at hsupport
  have hslope : Geometry.UnitDiskVoronoi.VoronoiStarArea.slope (Real.pi/3)=0 := by
    rw [Geometry.UnitDiskVoronoi.VoronoiStarArea.slope,Real.cos_pi_div_three]
    norm_num
  have hheight : height (Real.pi/3)=A := by
    rw [height, Real.sin_pi_div_three, Real.cos_pi_div_three]
    dsimp [A]; ring
  rw [hslope,hheight,zero_mul,add_zero] at hsupport
  exact (area_at_site h ff).trans ((one_triangle h ff).trans
    (mul_le_mul_of_nonneg_left hsupport (sq_nonneg _)))

theorem sum_actual_angles {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) :
    (∑ i, Geometry.Basic.SignedAngle.value (c (C.owner i)) (c (C.owner (C.next i)))) = 2*Real.pi := by
  have hh := Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C h workingUpper_lt_half
  simp only [Geometry.Basic.SignedAngle.turn,←Finset.sum_div] at hh
  have hw := (div_eq_iff (by positivity : (2*Real.pi) ≠ 0)).mp hh
  linarith

theorem sum_face_upper {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) :
    (∑ i, cross (c (C.owner i)) (c (C.owner (C.next i)))/(2*workingUpper^2)) ≤
      (Fintype.card (VoronoiFace c) : ℝ)*A := by
  have hg := owner_shoelace_eq_faces C h workingUpper_lt_half
  rw [Geometry.Radial.BoundaryFaceOrientation.outerEdges,Finset.sum_image] at hg
  · have hsum : (∑ f : VoronoiFace c, area f) ≤
        (Fintype.card (VoronoiFace c) : ℝ)*(workingUpper^2*A) := by
      calc
        _ ≤ ∑ _f : VoronoiFace c,workingUpper^2*A :=
          Finset.sum_le_sum (fun f _ => face_le_equilateral h f)
        _ = _ := by simp
    have hp := div_le_div_of_nonneg_right (hg.le.trans hsum) (sq_nonneg workingUpper)
    calc
      _ = (∑ i, cross (c (C.owner i)) (c (C.owner (C.next i)))/2)/workingUpper^2 := by
        rw [←Finset.sum_div,←Finset.sum_div]
        ring
      _ ≤ _ := hp
      _ = _ := by field_simp [workingUpper_pos.ne']
  · intro i _ j _ hij
    exact C.owner_injective (congrArg Prod.fst hij)

private theorem budget_of_row {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (L p : ℝ)
    (row : ∀ i, L+p*Geometry.Basic.SignedAngle.value (c (C.owner i)) (c (C.owner (C.next i))) ≤
      cross (c (C.owner i)) (c (C.owner (C.next i)))/(2*workingUpper^2)) :
    (C.count:ℝ)*L + p*(2*Real.pi) ≤ (Fintype.card (VoronoiFace c):ℝ)*A := by
  have hh := (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => row i)).trans (sum_face_upper C h)
  simpa only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_actual_angles C h] using hh

theorem face_count_eq {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) :
    Fintype.card (VoronoiFace c)+C.count+2 = 2*n := by
  have hh := Geometry.Radial.BoundaryFaceOrientation.face_count C h workingUpper_lt_half
  simpa only [VoronoiFace,Fintype.card_coe] using hh

theorem area_bounds : 0 ≤ A ∧ A ≤ (129904:ℝ)/100000 := by
  have hs : Real.sqrt 3 ≤ (1732051:ℝ)/1000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  constructor
  · dsimp [A]; positivity
  · dsimp [A]; linarith

/-- Fourteen genuine boundary owners exclude even a 25-site normalized competitor. -/
theorem exclude_fourteen_at_25 {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (hn : n ≤ 25) (hcount : C.count = 14) : False := by
  have hb := budget_of_row C h (-4) 16 (fun i => by
    have hh := polygon_row C h i (price := 16) (L := -4) (by norm_num)
      (fun hy hz => by
        have lb := (polygon_endpoint_prices hy hz).1
        norm_num at lb ⊢
        linarith only [lb])
    simpa only [Rat.cast_neg,Rat.cast_ofNat] using hh)
  have hF := face_count_eq C h
  have hFn : Fintype.card (VoronoiFace c) ≤ 34 := by omega
  have hFr : (Fintype.card (VoronoiFace c):ℝ) ≤ 34 := by exact_mod_cast hFn
  rw [hcount] at hb
  norm_num only [Nat.cast_ofNat] at hb
  nlinarith only [hb,mul_le_mul_of_nonneg_right hFr area_bounds.1,area_bounds.2,Real.pi_gt_d20]

/-- Fifteen boundary owners require at least 25 sites, before the OOI angle prices. -/
theorem exclude_fifteen_at_24 {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (hn : n ≤ 24) (hcount : C.count = 15) : False := by
  have hb := budget_of_row C h (-206/100) (23/2) (fun i => by
    have hh := polygon_row C h i (price := 23/2) (L := -206/100) (by norm_num)
      (fun hy hz => by
        have lb := (polygon_endpoint_prices hy hz).2
        norm_num at lb ⊢
        linarith only [lb])
    simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] using hh)
  have hF := face_count_eq C h
  have hFn : Fintype.card (VoronoiFace c) ≤ 31 := by omega
  have hFr : (Fintype.card (VoronoiFace c):ℝ) ≤ 31 := by exact_mod_cast hFn
  rw [hcount] at hb
  norm_num only [Nat.cast_ofNat] at hb
  nlinarith only [hb,mul_le_mul_of_nonneg_right hFr area_bounds.1,area_bounds.2,Real.pi_gt_d20]

theorem owner_bound_fixed {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) : 14 ≤ C.count := by
  have ha : Real.arcsin workingUpper < Real.pi/13 := by
    by_contra! hge
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi/13)
      (Real.arcsin_le_pi_div_two _) hge
    rw [Real.sin_arcsin (by norm_num [workingUpper]) (by norm_num [workingUpper])] at hs
    rw [show Real.pi/13 = Real.pi*(1/13 : ℝ) by ring] at hs
    exact (not_le_of_gt cap_lt_sin_thirteenth) hs
  apply Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity.boundary_count_gt C h workingUpper_lt_half 13
  norm_num; linarith

/-- A strict cover by at most 24 sites is impossible at the same fixed comparison cap. -/
theorem noStrictCover_at_most_twenty_four {n : ℕ} (hn : n ≤ 24) :
    NoStrictCover n workingUpper := by
  intro c r hc hr
  obtain ⟨ρ,moved,_,hρ,cov,normalized,_⟩ :=
    Geometry.Radial.CapRadialTransport.prepare_fixed hc hr (by norm_num [workingUpper])
  obtain ⟨C⟩ := boundaryCycle_exists normalized workingUpper_lt_half
  have hi := nine_le_interior_count cov hρ
  have hb := owner_bound_fixed C normalized
  have hsum := Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card moved
  have he := C.count_eq_boundary_card
  have hcase : C.count=14 ∨ C.count=15 := by omega
  rcases hcase with h14|h15
  · exact exclude_fourteen_at_25 C normalized (by omega) h14
  · exact exclude_fifteen_at_24 C normalized hn h15

end
end DiskCovering.N26.Lower.Minimality
