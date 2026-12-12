module

public import DiskCovering.N26.Lower.Minimality.EarRows

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.RawRows
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper_pos workingUpper)
open Geometry.Basic (length_nonneg length_sq sqDist_eq)

open DiskCovering.N26.Lower.Minimality.EndpointPrices DiskCovering.N26.Lower.Minimality.EarRows Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.SupportCapacityGeometry Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper)

include h hρ

theorem radii (i : Fin C.count) : r C i∈Set.Icc ((q:ℝ)-1) (q:ℝ) := by
  obtain ⟨lo,hi⟩ := owner_bounds_at_cap C h hρ i
  constructor
  · apply (le_div_iff₀ workingUpper_pos).2
    simpa only [show ((q:ℝ)-1)*workingUpper=1-workingUpper by norm_num [q,workingUpper]] using lo
  · apply (div_le_iff₀ workingUpper_pos).2
    simpa only [show (q:ℝ)*workingUpper=1 by norm_num [q,workingUpper]] using hi

theorem nonnegative_angle (i : Fin C.count) : 0≤θ C i := (owner_range_at_cap C h hρ i).1.1

/-- A generic physical edge price on the unmodified original source.
The row may purchase the squared physical chord with any nonnegative
coefficient b. The endpoint checker sees its actual footprint parameters. -/
theorem edge_price (i : Fin C.count) {price L : ℚ} {b : ℝ}
    (hb : 0≤b) (hL : (L:ℝ)≤ -b)
    (endpt : ∀ {y z : ℝ}, y∈Set.Icc (0:ℝ) (3/2) → z∈Set.Icc (0:ℝ) (3/2) →
      (L:ℝ) ≤ phiAt price y+phiAt price z-Real.sin (y+z)/2-2*b*(1-Real.cos (y+z))) :
    (L:ℝ)+(price:ℝ)*θ C i ≤ W C i-b*sqDist (c (C.owner i)) (c (C.owner (C.next i)))/workingUpper^2 := by
  let j := C.next i
  let p := c (C.owner i)
  let w := c (C.owner j)
  let u := r C i
  let v := r C j
  let δ := θ C i
  obtain ⟨u₁,u₂⟩ := owner_bounds_at_cap C h hρ i
  obtain ⟨v₁,v₂⟩ := owner_bounds_at_cap C h hρ j
  obtain ⟨y,hy,hyφ,hyc,hys⟩ := site_footprint_large u₁ u₂
  obtain ⟨z,hz,hzφ,hzc,hzs⟩ := site_footprint_large v₁ v₂
  let s := footprint y+footprint z
  have hs : δ∈Set.Icc (0:ℝ) s ∧ s≤Real.pi/2 := by
    simpa only [s,hyφ,hzφ,δ,θ,j] using owner_range_at_cap C h hρ i
  obtain ⟨hP,hC⟩ := touching_endpoint_identities hyc hys hzc hzs
  change u*v*Real.sin s/2 = _ at hP
  change u^2+v^2-2*u*v*Real.cos s = _ at hC
  have u0 : 0≤u := div_nonneg (length_nonneg _) workingUpper_pos.le
  have v0 : 0≤v := div_nonneg (length_nonneg _) workingUpper_pos.le
  have lu := radii C h hρ i
  have lv := radii C h hρ j
  have d1 : u-v≤1 := by change r C i-r C j≤1; linarith only [lu.2,lv.1]
  have d2 : -(1:ℝ)≤u-v := by change -(1:ℝ)≤r C i-r C j; linarith only [lu.1,lv.2]
  have ds : (u-v)^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr d1) (sub_nonneg.mpr d2)]
  have hch : sqDist p w/workingUpper^2 = u^2+v^2-2*u*v*Real.cos δ := by
    rw [sqDist_eq,←length_sq p,←length_sq w,Geometry.Basic.SignedAngle.gram_value]
    dsimp [p,w,u,v,r,δ,θ,j]
    field_simp [workingUpper_pos.ne']
  have fin := endpt hy hz
  dsimp only [phiAt] at fin
  have hh := trig_price_between (a := u*v/2) (b := 2*b*u*v) (t := (price:ℝ))
    (d := -b*(u^2+v^2)) (floor := (L:ℝ)) (by positivity) (by positivity) hs.2 hs.1
    (by simp only [Real.sin_zero,Real.cos_zero]; nlinarith only [hL,mul_le_mul_of_nonneg_left ds hb])
    (by dsimp only [s] at hP hC ⊢; nlinarith only [hP,congrArg (fun x : ℝ => b*x) hC,fin])
  have ww : W C i=u*v*Real.sin δ/2 := W_eq C i
  have H : (L:ℝ)+(price:ℝ)*δ≤W C i-b*(sqDist p w/workingUpper^2) := by
    rw [ww,hch]
    nlinarith only [hh]
  simpa only [mul_div_assoc,δ,p,w,j] using H

theorem angle_total : (∑ i,θ C i)=2*Real.pi := by
  have hh := Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C h (hρ.trans_lt workingUpper_lt_half)
  simp only [Geometry.Basic.SignedAngle.turn,←Finset.sum_div] at hh
  have hw := (div_eq_iff (by positivity : (2*Real.pi)≠0)).mp hh
  change (∑ i,Geometry.Basic.SignedAngle.value _ _)=_
  linarith

theorem shoelace : (∑ i,W C i)=∑ f : VoronoiFace c,area f/workingUpper^2 := by
  have hh := owner_shoelace_eq_faces C h (hρ.trans_lt workingUpper_lt_half)
  rw [Geometry.Radial.BoundaryFaceOrientation.outerEdges,Finset.sum_image] at hh
  · dsimp only [W]
    rw [←Finset.sum_div,←Finset.sum_div]
    rw [←Finset.sum_div] at hh
    rw [←hh]
    ring
  · intro i _ j _ he
    exact C.owner_injective (congrArg Prod.fst he)

theorem face_cost (f : VoronoiFace c) : area f/workingUpper^2≤A := by
  apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
  have sq : ρ^2 ≤ workingUpper^2 := by nlinarith only [mul_self_le_mul_self h.covering.1 hρ]
  simpa only [mul_comm] using (face_le_equilateral h f).trans (mul_le_mul_of_nonneg_right sq area_bounds.1)

theorem total_cost : (∑ i,W C i)≤(Fintype.card (VoronoiFace c):ℝ)*A := by
  rw [shoelace C h hρ]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun f _ => face_cost h hρ f)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hh

theorem count_faces : Fintype.card (VoronoiFace c)+C.count+2=2*n := by
  have hh := Geometry.Radial.BoundaryFaceOrientation.face_count C h (hρ.trans_lt workingUpper_lt_half)
  simpa only [VoronoiFace,Fintype.card_coe] using hh

theorem short_area (i : Fin C.count) (hi : θ C i≤63/100) : (495/100)*θ C i≤W C i := by
  rw [W_eq]
  exact short_sector (radii C h hρ i).1 (radii C h hρ (C.next i)).1 ⟨nonnegative_angle C h hρ i,hi⟩

end
end DiskCovering.N26.Lower.Minimality.RawRows
