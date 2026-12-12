module

public import DiskCovering.N26.Lower.Minimality.FootprintParameters
public import DiskCovering.Energy.Analytic.PolarEnvelope

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper_pos workingUpper)
open Geometry.Basic (cross length length_nonneg length_sq sqDist_eq)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N26.Lower.Minimality.EndpointPrices Energy.SupportCapacity.UnitCircleFootprint Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Basic.VectorAngle
open Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
noncomputable section

theorem trig_price_between {a b t d h x floor : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hh : h≤Real.pi/2) (hx : x∈Set.Icc (0:ℝ) h)
    (hl : floor ≤ a*Real.sin 0+b*Real.cos 0-t*0+d)
    (hr : floor ≤ a*Real.sin h+b*Real.cos h-t*h+d) :
    floor ≤ a*Real.sin x+b*Real.cos x-t*x+d := by
  by_cases he : h = 0
  · have hh' : x=0 := by linarith [hx.1,hx.2]
    simpa only [hh'] using hl
  have hp : 0<h := lt_of_le_of_ne (hx.1.trans hx.2) (Ne.symm he)
  let f := fun (z : ℝ) => a*Real.sin z+b*Real.cos z-t*z+d
  have hc : ConcaveOn ℝ (Set.Icc 0 h) f := by
    refine ⟨convex_Icc _ _,?_⟩
    intro u hu v hv k l hk hℓ hkl
    have hs := Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2
      (show u ∈ Set.Icc (0:ℝ) Real.pi from ⟨hu.1,by linarith [hu.2,Real.pi_pos]⟩)
      (show v ∈ Set.Icc (0:ℝ) Real.pi from ⟨hv.1,by linarith [hv.2,Real.pi_pos]⟩)
      hk hℓ hkl
    have hc' := Energy.Analytic.PolarEnvelope.cosine_concaveOn.2
      (show u ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hu.1,Real.pi_pos],hu.2.trans hh⟩)
      (show v ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hv.1,Real.pi_pos],hv.2.trans hh⟩)
      hk hℓ hkl
    change k*f u+l*f v ≤ f (k*u+l*v)
    dsimp only [f]
    simp only [smul_eq_mul] at hs hc'
    nlinarith only [mul_le_mul_of_nonneg_left hs ha,mul_le_mul_of_nonneg_left hc' hb,
      congrArg (fun z : ℝ => z*d) hkl]
  have hc' := Energy.Analytic.PolarEnvelope.concave_chord_lower hc hp hx hl hr
  simpa [f] using hc'

theorem owner_bounds_at_cap {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (i : Fin C.count) :
    1-workingUpper ≤ length (c (C.owner i)) ∧ length (c (C.owner i)) ≤ 1 := by
  refine ⟨Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far (covers_mono_radius h.covering hρ)
    ((C.owner_range _).2 ⟨i,rfl⟩),?_⟩
  have hh := h.radial_wall (C.owner i)
  have hh' := length_sq (c (C.owner i))
  by_contra! hn
  nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) hn,sq_nonneg ρ]

theorem owner_range_at_cap {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (i : Fin C.count) :
    let p := c (C.owner i)
    let w := c (C.owner (C.next i))
    let s := halfAngle workingUpper p + halfAngle workingUpper w
    Geometry.Basic.SignedAngle.value p w ∈ Set.Icc (0:ℝ) s ∧ s ≤ Real.pi/2 := by
  let p := c (C.owner i)
  let w := c (C.owner (C.next i))
  let z := C.switch i
  have hU := workingUpper_pos
  have hU1 : workingUpper < 1 := by norm_num [workingUpper]
  have hAsin : Real.arcsin workingUpper ≤ Real.pi/6 := by
    have ht : workingUpper ≤ Real.sin (Real.pi/6) := by rw [Real.sin_pi_div_six]; norm_num [workingUpper]
    have hh := Real.arcsin_le_arcsin ht
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hh
  have hb (j : Fin C.count) (hj : sqDist z (c (C.owner j)) ≤ workingUpper^2) :
      angle (c (C.owner j)) z ≤ halfAngle workingUpper (c (C.owner j)) ∧
      halfAngle workingUpper (c (C.owner j)) ≤ Real.pi/6 := by
    obtain ⟨hf,hl⟩ := owner_bounds_at_cap C h hρ j
    have hp : 0 < length (c (C.owner j)) := by linarith
    have ha : |length (c (C.owner j))-1| ≤ workingUpper := abs_le.mpr ⟨by linarith,by linarith⟩
    refine ⟨covered_angle hU.le hU1 hp ha (C.switch_unit _) hj,?_⟩
    have hg := (physical hU.le hU1 hp ha).2
    change halfAngle workingUpper (c (C.owner j))/Real.pi ≤ Real.arcsin workingUpper/Real.pi at hg
    exact ((div_le_div_iff_of_pos_right Real.pi_pos).mp hg).trans hAsin
  have ha := hb i (cell_distance_le (covers_mono_radius h.covering hρ) (C.switch_cells i).1)
  have hw := hb (C.next i) (cell_distance_le (covers_mono_radius h.covering hρ) (C.switch_cells i).2)
  have hsplit := Geometry.Radial.BoundaryCenterWinding.center_edge_turn C h (hρ.trans_lt workingUpper_lt_half) i
  change Geometry.Basic.SignedAngle.value p w/(2*Real.pi) =
    Geometry.Basic.SignedAngle.value p z/(2*Real.pi)+Geometry.Basic.SignedAngle.value z w/(2*Real.pi) at hsplit
  have hval : Geometry.Basic.SignedAngle.value p w = Geometry.Basic.SignedAngle.value p z+Geometry.Basic.SignedAngle.value z w := by
    field_simp [Real.pi_ne_zero] at hsplit
    linarith
  have hs : Geometry.Basic.SignedAngle.value p z ≤ angle p z :=
    (le_abs_self _).trans_eq (Geometry.Basic.SignedAngle.abs_value p z)
  have hs' : Geometry.Basic.SignedAngle.value z w ≤ angle w z :=
    (le_abs_self _).trans_eq ((Geometry.Basic.SignedAngle.abs_value z w).trans (angle_symm _ _))
  change (0 ≤ Geometry.Basic.SignedAngle.value p w ∧ Geometry.Basic.SignedAngle.value p w ≤ _) ∧ _
  have hpos := owner_cross_positive C h (hρ.trans_lt workingUpper_lt_half) i
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold Geometry.Basic.SignedAngle.value
    rw [ite_eq_left hpos.le]
    exact (angle_mem_Icc _ _).1
  · change Geometry.Basic.SignedAngle.value p w ≤ halfAngle workingUpper p + halfAngle workingUpper w
    exact hval.le.trans (add_le_add (hs.trans ha.1) (hs'.trans hw.1))
  · linarith [ha.2,hw.2,Real.pi_pos]

private theorem owner_radius_bounds {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (i : Fin C.count) :
    1-workingUpper ≤ length (c (C.owner i)) ∧ length (c (C.owner i)) ≤ 1 := owner_bounds_at_cap C h le_rfl i

theorem owner_angular_range {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (i : Fin C.count) :
    let p := c (C.owner i)
    let w := c (C.owner (C.next i))
    let s := halfAngle workingUpper p + halfAngle workingUpper w
    Geometry.Basic.SignedAngle.value p w ∈ Set.Icc (0:ℝ) s ∧ s ≤ Real.pi/2 := owner_range_at_cap C h le_rfl i

/-- The ordinary edge gives both exact price inequalities at its actual positive turn.
The only hypothetical contact used in the proof is an endpoint of a scalar interval. -/
theorem actual_outer_edge_prices {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (i : Fin C.count) :
    let p := c (C.owner i)
    let w := c (C.owner (C.next i))
    let δ := Geometry.Basic.SignedAngle.value p w
    let W := cross p w / (2*workingUpper^2)
    let z := sqDist p w / workingUpper^2
    (-2176:ℝ)/1000 ≤ W-11263/10000-(24224/100000)*z-(7792/1000)*δ ∧
    (-2176:ℝ)/1000 ≤ W-Real.pi/2-(7792/1000)*δ := by
  let p := c (C.owner i)
  let w := c (C.owner (C.next i))
  let u := length p/workingUpper
  let v := length w/workingUpper
  let δ := Geometry.Basic.SignedAngle.value p w
  obtain ⟨y,hy,hyφ,hyc,hys⟩ := owner_footprint_parameter C h i
  obtain ⟨z,hz,hzφ,hzc,hzs⟩ := owner_footprint_parameter C h (C.next i)
  let s := footprint y + footprint z
  have hU := workingUpper_pos
  have hu : 0 ≤ u := div_nonneg (length_nonneg _) hU.le
  have hv : 0 ≤ v := div_nonneg (length_nonneg _) hU.le
  have hs : δ ∈ Set.Icc (0:ℝ) s ∧ s ≤ Real.pi/2 := by
    simpa only [s,hyφ,hzφ,δ,p,w] using owner_angular_range C h i
  obtain ⟨hP,hC⟩ := touching_endpoint_identities hyc hys hzc hzs
  change u*v*Real.sin s/2 = _ at hP
  change u^2+v^2-2*u*v*Real.cos s = _ at hC
  have hpri := price_on_square hy hz
  simp only [phi] at hpri
  have ht : ((t:ℚ):ℝ) = (7792:ℝ)/1000 := by norm_num [t]
  rw [ht] at hpri
  have hscaled : cross p w/(2*workingUpper^2) = u*v*Real.sin δ/2 := by
    rw [Geometry.Basic.SignedAngle.cross_value p w]
    dsimp [u,v,δ]
    field_simp [hU.ne']
  have hchord : sqDist p w/workingUpper^2 = u^2+v^2-2*u*v*Real.cos δ := by
    rw [sqDist_eq,←length_sq p,←length_sq w,Geometry.Basic.SignedAngle.gram_value p w]
    dsimp [u,v,δ]
    field_simp [hU.ne']
  have hshort : (u-v)^2 ≤ 1 := by
    obtain ⟨hp₁,hp₂⟩ := owner_radius_bounds C h i
    obtain ⟨hw₁,hw₂⟩ := owner_radius_bounds C h (C.next i)
    have hp : length p-length w ≤ workingUpper := by linarith
    have hw : length w-length p ≤ workingUpper := by linarith
    have hlo : -(1:ℝ) ≤ u-v := by
      dsimp [u,v]; rw [←sub_div]; apply (le_div_iff₀ hU).2; linarith
    have hhi : u-v ≤ 1 := by
      dsimp [u,v]; rw [←sub_div]; apply (div_le_iff₀ hU).2; linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
  change _ ≤ cross p w/(2*workingUpper^2)-_ - _*(sqDist p w/workingUpper^2)-_ * δ ∧
    _ ≤ cross p w/(2*workingUpper^2)-Real.pi/2-_ * δ
  rw [hscaled,hchord]
  let b : ℝ := 24224/100000
  have hβ : 0 ≤ 2*b*u*v := by dsimp [b]; positivity
  have hA : 0 ≤ u*v/2 := by positivity
  have h₁ := trig_price_between (a := u*v/2) (b := 2*b*u*v) (t := 7792/1000)
    (d := -11263/10000-b*(u^2+v^2)) (floor := -2176/1000) hA hβ hs.2 hs.1
    (by simp only [Real.sin_zero,Real.cos_zero]; dsimp [b]; nlinarith only [hshort])
    (by dsimp [b,s] at *; nlinarith only [hP,hC,hpri.1])
  have h₂ := trig_price_between (a := u*v/2) (b := 0) (t := 7792/1000)
    (d := -Real.pi/2) (floor := -2176/1000) hA (by norm_num) hs.2 hs.1
    (by simp only [Real.sin_zero,Real.cos_zero]; linarith [Real.pi_lt_d20])
    (by dsimp [s] at *; linarith only [hP,hpri.2])
  dsimp only [b] at h₁
  constructor <;> nlinarith only [h₁,h₂]

end
end DiskCovering.N26.Lower.Minimality
