module

public import DiskCovering.Geometry.Wheel.FiniteWheelArea
public import DiskCovering.Geometry.Wheel.PolarChordDistance



@[expose] public section

/-!
Secants, tangents and product envelopes for one actual polar point.

The angular intervals are closed, including their endpoints.  The endpoint
values in `sine_chord_lower` may be rigorous lower bounds rather than exact
sines.  All product inequalities use one product of the same two real
variables.  Rational rounding and the provenance of previously proved
interval bounds are left to the finite certificate consumer.
-/

namespace DiskCovering.Energy.Analytic.PolarEnvelope

open Set
noncomputable section

/-- The affine interpolation of lower endpoint values lies below a concave
function throughout the interval. -/
theorem concave_chord_lower {f : ℝ → ℝ} {l h x y₀ y₁ : ℝ}
    (hf : ConcaveOn ℝ (Icc l h) f) (hlh : l < h) (hx : x ∈ Icc l h)
    (hy₀ : y₀ ≤ f l) (hy₁ : y₁ ≤ f h) :
    y₀ + (y₁-y₀)/(h-l)*(x-l) ≤ f x := by
  let a : ℝ := (h-x)/(h-l)
  let b : ℝ := (x-l)/(h-l)
  have hd : 0 < h-l := sub_pos.mpr hlh
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.2) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp [ne_of_gt hd]; ring
  have hmix : a*l+b*h=x := by dsimp [a,b]; field_simp [ne_of_gt hd]; ring
  have hc := hf.2 (show l ∈ Icc l h from ⟨le_rfl,hlh.le⟩)
    (show h ∈ Icc l h from ⟨hlh.le,le_rfl⟩) ha hb hab
  change a*f l+b*f h ≤ f (a*l+b*h) at hc
  rw [hmix] at hc
  calc
    _ = a*y₀+b*y₁ := by dsimp [a,b]; field_simp [ne_of_gt hd]; ring
    _ ≤ a*f l+b*f h := add_le_add
      (mul_le_mul_of_nonneg_left hy₀ ha) (mul_le_mul_of_nonneg_left hy₁ hb)
    _ ≤ f x := hc

theorem interpolation_mem {l h x y₀ y₁ : ℝ}
    (hlh : l < h) (hx : x ∈ Icc l h) :
    y₀+(y₁-y₀)/(h-l)*(x-l) ∈ Icc (min y₀ y₁) (max y₀ y₁) := by
  let a : ℝ := (h-x)/(h-l)
  let b : ℝ := (x-l)/(h-l)
  have hd : 0 < h-l := sub_pos.mpr hlh
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.2) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp [ne_of_gt hd]; ring
  have he : y₀+(y₁-y₀)/(h-l)*(x-l)=a*y₀+b*y₁ := by
    dsimp [a,b]; field_simp [ne_of_gt hd]; ring
  rw [he]
  constructor
  · have h₀ := mul_le_mul_of_nonneg_left (min_le_left y₀ y₁) ha
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right y₀ y₁) hb
    linarith [add_le_add h₀ h₁,
      show min y₀ y₁ = a * min y₀ y₁ + b * min y₀ y₁ by rw [← add_mul, hab, one_mul]]
  · have h₀ := mul_le_mul_of_nonneg_left (le_max_left y₀ y₁) ha
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right y₀ y₁) hb
    linarith [add_le_add h₀ h₁,
      show max y₀ y₁ = a * max y₀ y₁ + b * max y₀ y₁ by rw [← add_mul, hab, one_mul]]

theorem sine_concaveOn :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun x => Real.sin (Real.pi*x)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hpx : Real.pi*x ∈ Icc (0:ℝ) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos,hx.1,hx.2]
  have hpy : Real.pi*y ∈ Icc (0:ℝ) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos,hy.1,hy.2]
  have hh := Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2 hpx hpy ha hb hab
  change a*Real.sin (Real.pi*x)+b*Real.sin (Real.pi*y) ≤
    Real.sin (a*(Real.pi*x)+b*(Real.pi*y)) at hh
  change a*Real.sin (Real.pi*x)+b*Real.sin (Real.pi*y) ≤
    Real.sin (Real.pi*(a*x+b*y))
  convert hh using 2; ring

theorem sine_chord_lower {l h x y₀ y₁ : ℝ}
    (hl : 0 ≤ l) (hlh : l < h) (hh : h ≤ 1) (hx : x ∈ Icc l h)
    (hy₀ : y₀ ≤ Real.sin (Real.pi*l))
    (hy₁ : y₁ ≤ Real.sin (Real.pi*h)) :
    y₀+(y₁-y₀)/(h-l)*(x-l) ≤ Real.sin (Real.pi*x) := by
  have hc : ConcaveOn ℝ (Icc l h) (fun t => Real.sin (Real.pi*t)) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    exact sine_concaveOn.2
      ⟨hl.trans hx.1,hx.2.trans hh⟩ ⟨hl.trans hy.1,hy.2.trans hh⟩ ha hb hab
  exact concave_chord_lower hc hlh hx hy₀ hy₁

theorem sine_chord_min {l h x y₀ y₁ : ℝ}
    (hl : 0 ≤ l) (hlh : l < h) (hh : h ≤ 1) (hx : x ∈ Icc l h)
    (hy₀ : y₀ ≤ Real.sin (Real.pi*l))
    (hy₁ : y₁ ≤ Real.sin (Real.pi*h)) :
    min y₀ y₁ ≤ Real.sin (Real.pi*x) :=
  (interpolation_mem hlh hx).1.trans (sine_chord_lower hl hlh hh hx hy₀ hy₁)

/-- Cosine is concave precisely on the closed half-plane of projection
directions used below.  This fact is proved by its actual derivatives. -/
theorem cosine_concaveOn :
    ConcaveOn ℝ (Icc (-(Real.pi/2)) (Real.pi/2)) Real.cos := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    Real.continuous_cos.continuousOn
    (fun a _ => (Real.hasDerivAt_cos a).hasDerivWithinAt)
    (fun a _ => (Real.hasDerivAt_sin a).neg.hasDerivWithinAt)
  intro a ha
  have ha' : a ∈ Icc (-(Real.pi/2)) (Real.pi/2) := interior_subset ha
  exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc ha')

theorem cosine_turn_concaveOn {l h φ : ℝ}
    (hl : -(1:ℝ)/4 ≤ l-φ) (hh : h-φ ≤ 1/4) :
    ConcaveOn ℝ (Icc l h) (fun x => Real.cos (2*Real.pi*(x-φ))) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hpx : 2*Real.pi*(x-φ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> nlinarith [Real.pi_pos,hx.1,hx.2]
  have hpy : 2*Real.pi*(y-φ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> nlinarith [Real.pi_pos,hy.1,hy.2]
  have hc := cosine_concaveOn.2 hpx hpy ha hb hab
  change a*Real.cos (2*Real.pi*(x-φ))+b*Real.cos (2*Real.pi*(y-φ)) ≤
    Real.cos (a*(2*Real.pi*(x-φ))+b*(2*Real.pi*(y-φ))) at hc
  change a*Real.cos (2*Real.pi*(x-φ))+b*Real.cos (2*Real.pi*(y-φ)) ≤
    Real.cos (2*Real.pi*(a*x+b*y-φ))
  have he : 2*Real.pi*(a*x+b*y-φ)=
      a*(2*Real.pi*(x-φ))+b*(2*Real.pi*(y-φ)) := by
    have hw := congrArg (fun t : ℝ => (2*Real.pi*φ)*t) hab
    nlinarith [hw]
  rwa [he]

theorem cosine_chord_lower {l h φ x : ℝ}
    (hlh : l < h) (hl : -(1:ℝ)/4 ≤ l-φ) (hh : h-φ ≤ 1/4)
    (hx : x ∈ Icc l h) :
    Real.cos (2*Real.pi*(l-φ))+
      (Real.cos (2*Real.pi*(h-φ))-Real.cos (2*Real.pi*(l-φ)))/(h-l)*(x-l) ≤
        Real.cos (2*Real.pi*(x-φ)) :=
  concave_chord_lower (cosine_turn_concaveOn hl hh) hlh hx le_rfl le_rfl

theorem cosine_tangent_upper {l h φ a x : ℝ}
    (hl : -(1:ℝ)/4 ≤ l-φ) (hh : h-φ ≤ 1/4)
    (ha : a ∈ Icc l h) (hx : x ∈ Icc l h) :
    Real.cos (2*Real.pi*(x-φ)) ≤ Real.cos (2*Real.pi*(a-φ))+
      (-2*Real.pi*Real.sin (2*Real.pi*(a-φ)))*(x-a) := by
  let f : ℝ → ℝ := fun t => Real.cos (2*Real.pi*(t-φ))
  have hc : ConcaveOn ℝ (Icc l h) f := cosine_turn_concaveOn hl hh
  have hd : HasDerivAt f (-2*Real.pi*Real.sin (2*Real.pi*(a-φ))) a := by
    have h := (Real.hasDerivAt_cos (2*Real.pi*(a-φ))).comp a
      (((hasDerivAt_id a).sub_const φ).const_mul (2*Real.pi))
    convert h using 1 <;> first | rfl | ring
  change f x ≤ f a+(-2*Real.pi*Real.sin (2*Real.pi*(a-φ)))*(x-a)
  by_cases hax : a < x
  · have hs := hc.slope_le_of_hasDerivAt ha hx hax hd
    rw [slope_def_field] at hs
    have hn := (div_le_iff₀ (sub_pos.mpr hax)).mp hs
    linarith
  · by_cases hxa : x < a
    · have hs := hc.le_slope_of_hasDerivAt hx ha hxa hd
      rw [slope_def_field] at hs
      have hn := (le_div_iff₀ (sub_pos.mpr hxa)).mp hs
      nlinarith
    · have he : x=a := le_antisymm (le_of_not_gt hax) (le_of_not_gt hxa)
      simp [he]

/-- Four McCormick bounds for the very same product.  No separate product
variable or assertion of its independence occurs in this theorem. -/
theorem product_envelopes {r θ l h a b : ℝ}
    (hr : r ∈ Icc l h) (hθ : θ ∈ Icc a b) :
    l*θ+a*r-l*a≤r*θ ∧ h*θ+b*r-h*b≤r*θ ∧
    r*θ≤h*θ+a*r-h*a ∧ r*θ≤l*θ+b*r-l*b := by
  have h₀₀ := mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hθ.1)
  have h₁₁ := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hθ.2)
  have h₁₀ := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hθ.1)
  have h₀₁ := mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hθ.2)
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem projection_identity {p : Point} {r θ φ : ℝ}
    (hp : p=Geometry.Wheel.PolarChordDistance.polarPoint r (2*Real.pi*θ)) :
    Real.cos (2*Real.pi*φ)*p.1+Real.sin (2*Real.pi*φ)*p.2=
      r*Real.cos (2*Real.pi*(θ-φ)) := by
  rw [hp,show 2*Real.pi*(θ-φ)=2*Real.pi*θ-2*Real.pi*φ by ring,
    Real.cos_sub]
  unfold Geometry.Wheel.PolarChordDistance.polarPoint
  ring

theorem polar_chord_row {p : Point} {r θ l h φ : ℝ}
    (hp : p=Geometry.Wheel.PolarChordDistance.polarPoint r (2*Real.pi*θ)) (hr : 0≤r)
    (hlh : l<h) (hl : -(1:ℝ)/4≤l-φ) (hh : h-φ≤1/4)
    (hθ : θ∈Icc l h) :
    let s := (Real.cos (2*Real.pi*(h-φ))-Real.cos (2*Real.pi*(l-φ)))/(h-l);
    let b := Real.cos (2*Real.pi*(l-φ))-s*l;
    -Real.cos (2*Real.pi*φ)*p.1-Real.sin (2*Real.pi*φ)*p.2+b*r+s*(r*θ)≤0 := by
  dsimp
  have he := projection_identity hp (φ:=φ)
  have hm := mul_le_mul_of_nonneg_left (cosine_chord_lower hlh hl hh hθ) hr
  nlinarith

theorem polar_tangent_row {p : Point} {r θ l h φ a : ℝ}
    (hp : p=Geometry.Wheel.PolarChordDistance.polarPoint r (2*Real.pi*θ)) (hr : 0≤r)
    (hl : -(1:ℝ)/4≤l-φ) (hh : h-φ≤1/4)
    (ha : a∈Icc l h) (hθ : θ∈Icc l h) :
    let s := -2*Real.pi*Real.sin (2*Real.pi*(a-φ));
    let b := Real.cos (2*Real.pi*(a-φ))-s*a;
    Real.cos (2*Real.pi*φ)*p.1+Real.sin (2*Real.pi*φ)*p.2-b*r-s*(r*θ)≤0 := by
  dsimp
  have he := projection_identity hp (φ:=φ)
  have hm := mul_le_mul_of_nonneg_left (cosine_tangent_upper hl hh ha hθ) hr
  nlinarith


end
end DiskCovering.Energy.Analytic.PolarEnvelope
