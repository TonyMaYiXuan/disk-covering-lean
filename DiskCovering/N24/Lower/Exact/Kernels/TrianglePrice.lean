module

public import DiskCovering.Geometry.Circle.CircleTriangleSine
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice
open Set
noncomputable section

def area (a b c : ℝ) := 2*Real.sin a*Real.sin b*Real.sin c

/-- A slope bound at zero for the product of two sine factors, valid on
the full closed half interval. It avoids dividing by sin at a zero angle. -/
private theorem scaled_cosine {x : ℝ} (hx : x ∈ Icc 0 (Real.pi/2)) :
    (1-2/Real.pi*x)*Real.sin x ≤ x*Real.cos x := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,Real.pi_pos])
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  calc
    _ ≤ Real.cos x * Real.sin x := mul_le_mul_of_nonneg_right
      (Real.one_sub_mul_le_cos hx.1 hx.2) hsin
    _ ≤ x*Real.cos x := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.sin_le hx.1) hcos

private def pair (t x : ℝ) := Real.sin (t*x)*Real.sin ((1-t)*x)
private def pairSlope (t x : ℝ) :=
  t*Real.cos (t*x)*Real.sin ((1-t)*x)+(1-t)*Real.cos ((1-t)*x)*Real.sin (t*x)

private theorem pair_deriv (t x : ℝ) : HasDerivAt (pair t) (pairSlope t x) x := by
  have ha := (Real.hasDerivAt_sin (t*x)).comp x ((hasDerivAt_id x).const_mul t)
  have hb := (Real.hasDerivAt_sin ((1-t)*x)).comp x ((hasDerivAt_id x).const_mul (1-t))
  convert ha.mul hb using 1 <;> first | rfl | dsimp [pairSlope,pair,Function.comp_def]; ring

private theorem ratio_nondecreasing {t : ℝ} (ht : t ∈ Icc 0 1) :
    MonotoneOn (fun x => pair t x/x) (Ioc 0 (Real.pi/2)) := by
  let d := fun x : ℝ => (pairSlope t x*x-pair t x)/x^2
  have deriv (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y => pair t y/y) (d x) x := by
    convert (pair_deriv t x).div (hasDerivAt_id' x) hx.ne' using 1
    simp [d]
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (fun x hx => (deriv x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (deriv x (interior_subset hx).1).hasDerivWithinAt)
  intro x hx
  have h := interior_subset hx
  have hx : x ∈ Ioc 0 (Real.pi/2) := h
  have hu : t*x ∈ Icc 0 (Real.pi/2) :=
    ⟨mul_nonneg ht.1 hx.1.le,(mul_le_of_le_one_left hx.1.le ht.2).trans hx.2⟩
  have hv : (1-t)*x ∈ Icc 0 (Real.pi/2) :=
    ⟨mul_nonneg (by linarith [ht.2]) hx.1.le,
      (mul_le_of_le_one_left hx.1.le (by linarith [ht.1])).trans hx.2⟩
  have su := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2,Real.pi_pos])
  have sv := Real.sin_nonneg_of_nonneg_of_le_pi hv.1 (by linarith [hv.2,Real.pi_pos])
  have pu := mul_le_mul_of_nonneg_right (scaled_cosine hu) sv
  have pv := mul_le_mul_of_nonneg_right (scaled_cosine hv) su
  have hp : 0 ≤ 1-2/Real.pi*x := by
    have hx' : 2*x/Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [hx.2])
    rw [div_mul_eq_mul_div]
    exact sub_nonneg.mpr hx'
  apply div_nonneg _ (sq_nonneg _)
  dsimp [pairSlope,pair]
  nlinarith [mul_nonneg hp (mul_nonneg su sv)]

theorem obtuse_chord {s t : ℝ} (hs : s ∈ Icc 0 (Real.pi/2)) (ht : t ∈ Icc 0 1) :
    area (Real.pi-s) (t*s) ((1-t)*s) ≤
      s/(Real.pi/2)*area (Real.pi/2) (t*(Real.pi/2)) ((1-t)*(Real.pi/2)) := by
  rcases eq_or_lt_of_le hs.1 with hz | hp
  · simp [←hz,area]
  have h := ratio_nondecreasing ht (show s ∈ Ioc 0 (Real.pi/2) from ⟨hp,hs.2⟩)
    (show Real.pi/2 ∈ Ioc 0 (Real.pi/2) from ⟨by positivity,le_rfl⟩) hs.2
  have scaled : pair t s ≤ s / (Real.pi / 2) * pair t (Real.pi / 2) := by
    calc
      _ = (pair t s / s) * s := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ (pair t (Real.pi / 2) / (Real.pi / 2)) * s := mul_le_mul_of_nonneg_right h hp.le
      _ = _ := by ring
  have sp : 0 ≤ pair t s := by
    apply mul_nonneg
    · apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht.1 hs.1)
      linarith [mul_le_of_le_one_left hs.1 ht.2,hs.2,Real.pi_pos]
    · apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith [ht.2]) hs.1)
      linarith [mul_le_of_le_one_left hs.1 (show 1-t≤1 by linarith [ht.1]),hs.2,Real.pi_pos]
  have hh := mul_le_of_le_one_left sp (Real.sin_le_one s)
  calc
    _ = 2 * (Real.sin s * pair t s) := by simp [area, pair, Real.sin_pi_sub, mul_assoc]
    _ ≤ 2 * (s / (Real.pi / 2) * pair t (Real.pi / 2)) :=
      mul_le_mul_of_nonneg_left (hh.trans scaled) (by norm_num)
    _ = _ := by simp [area, pair, Real.sin_pi_div_two]; ring

/-- Extend an affine cap from the acute simplex and the obtuse vertex.
The price of every angle is kept in the same original corner. -/
theorem complete_at_first {a b c p q r K : ℝ} (ha : Real.pi/2 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a+b+c=Real.pi)
    (hvertex : p*Real.pi ≤ K)
    (hright : ∀ t ∈ Icc (0:ℝ) 1, area (Real.pi/2) (t*(Real.pi/2)) ((1-t)*(Real.pi/2)) +
      p*(Real.pi/2)+q*(t*(Real.pi/2))+r*((1-t)*(Real.pi/2)) ≤ K) :
    area a b c + p*a+q*b+r*c ≤ K := by
  let s := b+c
  by_cases hz : s=0
  · have hb' : b=0 := by dsimp [s] at hz; linarith
    have hc' : c=0 := by dsimp [s] at hz; linarith
    subst b; subst c
    simpa [area,show a = Real.pi by linarith] using hvertex
  have hspos : 0<s := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hz)
  let t := b/s
  have ht : t ∈ Icc 0 1 := ⟨div_nonneg hb hspos.le,(div_le_one hspos).mpr (by dsimp [s]; linarith)⟩
  have hs : s ∈ Icc 0 (Real.pi/2) := ⟨hspos.le,by dsimp [s]; linarith⟩
  have ht₁ : t*s=b := div_mul_cancel₀ _ hz
  have ht₂ : (1-t)*s=c := by rw [sub_mul,one_mul,ht₁]; dsimp [s]; ring
  have h := obtuse_chord hs ht
  rw [ht₁,ht₂,show Real.pi-s=a by dsimp [s]; linarith] at h
  let l := s/(Real.pi/2)
  have h0 : 0≤l := div_nonneg hspos.le (by positivity)
  have h1 : l≤1 := (div_le_one (by positivity : 0<Real.pi/2)).mpr hs.2
  have hx := mul_le_mul_of_nonneg_left (hright t ht) h0
  have hy := mul_le_mul_of_nonneg_left hvertex (sub_nonneg.mpr h1)
  have hls : l*(Real.pi/2)=s := div_mul_cancel₀ _ (by positivity)
  have ident : p*a+q*b+r*c =
      (1-l)*(p*Real.pi)+l*(p*(Real.pi/2)+q*(t*(Real.pi/2))+r*((1-t)*(Real.pi/2))) := by
    rw [show a=Real.pi-s by dsimp [s]; linarith,←ht₁,←ht₂,←hls]
    ring
  change area a b c ≤ l*_ at h
  linarith [ident]

theorem area_eq_sum {a b c : ℝ} (hsum : a+b+c=Real.pi) :
    area a b c = (Real.sin (2*a)+Real.sin (2*b)+Real.sin (2*c))/2 := by
  have he : c=Real.pi-(a+b) := by linarith
  rw [he]
  simp only [area,Real.sin_two_mul,Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_add,Real.cos_add]
  linear_combination (Real.sin a*Real.cos a)*(Real.sin_sq_add_cos_sq b) +
    (Real.sin b*Real.cos b)*(Real.sin_sq_add_cos_sq a)

private theorem sin_tangent {x y : ℝ} (hx : x ∈ Icc 0 Real.pi) (hy : y ∈ Icc 0 Real.pi) :
    Real.sin x ≤ Real.sin y+Real.cos y*(x-y) := by
  let f (z : ℝ) := Real.sin z-Real.cos y*z
  have hd (z : ℝ) : HasDerivAt f (Real.cos z-Real.cos y) z := by
    convert (Real.hasDerivAt_sin z).sub ((hasDerivAt_id' z).const_mul (Real.cos y)) using 1
    simp
  have hcont : Continuous f :=
    (show Differentiable ℝ f from fun z => (hd z).differentiableAt).continuous
  by_cases h : x≤y
  · have hmono : MonotoneOn f (Icc 0 y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont.continuousOn
        (fun z _ => (hd z).hasDerivWithinAt)
      intro z hz
      have hzi : z∈Icc (0:ℝ) y := interior_subset hz
      exact sub_nonneg.mpr (Real.antitoneOn_cos ⟨hzi.1,hzi.2.trans hy.2⟩ hy hzi.2)
    have hh := hmono ⟨hx.1,h⟩ ⟨hy.1,le_rfl⟩ h
    dsimp [f] at hh
    linarith
  · have hanti : AntitoneOn f (Icc y Real.pi) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hcont.continuousOn
        (fun z _ => (hd z).hasDerivWithinAt)
      intro z hz
      have hzi : z∈Icc y Real.pi := interior_subset hz
      exact sub_nonpos.mpr (Real.antitoneOn_cos hy ⟨hy.1.trans hzi.1,hzi.2⟩ hzi.1)
    have hh := hanti ⟨le_rfl,hy.2⟩ ⟨(le_of_not_ge h),hx.2⟩ (le_of_not_ge h)
    dsimp [f] at hh
    linarith

theorem acute_tangent {a b c a₀ b₀ c₀ : ℝ}
    (hs : a+b+c=Real.pi) (hs₀ : a₀+b₀+c₀=Real.pi)
    (ha : a∈Icc 0 (Real.pi/2)) (hb : b∈Icc 0 (Real.pi/2)) (hc : c∈Icc 0 (Real.pi/2))
    (ha₀ : a₀∈Icc 0 (Real.pi/2)) (hb₀ : b₀∈Icc 0 (Real.pi/2)) (hc₀ : c₀∈Icc 0 (Real.pi/2)) :
    area a b c ≤ area a₀ b₀ c₀ + Real.cos (2*a₀)*(a-a₀) +
      Real.cos (2*b₀)*(b-b₀) + Real.cos (2*c₀)*(c-c₀) := by
  have lift {x : ℝ} (h : x∈Icc 0 (Real.pi/2)) : 2*x∈Icc 0 Real.pi := by
    constructor <;> linarith [h.1,h.2]
  rw [area_eq_sum hs,area_eq_sum hs₀]
  linarith [sin_tangent (lift ha) (lift ha₀),sin_tangent (lift hb) (lift hb₀),
    sin_tangent (lift hc) (lift hc₀)]

/-- Three degenerate vertices and the complete closed acute region suffice
for any affine price on a triangle with a genuine circumradius bound. -/
theorem closed_support {p q r K : ℝ}
    (hpa : p*Real.pi ≤ K) (hpb : q*Real.pi ≤ K) (hpc : r*Real.pi ≤ K)
    (hacute : ∀ a b c, a+b+c=Real.pi → a∈Icc 0 (Real.pi/2) → b∈Icc 0 (Real.pi/2) →
      c∈Icc 0 (Real.pi/2) → area a b c + p*a+q*b+r*c ≤ K)
    {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : a+b+c=Real.pi) :
    area a b c + p*a+q*b+r*c ≤ K := by
  have facts {t : ℝ} (ht : t∈Icc 0 1) :
      t*(Real.pi/2)∈Icc 0 (Real.pi/2) ∧ (1-t)*(Real.pi/2)∈Icc 0 (Real.pi/2) := by
    have hp : 0≤Real.pi/2 := by positivity
    exact ⟨⟨mul_nonneg ht.1 hp,mul_le_of_le_one_left hp ht.2⟩,
      ⟨mul_nonneg (by linarith [ht.2]) hp,mul_le_of_le_one_left hp (by linarith [ht.1])⟩⟩
  have hm : Real.pi/2∈Icc (0:ℝ) (Real.pi/2) := ⟨by positivity,le_rfl⟩
  by_cases h₁ : Real.pi/2 ≤ a
  · apply complete_at_first h₁ hb hc hs hpa
    intro t ht
    exact hacute _ _ _ (by ring) hm (facts ht).1 (facts ht).2
  by_cases h₂ : Real.pi/2 ≤ b
  · have H := complete_at_first (p:=q) (q:=r) (r:=p) h₂ hc ha (by linarith : b+c+a=Real.pi) hpb
      (fun t ht => by
        have hv := hacute _ _ _ (by ring) (facts ht).2 hm (facts ht).1
        dsimp [area] at hv ⊢
        linarith)
    dsimp [area] at H ⊢
    linarith
  by_cases h₃ : Real.pi/2 ≤ c
  · have H := complete_at_first (p:=r) (q:=p) (r:=q) h₃ ha hb (by linarith : c+a+b=Real.pi) hpc
      (fun t ht => by
        have hv := hacute _ _ _ (by ring) (facts ht).1 (facts ht).2 hm
        dsimp [area] at hv ⊢
        linarith)
    dsimp [area] at H ⊢
    linarith
  exact hacute a b c hs ⟨ha,(lt_of_not_ge h₁).le⟩ ⟨hb,(lt_of_not_ge h₂).le⟩ ⟨hc,(lt_of_not_ge h₃).le⟩

end
end DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice
