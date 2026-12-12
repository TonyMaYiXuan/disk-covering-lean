module

public import DiskCovering.N23.Lower.Geometry.AnchorArea
public import DiskCovering.Geometry.Basic.TriangleChordAngles

@[expose] public section

/-! Continuous two-angle prices for the original B13 triangles.  The acute
part is a sum of three ordinary sine tangents.  The obtuse part uses a
quadratic cosine bound and one completed square, with no maximizer search.
All angles in the actual-point theorem are constructed from the same points. -/

namespace DiskCovering.N23.Lower.Geometry.TrianglePrice
open DiskCovering.Geometry.Basic (cross length_vsub_swap)

open Set DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry
open scoped BigOperators
noncomputable section

def normalizedArea (a b c : ℝ) : ℝ := 2 * Real.sin a * Real.sin b * Real.sin c

def angleDomain (a b c : ℝ) : Prop :=
  a ∈ Icc (0 : ℝ) Real.pi ∧ b ∈ Icc (0 : ℝ) Real.pi ∧
    c ∈ Icc (0 : ℝ) Real.pi ∧ a + b + c = Real.pi

theorem normalizedArea_nonneg {a b c : ℝ} (h : angleDomain a b c) :
    0 ≤ normalizedArea a b c := by
  have ha := Real.sin_nonneg_of_nonneg_of_le_pi h.1.1 h.1.2
  have hb := Real.sin_nonneg_of_nonneg_of_le_pi h.2.1.1 h.2.1.2
  have hc := Real.sin_nonneg_of_nonneg_of_le_pi h.2.2.1.1 h.2.2.1.2
  unfold normalizedArea
  positivity

theorem normalizedArea_sine_sum {a b c : ℝ} (hs : a + b + c = Real.pi) :
    normalizedArea a b c =
      (Real.sin (2*a) + Real.sin (2*b) + Real.sin (2*c)) / 2 := by
  have hc : c = Real.pi - (a+b) := by linarith
  have ha := congrArg (fun t : ℝ => Real.sin b * Real.cos b * t)
    (Real.sin_sq_add_cos_sq a)
  have hb := congrArg (fun t : ℝ => Real.sin a * Real.cos a * t)
    (Real.sin_sq_add_cos_sq b)
  simp only [normalizedArea, Real.sin_two_mul, hc, Real.sin_pi_sub,
    Real.cos_pi_sub, Real.sin_add, Real.cos_add]
  nlinarith [ha, hb]

/-- The same three-term sine identity gives the obtuse reduction. -/
theorem normalizedArea_obtuse {a b c : ℝ} (hs : a+b+c=Real.pi) :
    normalizedArea a b c = Real.sin (Real.pi-b) *
      (Real.cos (a-c) - Real.cos (Real.pi-b)) := by
  have hd : Real.pi-b=a+c := by linarith
  rw [hd, normalizedArea, Real.cos_sub, Real.cos_add]
  have hsine : Real.sin b = Real.sin (a+c) := by
    rw [show b=Real.pi-(a+c) by linarith, Real.sin_pi_sub]
  rw [hsine]
  ring

/-- A tangent at one acute triangle, with its nonzero gradient retained. -/
theorem acute_tangent {a b c a₀ b₀ c₀ p q : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (Real.pi/2))
    (hb : b ∈ Icc (0 : ℝ) (Real.pi/2))
    (hc : c ∈ Icc (0 : ℝ) (Real.pi/2))
    (ha₀ : a₀ ∈ Icc (0 : ℝ) (Real.pi/2))
    (hb₀ : b₀ ∈ Icc (0 : ℝ) (Real.pi/2))
    (hc₀ : c₀ ∈ Icc (0 : ℝ) (Real.pi/2))
    (hs : a+b+c=Real.pi) (hs₀ : a₀+b₀+c₀=Real.pi) :
    normalizedArea a b c + p*a + q*b ≤
      normalizedArea a₀ b₀ c₀ + p*a₀ + q*b₀ +
      (Real.cos (2*a₀)-Real.cos (2*c₀)+p)*(a-a₀) +
      (Real.cos (2*b₀)-Real.cos (2*c₀)+q)*(b-b₀) := by
  have hA := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent
    (show 2*a₀ ∈ Icc (0 : ℝ) Real.pi by constructor <;> linarith [ha₀.1,ha₀.2])
    (show 2*a ∈ Icc (0 : ℝ) Real.pi by constructor <;> linarith [ha.1,ha.2])
  have hB := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent
    (show 2*b₀ ∈ Icc (0 : ℝ) Real.pi by constructor <;> linarith [hb₀.1,hb₀.2])
    (show 2*b ∈ Icc (0 : ℝ) Real.pi by constructor <;> linarith [hb.1,hb.2])
  have hC := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent
    (show 2*c₀ ∈ Icc (0 : ℝ) Real.pi by constructor <;> linarith [hc₀.1,hc₀.2])
    (show 2*c ∈ Icc (0 : ℝ) Real.pi by constructor <;> linarith [hc.1,hc.2])
  rw [normalizedArea_sine_sum hs, normalizedArea_sine_sum hs₀]
  have he : c-c₀= -(a-a₀)-(b-b₀) := by linarith
  have hscaled := congrArg (fun t : ℝ => Real.cos (2*c₀)*t) he
  nlinarith [hscaled]

def acutePrice (p q a b c : ℝ) : ℝ :=
  normalizedArea a b c + p*a + q*b + Real.pi/2 *
    (|Real.cos (2*a)-Real.cos (2*c)+p| + |Real.cos (2*b)-Real.cos (2*c)+q|)

theorem acute_price {a b c a₀ b₀ c₀ p q : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (Real.pi/2))
    (hb : b ∈ Icc (0 : ℝ) (Real.pi/2))
    (hc : c ∈ Icc (0 : ℝ) (Real.pi/2))
    (ha₀ : a₀ ∈ Icc (0 : ℝ) (Real.pi/2))
    (hb₀ : b₀ ∈ Icc (0 : ℝ) (Real.pi/2))
    (hc₀ : c₀ ∈ Icc (0 : ℝ) (Real.pi/2))
    (hs : a+b+c=Real.pi) (hs₀ : a₀+b₀+c₀=Real.pi) :
    normalizedArea a b c+p*a+q*b ≤ acutePrice p q a₀ b₀ c₀ := by
  have hdist (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) (Real.pi/2))
      (hy : y ∈ Icc (0 : ℝ) (Real.pi/2)) : |x-y| ≤ Real.pi/2 := by
    exact abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
  have hterm (z x y : ℝ) (hx : x ∈ Icc (0 : ℝ) (Real.pi/2))
      (hy : y ∈ Icc (0 : ℝ) (Real.pi/2)) : z*(x-y) ≤ |z| * (Real.pi/2) := by
    calc
      _ ≤ |z*(x-y)| := le_abs_self _
      _ = |z| * |x-y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdist x y hx hy) (abs_nonneg _)
  have h := acute_tangent ha hb hc ha₀ hb₀ hc₀ hs hs₀ (p:=p) (q:=q)
  have hA := hterm (Real.cos (2*a₀)-Real.cos (2*c₀)+p) a a₀ ha ha₀
  have hB := hterm (Real.cos (2*b₀)-Real.cos (2*c₀)+q) b b₀ hb hb₀
  unfold acutePrice
  nlinarith

private theorem pi_sq_lt_ten : Real.pi^2 < 10 := by
  have h : Real.pi < (22/7 : ℝ) := by linarith [Real.pi_lt_d20]
  nlinarith [Real.pi_pos]

/-- Concavity on the quarter circle gives this rational global quadratic.
It is used only for |x|≤π/2, and includes both signs of x. -/
theorem cosine_quadratic {x : ℝ} (hx : |x| ≤ Real.pi/2) :
    Real.cos x ≤ 1-(2/5 : ℝ)*x^2 := by
  have hsqrt0 := Real.sqrt_nonneg (2 : ℝ)
  have hsqrt2 : (Real.sqrt (2 : ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) (Real.pi/4)) Real.sin := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro a ha b hb α β hα hβ hαβ
    exact DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2
      ⟨ha.1, by linarith [ha.2,Real.pi_pos]⟩
      ⟨hb.1, by linarith [hb.2,Real.pi_pos]⟩ hα hβ hαβ
  have hch := Energy.Analytic.PolarEnvelope.concave_chord_lower hconc
    (show (0 : ℝ)<Real.pi/4 by positivity)
    (show |x|/2 ∈ Icc (0 : ℝ) (Real.pi/4) by
      constructor <;> linarith [abs_nonneg x]) le_rfl le_rfl
  rw [Real.sin_zero, Real.sin_pi_div_four] at hch
  have hline : Real.sqrt 2 * |x| ≤ Real.pi*Real.sin (|x|/2) := by
    simp only [zero_add, sub_zero] at hch
    have he : (Real.sqrt 2/2)/(Real.pi/4)*(|x|/2) =
        Real.sqrt 2*|x|/Real.pi := by
      field_simp [ne_of_gt Real.pi_pos]
      ring
    rw [he] at hch
    simpa only [mul_comm] using (div_le_iff₀ Real.pi_pos).mp hch
  have hs0 : 0 ≤ Real.sin (|x|/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsquare := (sq_le_sq₀ (mul_nonneg hsqrt0 (abs_nonneg x))
    (mul_nonneg Real.pi_pos.le hs0)).mpr hline
  rw [mul_pow, mul_pow, hsqrt2, sq_abs] at hsquare
  have hpay := mul_nonneg (le_of_lt (sub_pos.mpr pi_sq_lt_ten))
    (sq_nonneg (Real.sin (|x|/2)))
  have hc := Real.cos_two_mul_eq_one_sub (|x|/2)
  rw [show 2*(|x|/2)=|x| by ring, Real.cos_abs] at hc
  nlinarith [hsquare,hpay,hc]

private theorem quarter_sine_cosine {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) (Real.pi/4)) :
    Real.sin d ≤ (5/7 : ℝ) ∧ (7/10 : ℝ) ≤ Real.cos d := by
  have hsqrt0 := Real.sqrt_nonneg (2 : ℝ)
  have hsqrt2 : (Real.sqrt (2 : ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [hd.1,Real.pi_pos]) (by linarith [Real.pi_pos]) hd.2
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hd.1
    (by linarith [Real.pi_pos]) hd.2
  rw [Real.sin_pi_div_four] at hs
  rw [Real.cos_pi_div_four] at hc
  constructor <;> nlinarith

/-- A separate quarter-circle chord controls the non-quadratic term. -/
theorem lower_cosine_chord {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) (Real.pi/2)) :
    Real.pi * (1-Real.cos d) ≤ 2*d := by
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) (Real.pi/2)) Real.sin := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro a ha b hb α β hα hβ hαβ
    exact DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2
      ⟨ha.1,by linarith [ha.2,Real.pi_pos]⟩
      ⟨hb.1,by linarith [hb.2,Real.pi_pos]⟩ hα hβ hαβ
  have h := Energy.Analytic.PolarEnvelope.concave_chord_lower hconc
    (show (0 : ℝ)<Real.pi/2 by positivity)
    (show Real.pi/2-d ∈ Icc (0 : ℝ) (Real.pi/2) by constructor <;> linarith [hd.1,hd.2])
    le_rfl le_rfl
  rw [Real.sin_zero,Real.sin_pi_div_two,Real.sin_pi_div_two_sub] at h
  simp only [zero_add, sub_zero, one_div] at h
  have he : (Real.pi/2)⁻¹*(Real.pi/2-d)=(Real.pi-2*d)/Real.pi := by
    field_simp [ne_of_gt Real.pi_pos]
  rw [he] at h
  have hh := (div_le_iff₀ Real.pi_pos).mp h
  nlinarith [hh]

def obtuseSmall (q : ℝ) : ℝ := q*Real.pi+3/14

def obtuseLarge (p q : ℝ) : ℝ :=
  1+Real.pi*(q/2+p/4)+25*p^2/112

/-- The larger price is placed at the obtuse angle. Two fixed analytic
intervals suffice; there is no angle grid or stationary-point assumption. -/
theorem obtuse_at_second {a b c p q : ℝ} (h : angleDomain a b c)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hspread : q-p/2 ≤ 3/5)
    (hb : Real.pi/2 ≤ b) :
    normalizedArea a b c+p*a+q*b ≤ max (obtuseSmall q) (obtuseLarge p q) := by
  let d := Real.pi-b
  let x := a-c
  have hd : d ∈ Icc (0 : ℝ) (Real.pi/2) := by
    constructor <;> dsimp [d] <;> linarith [h.2.1.2]
  have hda : a+c=d := by dsimp [d]; linarith [h.2.2.2]
  have hx : |x| ≤ d := by
    apply abs_le.mpr
    constructor <;> dsimp [x] <;> linarith [h.1.1,h.2.2.1.1]
  have hs0 : 0 ≤ Real.sin d :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd.1 (by linarith [hd.2,Real.pi_pos])
  have hcos : normalizedArea a b c = Real.sin d*(Real.cos x-Real.cos d) :=
    normalizedArea_obtuse h.2.2.2
  by_cases hsmall : d ≤ Real.pi/4
  · have bounds := quarter_sine_cosine ⟨hd.1,hsmall⟩
    have hf : Real.sin d*(1-Real.cos d) ≤ (3/14 : ℝ) := by
      have hc0 : 0≤1-Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
      calc
        _ ≤ (5/7 : ℝ)*(3/10) := mul_le_mul bounds.1 (by linarith [bounds.2]) hc0 (by norm_num)
        _ = _ := by norm_num
    have ha : normalizedArea a b c ≤ (3/14 : ℝ) := by
      rw [hcos]
      exact (mul_le_mul_of_nonneg_left (by linarith [Real.cos_le_one x]) hs0).trans hf
    have hangle : p*a+q*b ≤ q*Real.pi := by
      have hq : 0≤q := hp.trans hpq
      have hpa := mul_le_mul_of_nonneg_right hpq h.1.1
      have hqc := mul_nonneg hq h.2.2.1.1
      nlinarith [h.2.2.2]
    exact (show _ ≤ obtuseSmall q by unfold obtuseSmall; linarith).trans (le_max_left _ _)
  · have hsin : (7/10 : ℝ) ≤ Real.sin d := by
      have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hd.2 (le_of_not_ge hsmall)
      rw [Real.sin_pi_div_four] at hs
      have hr := Real.sq_sqrt (show (0 : ℝ)≤2 by norm_num)
      have hn := Real.sqrt_nonneg (2 : ℝ)
      nlinarith
    have hc := cosine_quadratic (hx.trans hd.2)
    have hform : normalizedArea a b c ≤
        Real.sin d*(1-Real.cos d)-(7/25 : ℝ)*x^2 := by
      rw [hcos]
      have hm := mul_le_mul_of_nonneg_left hc hs0
      have hbnd := mul_nonneg (sub_nonneg.mpr hsin) (sq_nonneg x)
      nlinarith [hm,hbnd]
    have hcosChord := lower_cosine_chord hd
    have hF : Real.pi*(Real.sin d*(1-Real.cos d)) ≤ 2*d := by
      have hc0 : 0≤1-Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
      have hh := mul_le_mul_of_nonneg_right (Real.sin_le_one d) hc0
      have hh' := mul_le_mul_of_nonneg_left hh Real.pi_pos.le
      nlinarith [hh']
    have hcoef : 0 ≤ 2-Real.pi*(q-p/2) := by
      have hh := mul_le_mul_of_nonneg_left hspread Real.pi_pos.le
      have hpihi : Real.pi < (10/3 : ℝ) := by linarith [Real.pi_lt_d20]
      linarith
    have hchord : Real.sin d*(1-Real.cos d)+(p/2-q)*d ≤
        1+(p/2-q)*(Real.pi/2) := by
      have hh := mul_nonneg hcoef (sub_nonneg.mpr hd.2)
      have hn : Real.pi*(Real.sin d*(1-Real.cos d)+(p/2-q)*d) ≤
          Real.pi*(1+(p/2-q)*(Real.pi/2)) := by nlinarith [hF,hh]
      exact le_of_mul_le_mul_left hn Real.pi_pos
    have hsquare : p*x/2-(7/25 : ℝ)*x^2 ≤ 25*p^2/112 := by
      nlinarith [sq_nonneg (x-25*p/28)]
    have hsum : p*a+q*b = q*Real.pi+(p/2-q)*d+p*x/2 := by
      have haeq : a=(d+x)/2 := by dsimp [d,x]; linarith [h.2.2.2]
      have hbeq : b=Real.pi-d := by dsimp [d]; ring
      rw [haeq,hbeq]
      ring
    have hall : normalizedArea a b c+p*a+q*b ≤ obtuseLarge p q := by
      rw [add_assoc, hsum]
      unfold obtuseLarge
      nlinarith [hform,hchord,hsquare]
    exact hall.trans (le_max_right _ _)

/-- Reordering is used only in the scalar obtuse bound; the public actual
point inequality below retains its named vertices and their original prices. -/
theorem all_angles {a b c a₀ b₀ c₀ p q C : ℝ}
    (h : angleDomain a b c) (hp : 0≤p) (hpq : p≤q)
    (hspread : q-p/2≤3/5)
    (ha₀ : a₀ ∈ Icc (0 : ℝ) (Real.pi/2))
    (hb₀ : b₀ ∈ Icc (0 : ℝ) (Real.pi/2))
    (hc₀ : c₀ ∈ Icc (0 : ℝ) (Real.pi/2))
    (hs₀ : a₀+b₀+c₀=Real.pi)
    (hacute : acutePrice p q a₀ b₀ c₀≤C)
    (hsmall : obtuseSmall q≤C) (hlarge : obtuseLarge p q≤C) :
    normalizedArea a b c+p*a+q*b≤C := by
  have hobt : max (obtuseSmall q) (obtuseLarge p q)≤C := max_le hsmall hlarge
  by_cases ha : Real.pi/2≤a
  · have hswap : angleDomain b a c := ⟨h.2.1,h.1,h.2.2.1,by linarith [h.2.2.2]⟩
    have hh := (obtuse_at_second hswap hp hpq hspread ha).trans hobt
    have hpq' := mul_nonneg (sub_nonneg.mpr hpq)
      (show 0≤a-b by linarith [h.2.2.2,h.2.2.1.1])
    have he : normalizedArea b a c=normalizedArea a b c := by unfold normalizedArea; ring
    rw [he] at hh
    nlinarith
  · by_cases hb : Real.pi/2≤b
    · exact (obtuse_at_second h hp hpq hspread hb).trans hobt
    · by_cases hc : Real.pi/2≤c
      · have hswap : angleDomain a c b := ⟨h.1,h.2.2.1,h.2.1,by linarith [h.2.2.2]⟩
        have hh := (obtuse_at_second hswap hp hpq hspread hc).trans hobt
        have hq := hp.trans hpq
        have he : normalizedArea a c b=normalizedArea a b c := by unfold normalizedArea; ring
        rw [he] at hh
        have hm := mul_nonneg hq (show 0≤c-b by linarith [h.2.2.2,h.1.1])
        nlinarith
      · exact (acute_price ⟨h.1.1,(le_of_not_ge ha)⟩
          ⟨h.2.1.1,(le_of_not_ge hb)⟩ ⟨h.2.2.1.1,(le_of_not_ge hc)⟩
          ha₀ hb₀ hc₀ h.2.2.2 hs₀).trans hacute

/-- Circumradius identity tied to actual points and their constructed angles. -/
theorem actual_area_eq {a b c o : Point} {R : ℝ} (hR : 0≤R)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)≠0) :
    triangleArea a b c=R^2*normalizedArea
      (angle (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)) (angle (DiskCovering.Geometry.Basic.vsub c b) (DiskCovering.Geometry.Basic.vsub a b))
      (angle (DiskCovering.Geometry.Basic.vsub a c) (DiskCovering.Geometry.Basic.vsub b c)) := by
  have hnB : cross (DiskCovering.Geometry.Basic.vsub c b) (DiskCovering.Geometry.Basic.vsub a b)≠0 := by
    have he : cross (DiskCovering.Geometry.Basic.vsub c b) (DiskCovering.Geometry.Basic.vsub a b)=cross (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a) := by
      unfold cross DiskCovering.Geometry.Basic.vsub; ring
    rwa [he]
  have hnC : cross (DiskCovering.Geometry.Basic.vsub a c) (DiskCovering.Geometry.Basic.vsub b c)≠0 := by
    have he : cross (DiskCovering.Geometry.Basic.vsub a c) (DiskCovering.Geometry.Basic.vsub b c)=cross (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a) := by
      unfold cross DiskCovering.Geometry.Basic.vsub; ring
    rwa [he]
  have hB := DiskCovering.Geometry.Basic.TriangleChordAngles.actual_sine hR hb hc ha hnB
  have hC := DiskCovering.Geometry.Basic.TriangleChordAngles.actual_sine hR hc ha hb hnC
  rw [triangleArea_eq_of_gram (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2 (gram _ _)]
  rw [length_vsub_swap b a, hC, hB]
  unfold normalizedArea
  ring

theorem actual_price {a b c o : Point} {R r p q C : ℝ}
    (hR : 0≤R) (hr : 0≤r) (hRr : R≤r)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)≠0)
    (price : ∀ a b c : ℝ, angleDomain a b c → normalizedArea a b c+p*a+q*b≤C) :
    triangleArea a b c+r^2*(p*angle (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)+
      q*angle (DiskCovering.Geometry.Basic.vsub c b) (DiskCovering.Geometry.Basic.vsub a b))≤r^2*C := by
  let A:=angle (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)
  let B:=angle (DiskCovering.Geometry.Basic.vsub c b) (DiskCovering.Geometry.Basic.vsub a b)
  let C':=angle (DiskCovering.Geometry.Basic.vsub a c) (DiskCovering.Geometry.Basic.vsub b c)
  have hd : angleDomain A B C' :=
    ⟨angle_mem_Icc _ _,angle_mem_Icc _ _,angle_mem_Icc _ _,DiskCovering.Geometry.Basic.TriangleChordAngles.triangle_angle_sum hne⟩
  have hn := normalizedArea_nonneg hd
  have hm := mul_le_mul_of_nonneg_right
    (show R^2≤r^2 by nlinarith) hn
  have hp := mul_le_mul_of_nonneg_left (price A B C' hd) (sq_nonneg r)
  rw [actual_area_eq hR ha hb hc hne]
  change R^2*normalizedArea A B C'+r^2*(p*A+q*B)≤r^2*C
  nlinarith

end
end DiskCovering.N23.Lower.Geometry.TrianglePrice
