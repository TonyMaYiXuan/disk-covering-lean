module

public import DiskCovering.N25.Lower.Energy.RadialPlane
public import DiskCovering.Geometry.Wheel.FiniteWheelArea
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

namespace DiskCovering.N25.Lower.B16.LensEnvelope
open DiskCovering.Geometry.Basic (blend)

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity
open scoped BigOperators

abbrev U : ℚ := Classification.AngularCaps.upper
abbrev A : ℚ := Classification.AngularCaps.cap 0
abbrev B : ℚ := 1/12

/-- A global radial tangent with both coefficients proportional to the actual
projected price. The two sine intervals belong to its closed interval ends. -/
structure Strip where
  left : ℚ
  right : ℚ
  slope : ℚ
  plane : DiskCovering.N25.Lower.Energy.RadialPlane.Certificate
  sinLeft : Exact.Interval.Bounds
  sinRight : Exact.Interval.Bounds
  deriving Repr, DecidableEq

def Strip.facts (s : Strip) (p q b : ℚ) : Prop :=
  s.left<s.right ∧ 0≤b-s.right ∧ b-s.left≤1/2 ∧
  0≤s.slope ∧ s.plane.arcPrice=s.slope*p ∧ s.plane.turnPrice=s.slope*q ∧
  0≤s.sinRight.lo ∧ s.sinRight.lo≤s.sinLeft.lo ∧ 0≤s.plane.intercept+s.slope*s.left ∧
  1≤(s.plane.intercept+s.slope*s.left)*s.sinLeft.lo ∧
  1≤(s.plane.intercept+s.slope*s.right)*s.sinRight.lo

instance (s : Strip) (p q b : ℚ) : Decidable (s.facts p q b) := by
  dsimp only [Strip.facts]
  infer_instance

def Strip.check (s : Strip) (p q b : ℚ) : Bool :=
  decide (s.facts p q b) && DiskCovering.N25.Lower.Energy.RadialPlane.check U A B s.plane &&
    Exact.Interval.HighPrecisionTrig.checkSinPi (b-s.left) s.sinLeft &&
    Exact.Interval.HighPrecisionTrig.checkSinPi (b-s.right) s.sinRight

def covers (p q b : ℚ) : ℚ → ℚ → List Strip → Bool
  | lo,hi,[] => decide (lo=hi)
  | lo,hi,s::ss => decide (lo=s.left) && s.check p q b && covers p q b s.right hi ss

structure Source where
  arcPrice : ℚ
  turnPrice : ℚ
  upper : ℚ
  limit : ℚ
  strips : List Strip
  deriving Repr, DecidableEq

def Source.check (s : Source) : Bool :=
  decide (0≤s.arcPrice ∧ 0≤s.turnPrice ∧ 0≤s.upper ∧ max 0 (s.upper-1/2)<s.limit) &&
    covers s.arcPrice s.turnPrice s.upper (max 0 (s.upper-1/2)) s.limit s.strips

private theorem product_interp {t x₀ x₁ y₀ y₁ : ℝ}
    (ht : 0≤t ∧ t≤1) (hx : x₀≤x₁) (hy : y₁≤y₀)
    (h₀ : 1≤x₀*y₀) (h₁ : 1≤x₁*y₁) :
    1≤((1-t)*x₀+t*x₁)*((1-t)*y₀+t*y₁) := by
  have hpos := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
  have he := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₁ ht.1)
  nlinarith only [he,hpos]

/-- A lower chord for the sine and an increasing affine lower bound for
radius have a concave product. Two endpoint prices control the closed strip. -/
private theorem projected_product {L R b c m y₀ y₁ z s : ℝ}
    (hI : L<R) (hz : L≤z ∧ z≤R) (hθ : 0≤b-R ∧ b-L≤1/2)
    (hm : 0≤m) (hy : 0≤y₁ ∧ y₁≤y₀)
    (h₀ : y₀≤Real.sin (Real.pi*(b-L))) (h₁ : y₁≤Real.sin (Real.pi*(b-R)))
    (hx : 0≤c+m*L) (hs : c+m*z≤s)
    (e₀ : 1≤(c+m*L)*y₀) (e₁ : 1≤(c+m*R)*y₁) :
    1≤s*Real.sin (Real.pi*(b-z)) := by
  let t := (z-L)/(R-L)
  have ht : 0≤t ∧ t≤1 :=
    ⟨div_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hI.le),
      (div_le_one (sub_pos.mpr hI)).mpr (by linarith [hz.2])⟩
  have blend : (1-t)*L+t*R=z := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hI)]
    ring
  have theta (v : ℝ) (hv : L≤v ∧ v≤R) :
      Real.pi*(b-v)∈Set.Icc (0:ℝ) Real.pi := by
    constructor
    · exact mul_nonneg Real.pi_pos.le (by linarith [hv.2,hθ.1])
    · have hh := mul_le_mul_of_nonneg_left (show b-v≤1 by linarith [hv.1,hθ.2]) Real.pi_pos.le
      simpa using hh
  have chord := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2 (theta L ⟨le_rfl,hI.le⟩)
    (theta R ⟨hI.le,le_rfl⟩) (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
  have angle : (1-t)*(Real.pi*(b-L))+t*(Real.pi*(b-R))=Real.pi*(b-z) := by
    rw [←blend]
    ring
  simp only [smul_eq_mul,angle] at chord
  have yc := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₁ ht.1)
  have y := yc.trans chord
  have yy : 0≤(1-t)*y₀+t*y₁ :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hy.1.trans hy.2))
      (mul_nonneg ht.1 hy.1)
  have xx : 0≤c+m*z :=
    hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.1 hm))
  have xy := product_interp ht (add_le_add le_rfl (mul_le_mul_of_nonneg_left hI.le hm))
    hy.2 e₀ e₁
  have line : (1-t)*(c+m*L)+t*(c+m*R)=c+m*z := by rw [←blend]; ring
  rw [line] at xy
  exact xy.trans (mul_le_mul hs y yy (xx.trans hs))

private theorem strip_sound {p q b : ℚ} {row : Strip} (hc : row.check p q b=true)
    {a g s : ℝ} (phys : DiskCovering.N25.Lower.Energy.RadialLens.Physical Residual.Capacity.upper a g)
    (turnB : |g|≤(B:ℝ)) (rad : DiskCovering.N25.Lower.Energy.RadialLens.obstruction Residual.Capacity.upper a g≤s)
    (rpos : 1<s) (z : ℝ) (zeq : z=(p:ℝ)*a+(q:ℝ)*g)
    (hz : (row.left:ℝ)≤z ∧ z≤(row.right:ℝ)) :
    Real.arcsin (1/s)/Real.pi≤(b:ℝ)-z := by
  simp only [Strip.check,Bool.and_eq_true] at hc
  obtain ⟨hi,htR,htL,hm,hp,hq,hy,ho,hx,el,er⟩ := of_decide_eq_true hc.1.1.1
  have lo := (Exact.Interval.HighPrecisionTrig.checkSinPi_sound hc.1.2).1
  have hiSin := (Exact.Interval.HighPrecisionTrig.checkSinPi_sound hc.2).1
  push_cast at lo hiSin
  have ht := (DiskCovering.N25.Lower.Energy.RadialPlane.sound hc.1.1.2 Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le phys turnB).trans rad
  rw [hp,hq] at ht
  push_cast at ht
  have hs : (row.plane.intercept:ℝ)+(row.slope:ℝ)*z≤s := by
    rw [zeq]
    nlinarith only [ht]
  have hθ : (0:ℝ)≤(b:ℝ)-(row.right:ℝ) ∧ (b:ℝ)-(row.left:ℝ)≤1/2 :=
    ⟨by exact_mod_cast htR, by have h := Rat.cast_le (K := ℝ).mpr htL; push_cast at h; exact h⟩
  have hmul := projected_product (by exact_mod_cast hi : (row.left:ℝ)<row.right) hz hθ
    (by exact_mod_cast hm : 0≤(row.slope:ℝ))
    (show 0≤(row.sinRight.lo:ℝ) ∧ (row.sinRight.lo:ℝ)≤row.sinLeft.lo from
      ⟨by exact_mod_cast hy,by exact_mod_cast ho⟩)
    lo hiSin (by exact_mod_cast hx) hs (by exact_mod_cast el) (by exact_mod_cast er)
  have sx : 0<s := by linarith
  have ratio : (1:ℝ)/s≤Real.sin (Real.pi*((b:ℝ)-z)) := by
    apply (div_le_iff₀ sx).mpr
    rwa [mul_comm] at hmul
  have xmem : (1/s:ℝ)∈Set.Icc (-1:ℝ) 1 :=
    ⟨by linarith [one_div_pos.mpr sx],(div_le_one sx).mpr rpos.le⟩
  have zlo : 0≤(b:ℝ)-z := by linarith [hz.2,hθ.1]
  have zhi : (b:ℝ)-z≤1/2 := by linarith [hz.1,hθ.2]
  have amem : Real.pi*((b:ℝ)-z)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [mul_nonneg Real.pi_pos.le zlo,Real.pi_pos],
      by nlinarith only [mul_le_mul_of_nonneg_left zhi Real.pi_pos.le]⟩
  have ha := (Real.arcsin_le_iff_le_sin xmem amem).mpr ratio
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)

private theorem covers_sound {p q b hi : ℚ} {a g s z : ℝ}
    (phys : DiskCovering.N25.Lower.Energy.RadialLens.Physical Residual.Capacity.upper a g)
    (turnB : |g|≤(B:ℝ)) (rad : DiskCovering.N25.Lower.Energy.RadialLens.obstruction Residual.Capacity.upper a g≤s)
    (rpos : 1<s) (zeq : z=(p:ℝ)*a+(q:ℝ)*g) (zh : z≤(hi:ℝ))
    {lo : ℚ} {ss : List Strip} (hc : covers p q b lo hi ss=true)
    (span : lo<hi) (zlo : (lo:ℝ)≤z) : Real.arcsin (1/s)/Real.pi≤(b:ℝ)-z := by
  induction ss generalizing lo with
  | nil =>
    have eq : lo=hi := of_decide_eq_true hc
    exact (ne_of_lt span eq).elim
  | cons row rest ih =>
    simp only [covers,Bool.and_eq_true] at hc
    have he : lo=row.left := of_decide_eq_true hc.1.1
    by_cases inside : z≤(row.right:ℝ)
    · exact strip_sound hc.1.2 phys turnB rad rpos z zeq ⟨he ▸ zlo,inside⟩
    · have hr : (row.right:ℝ)<hi := (lt_of_not_ge inside).trans_le zh
      exact ih hc.2 (by exact_mod_cast hr) (le_of_lt (lt_of_not_ge inside))

theorem Source.sound (src : Source) (hc : src.check=true) {a g s : ℝ}
    (phys : DiskCovering.N25.Lower.Energy.RadialLens.Physical Residual.Capacity.upper a g)
    (turnB : |g|≤(B:ℝ)) (rad : DiskCovering.N25.Lower.Energy.RadialLens.obstruction Residual.Capacity.upper a g≤s)
    (rpos : 1<s) (gpos : 0≤g)
    (limit : (src.arcPrice:ℝ)*a+(src.turnPrice:ℝ)*g≤(src.limit:ℝ)) :
    Real.arcsin (1/s)/Real.pi≤
      (src.upper:ℝ)-((src.arcPrice:ℝ)*a+(src.turnPrice:ℝ)*g) := by
  simp only [Source.check,Bool.and_eq_true] at hc
  obtain ⟨hp,hq,_,span⟩ := of_decide_eq_true hc.1
  let z := (src.arcPrice:ℝ)*a+(src.turnPrice:ℝ)*g
  have z0 : 0≤z := add_nonneg (mul_nonneg (by exact_mod_cast hp) phys.1.1)
    (mul_nonneg (by exact_mod_cast hq) gpos)
  by_cases wide : 1/2≤(src.upper:ℝ)-z
  · exact ((div_le_iff₀ Real.pi_pos).mpr (by nlinarith only [Real.arcsin_le_pi_div_two (1/s)])).trans wide
  apply covers_sound phys turnB rad rpos rfl limit hc.2 span
  push_cast
  exact max_le z0 (by linarith)

end DiskCovering.N25.Lower.B16.LensEnvelope
