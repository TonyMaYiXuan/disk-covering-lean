module

public import DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice
public import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

namespace DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice
open DiskCovering.Exact.Interval
open Set

structure Corner where
  ref : ℚ
  price : ℚ
  sine : Bounds
  cosine : Bounds

structure Certificate where
  a : Corner
  b : Corner
  c : Corner
  slope : ℚ
  upper : ℚ

def Corner.lin (a : Corner) : Bounds := scaleBounds a.cosine a.ref

def Corner.check (a : Corner) (s K : ℚ) : Bool :=
  (decide (0 ≤ a.ref ∧ a.ref ≤ 1/2 ∧ a.cosine.hi+a.price ≤ s ∧
    (scaleBounds DiskCovering.Exact.Interval.RationalTrig50.piBounds a.price).hi ≤ K) &&
    DiskCovering.Exact.Interval.RationalTrig50.checkSinPi a.ref a.sine) &&
    DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (2*a.ref) a.cosine

def Certificate.tangent (d : Certificate) : Bounds :=
  let v := scaleBounds (mulBounds (mulBounds d.a.sine d.b.sine) d.c.sine) 2
  let refDot := addBounds (addBounds d.a.lin d.b.lin) d.c.lin
  addBounds v (mulBounds DiskCovering.Exact.Interval.RationalTrig50.piBounds (subBounds (pointBounds d.slope) refDot))

def Certificate.check (d : Certificate) : Bool :=
  (((d.a.check d.slope d.upper && d.b.check d.slope d.upper) &&
    d.c.check d.slope d.upper) && decide (d.a.ref+d.b.ref+d.c.ref=1 ∧ d.tangent.hi ≤ d.upper))

noncomputable section

private def phase (a : Corner) : ℝ := Real.pi*(a.ref:ℝ)

private theorem correct_corner {a : Corner} {s K : ℚ} (h : a.check s K=true) :
    phase a∈Icc (0:ℝ) (Real.pi/2) ∧ Real.cos (2*phase a)+(a.price:ℝ) ≤ (s:ℝ) ∧
    (a.price:ℝ)*Real.pi ≤ (K:ℝ) ∧ Contains a.sine (Real.sin (phase a)) ∧
    Contains a.cosine (Real.cos (2*phase a)) := by
  simp only [Corner.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0,h1,hp,hK⟩,hs⟩,hc⟩ := h
  have hsin := DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound hs
  have hcos := DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound hc
  have he : Real.pi*((2*a.ref:ℚ):ℝ) = 2*phase a := by push_cast; unfold phase; ring
  rw [he] at hcos
  have h0' : (0:ℝ) ≤ a.ref := by exact_mod_cast h0
  have h1' : (a.ref:ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h1
  have hm := mul_le_mul_of_nonneg_left h1' Real.pi_pos.le
  have hK' : ((scaleBounds DiskCovering.Exact.Interval.RationalTrig50.piBounds a.price).hi:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hupper := (scaleBounds_contains DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains a.price).2.trans hK'
  have hp' : (a.cosine.hi:ℝ)+(a.price:ℝ) ≤ s := by exact_mod_cast hp
  exact ⟨⟨mul_nonneg Real.pi_pos.le h0',by dsimp [phase]; linarith⟩,
    by linarith [hcos.2],by linarith,hsin,hcos⟩

theorem certificate_sound (d : Certificate) (h : d.check=true)
    {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hsum : a+b+c=Real.pi) :
    area a b c + (d.a.price:ℝ)*a+(d.b.price:ℝ)*b+(d.c.price:ℝ)*c ≤ (d.upper:ℝ) := by
  simp only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨wa,wb⟩,wc⟩,href,hK⟩ := h
  obtain ⟨ia,sa,ka,vsA,vcA⟩ := correct_corner wa
  obtain ⟨ib,sb,kb,vsB,vcB⟩ := correct_corner wb
  obtain ⟨ic,sc,kc,vsC,vcC⟩ := correct_corner wc
  have hrefR : (d.a.ref:ℝ)+d.b.ref+d.c.ref=1 := by exact_mod_cast href
  have hph : phase d.a + phase d.b + phase d.c = Real.pi := by
    dsimp [phase]; rw [←mul_add,←mul_add,hrefR,mul_one]
  have hj := scaleBounds_contains (mulBounds_contains (mulBounds_contains vsA vsB) vsC) 2
  have hl := addBounds_contains (addBounds_contains (scaleBounds_contains vcA d.a.ref)
    (scaleBounds_contains vcB d.b.ref)) (scaleBounds_contains vcC d.c.ref)
  have hu := (addBounds_contains hj (mulBounds_contains DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains
    (subBounds_contains (pointBounds_contains d.slope) hl))).2
  have hK' : (d.tangent.hi:ℝ) ≤ (d.upper:ℝ) := by exact_mod_cast hK
  have H := hu.trans hK'
  apply closed_support ka kb kc ?_ ha hb hc hsum
  intro u v w htotal uc vc wc
  have T := acute_tangent htotal hph uc vc wc ia ib ic
  have U := mul_le_mul_of_nonneg_right sa uc.1
  have V := mul_le_mul_of_nonneg_right sb vc.1
  have W := mul_le_mul_of_nonneg_right sc wc.1
  have E := congrArg (fun t : ℝ => (d.slope:ℝ)*t) htotal
  dsimp only [area,phase] at T H U V W ⊢
  norm_num only [Rat.cast_ofNat] at H
  nlinarith only [T,H,U,V,W,E]

end
end DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice
