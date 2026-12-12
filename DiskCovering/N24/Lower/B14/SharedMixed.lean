module

public import DiskCovering.N24.Lower.B14.SharedCorners
public import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

namespace DiskCovering.N24.Lower.B14.SharedEdge
open Set DiskCovering.Exact.Interval
noncomputable section

/-- The upper quadratic through the extreme cosine values on a physical
endpoint-angle difference. Its equality at zero is needed for equal prices. -/
theorem cos_dent {z : ℝ} (hz : |z|≤Real.pi) :
    Real.cos z ≤ 1-2*z^2/Real.pi^2 := by
  let x := |z|/2
  have xx : x∈Icc (0:ℝ) (Real.pi/2) := ⟨by dsimp [x]; positivity,by dsimp [x]; linarith only [hz]⟩
  have lo := Real.one_sub_mul_le_cos (x:=Real.pi/2-x) (by linarith only [xx.2]) (by linarith only [xx.1])
  rw [Real.cos_pi_div_two_sub] at lo
  have lb : 2*x/Real.pi≤Real.sin x := by
    have he : 1-2/Real.pi*(Real.pi/2-x)=2*x/Real.pi := by field_simp [Real.pi_ne_zero]; ring
    rwa [he] at lo
  have sq := pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) xx.1) Real.pi_pos.le) lb 2
  have c : Real.cos z=1-2*(Real.sin x)^2 := by
    rw [←Real.cos_abs,show |z|=2*x by dsimp [x]; ring,Real.cos_two_mul_eq_one_sub]
  have xeq : (2*x/Real.pi)^2=z^2/Real.pi^2 := by rw [show 2*x=|z| by dsimp [x]; ring,div_pow,sq_abs]
  rw [xeq] at sq
  rw [c]
  rw [show 2*z^2/Real.pi^2 = 2*(z^2/Real.pi^2) by ring]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left sq (by norm_num)) _

private theorem tilted_cos {s z w : ℝ} (hs : 1/2≤s) (hz : |z|≤Real.pi) :
    s*Real.cos z+w*z/2 ≤ s+Real.pi^2*w^2/16 := by
  have pr := mul_le_mul_of_nonneg_left (cos_dent hz) (show 0≤s by linarith)
  have zr := div_nonneg (sq_nonneg z) (sq_pos_of_pos Real.pi_pos).le
  have const := mul_le_mul_of_nonneg_right hs zr
  have square := sq_nonneg (z/Real.pi-Real.pi*w/4)
  have id : (z/Real.pi-Real.pi*w/4)^2 =
      z^2/Real.pi^2-w*z/2+Real.pi^2*w^2/16 := by field_simp [Real.pi_ne_zero]; ring
  rw [id] at square
  have bound : s * Real.cos z ≤ s - z^2/Real.pi^2 := by
    rw [show s * (1 - 2 * z^2 / Real.pi^2) = s - 2 * (s * (z^2 / Real.pi^2)) by ring] at pr
    linarith only [pr, const]
  linarith only [bound, square]

/-- m bounds the scalar 2 sin(a)-d a. Both mixed cap formulas retain
the true endpoint-angle difference of each original triangle. -/
theorem mixed_bound {a t s p q u v m : ℝ} (ha : a∈Ioc (0:ℝ) (Real.pi/2))
    (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (pq : p≤q)
    (du : |u-v|≤Real.sqrt 3) (hm : 2*Real.sin a-|u-v| *a≤m) :
    single (Real.sin a) t p q u a + single (Real.sin a) s p q v (Real.pi-a) ≤
    min (Real.pi*(q+max u v)+m)
      (max (Real.pi*(q+max u v)+m+Real.pi*(p-q)/2+Real.pi^2*(p-q)^2/8)
        (Real.pi*(q+max u v)+1-|u-v| *Real.pi/6)) := by
  let x := Real.pi-a
  let b := (2*t-1)*a
  let c := (2*s-1)*x
  let w := p-q
  let d := |u-v|
  let sn := Real.sin a
  have sa := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,Real.pi_pos])
  have x0 : 0≤x := by dsimp [x]; linarith [ha.2,Real.pi_pos]
  have alu : a≤Real.pi := by linarith [ha.2,Real.pi_pos]
  have angle {k y : ℝ} (hk : k∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) Real.pi) :
      |(2*k-1)*y|≤Real.pi := by
    rw [abs_mul,abs_of_nonneg hy.1]
    have co : |2*k-1|≤1 := abs_le.mpr ⟨by linarith only [hk.1],by linarith only [hk.2]⟩
    exact (mul_le_of_le_one_left hy.1 co).trans hy.2
  have bb := angle ht ⟨ha.1.le,alu⟩
  have cc := angle hs (show x∈Icc 0 Real.pi from ⟨x0,by dsimp [x]; linarith only [ha.1]⟩)
  have cosabs (k y : ℝ) : Real.cos (|2*k-1| * y)=Real.cos ((2*k-1)*y) := by
    rcases le_total 0 (2*k-1) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_mul,Real.cos_neg]
  have base :
      single sn t p q u a+single sn s p q v x =
       sn*(Real.cos b+Real.cos c)+Real.pi*q+w*(Real.pi+b+c)/2+u*x+v*a := by
    have hsin : Real.sin x=sn := Real.sin_pi_sub a
    have hcos : Real.cos x= -Real.cos a := Real.cos_pi_sub a
    dsimp only [single,fixedHeight]; rw [hsin,hcos,cosabs,cosabs]
    dsimp only [sn,x,w,b,c] at *
    field_simp [sa.ne']; ring
  have opp : u*x+v*a≤Real.pi*max u v-d*a := by
    dsimp [x,d]
    rcases le_total u v with a0|a0
    · rw [max_eq_right a0,abs_of_nonpos (sub_nonpos.mpr a0)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr a0) (show 0≤Real.pi-2*a by linarith only [ha.2])]
    · rw [max_eq_left a0,abs_of_nonneg (sub_nonneg.mpr a0)]
      ring_nf; exact le_rfl
  have w0 : w≤0 := sub_nonpos.mpr pq
  have weighted : w*(Real.pi+b+c)/2≤0 := by
    have z : 0≤Real.pi+b+c := by
      dsimp [b,c,x]
      nlinarith only [mul_nonneg ht.1 ha.1.le,mul_nonneg hs.1 x0,show x=Real.pi-a from rfl]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg w0 z) (by norm_num)
  have c1 : sn*(Real.cos b+Real.cos c)≤2*sn := by
    nlinarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one b) sa.le,
      mul_le_mul_of_nonneg_left (Real.cos_le_one c) sa.le]
  change single sn t p q u a + single sn s p q v x ≤ _
  rw [base]
  apply le_min
  · change _≤Real.pi*(q+max u v)+m
    linarith only [opp,hm,c1,weighted]
  · by_cases high : Real.pi/6≤a
    · have sn_high : 1/2≤sn := by
        have ss := Real.sin_le_sin_of_le_of_le_pi_div_two
          (show -(Real.pi/2)≤Real.pi/6 by linarith [Real.pi_pos]) ha.2 high
        rwa [Real.sin_pi_div_six] at ss
      have B := tilted_cos (w:=w) sn_high bb
      have C := tilted_cos (w:=w) sn_high cc
      apply le_trans _ (le_max_left _ _)
      change sn*Real.cos b+w*b/2≤_ at B
      change sn*Real.cos c+w*c/2≤_ at C
      dsimp only [w,d,sn] at *
      linarith only [B,C,opp,hm]
    · have l := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent
        (show Real.pi/6∈Icc (0:ℝ) Real.pi by constructor <;> linarith [Real.pi_pos])
        ⟨ha.1.le,alu⟩
      rw [Real.cos_pi_div_six,Real.sin_pi_div_six] at l
      have p := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr du) (sub_nonpos.mpr (le_of_not_ge high))
      apply le_trans _ (le_max_right _ _)
      dsimp only [d,sn] at *
      nlinarith only [p,l,c1,weighted,opp]

end
end DiskCovering.N24.Lower.B14.SharedEdge
