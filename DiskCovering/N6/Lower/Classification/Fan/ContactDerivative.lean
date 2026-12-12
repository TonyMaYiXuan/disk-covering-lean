module

public import DiskCovering.N6.Root.Contacts
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Actual partial derivatives of the six-disk contact residual on its open
radical domain. These are general identities, not a stationary-root claim. -/

namespace DiskCovering.N6.Lower.Classification.Fan.ContactDerivative
open Root (contactResidual point5 pointC x1 x2 x3 x4 x5 y1 y2 y3 y4 y5)
noncomputable section

def da (a r : ℝ) : ℝ := -(a ^ 2 - 1 + r ^ 2) / (2 * a ^ 2)
def db (b r : ℝ) : ℝ := 1 / 2 - (1 - r ^ 2) / (2 * b ^ 2)

theorem x1_hasDerivAt (a r : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x => x1 x r) (da a r) a := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq] using
      (HasDerivAt.fun_pow (hasDerivAt_id a) 2)
  have hp1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * a) a := hp.const_add 1
  have hp2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2 - r ^ 2) (2 * a) a := hp1.sub_const (r ^ 2)
  have hnum : HasDerivAt (fun x : ℝ => -(1 + x ^ 2 - r ^ 2)) (-2 * a) a := by
    simpa only [Pi.neg_apply, neg_mul] using (HasDerivAt.fun_neg hp2)
  have hden : HasDerivAt (fun x : ℝ => 2 * x) 2 a := by
    simpa using (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id a))
  change HasDerivAt (fun x : ℝ => -(1 + x ^ 2 - r ^ 2) / (2 * x)) (da a r) a
  have heq : da a r =
      ((-2 * a) * (2 * a) - (-(1 + a ^ 2 - r ^ 2)) * 2) / (2 * a) ^ 2 := by
    dsimp [da]
    field_simp [ha]; ring
  rw [heq]
  exact HasDerivAt.fun_div hnum hden (mul_ne_zero (by norm_num) ha)

theorem x2_hasDerivAt (b r : ℝ) (hb : b ≠ 0) :
    HasDerivAt (fun x => x2 x r) (db b r) b := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * b) b := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq] using
      (HasDerivAt.fun_pow (hasDerivAt_id b) 2)
  have hp1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * b) b := hp.const_add 1
  have hnum : HasDerivAt (fun x : ℝ => 1 + x ^ 2 - r ^ 2) (2 * b) b := hp1.sub_const (r ^ 2)
  have hden : HasDerivAt (fun x : ℝ => 2 * x) 2 b := by
    simpa using (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id b))
  change HasDerivAt (fun x : ℝ => (1 + x ^ 2 - r ^ 2) / (2 * x)) (db b r) b
  have heq : db b r =
      ((2 * b) * (2 * b) - (1 + b ^ 2 - r ^ 2) * 2) / (2 * b) ^ 2 := by
    dsimp [db]
    field_simp [hb]; ring
  rw [heq]
  exact HasDerivAt.fun_div hnum hden (mul_ne_zero (by norm_num) hb)

private theorem sqrt_sub_sq_hasDerivAt {f : ℝ → ℝ} {x d c : ℝ}
    (hf : HasDerivAt f d x) (hpos : 0 < c - (f x) ^ 2) :
    HasDerivAt (fun u => Real.sqrt (c - (f u) ^ 2))
      (-(f x * d) / Real.sqrt (c - (f x) ^ 2)) x := by
  have hp : HasDerivAt (fun u => (f u) ^ 2) (2 * f x * d) x := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (HasDerivAt.fun_pow hf 2)
  have hd : HasDerivAt (fun u => c - (f u) ^ 2) (-(2 * f x * d)) x :=
    HasDerivAt.const_sub c hp
  have hs := HasDerivAt.sqrt hd (ne_of_gt hpos)
  have hy : Real.sqrt (c - (f x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  convert hs using 1
  field_simp [hy]

theorem y1_hasDerivAt (a r : ℝ) (ha : a ≠ 0)
    (hpos : 0 < 1 - (x1 a r) ^ 2) :
    HasDerivAt (fun x => y1 x r) (-(x1 a r * da a r) / y1 a r) a := by
  exact sqrt_sub_sq_hasDerivAt (x1_hasDerivAt a r ha) hpos

theorem y2_hasDerivAt (b r : ℝ) (hb : b ≠ 0)
    (hpos : 0 < 1 - (x2 b r) ^ 2) :
    HasDerivAt (fun x => y2 x r) (-(x2 b r * db b r) / y2 b r) b := by
  exact sqrt_sub_sq_hasDerivAt (x2_hasDerivAt b r hb) hpos

theorem y3_hasDerivAt_a (a b r : ℝ)
    (hpos : 0 < r ^ 2 - ((a + b) / 2) ^ 2) :
    HasDerivAt (fun x => y3 x b r) (-(a + b) / (4 * y3 a b r)) a := by
  have hp : HasDerivAt (fun x : ℝ => x + b) 1 a := (hasDerivAt_id a).add_const b
  have hh : HasDerivAt (fun x : ℝ => (x + b) / 2) (1 / 2) a := hp.div_const 2
  have hs := sqrt_sub_sq_hasDerivAt hh hpos
  have hy : Real.sqrt (r ^ 2 - ((a + b) / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  change HasDerivAt (fun x => Real.sqrt (r ^ 2 - ((x + b) / 2) ^ 2))
    (-(a + b) / (4 * Real.sqrt (r ^ 2 - ((a + b) / 2) ^ 2))) a
  convert hs using 1; field_simp [hy]; ring

theorem y3_hasDerivAt_b (a b r : ℝ)
    (hpos : 0 < r ^ 2 - ((a + b) / 2) ^ 2) :
    HasDerivAt (fun x => y3 a x r) (-(a + b) / (4 * y3 a b r)) b := by
  have hp : HasDerivAt (fun x : ℝ => a + x) 1 b := (hasDerivAt_id b).const_add a
  have hh : HasDerivAt (fun x : ℝ => (a + x) / 2) (1 / 2) b := hp.div_const 2
  have hs := sqrt_sub_sq_hasDerivAt hh hpos
  have hy : Real.sqrt (r ^ 2 - ((a + b) / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  change HasDerivAt (fun x => Real.sqrt (r ^ 2 - ((a + x) / 2) ^ 2))
    (-(a + b) / (4 * Real.sqrt (r ^ 2 - ((a + b) / 2) ^ 2))) b
  convert hs using 1; field_simp [hy]; ring

theorem contactResidual_deriv_a (a b r : ℝ) (ha : a ≠ 0)
    (h1 : 0 < 1 - (x1 a r) ^ 2)
    (h3 : 0 < r ^ 2 - ((a + b) / 2) ^ 2) :
    deriv (fun x => contactResidual x b r) a =
      2 * (x5 a r - x4 a b r) *
        (da a r * (1 - 2 * r ^ 2) -
          (2 * r * Real.sqrt (1 - r ^ 2)) * x1 a r * da a r / y1 a r + 1 / 2) +
      2 * (y5 a r - y4 a b r) *
        (-(x1 a r * da a r) * (1 - 2 * r ^ 2) / y1 a r -
          (2 * r * Real.sqrt (1 - r ^ 2)) * da a r + (a + b) / (4 * y3 a b r)) := by
  have hx1 := x1_hasDerivAt a r ha
  have hy1 := y1_hasDerivAt a r ha h1
  have hy3 := y3_hasDerivAt_a a b r h3
  have hx3 : HasDerivAt (fun x => x3 x b) (-(1 : ℝ) / 2) a := by
    have ht : HasDerivAt (fun x : ℝ => b - x) (-1) a :=
      HasDerivAt.const_sub b (hasDerivAt_id a)
    exact ht.div_const 2
  have hx4 : HasDerivAt (fun x => x4 x b r) (-(1 : ℝ) / 2) a := by
    change HasDerivAt (fun x => x2 b r + x3 x b - b) (-(1 : ℝ) / 2) a
    have ht : HasDerivAt (fun x => x2 b r + x3 x b) (-(1 : ℝ) / 2) a := by
      simpa only [Pi.add_apply, zero_add] using
        (HasDerivAt.fun_add (hasDerivAt_const a (x2 b r)) hx3)
    exact ht.sub_const b
  have hy4 : HasDerivAt (fun x => y4 x b r) (-(a + b) / (4 * y3 a b r)) a := by
    change HasDerivAt (fun x => y2 b r + y3 x b r) (-(a + b) / (4 * y3 a b r)) a
    simpa only [Pi.add_apply, zero_add] using
      (HasDerivAt.fun_add (hasDerivAt_const a (y2 b r)) hy3)
  let f : ℝ := 1 - 2 * r ^ 2
  let w : ℝ := 2 * r * Real.sqrt (1 - r ^ 2)
  have hx5 : HasDerivAt (fun x => x5 x r)
      (da a r * f + (-(x1 a r * da a r) / y1 a r) * w) a := by
    change HasDerivAt (fun x => x1 x r * f + y1 x r * w) _ a
    exact HasDerivAt.fun_add (HasDerivAt.mul_const hx1 f) (HasDerivAt.mul_const hy1 w)
  have hy5 : HasDerivAt (fun x => y5 x r)
      (-(x1 a r * da a r) / y1 a r * f - da a r * w) a := by
    change HasDerivAt (fun x => y1 x r * f - x1 x r * w) _ a
    exact HasDerivAt.fun_sub (HasDerivAt.mul_const hy1 f) (HasDerivAt.mul_const hx1 w)
  have hx : HasDerivAt (fun x => x5 x r - x4 x b r)
      (da a r * f + (-(x1 a r * da a r) / y1 a r) * w - (-(1 : ℝ) / 2)) a :=
    HasDerivAt.fun_sub hx5 hx4
  have hy : HasDerivAt (fun x => y5 x r - y4 x b r)
      (-(x1 a r * da a r) / y1 a r * f - da a r * w -
        (-(a + b) / (4 * y3 a b r))) a := HasDerivAt.fun_sub hy5 hy4
  have hxs := HasDerivAt.fun_pow hx 2
  have hys := HasDerivAt.fun_pow hy 2
  have hsum := HasDerivAt.fun_add hxs hys
  have hg := HasDerivAt.sub_const (r ^ 2) hsum
  have h : HasDerivAt (fun x => contactResidual x b r)
      (2 * (x5 a r - x4 a b r) *
        (da a r * f + (-(x1 a r * da a r) / y1 a r) * w - (-(1 : ℝ) / 2)) +
       2 * (y5 a r - y4 a b r) *
        (-(x1 a r * da a r) / y1 a r * f - da a r * w -
          (-(a + b) / (4 * y3 a b r)))) a := by
    simpa only [contactResidual, sqDist, point5, pointC, Prod.fst, Prod.snd,
      Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using hg
  convert h.deriv using 1; dsimp [f, w]; ring

theorem contactResidual_deriv_b (a b r : ℝ) (hb : b ≠ 0)
    (h2 : 0 < 1 - (x2 b r) ^ 2)
    (h3 : 0 < r ^ 2 - ((a + b) / 2) ^ 2) :
    deriv (fun x => contactResidual a x r) b =
      2 * (x5 a r - x4 a b r) * (1 / 2 - db b r) +
      2 * (y5 a r - y4 a b r) *
        (x2 b r * db b r / y2 b r + (a + b) / (4 * y3 a b r)) := by
  have hx2 := x2_hasDerivAt b r hb
  have hy2 := y2_hasDerivAt b r hb h2
  have hy3 := y3_hasDerivAt_b a b r h3
  have hx3 : HasDerivAt (fun x => x3 a x) (1 / 2) b := by
    have ht : HasDerivAt (fun x : ℝ => x - a) 1 b := (hasDerivAt_id b).sub_const a
    exact ht.div_const 2
  have hx4 : HasDerivAt (fun x => x4 a x r) (db b r - 1 / 2) b := by
    change HasDerivAt (fun x => x2 x r + x3 a x - x) (db b r - 1 / 2) b
    have ht : HasDerivAt (fun x => x2 x r + x3 a x - x) (db b r + 1 / 2 - 1) b :=
      HasDerivAt.fun_sub (HasDerivAt.fun_add hx2 hx3) (hasDerivAt_id b)
    have heq : db b r + 1 / 2 - 1 = db b r - 1 / 2 := by ring
    rw [heq] at ht
    exact ht
  have hy4 : HasDerivAt (fun x => y4 a x r)
      (-(x2 b r * db b r) / y2 b r - (a + b) / (4 * y3 a b r)) b := by
    simpa only [y4, neg_div, sub_eq_add_neg] using (HasDerivAt.fun_add hy2 hy3)
  have hx5 : HasDerivAt (fun _ : ℝ => x5 a r) 0 b := hasDerivAt_const b (x5 a r)
  have hy5 : HasDerivAt (fun _ : ℝ => y5 a r) 0 b := hasDerivAt_const b (y5 a r)
  have hx : HasDerivAt (fun x => x5 a r - x4 a x r) (0 - (db b r - 1 / 2)) b :=
    HasDerivAt.fun_sub hx5 hx4
  have hy : HasDerivAt (fun x => y5 a r - y4 a x r)
      (0 - (-(x2 b r * db b r) / y2 b r - (a + b) / (4 * y3 a b r))) b :=
    HasDerivAt.fun_sub hy5 hy4
  have hxs := HasDerivAt.fun_pow hx 2
  have hys := HasDerivAt.fun_pow hy 2
  have hsum := HasDerivAt.fun_add hxs hys
  have hg := HasDerivAt.sub_const (r ^ 2) hsum
  have h : HasDerivAt (fun x => contactResidual a x r)
      (2 * (x5 a r - x4 a b r) * (0 - (db b r - 1 / 2)) +
       2 * (y5 a r - y4 a b r) *
        (0 - (-(x2 b r * db b r) / y2 b r - (a + b) / (4 * y3 a b r)))) b := by
    simpa only [contactResidual, sqDist, point5, pointC, Prod.fst, Prod.snd,
      Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using hg
  convert h.deriv using 1; ring

end
end DiskCovering.N6.Lower.Classification.Fan.ContactDerivative
