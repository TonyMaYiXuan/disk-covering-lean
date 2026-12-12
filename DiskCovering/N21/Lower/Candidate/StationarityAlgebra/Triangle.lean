module

public import DiskCovering.N21.Root.Contacts

@[expose] public section

/-! Local algebra on actual geometric inputs; no competitor assumptions. -/

namespace DiskCovering.N21.Lower.Candidate.StationarityAlgebra
open Geometry.Basic (circumcenter cross sqNorm vsmul vsub)
noncomputable section

def triangleM (a b c : Point) : Point :=
  let u := vsub b a
  let v := vsub c a
  (sqNorm u * v.2 - sqNorm v * u.2, u.1 * sqNorm v - v.1 * sqNorm u)

def triangleD (a b c : Point) : ℝ := Geometry.Basic.cross (vsub b a) (vsub c a)

def triangleB (a b c : Point) : Fin 3 → ℝ :=
  let u := vsub b a
  let v := vsub c a
  let m := triangleM a b c
  let bb := Geometry.Basic.cross m v
  let bc := Geometry.Basic.cross u m
  ![2 * (triangleD a b c)^2 - bb - bc, bb, bc]

def triangleDGradient (a b c : Point) : Fin 3 → Point :=
  ![(b.2 - c.2, c.1 - b.1), (c.2 - a.2, a.1 - c.1), (a.2 - b.2, b.1 - a.1)]

def triangleGradient (a b c : Point) (r : ℝ) : Fin 3 → Point :=
  let u := vsub b a
  let v := vsub c a
  let w := vsub c b
  let A := sqNorm u
  let B := sqNorm v
  let C := sqNorm w
  let d := triangleD a b c
  ![( -2 * u.1 * B * C - 2 * v.1 * A * C - 8 * r^2 * d * (b.2-c.2),
       -2 * u.2 * B * C - 2 * v.2 * A * C - 8 * r^2 * d * (c.1-b.1)),
    ( 2 * u.1 * B * C - 2 * w.1 * A * B - 8 * r^2 * d * (c.2-a.2),
       2 * u.2 * B * C - 2 * w.2 * A * B - 8 * r^2 * d * (a.1-c.1)),
    ( 2 * v.1 * A * C + 2 * w.1 * A * B - 8 * r^2 * d * (a.2-b.2),
       2 * v.2 * A * C + 2 * w.2 * A * B - 8 * r^2 * d * (b.1-a.1))]

theorem triangle_numerator_identity (a b c : Point) (r : ℝ) (j : Fin 3) :
    vsub (vsmul (4 * triangleD a b c * triangleB a b c j)
      (vsub (![a,b,c] j) a)) (vsmul (2 * triangleB a b c j) (triangleM a b c)) =
    vsub (vsmul (triangleD a b c) (triangleGradient a b c r j))
      (vsmul (2 * Root.Upper.trianglePolynomial a b c r) (triangleDGradient a b c j)) := by
  fin_cases j <;> apply Prod.ext <;>
    norm_num [triangleD, triangleB, triangleM, triangleGradient, triangleDGradient,
      Root.Upper.trianglePolynomial, vsub, vsmul, sqNorm, sqDist, Geometry.Basic.cross] <;> ring

private theorem cancel_triangle {d B x a m g e t : ℝ}
    (hd : d ≠ 0) (he : e = 0)
    (h : 4 * d * B * (x-a) - 2 * B * m = d*g - 2*e*t) :
    B * (x - (a + m / (2*d))) = g / 4 := by
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hd))
  calc
    4*d*(B*(x-(a+m/(2*d)))) = 4*d*B*(x-a)-2*B*m := by field_simp [hd]; ring
    _ = d*g := by simpa only [he, mul_zero, zero_mul, sub_zero] using h
    _ = 4*d*(g/4) := by ring

theorem triangle_force_identity (a b c : Point) (r : ℝ) (j : Fin 3)
    (hd : triangleD a b c ≠ 0) (he : Root.Upper.trianglePolynomial a b c r = 0) :
    vsmul (triangleB a b c j) (vsub (![a,b,c] j) (circumcenter a b c)) =
      vsmul (1/4) (triangleGradient a b c r j) := by
  have h := triangle_numerator_identity a b c r j
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext
  · simpa [vsmul, vsub, circumcenter, triangleM, triangleD, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using cancel_triangle hd he hx
  · simpa [vsmul, vsub, circumcenter, triangleM, triangleD, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using cancel_triangle hd he hy

private theorem barycentric_balance (u v m : Point) (s : ℝ)
    (hd : Geometry.Basic.cross u v ≠ 0) :
    let d := Geometry.Basic.cross u v
    let b := Geometry.Basic.cross m v
    let c := Geometry.Basic.cross u m
    let a := 2*d^2-b-c
    (s*a*(m.1/(2*d)) + s*b*(m.1/(2*d)-u.1) +
      s*c*(m.1/(2*d)-v.1) = 0) ∧
    (s*a*(m.2/(2*d)) + s*b*(m.2/(2*d)-u.2) +
      s*c*(m.2/(2*d)-v.2) = 0) := by
  dsimp only
  constructor <;> dsimp [Geometry.Basic.cross] at hd ⊢ <;>
    field_simp [hd] <;> ring

/-- Barycentric balance at the actual circumcenter, independent of contact. -/
theorem triangle_endpoint_balance (a b c : Point) (jscale : ℝ)
    (hd : triangleD a b c ≠ 0) :
    (∑ j : Fin 3, jscale * triangleB a b c j *
      ((circumcenter a b c).1 - (![a,b,c] j).1)) = 0 ∧
    (∑ j : Fin 3, jscale * triangleB a b c j *
      ((circumcenter a b c).2 - (![a,b,c] j).2)) = 0 := by
  have hc : circumcenter a b c =
      (a.1 + (triangleM a b c).1 / (2 * triangleD a b c),
       a.2 + (triangleM a b c).2 / (2 * triangleD a b c)) := by
    apply Prod.ext <;> dsimp [circumcenter, triangleM, triangleD] <;> ring
  have hb := barycentric_balance (vsub b a) (vsub c a) (triangleM a b c) jscale hd
  rw [hc]
  constructor
  · convert hb.1 using 1;
      simp only [Fin.sum_univ_three, triangleB, triangleD, vsub,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply]; ring
  · convert hb.2 using 1;
      simp only [Fin.sum_univ_three, triangleB, triangleD, vsub,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply]; ring


end
end DiskCovering.N21.Lower.Candidate.StationarityAlgebra
