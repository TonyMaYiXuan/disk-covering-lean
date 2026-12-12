module

public import DiskCovering.N24.Lower.Candidate.VirtualWork

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.VirtualWork
open Geometry.Basic (cross dot sqNorm vsub)
open Geometry.Rod (orient)
noncomputable section

private def value (z : Root.Vector) (p : Root.EPoint) : Point := (p.1.eval z,p.2.eval z)

def differential (z : Root.Vector) (j : Fin 24) (p : Root.EPoint) : Point :=
  ((p.1.partialDerivative (Root.chartIndex j)).eval z,
    (p.2.partialDerivative (Root.chartIndex j)).eval z)

def velocity (j : Fin 24) (i : Fin 24) : Point := differential Root.exactRoot j (Root.centerExpr i)

private def timeVelocity (z : Root.Vector) (j : Fin 24) : ℝ :=
  ((Root.Expr.var 23 : Root.Expr 42).partialDerivative (Root.chartIndex j)).eval z

private theorem value_add {n : ℕ} (a b : Root.Expr n) (z : Fin n → ℝ) :
    (a + b).eval z = a.eval z + b.eval z := rfl

private theorem value_sub {n : ℕ} (a b : Root.Expr n) (z : Fin n → ℝ) :
    (a - b).eval z = a.eval z - b.eval z := by
  change a.eval z + -(b.eval z) = _
  rw [sub_eq_add_neg]

private theorem value_mul {n : ℕ} (a b : Root.Expr n) (z : Fin n → ℝ) :
    (a * b).eval z = a.eval z * b.eval z := rfl

private theorem value_zero {n : ℕ} (z : Fin n → ℝ) :
    (0 : Root.Expr n).eval z = 0 := by
  change ((0 : ℚ) : ℝ) = _
  norm_num

private theorem value_one {n : ℕ} (z : Fin n → ℝ) :
    (1 : Root.Expr n).eval z = 1 := by
  change ((1 : ℚ) : ℝ) = _
  norm_num

private theorem value_two {n : ℕ} (z : Fin n → ℝ) :
    (2 : Root.Expr n).eval z = 2 := by
  change ((2 : ℚ) : ℝ) = _
  norm_num

private theorem value_four {n : ℕ} (z : Fin n → ℝ) :
    (4 : Root.Expr n).eval z = 4 := by
  change ((4 : ℚ) : ℝ) = _
  norm_num

private theorem derivative_one {n : ℕ} (j : Fin n) (z : Fin n → ℝ) :
    ((1 : Root.Expr n).partialDerivative j).eval z = 0 :=
  value_zero z

private theorem derivative_two {n : ℕ} (j : Fin n) (z : Fin n → ℝ) :
    ((2 : Root.Expr n).partialDerivative j).eval z = 0 :=
  value_zero z

private theorem derivative_four {n : ℕ} (j : Fin n) (z : Fin n → ℝ) :
    ((4 : Root.Expr n).partialDerivative j).eval z = 0 :=
  value_zero z

private theorem derivative_add {n : ℕ} (a b : Root.Expr n) (j : Fin n) (z : Fin n → ℝ) :
    ((a + b).partialDerivative j).eval z =
      (a.partialDerivative j).eval z + (b.partialDerivative j).eval z := rfl

private theorem derivative_sub {n : ℕ} (a b : Root.Expr n) (j : Fin n) (z : Fin n → ℝ) :
    ((a - b).partialDerivative j).eval z =
      (a.partialDerivative j).eval z - (b.partialDerivative j).eval z := by
  change (a.partialDerivative j).eval z + -((b.partialDerivative j).eval z) = _
  rw [sub_eq_add_neg]

private theorem derivative_mul {n : ℕ} (a b : Root.Expr n) (j : Fin n) (z : Fin n → ℝ) :
    ((a * b).partialDerivative j).eval z =
      (a.partialDerivative j).eval z * b.eval z + a.eval z * (b.partialDerivative j).eval z := rfl

private theorem value_var {n : ℕ} (i : Fin n) (z : Fin n → ℝ) :
    (Root.Expr.var i).eval z = z i := rfl

set_option maxRecDepth 12000 in
private theorem pair_expr (z : Root.Vector) (j : Fin 24) (a b : Root.EPoint) :
    ((Root.pairE a b).partialDerivative (Root.chartIndex j)).eval z =
    pairDifferential (value z a) (value z b) (z 23) (differential z j a) (differential z j b)
      (timeVelocity z j) := by
  simp only [Root.pairE, Root.dotE, Root.detE, Root.Expr.sq, derivative_add, derivative_sub,
    derivative_mul, derivative_one, derivative_two, derivative_four,
    value_add, value_sub, value_mul, value_one, value_two, value_four, value_var,
    pairDifferential, value, differential, timeVelocity, sqNorm, dot, cross]
  ring

set_option maxRecDepth 12000 in
private theorem tri_expr (z : Root.Vector) (j : Fin 24) (a b c : Root.EPoint) :
    ((Root.triE a b c).partialDerivative (Root.chartIndex j)).eval z =
    triangleDifferential (value z a) (value z b) (value z c) (z 23) (differential z j a)
      (differential z j b) (differential z j c) (timeVelocity z j) := by
  simp only [Root.triE, Root.dotE, Root.subE, Root.detE, Root.Expr.sq, derivative_add,
    derivative_sub, derivative_mul, derivative_four, value_add, value_sub, value_mul, value_four, value_var,
    triangleDifferential, value, differential, timeVelocity, sqNorm, dot, cross, vsub, orient]
  ring

def contactExpr : Contact → Root.Expr 42
  | .boundary a b => Root.pairE (Root.centerExpr a) (Root.centerExpr b)
  | .triangle a b c => Root.triE (Root.centerExpr a) (Root.centerExpr b) (Root.centerExpr c)

set_option maxHeartbeats 1800000 in
private theorem alternate_source (j : Fin 35) (z : Root.Vector) :
    (Root.constraints (orbitAddress j).1).eval z =
    (Root.contactScale (orbitAddress j).1 : ℝ)*(contactExpr (contacts j)).eval z := by
  fin_cases j <;> dsimp [Root.constraints,Root.activeContact,Root.contactScale,Root.centerExpr,
    Root.pairE,Root.triE,Root.subE,Root.dotE,Root.detE,Root.Expr.sq,
    contactExpr,contacts,orbitAddress] <;>
    first
    | rfl
    | simp only [value_sub, Root.Expr.eval]; push_cast; ring

private theorem alternate_gradient (r : Fin 35) (j : Fin 24) :
    (Root.gradientExpr (orbitAddress r).1 j).eval Root.exactRoot =
      (Root.contactScale (orbitAddress r).1 : ℝ)*
        ((contactExpr (contacts r)).partialDerivative (Root.chartIndex j)).eval Root.exactRoot := by
  let k := (orbitAddress r).1
  let z := Root.exactRoot
  let l := Root.chartIndex j
  have h := Root.Expr.coordinate_derivative (Root.constraints k) l z
  have g := (Root.Expr.coordinate_derivative (contactExpr (contacts r)) l z).const_mul
    (Root.contactScale k : ℝ)
  have eq : (fun v => (Root.constraints k).eval (Function.update z l v)) =
      (fun v => (Root.contactScale k : ℝ) * (contactExpr (contacts r)).eval (Function.update z l v)) :=
    funext (fun v => alternate_source r _)
  rw [eq] at h
  simpa [Root.gradientExpr,Root.Expr.clean_eval,k,l,z] using h.unique g

def contactWork (c : Contact) (j : Fin 24) : ℝ :=
  let wk := fun (i : Fin 24) (s : Fin 3) => share c s * dot (vsub (centers i) c.witness) (velocity j i)
  match c with
  | .boundary a b => wk a 0 + wk b 1
  | .triangle a b d => wk a 0 + wk b 1 + wk d 2

private theorem time_slope (j : Fin 23) : timeVelocity Root.exactRoot (Fin.castSucc j) = 0 := by
  have h : (23 : Fin 42) ≠ Root.chartIndex (Fin.castSucc j) := by
    intro hh
    have := congrArg Fin.val hh
    simp [Root.chartIndex] at this
    omega
  simp [timeVelocity,Root.Expr.partialDerivative,h,Root.Expr.eval]

private theorem time_sites (i : Fin 24) : velocity 23 i = (0,0) := by
  fin_cases i <;> norm_num [velocity,differential,Root.centerExpr,Root.Expr.partialDerivative,
    Root.chartIndex,Root.Expr.eval]

private theorem time_unit : timeVelocity Root.exactRoot 23 = 1 := by
  norm_num [timeVelocity,Root.chartIndex,Root.Expr.eval,Root.Expr.partialDerivative]

/-- The KKT coordinate partial on any of the 35 actual contacts equals its
physical rod work, including the reflected copy of each source equation. -/
theorem local_balance (r : Fin 35) (j : Fin 23) :
    (Root.gradientExpr (orbitAddress r).1 (Fin.castSucc j)).eval Root.exactRoot +
     2*(Root.gradientExpr (orbitAddress r).1 23).eval Root.exactRoot*
       contactWork (contacts r) (Fin.castSucc j) = 0 := by
  rw [alternate_gradient,alternate_gradient]
  have hd := determinant_nonzero r
  have he := residual_zero r
  cases hc : contacts r with
  | boundary a b =>
    rw [hc] at hd he
    simp only [contactExpr,pair_expr,time_slope,time_unit]
    change _*pairDifferential (centers a) (centers b) _ (velocity _ a) (velocity _ b) 0 +
      2*(_*pairDifferential (centers a) (centers b) _ (velocity 23 a) (velocity 23 b) 1)*_ = 0
    rw [time_sites,time_sites]
    have h := pair_work (centers a) (centers b) (velocity (Fin.castSucc j) a)
      (velocity (Fin.castSucc j) b) _ hd he (clamp_ne r hc)
    dsimp only at h
    simp only [contactWork,share,DiskCovering.N24.Lower.Candidate.WeightExpr.portion,ite_true,
      show (1 : Fin 3) ≠ 0 by decide,ite_false,boundary_share,DiskCovering.N24.Lower.Candidate.Contact.witness]
    linear_combination (Root.contactScale (orbitAddress r).1 : ℝ)*h
  | triangle a b c =>
    rw [hc] at hd he
    simp only [contactExpr,tri_expr,time_slope,time_unit]
    change _*triangleDifferential (centers a) (centers b) (centers c) _
      (velocity _ a) (velocity _ b) (velocity _ c) 0 +
      2*(_*triangleDifferential (centers a) (centers b) (centers c) _
      (velocity 23 a) (velocity 23 b) (velocity 23 c) 1)*_ = 0
    rw [time_sites,time_sites,time_sites]
    have h := triangle_work (centers a) (centers b) (centers c) (velocity (Fin.castSucc j) a)
      (velocity (Fin.castSucc j) b) (velocity (Fin.castSucc j) c) _ hd he
    dsimp only at h
    simp only [contactWork,share,DiskCovering.N24.Lower.Candidate.WeightExpr.portion,ite_true,
      show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide,ite_false,(triangle_share a b c).1,(triangle_share a b c).2,DiskCovering.N24.Lower.Candidate.Contact.witness]
    linear_combination (Root.contactScale (orbitAddress r).1 : ℝ)*h

end
end DiskCovering.N24.Lower.Candidate.VirtualWork
