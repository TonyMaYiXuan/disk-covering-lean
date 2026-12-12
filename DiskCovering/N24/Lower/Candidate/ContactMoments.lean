module

public import DiskCovering.N24.Lower.Candidate.Alignment
public import DiskCovering.N24.Lower.Candidate.ContactPorts
meta import DiskCovering.N24.Lower.Candidate.Alignment
meta import DiskCovering.N24.Lower.Candidate.ContactPorts

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Geometry.Basic (cross sqNorm vsmul vsub)
open Geometry.Rod (orient)
open scoped BigOperators
open Exact.Interval
noncomputable section

private def evalP (u : WeightExpr.XY) : Point := (u.1.eval Root.exactRoot,u.2.eval Root.exactRoot)

private theorem eval_det (u v : WeightExpr.XY) :
    (WeightExpr.detP u v).eval Root.exactRoot = cross (evalP u) (evalP v) := by
  simp only [WeightExpr.detP, evalP, cross]
  rfl

private theorem eval_sub (u v : WeightExpr.XY) :
    evalP (WeightExpr.subP u v) = vsub (evalP u) (evalP v) := by
  apply Prod.ext <;> simp only [WeightExpr.subP, evalP, vsub] <;> rfl

private theorem eval_boundary (a b : Fin 24) :
    evalP (WeightExpr.boundaryWitness (WeightExpr.center a) (WeightExpr.center b)) =
      (Contact.boundary a b).witness := by
  apply Prod.ext <;> simp [evalP,WeightExpr.boundaryWitness,Contact.witness,Upper.contactAnchor,
    WeightExpr.center,WeightExpr.normP,WeightExpr.detP,WeightExpr.t,WeightExpr.eval,
    Root.Expr.eval,DiskCovering.N24.Root.centers,DiskCovering.N24.Root.centersAt,sqNorm,cross,sub_eq_add_neg,div_eq_mul_inv]
  all_goals left; ring

private theorem eval_triangle (a b c : Fin 24) :
    evalP (WeightExpr.triangleWitness (WeightExpr.center a) (WeightExpr.center b) (WeightExpr.center c)) =
      (Contact.triangle a b c).witness := by
  apply Prod.ext <;> simp [evalP,WeightExpr.triangleWitness,Contact.witness,Upper.faceWitness,
    WeightExpr.center,WeightExpr.normP,WeightExpr.detP,WeightExpr.subP,WeightExpr.eval,
    Root.Expr.eval,DiskCovering.N24.Root.centers,DiskCovering.N24.Root.centersAt,sqNorm,cross,orient,vsub,sub_eq_add_neg,div_eq_mul_inv]
  all_goals left; ring

def clampDen (a b : Fin 24) : WeightExpr :=
  let q := WeightExpr.boundaryWitness (WeightExpr.center a) (WeightExpr.center b)
  WeightExpr.detP q (WeightExpr.center a)-WeightExpr.detP q (WeightExpr.center b)

private theorem clamp_eval (a b : Fin 24) :
    (clampDen a b).eval Root.exactRoot =
      cross (Contact.boundary a b).witness (centers a) - cross (Contact.boundary a b).witness (centers b) := by
  change _ + -_ = _ - _
  simp only [eval_det,eval_boundary,sub_eq_add_neg]
  rfl

@[noinline] private def clampCheckB (j : Fin 15) : Bool :=
  match contacts ⟨j.val, by omega⟩ with
  | .boundary a b =>
    let e := clampDen a b
    e.safe && decide (Upper.NonzeroB e.bounds)
  | .triangle _ _ _ => true

private theorem clampCheckB_all : ∀ j : Fin 15, clampCheckB j = true := by
  native_decide

private theorem contacts_ge15 (j : Fin 35) (h : 15 ≤ j.val) :
    match contacts j with | .boundary _ _ => False | .triangle _ _ _ => True := by
  fin_cases j <;> simp_all [contacts]

private theorem clamp_check (j : Fin 35) :
    match contacts j with
    | .boundary a b => (clampDen a b).safe = true ∧ Upper.NonzeroB (clampDen a b).bounds
    | .triangle _ _ _ => True := by
  by_cases hj : j.val < 15
  · have h := clampCheckB_all ⟨j.val, hj⟩
    unfold clampCheckB at h
    cases hc : contacts j with
    | boundary a b =>
      rw [hc] at h
      exact ⟨(Bool.and_eq_true_iff.mp h).1, of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
    | triangle _ _ _ => trivial
  · have ht := contacts_ge15 j (by omega)
    cases hc : contacts j with
    | boundary a b => rw [hc] at ht; exact ht.elim
    | triangle _ _ _ => trivial

theorem clamp_ne {a b : Fin 24} (j : Fin 35) (h : contacts j = .boundary a b) :
    cross (Contact.boundary a b).witness (centers a) -
    cross (Contact.boundary a b).witness (centers b) ≠ 0 := by
  have p := clamp_check j
  rw [h] at p
  have hz := WeightExpr.bounds_sound _ p.1
  rw [←clamp_eval]
  rcases p.2 with hp|hn
  · exact (Upper.pos_sound hz hp).ne'
  · exact (lt_of_le_of_lt hz.2 (by exact_mod_cast hn)).ne

/-- The two-source clamp cancels tangential work. Its denominator is tested
on the same root box, and its numerator is an identity over the reals. -/
theorem pair_moment (q a b : Point) (w : ℝ) (hd : cross q a-cross q b ≠ 0) :
    let s := -cross q b/(cross q a-cross q b)
    cross q (vsmul (w*s) (vsub q a) + vsmul (w*(1-s)) (vsub q b)) = 0 := by
  dsimp [cross,vsmul,vsub] at *
  field_simp [hd]
  ring

/-- Equilibrium at an actual common triangle witness in barycentric coordinates. -/
theorem triangle_moment (q a b c : Point) (w : ℝ) (hd : orient a b c ≠ 0) :
    let s := cross (vsub q a) (vsub c a) / orient a b c
    let t := cross (vsub b a) (vsub q a) / orient a b c
    vsmul (w*(1-s-t)) (vsub q a) + vsmul (w*s) (vsub q b) + vsmul (w*t) (vsub q c) = (0,0) := by
  apply Prod.ext
  all_goals
    dsimp [vsmul, vsub]
    field_simp [hd]
    dsimp [orient, cross, vsub]
    ring

theorem boundary_share (a b : Fin 24) :
    (WeightExpr.firstShare (.boundary a b)).eval Root.exactRoot =
      -cross (Contact.boundary a b).witness (centers b) /
        (cross (Contact.boundary a b).witness (centers a)-cross (Contact.boundary a b).witness (centers b)) := by
  change -_ * (_ + -_)⁻¹ = _
  simp only [eval_det,eval_boundary,sub_eq_add_neg,div_eq_mul_inv]
  rfl

theorem triangle_share (a b c : Fin 24) :
    (WeightExpr.firstShare (.triangle a b c)).eval Root.exactRoot =
      cross (vsub (Contact.triangle a b c).witness (centers a)) (vsub (centers c) (centers a)) /
        orient (centers a) (centers b) (centers c) ∧
    (WeightExpr.secondShare (.triangle a b c)).eval Root.exactRoot =
      cross (vsub (centers b) (centers a)) (vsub (Contact.triangle a b c).witness (centers a)) /
        orient (centers a) (centers b) (centers c) := by
  constructor <;> change _ * _⁻¹ = _
  all_goals simp only [eval_det,eval_sub,eval_triangle,div_eq_mul_inv]; rfl

end
end DiskCovering.N24.Lower.Candidate
