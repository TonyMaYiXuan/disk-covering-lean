module

public import DiskCovering.N24.Root.RationalData

@[expose] public section

namespace DiskCovering.N24.Root
open scoped BigOperators Matrix

namespace Expr

/-- Evaluate a polynomial and its derivative in one coordinate in one traversal. -/
def ratJet (x : Fin 42 → ℚ) (j : Fin 42) : Expr 42 → ℚ × ℚ
  | .const q => (q,0)
  | .var i => (x i,if i=j then 1 else 0)
  | .add p q => let a := ratJet x j p; let b := ratJet x j q; (a.1+b.1,a.2+b.2)
  | .neg p => let a := ratJet x j p; (-a.1,-a.2)
  | .mul p q => let a := ratJet x j p; let b := ratJet x j q; (a.1*b.1,a.2*b.1+a.1*b.2)

theorem ratJet_eq (x : Fin 42 → ℚ) (j : Fin 42) (p : Expr 42) :
    ratJet x j p = (p.eval x,(Expr.partialDerivative j p).eval x) := by
  induction p with
  | const q => rfl
  | var i => by_cases h : i=j <;> simp [ratJet,partialDerivative,h,eval]
  | add p q hp hq => simp [ratJet,partialDerivative,eval,hp,hq]
  | neg p hp => simp [ratJet,partialDerivative,eval,hp]
  | mul p q hp hq => simp [ratJet,partialDerivative,eval,hp,hq]

end Expr

def leftEntry (i j : Fin 42) : ℤ :=
  (if i=j then seedDen*jacDen else 0) - ∑ k : Fin 42, inverseNumerator i k * jacNumerator k j

def rightEntry (i j : Fin 42) : ℤ :=
  (if i=j then seedDen*jacDen else 0) - ∑ k : Fin 42, jacNumerator i k * inverseNumerator k j

private def ratioMatrix (X : Matrix (Fin 42) (Fin 42) ℤ) (d : ℤ) :
    Matrix (Fin 42) (Fin 42) ℚ := fun i j => (X i j : ℚ) / d

private theorem residual_entry {X Y : Matrix (Fin 42) (Fin 42) ℤ} {d e : ℤ}
    (hd : (d : ℚ) ≠ 0) (he : (e : ℚ) ≠ 0) (i j : Fin 42) :
    (1 - ratioMatrix X d * ratioMatrix Y e) i j =
    (((if i=j then d*e else 0) - ∑ k : Fin 42, X i k*Y k j : ℤ) : ℚ) / (d*e) := by
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, ratioMatrix,
    Int.cast_sub, Int.cast_sum, Int.cast_mul, apply_ite, Int.cast_zero,
    div_mul_div_comm, ← Finset.sum_div]
  by_cases h : i = j <;> simp [h] <;> field_simp

def checkedRow (i : Fin 42) : Prop :=
  (∀ j : Fin 42, (Expr.ratJet seed j (equations i)).2 = frozenJac i j) ∧
  |seed i| ≤ 3 ∧
  (∑ j : Fin 42, |inverse i j|) ≤ 1000000 ∧
  4 * (∑ j : Fin 42, |leftEntry i j|) ≤ seedDen*jacDen ∧
  4 * (∑ j : Fin 42, |rightEntry i j|) ≤ seedDen*jacDen ∧
  Exact.Root.PolynomialExpr.Expr.curve (equations i) ≤ 1000000000000000000 ∧
  |Expr.eval (equations i) seed| ≤ boxRadius / 2000000

instance (i : Fin 42) : Decidable (checkedRow i) := by unfold checkedRow; infer_instance

private theorem residual_sum {Z : Fin 42 → ℤ} {G : Fin 42 → ℚ}
    (h : ∀ j, G j = (Z j : ℚ)/((seedDen:ℚ)*jacDen))
    (cap : 4 * (∑ j, |Z j|) ≤ seedDen*jacDen) : (∑ j, |G j|) ≤ 1/4 := by
  have d : 0 < (seedDen:ℚ)*(jacDen:ℚ) := by unfold seedDen jacDen; positivity
  have hd := abs_of_pos d
  simp only [h, abs_div,hd,← Int.cast_abs,← Finset.sum_div,← Int.cast_sum]
  rw [div_le_iff₀ d]
  have hc : (4 : ℚ) * ((∑ j, |Z j| : ℤ) : ℚ) ≤ (seedDen:ℚ)*jacDen := by exact_mod_cast cap
  push_cast at *
  linarith

theorem conditions_of_rows (h : ∀ i, checkedRow i) : Exact.Root.PolynomialExprCertificate.Conditions actual := by
  have hj : Exact.Root.PolynomialExprCertificate.jacobian actual = frozenJac := by
    ext i j
    have hh := (h i).1 j
    rw [Expr.ratJet_eq] at hh
    exact hh
  have ds : (seedDen:ℚ) ≠ 0 := by norm_num [seedDen]
  have dj : (jacDen:ℚ) ≠ 0 := by unfold jacDen; positivity
  refine ⟨by norm_num [actual,boxRadius],by norm_num [actual,boxRadius],
    by norm_num [actual,boxRadius],fun i => (h i).2.1,fun i => (h i).2.2.1,?_,?_,
    fun i => (h i).2.2.2.2.2.1,fun i => (h i).2.2.2.2.2.2⟩
  · intro i
    refine residual_sum (Z := leftEntry i) ?_ (h i).2.2.2.1
    intro j
    rw [Exact.Root.PolynomialExprCertificate.leftResidual,hj]
    exact residual_entry (X := inverseNumerator) (Y := jacNumerator) ds dj i j
  · intro i
    refine residual_sum (Z := rightEntry i) ?_ (h i).2.2.2.2.1
    intro j
    rw [Exact.Root.PolynomialExprCertificate.rightResidual,hj]
    change (1 - ratioMatrix jacNumerator jacDen * ratioMatrix inverseNumerator seedDen) i j = _
    simpa only [rightEntry,Int.mul_comm jacDen seedDen,mul_comm (jacDen:ℚ) (seedDen:ℚ)] using
      (residual_entry (X := jacNumerator) (Y := inverseNumerator) dj ds i j)

end DiskCovering.N24.Root
