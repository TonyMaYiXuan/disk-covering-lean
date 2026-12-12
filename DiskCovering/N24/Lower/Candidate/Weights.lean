module

public import DiskCovering.N24.Lower.Candidate.RootNetwork
meta import DiskCovering.N24.Lower.Candidate.RootNetwork
import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open scoped BigOperators
open Exact.Interval
-- Recompile the original finite tables so each interval check uses indexed rows.
private def rodAtRows : Vector (RodAddress) 90 :=
  Vector.ofFn (compiledBody% rodAddress)

private def rodAt (i : Fin 90) : RodAddress := rodAtRows[i.val]

@[local csimp] private theorem rodAt_eq : rodAddress = rodAt := by
  funext i
  simp only [rodAt, rodAtRows, Vector.getElem_ofFn]
  rfl

private def contactAtRows : Vector (Contact) 35 :=
  Vector.ofFn (compiledBody% contacts)

private def contactAt (i : Fin 35) : Contact := contactAtRows[i.val]

@[local csimp] private theorem contactAt_eq : contacts = contactAt := by
  funext i
  simp only [contactAt, contactAtRows, Vector.getElem_ofFn]
  rfl

private def orbitAtRows : Vector (Fin 18 × Nat) 35 :=
  Vector.ofFn (compiledBody% orbitAddress)

private def orbitAt (i : Fin 35) : Fin 18 × Nat := orbitAtRows[i.val]

@[local csimp] private theorem orbitAt_eq : orbitAddress = orbitAt := by
  funext i
  simp only [orbitAt, orbitAtRows, Vector.getElem_ofFn]
  rfl

private def rodExpressionAt : Rod → WeightExpr := compiledBody% WeightExpr.rod

@[local csimp] private theorem rodExpressionAt_eq : WeightExpr.rod = rodExpressionAt := rfl

noncomputable section

theorem rodExpression_eq (e : Rod) :
    (WeightExpr.rod e).eval Root.exactRoot = criticalWeight e := by
  unfold WeightExpr.rod criticalWeight share
  simp only [WeightExpr.eval_mul,WeightExpr.eval_div,WeightExpr.eval_nat,WeightExpr.eval_portion]
  rfl

theorem weight_enclosures_safe : ∀ e : Rod, (WeightExpr.rod e).safe = true := by
  native_decide

theorem weight_contains (e : Rod) : Contains (WeightExpr.rod e).bounds (criticalWeight e) := by
  rw [←rodExpression_eq]
  exact WeightExpr.bounds_sound _ (weight_enclosures_safe e)

theorem weight_strict_check : ∀ e : Rod, 0 < (WeightExpr.rod e).bounds.lo := by
  native_decide

theorem weight_positive (e : Rod) : 0 < criticalWeight e :=
  Upper.pos_sound (weight_contains e) (weight_strict_check e)

-- Real variables stay abstract while the finite sum rearranges the 90 rods.
-- This identity only expands the catalog, never a root coordinate or derivative.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem sum_ports (m : Fin 18 → ℝ) (p q : Fin 35 → ℝ) :
    (∑ e : Rod, (m (orbitAddress (rodAddress e).source).1 /
        ((orbitAddress (rodAddress e).source).2 : ℝ)) *
      WeightExpr.portion (contacts (rodAddress e).source) (rodAddress e).slot
        (p (rodAddress e).source) (q (rodAddress e).source)) = ∑ j, m j := by
  norm_num [Fin.sum_univ_succ,rodAddress,contacts,orbitAddress,WeightExpr.portion]
  ring

theorem weight_sum : ∑ e, criticalWeight e = 1 := by
  calc
    _ = ∑ j, orbitMass j := sum_ports orbitMass
      (fun j => (WeightExpr.firstShare (contacts j)).eval Root.exactRoot)
      (fun j => (WeightExpr.secondShare (contacts j)).eval Root.exactRoot)
    _ = 1 := Root.orbitWeight_sum

end
end DiskCovering.N24.Lower.Candidate
