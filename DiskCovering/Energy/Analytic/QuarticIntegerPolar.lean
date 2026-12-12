module

public import DiskCovering.Energy.Simplex.QuarticSimplex
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiskCovering.Energy.Analytic.QuarticSimplex
open Simplex.QuarticSimplex (monomial polar)

open scoped BigOperators

/-- Elementary symmetric polynomials in four integer entries, using the
products of two linear-factor pairs. -/
def integerElementary (x : Fin 4 → ℤ) (k : Fin 5) : ℤ :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  match k.val with
  | 0 => 1
  | 1 => a + b + c + d
  | 2 => a*b + (a+b)*(c+d) + c*d
  | 3 => a*b*(c+d) + (a+b)*c*d
  | _ => a*b*c*d

theorem integerElementary_cast (x : Fin 4 → ℤ) (k : Fin 5) :
    (integerElementary x k : ℝ) =
      ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard k.val, ∏ j ∈ s, (x j : ℝ) := by
  have h1 : (Finset.univ : Finset (Fin 4)).powersetCard 1 = {{0}, {1}, {2}, {3}} := by
    decide +kernel
  have h2 : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}} := by decide +kernel
  have h3 : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      {{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}} := by decide +kernel
  have h4 : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {{0,1,2,3}} := by
    decide +kernel
  fin_cases k <;>
    norm_num [integerElementary, h1, h2, h3, h4] <;>
    (try simp (disch := decide) only [Finset.sum_insert, Finset.prod_insert,
      Finset.sum_singleton, Finset.prod_singleton]) <;>
    ring

/-- A common real phase scale is raised to the degree once. The residual
coefficient at that degree is a symmetric polynomial in integers. -/
theorem polar_scaled_integer {I : Type*} (a : ℝ) (z : I → ℤ)
    (coefficient : Fin 5 → ℝ) (t : Fin 4 → I) :
    polar (fun j => a * (z j : ℝ)) coefficient t =
      ∑ k : Fin 5, (coefficient k / (Nat.choose 4 k.val : ℝ) * a^k.val) *
        (integerElementary (fun j => z (t j)) k : ℝ) := by
  unfold polar
  apply Finset.sum_congr rfl
  intro k _
  have hf (s : Finset (Fin 4))
      (hs : s ∈ (Finset.univ : Finset (Fin 4)).powersetCard k.val) :
      monomial (fun j => a * (z j : ℝ)) s t =
        a^k.val * ∏ j ∈ s, (z (t j) : ℝ) := by
    rw [monomial, Finset.prod_mul_distrib, Finset.prod_const,
      (Finset.mem_powersetCard.mp hs).2]
  rw [integerElementary_cast]
  simp_rw [Finset.sum_congr rfl hf, ← Finset.mul_sum]
  ring

end DiskCovering.Energy.Analytic.QuarticSimplex
