module

public import DiskCovering.Energy.Simplex.QuarticSimplex
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.Energy.Simplex.QuarticSimplex

open scoped BigOperators

section Midpoint

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One vertex of a midpoint child maps to either endpoint of the split edge.
All other vertices map to themselves. -/
def midpointChoice (a b : I) (i : I) (flip : Bool) : I :=
  if flip && decide (i = b) then a else i

def midpointTuple {d : ℕ} (a b : I) (t : Fin d → I) (bits : Fin d → Bool) : Fin d → I :=
  fun k => midpointChoice a b (t k) (bits k)

noncomputable section

private def pushforward {J : Type*} [Fintype J] (f : J → I) (x : J → ℝ) (i : I) : ℝ :=
  ∑ j, if f j = i then x j else 0

private theorem average_pushforward {J : Type*} [Fintype J] {d : ℕ}
    (f : J → I) (x : J → ℝ) (g : (Fin d → I) → ℝ) :
    average (pushforward f x) g = average x (fun t => g (f ∘ t)) := by
  classical
  unfold average weight pushforward
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hp (q : Fin d → I) :
      (∏ k, if f (t k) = q k then x (t k) else 0) =
        if f ∘ t = q then ∏ k, x (t k) else 0 := by
    by_cases h : f ∘ t = q
    · simp [← h]
    · rw [ite_eq_right h]
      obtain ⟨k, hk⟩ : ∃ k, f (t k) ≠ q k := by
        simpa [funext_iff] using h
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
  simp_rw [hp, ite_mul, zero_mul]
  simp

/-- Parent barycentric coordinates of a point in the child with vertex `b`
replaced by the midpoint of `a` and `b`. -/
def midpointMap (a b : I) (x : I → ℝ) (i : I) : ℝ :=
  x i + (if i = a then x b / 2 else 0) - (if i = b then x b / 2 else 0)

private theorem midpointMap_eq_pushforward (a b : I) (x : I → ℝ) :
    midpointMap a b x = pushforward (fun p : I × Bool => midpointChoice a b p.1 p.2)
      (fun p => x p.1 / 2) := by
  funext i
  have htrue (j : I) :
      (if midpointChoice a b j true = i then x j / 2 else 0) =
        (if j = i then if i = b then 0 else x i / 2 else 0) +
        (if j = b then if i = a then x b / 2 else 0 else 0) := by
    by_cases h : j = b
    · subst j
      by_cases hib : i = b
      · subst i
        by_cases hab : a = b <;> simp [midpointChoice, hab, Ne.symm]
      · by_cases hai : a = i
        · simp [midpointChoice, Ne.symm hib, hai]
        · simp [midpointChoice, Ne.symm hib, hai, Ne.symm hai]
    · by_cases hji : j = i
      · subst j
        simp [midpointChoice, h]
      · simp [midpointChoice, h, hji]
  have hfalse (j : I) : midpointChoice a b j false = j := rfl
  simp only [pushforward, Fintype.sum_prod_type, Fintype.sum_bool, htrue, hfalse]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, midpointMap]
  by_cases h : i = b <;> simp [h] <;> ring

theorem average_midpoint (a b : I) (x : I → ℝ) (f : (Fin 4 → I) → ℝ) :
    average x (fun t => (∑ bits : Fin 4 → Bool, f (midpointTuple a b t bits)) / 16) =
      average (midpointMap a b x) f := by
  classical
  rw [midpointMap_eq_pushforward, average_pushforward]
  unfold average
  simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  let e := Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => I) (fun _ => Bool)
  let g (p : (Fin 4 → I) × (Fin 4 → Bool)) := weight x p.1 * f (midpointTuple a b p.1 p.2)
  have hg := Fintype.sum_prod_type g
  dsimp only [g] at hg
  rw [← hg, ← e.sum_comp g]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  have hw : weight (fun p : I × Bool => x p.1 / 2) t =
      weight x (fun k => (t k).1) / 16 := by
    unfold weight
    rw [Finset.prod_div_distrib]
    norm_num
  rw [hw]
  let v (k : Fin 4) := midpointChoice a b (t k).1 (t k).2
  change (weight x (fun k => (t k).1) * f v)/16 =
    weight x (fun k => (t k).1)/16 * f v
  ring

/-- Points on the side `x b ≤ x a` come from the child with vertex `b`
replaced by the midpoint. Swapping the endpoints covers the other side. -/
theorem midpointMap_cover (a b : I) (hab : a ≠ b) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (h : x b ≤ x a) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = 1 ∧ midpointMap a b y = x := by
  let y (i : I) := x i - (if i = a then x b else 0) + (if i = b then x b else 0)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = a
    · subst i
      simpa [y, hab] using sub_nonneg.mpr h
    · simp only [y, ite_eq_right hi, sub_zero]
      exact add_nonneg (hx i) (by split_ifs <;> simp [hx])
  · simp [y, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs]
  · have hyb : y b = 2 * x b := by
      simp [y, hab.symm]
      ring
    funext i
    unfold midpointMap
    rw [hyb]
    by_cases hi : i = a <;> by_cases hj : i = b <;> simp [y, hi, hj] <;> ring

end
end Midpoint
end DiskCovering.Energy.Simplex.QuarticSimplex
