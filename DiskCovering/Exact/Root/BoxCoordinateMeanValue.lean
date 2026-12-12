module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

/-! Coordinatewise mean value estimate on a closed product of real intervals. -/
namespace DiskCovering.Exact.Root.BoxCoordinateMeanValue

abbrev InBox {n : ℕ} (lo hi x : Fin n → ℝ) : Prop :=
  ∀ i, x i ∈ Set.Icc (lo i) (hi i)

theorem abs_sub_le {n : ℕ} {lo hi : Fin n → ℝ}
    (f : (Fin n → ℝ) → ℝ) (d : Fin n → (Fin n → ℝ) → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x, InBox lo hi x → ∀ i, HasDerivAt
      (fun t => f (Function.update x i t)) (d i x) (x i))
    (hb : ∀ x, InBox lo hi x → ∀ i, |d i x| ≤ M)
    {p q : Fin n → ℝ} (hp : InBox lo hi p) (hq : InBox lo hi q) :
    |f p - f q| ≤ n * M * ‖p - q‖ := by
  classical
  let walk (k : ℕ) (i : Fin n) := if i.val < k then q i else p i
  have hwalk (k : ℕ) : InBox lo hi (walk k) := by
    intro i
    by_cases h : i.val < k
    · simpa [walk, h] using hq i
    · simpa [walk, h] using hp i
  have hstep (k : ℕ) (hk : k < n) : |f (walk k) - f (walk (k+1))| ≤ M * ‖p-q‖ := by
    let i : Fin n := ⟨k, hk⟩
    have hat : walk k i = p i := by simp [walk, i]
    have hup : Function.update (walk k) i (q i) = walk (k+1) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [walk, i]
      · have hne : j.val ≠ k := fun he => hj (Fin.ext he)
        have hlt : (j.val < k+1) = (j.val < k) := by
          apply propext
          omega
        simp [Function.update_of_ne hj, walk, hlt]
    have hu (t : ℝ) (ht : t ∈ Set.Icc (lo i) (hi i)) :
        InBox lo hi (Function.update (walk k) i t) := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa using ht
      · simpa [Function.update_of_ne hj] using hwalk k j
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => f (Function.update (walk k) i t))
      (f' := fun t => d i (Function.update (walk k) i t))
      (fun t ht => by
        have h := hd _ (hu t ht) i
        have h' : HasDerivAt (fun u => f (Function.update (walk k) i u))
            (d i (Function.update (walk k) i t)) t := by
          simpa only [Function.update_self, Function.update_idem] using h
        exact h'.hasDerivWithinAt)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hb _ (hu t ht) i)
      (convex_Icc (lo i) (hi i)) (hq i) (hp i)
    have hm' : |f (walk k) - f (walk (k+1))| ≤ M * |p i - q i| := by
      have hself : Function.update (walk k) i (p i) = walk k := by
        rw [← hat, Function.update_eq_self]
      simpa only [Real.norm_eq_abs, hself, hup] using hm
    have hi' : |p i - q i| ≤ ‖p-q‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (p-q) i
    exact hm'.trans (mul_le_mul_of_nonneg_left hi' hM)
  have hsum (k : ℕ) (hk : k ≤ n) : |f (walk 0) - f (walk k)| ≤ k * M * ‖p-q‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hprev := ih (by omega)
        have hnext := hstep k (by omega)
        have htri := _root_.abs_sub_le (f (walk 0)) (f (walk k)) (f (walk (k+1)))
        push_cast
        linarith
  have h0 : walk 0 = p := by funext i; simp [walk]
  have hn : walk n = q := by funext i; simp [walk, i.isLt]
  simpa only [h0, hn] using hsum n le_rfl

end DiskCovering.Exact.Root.BoxCoordinateMeanValue
