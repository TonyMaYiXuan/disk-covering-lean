module

public import DiskCovering.N24.Lower.B15.Radial.DirectElevation
public import DiskCovering.Exact.Root.BoundedCompositions

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.CountEnvelope
open Exact.Root.BoundedCompositions
open scoped BigOperators
variable {ports : ℕ}

def counts {d : ℕ} (v : Fin d → Fin ports) (p : Fin ports) : ℕ :=
  ∑ j, if v j = p then 1 else 0

def remove (w : Fin ports → ℕ) (p q : Fin ports) := w q - (if p=q then 1 else 0)

def stepCheck (lower : ℕ → (Fin ports → ℕ) → ℤ) (d : ℕ) (w : Fin ports → ℕ) : Bool :=
  decide (((d+1:ℕ):ℤ)*lower (d+1) w ≤
    ∑ p, (w p:ℤ)*lower d (remove w p))

private theorem admissible {d : ℕ} (v : Fin d → Fin ports) :
    counts v ∈ words d ports d := by
  apply (mem_words _ _ _ _).mpr
  constructor
  · intro p
    calc counts v p ≤ ∑ _j : Fin d, 1 :=
           Finset.sum_le_sum (fun j _ => by split <;> decide)
         _ = d := by simp
  · unfold counts
    rw [Finset.sum_comm]
    simp

private theorem delete_counts {d : ℕ} (v : Fin (d+1) → Fin ports) (j : Fin (d+1)) :
    counts (j.removeNth v) = remove (counts v) (v j) := by
  funext p
  unfold counts remove
  dsimp only
  rw [Fin.sum_univ_succAbove (fun k => if v k = p then 1 else 0) j]
  change _ = ((if v j = p then 1 else 0) +
    ∑ k : Fin d, if v (j.succAbove k) = p then 1 else 0) - _
  simp only [Nat.add_sub_cancel_left,Fin.removeNth]
  rfl

private theorem weighted_delete {d : ℕ} (lower : ℕ → (Fin ports → ℕ) → ℤ) (v : Fin (d+1) → Fin ports) :
    (∑ p, ((counts v p):ℤ)*lower d (remove (counts v) p)) =
    ∑ j : Fin (d+1), lower d (counts (j.removeNth v)) := by
  simp_rw [delete_counts]
  unfold counts
  push_cast
  simp only [Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

open Radial.DirectPrice (expect expect_joint expect_const expect_scale expect_sum drop_expect)

theorem positive (lower : ℕ → (Fin ports → ℕ) → ℤ) (depth : ℕ)
    (levels : ∀ k<depth, checkAllWords (6+k) ports (6+k) (stepCheck lower (5+k))=true)
    (terminal : checkAllWords (5+depth) ports (5+depth) (fun w => decide (1≤lower (5+depth) w))=true)
    (x : Fin ports → ℝ) (hx : ∀ p,0≤x p) (h1 : ∑ p,x p=1) :
    1≤expect x (fun v : Fin 5 → Fin ports => (lower 5 (counts v):ℝ)) := by
  have next_le (k : ℕ) (hk : k<depth) (v : Fin (5+k+1) → Fin ports) :
      ((5+k+1:ℕ):ℤ)*lower (5+k+1) (counts v)≤∑ j : Fin (5+k+1),lower (5+k) (counts (j.removeNth v)) := by
    have hs:=(checkAllWords_eq _ _ _ _).mp (levels k hk) (counts v)
      (by simpa only [show 6+k = 5+k+1 by omega] using admissible v)
    exact (of_decide_eq_true hs).trans_eq (weighted_delete lower v)
  let E (k : ℕ) := expect x (fun v : Fin (5+k) → Fin ports =>
    (lower (5+k) (counts v) : ℝ))
  have decreases (k : ℕ) (hk : k < depth) : E (k+1) ≤ E k := by
    let d := 5+k
    have bound (v : Fin (d+1) → Fin ports) :
        ((d+1:ℕ):ℝ)*(lower (d+1) (counts v):ℝ) ≤
          ∑ j : Fin (d+1), (lower d (counts (j.removeNth v)) : ℝ) := by
      exact_mod_cast next_le k hk v
    have h := expect_joint x hx bound
    rw [expect_scale,expect_sum] at h
    have avg (j : Fin (d+1)) : expect x (fun v : Fin (d+1) → Fin ports =>
        (lower d (counts (j.removeNth v)) : ℝ)) = E k :=
      drop_expect (d := d) x h1 j (fun v => (lower d (counts v) : ℝ))
    simp only [avg] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact le_of_mul_le_mul_left h (by positivity)
  have chain (k : ℕ) (hk : k ≤ depth) : E k ≤ E 0 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (decreases k (by omega)).trans (ih (by omega))
  have pos (v : Fin (5+depth) → Fin ports) : (1:ℝ) ≤ lower (5+depth) (counts v) := by
    have h : (1 : ℤ) ≤ lower (5+depth) (counts v) :=
      of_decide_eq_true ((checkAllWords_eq _ _ _ _).mp terminal (counts v) (admissible v))
    exact_mod_cast h
  have htop := expect_joint x hx pos
  rw [expect_const x h1] at htop
  exact htop.trans (chain _ le_rfl)

end DiskCovering.N24.Lower.B15.Circle.CountEnvelope
