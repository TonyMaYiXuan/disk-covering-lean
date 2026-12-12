module

public import DiskCovering.N29.Lower.B15.K11.WalletLedger
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B15.K11.WalletLedger
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet
open DiskCovering.Exact.Certificate.CompactStream DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section

private theorem scalar_eval (z : Node → Point) (q : ℚ) (xs : Form) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (multiply q xs) = (q : ℝ) * DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z xs := by
  induction xs with
  | nil => simp [multiply, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  | cons a xs ih => obtain ⟨k, v⟩ := a; simp only [multiply, List.map_cons, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval] at ih ⊢; rw [ih]; push_cast; ring

theorem accounting {p : Plan} {c : Row} (pos : 0 < p.coins.sum) (h : equalForms p c) (z : Node → Point) :
    value z (weighted p) = (p.coins.sum : ℝ) * DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z c.paid := by
  dsimp [equalForms] at h
  rw [h, paidOf, scalar_eval, DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.hermitian_sound]
  have hp : (p.coins.sum : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  field_simp [hp]

theorem accounting_at {b : Page} {ps : List Plan} {cs : List Row} (source : ledger b = some ps)
    (stored : readPage (payload b) b = some cs)
    {j : Nat} {p : Plan} {c : Row} (hp : ps[j]? = some p) (hc : cs[j]? = some c) :
    compatible p c ∧ equalForms p c := by
  have hcompat := readPage_compatible source stored hp hc
  have hcert := certified b
  dsimp [verifyPlans] at hcert
  rw [source] at hcert
  obtain ⟨_, hvalid⟩ := Bool.and_eq_true_iff.mp hcert
  have hpValid : planValid p := of_decide_eq_true (List.all_eq_true.mp hvalid p (List.mem_of_getElem? hp))
  exact ⟨⟨hcompat.1, hcompat.2.1, hcompat.2.2.1, hpValid.1, hpValid.2.1, hpValid.2.2.1, hpValid.2.2.2.1, hpValid.2.2.2.2.1, hpValid.2.2.2.2.2.1, hpValid.2.2.2.2.2.2⟩, hcompat.2.2.2⟩

theorem budget {p : Plan} {c : Row} (shape : compatible p c) (equal : equalForms p c)
    {r : ℝ} (z : Node → Point) (bounds : ∀ f ∈ menu p, value z (terms p f) ≤ (cap p f : ℝ) * r ^ 2) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z c.paid ≤ r ^ 2 := by
  obtain ⟨_, _, _, number, positive, rates, _, _, _, _⟩ := shape
  have one (f) (hf : f ∈ menu p) (w : Nat) :
      value z (weight ((w : ℚ) / cap p f) (terms p f)) ≤ (w : ℝ) * r ^ 2 := by
    have cp : (0 : ℝ) < cap p f := by exact_mod_cast rates f hf
    rw [value_weight]; push_cast
    calc
      _ ≤ ((w : ℝ) / (cap p f : ℝ)) * ((cap p f : ℝ) * r ^ 2) := mul_le_mul_of_nonneg_left (bounds _ hf) (by positivity)
      _ = _ := by field_simp [cp.ne']
  have sum {xs : List (Fee × Nat)} (inside : ∀ u ∈ xs, u.1 ∈ menu p) :
      value z (xs.flatMap (fun (f, w) => weight ((w : ℚ) / cap p f) (terms p f))) ≤ ((xs.map Prod.snd).sum : ℝ) * r ^ 2 := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      obtain ⟨f, w⟩ := u
      have lower := ih (fun v hv => inside v (List.mem_cons_of_mem _ hv))
      simp only [List.flatMap_cons, value_append, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
      exact add_le_add (one f (inside (f, w) (by simp)) w) lower
  have result := sum (xs := charges p) (fun u hu => List.of_mem_zip hu |>.1)
  have coins : (charges p).map Prod.snd = p.coins := List.map_snd_zip number.le
  change value z (weighted p) ≤ ((charges p).map Prod.snd).sum * r ^ 2 at result
  rw [coins, accounting positive equal] at result
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast positive : (0 : ℝ) < p.coins.sum)).mp result

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet
