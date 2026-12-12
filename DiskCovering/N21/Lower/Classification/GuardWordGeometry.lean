module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! Exact finite cyclic-prefix facts on all five actual step domains.
Zero steps retain their identical physical owner; closing steps use the
same original total owner count, including the seam. -/

namespace DiskCovering.N21.Lower.Classification.GuardWordGeometry

open scoped BigOperators

def mark {k : ℕ} (B : ℕ) (hB : 0<B) (s : Fin k → ℕ) (i : Fin k) : Fin B :=
  ⟨(∑ h : Fin k, if 0 < h.val ∧ h.val ≤ i.val then s h else 0)%B,Nat.mod_lt _ hB⟩

def positiveCount {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  (Finset.univ.filter (fun i=>0<s i)).card

def Properties {k : ℕ} [NeZero k] (B : ℕ) (hB : 0<B) (s : Fin k → ℕ) : Prop :=
  (Finset.univ.image (mark B hB s)).card=positiveCount s ∧
    ∀ i : Fin k, (mark B hB s (i-1)=mark B hB s i ↔ s i=0)

instance {k : ℕ} [NeZero k] (B : ℕ) (hB : 0<B) (s : Fin k → ℕ) :
    Decidable (Properties B hB s) := by
  unfold Properties
  infer_instance

def check (k bound B : ℕ) [NeZero k] (hB : 0<B) : Bool :=
  decide (∀ w : Fin k → Fin bound, (∑ i,(w i).val)=B →
    Properties B hB (fun i=>(w i).val))

theorem check_sound {k bound B : ℕ} [NeZero k] (hB : 0<B)
    (hc : check k bound B hB=true) (s : Fin k → ℕ)
    (hrange : ∀ i,s i<bound) (hsum : (∑ i,s i)=B) :
    Properties B hB s := by
  let w : Fin k → Fin bound := fun i=>⟨s i,hrange i⟩
  exact (of_decide_eq_true hc) w hsum

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem b12_check : check 8 3 12 (by decide)=true := by native_decide

theorem b12 (s : Fin 8 → ℕ) (hrange : ∀ i,s i<3)
    (hsum : (∑ i,s i)=12) : Properties 12 (by decide) s :=
  check_sound (by decide) b12_check s hrange hsum

theorem b13_seven_check : check 7 4 13 (by decide)=true := by native_decide

theorem b13_seven (s : Fin 7 → ℕ) (hrange : ∀ i,s i<4)
    (hsum : (∑ i,s i)=13) : Properties 13 (by decide) s :=
  check_sound (by decide) b13_seven_check s hrange hsum

theorem b13_eight_check : check 8 4 13 (by decide)=true := by native_decide

theorem b13_eight (s : Fin 8 → ℕ) (hrange : ∀ i,s i<4)
    (hsum : (∑ i,s i)=13) : Properties 13 (by decide) s :=
  check_sound (by decide) b13_eight_check s hrange hsum

theorem b14_six_check : check 6 5 14 (by decide)=true := by native_decide

theorem b14_six (s : Fin 6 → ℕ) (hrange : ∀ i,s i<5)
    (hsum : (∑ i,s i)=14) : Properties 14 (by decide) s :=
  check_sound (by decide) b14_six_check s hrange hsum

theorem b14_seven_check : check 7 5 14 (by decide)=true := by native_decide

theorem b14_seven (s : Fin 7 → ℕ) (hrange : ∀ i,s i<5)
    (hsum : (∑ i,s i)=14) : Properties 14 (by decide) s :=
  check_sound (by decide) b14_seven_check s hrange hsum

end DiskCovering.N21.Lower.Classification.GuardWordGeometry

