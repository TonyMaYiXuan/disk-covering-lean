module

public import Mathlib.Tactic

@[expose] public section


/-! A local incidence calculation on three shared labels. Two fixed arms
meet a shell vertex. Every label has incidence zero or two, so the only
possible additional pair edges are the direct route or the route through
the third label. The calculation has no geometry or disk-count premise. -/
namespace DiskCovering.N27.Lower.Exact.ThreeLabelIncidence
open scoped BigOperators
set_option maxHeartbeats 0

def pairs : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
def bit (b : Bool) : ℕ := if b then 1 else 0

def localCount (a b : Fin 3) (row : Fin 3 → Bool) (d : Fin 3) : ℕ :=
  (if a=d then 1 else 0)+(if b=d then 1 else 0)+
    ∑ p, if (pairs p).1=d ∨ (pairs p).2=d then bit (row p) else 0

def LocalValid (a b : Fin 3) (row : Fin 3 → Bool) : Prop :=
  ∀ d, localCount a b row d=0 ∨ localCount a b row d=2

instance (a b : Fin 3) (row : Fin 3 → Bool) : Decidable (LocalValid a b row) := by
  unfold LocalValid
  infer_instance

def pattern (a b : Fin 3) (via : Bool) (p : Fin 3) : Bool :=
  if a=b then false else
    if via then decide (¬ (((pairs p).1=a ∧ (pairs p).2=b) ∨
      ((pairs p).1=b ∧ (pairs p).2=a)))
    else decide (((pairs p).1=a ∧ (pairs p).2=b) ∨
      ((pairs p).1=b ∧ (pairs p).2=a))

def checkLocal : Bool := decide (∀ a b : Fin 3, ∀ row : Fin 3 → Bool,
  LocalValid a b row → ∃ via : Bool, row=pattern a b via)

theorem local_checked : checkLocal=true := by native_decide

theorem local_complete (a b : Fin 3) (row : Fin 3 → Bool)
    (h : LocalValid a b row) : ∃ via : Bool, row=pattern a b via :=
  (of_decide_eq_true local_checked) a b row h

end DiskCovering.N27.Lower.Exact.ThreeLabelIncidence
