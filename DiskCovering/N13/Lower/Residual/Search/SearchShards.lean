module

public import Mathlib.Tactic

@[expose] public section

/-! Cut a finite search into individually checkable prefixes. The conjunction
over the frontier gives exactly the result of the original search. -/

namespace DiskCovering.N13.Lower.Residual.Search.SearchShards

def frontier {α : Type} (keep : α → Bool) (children : α → List α) :
    Nat → Nat → α → List (Nat × α)
  | 0, fuel, p => [(fuel, p)]
  | _ + 1, 0, p => [(0, p)]
  | depth + 1, fuel + 1, p =>
    if keep p then (children p).flatMap (frontier keep children depth fuel) else []

theorem frontier_all {α : Type} (keep : α → Bool) (children : α → List α)
    (check : Nat → α → Bool)
    (step : ∀ fuel p, check (fuel + 1) p =
      if keep p then (children p).all (check fuel) else true)
    (depth fuel : Nat) (p : α) :
    (frontier keep children depth fuel p).all (fun node => check node.1 node.2) =
      check fuel p := by
  induction depth generalizing fuel p with
  | zero => simp [frontier]
  | succ depth ih =>
    cases fuel with
    | zero => simp [frontier]
    | succ fuel =>
      rw [frontier, step]
      split
      · simp only [List.all_flatMap, ih]
      · rfl

/-- A batch covers a consecutive part of the frontier. An absent width takes
the remainder. Each batch evaluates only its own subtree checks. -/
def checkBatch {α : Type} (work : List α) (check : α → Bool)
    (offset : Nat) (width : Option Nat) : Bool :=
  let suffix := work.drop offset
  let batch := match width with
    | some n => suffix.take n
    | none => suffix
  batch.all check

theorem checkBatch_split {α : Type} (work : List α) (check : α → Bool)
    (offset width : Nat) :
    checkBatch work check offset none =
      (checkBatch work check offset (some width) &&
        checkBatch work check (offset + width) none) := by
  unfold checkBatch
  rw [← List.drop_drop (i := width) (j := offset), ← List.all_append, List.take_append_drop]

end DiskCovering.N13.Lower.Residual.Search.SearchShards
