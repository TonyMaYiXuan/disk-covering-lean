module

public import DiskCovering.N20.Lower.Residual.Domain

@[expose] public section

/-!
Flat angle-tree replay.  Missing nodes and exhausted fuel reject.  This
proves whole-domain coverage, including equality at a split, and does not
replace a source tree by a list of sampled leaf boxes.

DUAL and LOCAL are separate pure checkers.  Their soundness hypotheses are
the precise semantic interfaces to the force theorem and candidate isolation;
the tree itself supplies all tightening and branch-coverage arguments.
-/

namespace DiskCovering.N20.Lower.Residual.Forest

inductive Node (n : ℕ) (Dual Local : Type) where
  | dual (data : Dual)
  | localLeaf (data : Local)
  | empty
  | split (axis : Fin n) (mid : ℚ) (left right : ℕ)

def checkAt {n : ℕ} {Dual Local : Type}
    (nodes : Array (Node n Dual Local)) (M : DifferenceBounds n)
    (dualCheck : Dual → AngleBox n → Bool)
    (localCheck : Local → AngleBox n → Bool)
    (fuel index : ℕ) (incoming : AngleBox n) : Bool :=
  match fuel with
  | 0 => false
  | fuel+1 =>
    match nodes[index]? with
    | none => false
    | some node =>
      let b := (Vector.ofFn (tighten M incoming)).get
      match node with
      | .dual data => dualCheck data b
      | .localLeaf data => localCheck data b
      | .empty => emptyCheck b
      | .split axis mid left right =>
        decide ((b axis).lo < mid ∧ mid < (b axis).hi ∧
          index < left ∧ index < right ∧ left ≠ right) &&
        checkAt nodes M dualCheck localCheck fuel left (leftBox b axis mid) &&
        checkAt nodes M dualCheck localCheck fuel right (rightBox b axis mid)

def treeCheck {n : ℕ} {Dual Local : Type}
    (nodes : Array (Node n Dual Local)) (M : DifferenceBounds n)
    (dualCheck : Dual → AngleBox n → Bool)
    (localCheck : Local → AngleBox n → Bool) : Bool :=
  checkAt nodes M dualCheck localCheck (nodes.size+1) 0 (rootBox M)

theorem checkAt_sound {n : ℕ} {Dual Local : Type}
    (nodes : Array (Node n Dual Local)) (M : DifferenceBounds n)
    (dualCheck : Dual → AngleBox n → Bool)
    (localCheck : Local → AngleBox n → Bool)
    (P : (Fin n → ℝ) → Prop)
    (dualSound : ∀ d b u, dualCheck d b = true → P u → InBox b u → False)
    (localSound : ∀ d b u, localCheck d b = true → P u → InBox b u → False)
    (fuel index : ℕ) (b : AngleBox n) (u : Fin n → ℝ)
    (hc : checkAt nodes M dualCheck localCheck fuel index b = true)
    (hP : P u) (hb : InBox b u) (hM : InDifference M u) : False := by
  induction fuel generalizing index b with
  | zero => simp [checkAt] at hc
  | succ fuel ih =>
    have ht : InBox (tighten M b) u := tighten_mem hb hM
    cases hn : nodes[index]? with
    | none => simp [checkAt, hn] at hc
    | some node =>
      cases node with
      | dual d =>
        exact dualSound d (tighten M b) u (by simpa [checkAt, hn, Exact.Certificate.FiniteTable.vector_get_ofFn] using hc) hP ht
      | localLeaf d =>
        exact localSound d (tighten M b) u (by simpa [checkAt, hn, Exact.Certificate.FiniteTable.vector_get_ofFn] using hc) hP ht
      | empty =>
        exact emptyCheck_sound (by simpa [checkAt, hn, Exact.Certificate.FiniteTable.vector_get_ofFn] using hc) ht
      | split axis mid left right =>
        have hs :
            decide (((tighten M b) axis).lo < mid ∧
              mid < ((tighten M b) axis).hi ∧
              index < left ∧ index < right ∧ left ≠ right) = true ∧
            checkAt nodes M dualCheck localCheck fuel left
              (leftBox (tighten M b) axis mid) = true ∧
            checkAt nodes M dualCheck localCheck fuel right
              (rightBox (tighten M b) axis mid) = true := by
          simpa only [checkAt, hn, Exact.Certificate.FiniteTable.vector_get_ofFn, Bool.and_eq_true, and_assoc] using hc
        rcases split_covers axis mid ht with hl | hr
        · exact ih left (leftBox (tighten M b) axis mid) hs.2.1 hl
        · exact ih right (rightBox (tighten M b) axis mid) hs.2.2 hr

theorem treeCheck_sound {n : ℕ} {Dual Local : Type}
    (nodes : Array (Node n Dual Local)) (M : DifferenceBounds n)
    (dualCheck : Dual → AngleBox n → Bool)
    (localCheck : Local → AngleBox n → Bool)
    (P : (Fin n → ℝ) → Prop)
    (dualSound : ∀ d b u, dualCheck d b = true → P u → InBox b u → False)
    (localSound : ∀ d b u, localCheck d b = true → P u → InBox b u → False)
    (hc : treeCheck nodes M dualCheck localCheck = true)
    (u : Fin n → ℝ) (hP : P u) (hM : InDifference M u) : False :=
  checkAt_sound nodes M dualCheck localCheck P dualSound localSound
    (nodes.size+1) 0 (rootBox M) u hc hP (rootBox_mem hM) hM

/-- An unchanged source tree excludes a target angular domain when the target
difference bounds refine the source bounds and every source leaf is checked
with the target's physical work budget.  `P` retains one and the same target
realization throughout the recursion.  The checker may select a distinct
rerouting pivot at each leaf, but may not silently replace the center map. -/
theorem whole_tree_transport {n : ℕ} {Dual Local : Type}
    (nodes : Array (Node n Dual Local))
    (source target : DifferenceBounds n)
    (dualCheck : Dual → AngleBox n → Bool)
    (localCheck : Local → AngleBox n → Bool)
    (P : (Fin n → ℝ) → Prop)
    (dualSound : ∀ d b u, dualCheck d b = true → P u → InBox b u → False)
    (localSound : ∀ d b u, localCheck d b = true → P u → InBox b u → False)
    (hsubset : refinesCheck target source = true)
    (htree : treeCheck nodes source dualCheck localCheck = true)
    (u : Fin n → ℝ) (hP : P u) (hu : InDifference target u) : False :=
  treeCheck_sound nodes source dualCheck localCheck P dualSound localSound htree u hP
    (refinesCheck_sound hsubset hu)

end DiskCovering.N20.Lower.Residual.Forest
