module

public import DiskCovering.N29.Lower.B15.ClusterExit
public import DiskCovering.N29.Lower.Classification.IntegerRadianBounds
meta import DiskCovering.N29.Lower.Classification.IntegerRadianBounds
meta import DiskCovering.N29.Lower.B15.ClusterExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.AnnularPrice
open DiskCovering.N29.Lower.Classification.AnnularPrice (Price base cost dl du leaf pl propose pu run sl su turnStop valid zl zu)

open Exact.Interval Geometry.Circle.HarmonicCapTree Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot

private structure RadialInput where
  box : Bounds
  upper : ℚ
  checked : Bool

private structure TurnInput where
  box : Bounds
  lowSq : ℚ
  highSq : ℚ
  sinTail : ℚ

@[noinline] private def radialInput (V : Bounds) : RadialInput :=
  let a := angleRow V q
  ⟨V, a.upper, a.check V q⟩

@[noinline] private def turnInput (T : Bounds) : TurnInput :=
  ⟨T, (sl T)^2, (su T)^2, (Exact.Interval.RationalTrig.sinRadianBounds T.hi).1 - T.hi⟩

@[noinline] private def leafWith (c : Price) (a b : RadialInput) (t : TurnInput) : Bool :=
  let V := a.box
  let W := b.box
  let T := t.box
  decide (0 ≤ V.lo ∧ 0 ≤ W.lo ∧ 0 ≤ T.lo ∧ T.hi ≤ 1 ∧ 0 ≤ c.rate) &&
    ((decide (a.upper + b.upper < T.lo) && (a.checked && b.checked)) ||
      (let p := pl V W
       let lo := (dl V W)^2 + 4*p*t.lowSq
       decide (4 < lo) ||
         (let hi := (du V W)^2 + 4*pu V W*t.highSq
          let band := propose lo hi
          let gain := (scaleBounds T (p/2-c.slope)).lo + (p/2)*t.sinTail
          decide (cost c.rate band + c.intercept ≤ gain) && valid band)))

private theorem combineChecks (a b c d e : Bool) :
    ((b && a) || (c || (d && e))) = (((a && b) || c) || (e && d)) := by
  rw [Bool.and_comm b a, ← Bool.or_assoc, Bool.and_comm d e]

private theorem leafWith_eq (c : Price) (V W T : Bounds) :
    leafWith c (radialInput V) (radialInput W) (turnInput T) = leaf c V W T := by
  dsimp only [leafWith, radialInput, turnInput, leaf, turnStop, zl, zu, base]
  rw [combineChecks]
  rfl

private theorem radialInput_box (V : Bounds) : (radialInput V).box = V := rfl

private theorem turnInput_box (T : Bounds) : (turnInput T).box = T := rfl


/-- A dyadic axis is shared by every box that uses the same subinterval.
The runtime stores each requested child for the rest of the traversal. -/
private inductive Axis (α : Type) where
  | terminal (input : α)
  | split (input : α) (left right : Thunk (Axis α))

private def Axis.input {α : Type} : Axis α → α
  | .terminal a | .split a _ _ => a

private def Axis.left {α : Type} : Axis α → Axis α
  | .terminal a => .terminal a
  | .split _ a _ => a.get

private def Axis.right {α : Type} : Axis α → Axis α
  | .terminal a => .terminal a
  | .split _ _ b => b.get

private def axis {α : Type} (make : Bounds → α) (V : Bounds) : Nat → Axis α
  | 0 => .terminal (make V)
  | n+1 => .split (make V)
      ⟨fun _ => axis make (leftHalf V) n⟩
      ⟨fun _ => axis make (rightHalf V) n⟩

private theorem axisInput {α : Type} (make : Bounds → α) (V : Bounds) (n : Nat) :
    (axis make V n).input = make V := by cases n <;> rfl

private theorem axisLeft {α : Type} (make : Bounds → α) (V : Bounds) (n : Nat) :
    (axis make V (n+1)).left = axis make (leftHalf V) n := rfl

private theorem axisRight {α : Type} (make : Bounds → α) (V : Bounds) (n : Nat) :
    (axis make V (n+1)).right = axis make (rightHalf V) n := rfl

private def runTree (c : Price) (a b : Axis RadialInput) (t : Axis TurnInput) : ℕ → Bool
  | 0 => leafWith c a.input b.input t.input
  | k+1 =>
    let V := a.input.box
    let W := b.input.box
    let T := t.input.box
    leafWith c a.input b.input t.input ||
      if 2*(T.hi-T.lo) ≥ max (V.hi-V.lo) (W.hi-W.lo) then
        runTree c a b t.left k && runTree c a b t.right k
      else if V.hi-V.lo ≥ W.hi-W.lo then
        runTree c a.left b t k && runTree c a.right b t k
      else
        runTree c a b.left t k && runTree c a b.right t k

private theorem runTree_eq (c : Price) (V W T : Bounds) (k nv nw nt : Nat)
    (v : k ≤ nv) (w : k ≤ nw) (t : k ≤ nt) :
    runTree c (axis radialInput V nv) (axis radialInput W nw) (axis turnInput T nt) k =
      run c V W T k := by
  induction k generalizing V W T nv nw nt with
  | zero => simp only [runTree, run, axisInput, leafWith_eq]
  | succ k ih =>
    obtain ⟨nv, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nv ≠ 0)
    obtain ⟨nw, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nw ≠ 0)
    obtain ⟨nt, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nt ≠ 0)
    simp only [runTree, run, axisInput, axisLeft, axisRight, leafWith_eq, radialInput_box, turnInput_box]
    have vn : k ≤ nv := by omega
    have wn : k ≤ nw := by omega
    have tn : k ≤ nt := by omega
    have vs := vn.trans (Nat.le_succ nv)
    have ws := wn.trans (Nat.le_succ nw)
    have ts := tn.trans (Nat.le_succ nt)
    rw [ih V W (leftHalf T) _ _ _ vs ws tn, ih V W (rightHalf T) _ _ _ vs ws tn,
      ih (leftHalf V) W T _ _ _ vn ws ts, ih (rightHalf V) W T _ _ _ vn ws ts,
      ih V (leftHalf W) T _ _ _ vs wn ts, ih V (rightHalf W) T _ _ _ vs wn ts]

private def runTreeFast (c : Price) (V W T : Bounds) (k : Nat) : Bool :=
  runTree c (axis radialInput V k) (axis radialInput W k) (axis turnInput T k) k

private theorem runTreeFast_eq (c : Price) (V W T : Bounds) (k : Nat) :
    runTreeFast c V W T k = run c V W T k := runTree_eq c V W T k k k k le_rfl le_rfl le_rfl

private def child (right : Bool) (V W T : Bounds) : Bounds × Bounds × Bounds :=
  let half := if right then rightHalf else leftHalf
  if 2*(T.hi-T.lo) ≥ max (V.hi-V.lo) (W.hi-W.lo) then (V, W, half T)
  else if V.hi-V.lo ≥ W.hi-W.lo then (half V, W, T)
  else (V, half W, T)

private theorem run_step (c : Price) (V W T : Bounds) (fuel : ℕ) :
    run c V W T (fuel+1) = (leaf c V W T ||
      ((let (v,w,t) := child false V W T; run c v w t fuel) &&
       (let (v,w,t) := child true V W T; run c v w t fuel))) := by
  rw [run]
  by_cases turn : 2*(T.hi-T.lo) ≥ max (V.hi-V.lo) (W.hi-W.lo)
  · simp only [child, ite_eq_left turn, Bool.false_eq_true, ite_false, ite_true]
  · by_cases radial : V.hi-V.lo ≥ W.hi-W.lo
    · simp only [child, ite_eq_right turn, ite_eq_left radial, Bool.false_eq_true, ite_false, ite_true]
    · simp only [child, ite_eq_right turn, ite_eq_right radial, Bool.false_eq_true, ite_false, ite_true]

@[no_expose] def prefixCheck (c : Price) (V W T : Bounds) (code : ℕ) : ℕ → ℕ → Bool
  | 0, fuel => runTreeFast c V W T fuel
  | _+1, 0 => leaf c V W T
  | digits+1, fuel+1 => leaf c V W T ||
      let (v,w,t) := child (decide (code%2 = 1)) V W T
      prefixCheck c v w t (code/2) digits fuel

theorem prefixCheck_iff (c : Price) (V W T : Bounds) (digits fuel : ℕ) :
    run c V W T fuel = true ↔
      ∀ code : Fin (2^digits), prefixCheck c V W T code.val digits fuel = true := by
  induction digits generalizing V W T fuel with
  | zero => simp only [prefixCheck, runTreeFast_eq, pow_zero]; exact ⟨fun yes _ => yes, fun yes => yes 0⟩
  | succ d ih =>
    cases fuel with
    | zero => simp only [prefixCheck, run]; exact ⟨fun yes _ => yes, fun yes => yes 0⟩
    | succ fuel =>
      rw [run_step]
      by_cases paid : leaf c V W T = true
      · simp [prefixCheck, paid]
      have unpaid := Bool.eq_false_iff.mpr paid
      simp only [prefixCheck, unpaid, Bool.false_or, Bool.and_eq_true]
      constructor
      · intro good code
        have below : code.val/2 < 2^d := by
          have h : code.val < 2^d*2 := by simpa only [Nat.pow_succ] using code.isLt
          omega
        by_cases odd : code.val%2 = 1
        · simp only [decide_eq_true odd]
          rcases e : child true V W T with ⟨v,w,t⟩
          exact (ih v w t fuel).mp (by simpa only [e] using good.2) ⟨code.val/2,below⟩
        · simp only [decide_eq_false odd]
          rcases e : child false V W T with ⟨v,w,t⟩
          exact (ih v w t fuel).mp (by simpa only [e] using good.1) ⟨code.val/2,below⟩
      · intro good
        have sub (b : Bool) : let (v,w,t) := child b V W T; run c v w t fuel = true := by
          rcases e : child b V W T with ⟨v,w,t⟩
          apply (ih v w t fuel).mpr
          intro code
          have small := code.isLt
          cases b
          · have bound : 2*code.val < 2^(d+1) := by simpa only [Nat.pow_succ] using (show _ < 2^d*2 by omega)
            have ok := good ⟨2*code.val,bound⟩
            have modTwo : 2*code.val%2 ≠ 1 := by omega
            have divTwo : 2*code.val/2 = code.val := by omega
            simpa only [decide_eq_false modTwo, divTwo, e] using ok
          · have bound : 2*code.val+1 < 2^(d+1) := by simpa only [Nat.pow_succ] using (show _ < 2^d*2 by omega)
            have ok := good ⟨2*code.val+1,bound⟩
            have modTwo : (2*code.val+1)%2 = 1 := by omega
            have divTwo : (2*code.val+1)/2 = code.val := by omega
            simpa only [decide_eq_true modTwo, divTwo, e] using ok
        exact ⟨sub false, sub true⟩

end DiskCovering.N29.Lower.B15.Classification.AnnularPrice
