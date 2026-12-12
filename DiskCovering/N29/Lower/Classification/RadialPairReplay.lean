module

public import DiskCovering.N29.Lower.Classification.TenInnerReplay
public import Std.Data.HashMap.Lemmas

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.RadialPairReplay

open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCapTree

/-- Both interval trees keep their own empty-box test and split rule. -/
def runWith (empty splitRadial test : Bounds → Bounds → Bool) (T S : Bounds) : Nat → Bool
  | 0 => empty T S || test T S
  | k + 1 => (empty T S || test T S) ||
    (if splitRadial T S then
       runWith empty splitRadial test (leftHalf T) S k && runWith empty splitRadial test (rightHalf T) S k
     else runWith empty splitRadial test T (leftHalf S) k && runWith empty splitRadial test T (rightHalf S) k)

abbrev Memo (α : Type) := Std.HashMap (ℚ × ℚ) α

def endpoints (T : Bounds) : ℚ × ℚ := (T.lo, T.hi)

private def Valid {α : Type} (f : Bounds → α) (m : Memo α) : Prop :=
  ∀ T a, m[endpoints T]? = some a → a = f T

def lookup {α : Type} (f : Bounds → α) (m : Memo α) (T : Bounds) : α × Memo α :=
  match m[endpoints T]? with
  | some a => (a, m)
  | none =>
    let a := f T
    (a, m.insert (endpoints T) a)

private theorem lookup_spec {α : Type} (f : Bounds → α) (m : Memo α) (T : Bounds) (valid : Valid f m) :
    (lookup f m T).1 = f T ∧ Valid f (lookup f m T).2 := by
  cases found : m[endpoints T]? with
  | some a => simpa only [lookup, found] using And.intro (valid T a found) valid
  | none =>
    refine ⟨by simp [lookup, found], ?_⟩
    intro U a
    simp only [lookup, found, Std.HashMap.getElem?_insert]
    split
    · rename_i same
      have h : endpoints T = endpoints U := eq_of_beq same
      have eq : T = U := by cases T; cases U; simpa [endpoints] using h
      subst U
      exact fun ha => (Option.some.inj ha).symm
    · exact valid U a

section

variable {α β : Type} (empty splitRadial : Bounds → Bounds → Bool)
  (radial : Bounds → α) (distance : Bounds → β)
  (test : Bounds → Bounds → α → β → Bool)

def early (T S : Bounds) (m : Memo α × Memo β) : Bool × (Memo α × Memo β) :=
  if empty T S then (true, m)
  else
    let f := lookup radial m.1 T
    let d := lookup distance m.2 S
    (test T S f.1 d.1, (f.2, d.2))

private theorem early_spec (T S : Bounds) (m : Memo α × Memo β)
    (valid : Valid radial m.1 ∧ Valid distance m.2) :
    (early empty radial distance test T S m).1 = (empty T S || test T S (radial T) (distance S)) ∧
      Valid radial (early empty radial distance test T S m).2.1 ∧
      Valid distance (early empty radial distance test T S m).2.2 := by
  cases h : empty T S with
  | true => simpa [early, h] using valid
  | false =>
    obtain ⟨hf, vf⟩ := lookup_spec radial m.1 T valid.1
    obtain ⟨hd, vd⟩ := lookup_spec distance m.2 S valid.2
    simpa [early, h, hf, hd] using And.intro vf vd

def replay (T S : Bounds) (m : Memo α × Memo β) : Nat → Bool × (Memo α × Memo β)
  | 0 => early empty radial distance test T S m
  | k + 1 =>
    let (ok, m) := early empty radial distance test T S m
    if ok then (true, m)
    else
      let split := splitRadial T S
      let (lo, m) := if split then replay (leftHalf T) S m k else replay T (leftHalf S) m k
      if lo then
        if split then replay (rightHalf T) S m k else replay T (rightHalf S) m k
      else (false, m)

private theorem replay_spec (fuel : Nat) (T S : Bounds) (m : Memo α × Memo β)
    (valid : Valid radial m.1 ∧ Valid distance m.2) :
    (replay empty splitRadial radial distance test T S m fuel).1 =
      runWith empty splitRadial (fun T S => test T S (radial T) (distance S)) T S fuel ∧
      Valid radial (replay empty splitRadial radial distance test T S m fuel).2.1 ∧
      Valid distance (replay empty splitRadial radial distance test T S m fuel).2.2 := by
  induction fuel generalizing T S m with
  | zero => exact early_spec empty radial distance test T S m valid
  | succ k ih =>
    obtain ⟨he, ve⟩ := early_spec empty radial distance test T S m valid
    let next := (early empty radial distance test T S m).2
    by_cases first : (early empty radial distance test T S m).1 = true
    · have hit := he.symm.trans first
      simpa [replay, runWith, first, hit] using ve
    · have miss := Bool.eq_false_iff.mpr first
      have miss' := he.symm.trans miss
      cases split : splitRadial T S with
      | true =>
        obtain ⟨hl, vl⟩ := ih (leftHalf T) S next ve
        by_cases left : (replay empty splitRadial radial distance test (leftHalf T) S next k).1 = true
        · have hit := hl.symm.trans left
          simpa [replay, runWith, next, miss, miss', split, left, hit] using ih (rightHalf T) S _ vl
        · have fail := Bool.eq_false_iff.mpr left
          simpa [replay, runWith, next, miss, miss', split, fail, hl.symm.trans fail] using vl
      | false =>
        obtain ⟨hl, vl⟩ := ih T (leftHalf S) next ve
        by_cases left : (replay empty splitRadial radial distance test T (leftHalf S) next k).1 = true
        · have hit := hl.symm.trans left
          simpa [replay, runWith, next, miss, miss', split, left, hit] using ih T (rightHalf S) _ vl
        · have fail := Bool.eq_false_iff.mpr left
          simpa [replay, runWith, next, miss, miss', split, fail, hl.symm.trans fail] using vl

/-- Share only each axis's interval data. The coupled inequalities are evaluated
on each rectangle reached by the same subdivision. -/
def cachedWith (T S : Bounds) (fuel : Nat) : Bool := (replay empty splitRadial radial distance test T S (∅, ∅) fuel).1

theorem runWith_eq_cached : runWith empty splitRadial (fun T S => test T S (radial T) (distance S)) =
    cachedWith empty splitRadial radial distance test := by
  funext T S fuel
  exact (replay_spec empty splitRadial radial distance test fuel T S (∅, ∅) (by simp [Valid])).1.symm

end

def outside (T S : Bounds) : Bool := decide (outsideBand T S)
def radialWider (T S : Bounds) : Bool := decide (S.hi - S.lo ≤ T.hi - T.lo)

abbrev run := runWith outside radialWider
abbrev cached {α β : Type} := @cachedWith α β outside radialWider

theorem run_eq_cached {α β : Type} (radial : Bounds → α) (distance : Bounds → β)
    (test : Bounds → Bounds → α → β → Bool) :
    run (fun T S => test T S (radial T) (distance S)) = cached radial distance test :=
  runWith_eq_cached outside radialWider radial distance test

end DiskCovering.N29.Lower.Classification.RadialPairReplay
