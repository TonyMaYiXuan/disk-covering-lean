module

public import DiskCovering.N29.Lower.B15.Bridge.WordRods

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim arcTurnCap cycleNext positiveOwners)
open Residual.Bridge.Receiver.BridgeLeaf (steps turnLimit liftDiff)
open scoped Classical BigOperators
noncomputable section
abbrev I := Slot
abbrev S := Small
abbrev Site := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.Site
abbrev Rows := Finset (Finset Site)
abbrev inner := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.inner
abbrev outer := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.outer
def next15 (i : I) := i+1
def edge (F : Rows) (x y : Site) : Prop := ∃ f : ↥F,x∈f.val ∧ y∈f.val
instance (F : Rows) (x y : Site) : Decidable (edge F x y) := by unfold edge; infer_instance

/-- The source guard records which physical owner supplies the first leg
of each of the two original short rods. -/
inductive Guard where
  | forward | backward
  | rod (wide : Bool) (x y : S) (a b : I)
  deriving DecidableEq, Repr

def CanSee (F : Rows) (x : S) (a t : I) := edge F (inner x) (outer a) ∧ (a=t ∨ next15 a=t)
instance (F : Rows) (x : S) (a t : I) : Decidable (CanSee F x a t) := by unfold CanSee; infer_instance

def Admissible (F : Rows) (i j : I) : Guard→Prop
  | .forward => j=next15 i
  | .backward => i=next15 j
  | .rod w x y a b =>
    CanSee F x a i ∧ CanSee F y b j ∧
    (if w then x≠y ∧ edge F (inner x) (inner y) else x=y) ∧
    (steps i j:ℚ)*arcTurnCap<1-turnLimit w

instance (F : Rows) (i j : I) (g : Guard) : Decidable (Admissible F i j g) := by
  cases g <;> unfold Admissible <;> infer_instance

def wrap (i j : I) : ℚ := if j.val< i.val then 1 else 0

def cost (i j : I) : Guard→ℚ
  | .forward => arcTurnCap-wrap i j
  | .backward => wrap j i
  | .rod w _ _ _ _ => turnLimit w-wrap i j


variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=15}
theorem castStep {b : ℕ} (h : 15=b) (i j : I) : steps (finCongr h i) (finCongr h j)=steps i j := by subst b; rfl
theorem castNext {b : ℕ} (h : 15=b) (i : I) : cycleNext (finCongr h i)=finCongr h (next15 i) := by
  subst b
  exact (by decide : ∀ i : I,cycleNext i=next15 i) i


def turn (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) (i : I) : ℝ :=
  (D.turns (finCongr hb.symm i).castSucc).val

theorem delta (i j : I) :
    liftDiff D.turns (finCongr hb.symm i) (finCongr hb.symm j)=turn D hb j-turn D hb i+(wrap i j:ℝ) := by
  by_cases lt : j.val< i.val <;> simp [liftDiff,turn,wrap,lt]

theorem nonnegative (i j : I) :
    0≤turn D hb j-turn D hb i+(wrap i j:ℝ) := by
  let e := finCongr hb.symm
  change 0≤(D.turns (e j).castSucc).val-(D.turns (e i).castSucc).val+(wrap i j:ℝ)
  by_cases h : j.val< i.val
  · have first := D.arcs.turns_strict.monotone (Fin.zero_le (e j).castSucc)
    have last := D.arcs.turns_strict.monotone (Fin.le_last (e i).castSucc)
    have close := D.arcs.closed_arcs.1
    simp only [wrap,ite_eq_left h,Rat.cast_one]
    linarith only [first,last,close]
  · have ord := D.arcs.turns_strict.monotone (show (e i).castSucc≤(e j).castSucc by change i.val≤j.val; omega)
    simp only [wrap,ite_eq_right h,Rat.cast_zero,add_zero]
    exact sub_nonneg.mpr ord

def Check (m : ℕ) (F : Rows) (visit : Fin m→I) (guards : Fin m→Guard) :=
  (∀ k,Admissible F (visit k) (visit (finRotate m k)) (guards k)) ∧
    (∑ k,cost (visit k) (visit (finRotate m k)) (guards k))<0
instance (m : ℕ) (F : Rows) (visit : Fin m→I) (guards : Fin m→Guard) : Decidable (Check m F visit guards) := by
  unfold Check; infer_instance


end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window
