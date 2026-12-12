module

public import DiskCovering.N29.Lower.B16.Sole.ScalarDomain
public import Mathlib.Order.Fin.Basic
meta import DiskCovering.N29.Lower.B16.Sole.ScalarDomain

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving
open Geometry.Basic (length vsub)
open Exact.Interval DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical

def index (k : Kind) (y : ℚ) : Fin 420 :=
  ⟨Nat.findGreatest (fun n=>knot k n≤y) 419,Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩
def ceiling (k : Kind) (y : ℚ) : ℚ :=
  if right k<y then 0 else price k (index k y)

theorem price_steps : ∀ k : Kind,∀ i : Fin 419,price k i.succ≤price k i.castSucc := by
  intro k;cases k <;> native_decide

theorem price_noninc (k : Kind) : Antitone (price k) := Fin.antitone_iff_succ_le.mpr (price_steps k)

theorem ceiling_nonneg (k : Kind) (y : ℚ) : 0≤ceiling k y:=by
  unfold ceiling;split
  · rfl
  · unfold price;positivity

theorem ceiling_noninc (k : Kind) : Antitone (ceiling k):=by
  intro a b h
  by_cases beyond : right k<b
  · rw [ceiling,ite_eq_left beyond];exact ceiling_nonneg k a
  · have small : ¬right k<a:=by linarith
    simp only [ceiling,ite_eq_right beyond,ite_eq_right small]
    exact price_noninc k (Nat.findGreatest_mono_left (fun _ u=>le_trans u h) _)

/-- The part of the two curves not yet evaluated by one of the three
concrete radial targets. Each proposed depth is checked by the same
sound numerical program before its real price can be used. -/
def Remaining : Prop := ∀ (k : Kind) (i : Fin 420),i≠0 → i≠sample →
    (k=.shell → i≠29) → ∃ depth,check k i depth=true

theorem checked (bank : Remaining) (k : Kind) (i : Fin 420) : ∃ depth,check k i depth=true := by
  by_cases base : i=0
  · subst i;cases k
    · exact ⟨_,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.masses.1⟩
    · exact ⟨_,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.masses.2.1⟩
  by_cases hi : i=sample
  · subst i;cases k
    · exact ⟨_,samples.1⟩
    · exact ⟨_,samples.2⟩
  cases k with
  | shell =>
    by_cases selected : i=29
    · subst i;exact ⟨_,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.masses.2.2⟩
    · exact bank .shell i base hi (fun _=>selected)
  | provider => exact bank .provider i base hi (by intro bad;cases bad)

noncomputable section
def place (k : Kind) (y : ℝ) : Fin 420 :=
  ⟨Nat.findGreatest (fun n=>(knot k n:ℝ)≤y) 419,Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩
def bound (k : Kind) (y : ℝ) : ℝ := if (right k:ℝ)<y then 0 else (price k (place k y):ℝ)

theorem cells (k : Kind) {y : ℝ} (lo : (left k:ℝ)≤y) (hi : y≤(right k:ℝ)) :
    Contains (cell k (place k y)) y := by
  let P:=fun i : ℕ=>(knot k i:ℝ)≤y
  let j:=Nat.findGreatest P 419
  have small : j≤419:=Nat.findGreatest_le _
  have l : P j:=Nat.findGreatest_spec (m:=0) (by decide) (by simpa [P,knot] using lo)
  refine ⟨l,?_⟩
  change y≤(knot k (j+1):ℝ)
  by_cases last : j=419
  · have endv : knot k 420=right k:=by unfold knot;push_cast;ring
    rw [last,show 419+1=420 by decide,endv];exact hi
  · by_contra! strict
    have fail : j+1≤j:=Nat.le_findGreatest (by omega) (show P (j+1) from strict.le)
    omega

theorem physical (bank : Remaining) (X Y : Point) (hx : length X≤(E:ℝ)) (k : Kind)
    (lo : (left k:ℝ)≤length Y) : radialMass X Y (kindRadius k)≤bound k (length Y) := by
  unfold bound;split
  · rename_i far
    have hd:=abs_le.mp (metric X Y hx).1
    have far' : 1+(kindRadius k:ℝ)≤length (vsub Y X):=by
      unfold right at far;push_cast at far;linarith only [far,hd.2]
    rw [show radialMass X Y (kindRadius k)=0 from no_arc (by cases k <;> norm_num [kindRadius]) far' _ _]
  · rename_i small
    obtain ⟨depth,ok⟩:=checked bank k (place k (length Y))
    exact DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.physical X Y hx k _ depth ok (cells k lo (le_of_not_gt small))

theorem on_lower (k : Kind) {l : ℚ} {y : ℝ} (h : (l:ℝ)≤y) : bound k y≤(ceiling k l:ℝ) := by
  unfold bound;split
  · exact_mod_cast ceiling_nonneg k l
  · rename_i near
    have close : ¬right k<l:=by intro bad;exact near ((by exact_mod_cast bad : (right k:ℝ)<(l:ℝ)).trans_le h)
    rw [ceiling,ite_eq_right close]
    apply Rat.cast_le.mpr
    apply price_noninc k
    exact Nat.findGreatest_mono_left (fun (n : ℕ) (p : knot k n≤l)=>(by exact_mod_cast p : (knot k n:ℝ)≤(l:ℝ)).trans h) _

theorem after_right (k : Kind) (y : ℝ) (h : (right k:ℝ)<y) : bound k y=0:=ite_eq_left h
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving
