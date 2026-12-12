module

public import DiskCovering.N30.Lower.B18.Lenses.Windows

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseBounds

open Exact.Root.IntegerDifferenceClosure Classification.OwnerWindows
open Four.B18Actual.FourPrice Four.B18Actual.FourCircle
open scoped BigOperators

abbrev Chord := Fin 153
abbrev Matrix := Array (Array Int)
def unit : Int := 1000000

def val (M : Matrix) (a b : Fin 18) := matrixGet unit M a b

def wrapTick (a : Chord) : Int := if dst a.val<src a.val then unit else 0
def seed (i j : Fin 18) : Int :=
  min (((j-i).val:Int)*70000) unit - if j < i then unit else 0
def start := matrixOfFn seed
def upper (M : Matrix) (a : Chord) := val M (src a.val) (dst a.val)+wrapTick a
def lower (M : Matrix) (a : Chord) := wrapTick a-val M (dst a.val) (src a.val)

structure Window where
  arc : Chord
  lo : Int
  hi : Int
  deriving Inhabited, DecidableEq

def tighten (M : Matrix) (a b : Fin 18) (fee : Int) := matrixOfFn (fun i j : Fin 18=>
  min (val M i j) (val M i a+fee+val M b j))
def add (M : Matrix) (s : Window) :=
  tighten (tighten M (src s.arc.val) (dst s.arc.val) (s.hi-wrapTick s.arc))
    (dst s.arc.val) (src s.arc.val) (wrapTick s.arc-s.lo)

noncomputable section

def time (x : Fin 18→ℝ) (a : Chord) := Four.B18Actual.FourAngle.angle a.val (gaps x)
def holds (x : Fin 18→ℝ) (s : Window) :=
  (s.lo:ℝ)≤time x s.arc*1000000 ∧ time x s.arc*1000000≤(s.hi:ℝ)
def valid (x : Fin 18→ℝ) (M : Matrix) := ∀i j,(x j-x i)*1000000≤(val M i j:ℝ)

theorem turn_tick (x : Fin 18→ℝ) (a : Chord) :
    time x a*1000000=(x (dst a.val)-x (src a.val))*1000000+(wrapTick a:ℝ) := by
  rw [time,arc_gap]
  unfold wrap wrapTick
  split
  · dsimp only [unit]; push_cast; ring
  · simp

theorem start_sound (x : Fin 18→ℝ) (nonneg : ∀i,0≤gaps x i)
    (small : ∀i,gaps x i≤(maxTurn:ℝ)) : valid x start := by
  intro i j
  have step:=Lenses.B18Actual.LensWindows.bounds x nonneg small i j
  have opp:=(Lenses.B18Actual.LensWindows.bounds x nonneg small j i).1
  have count : (0:ℝ)≤(j-i).val:=Nat.cast_nonneg _
  rw [val,start,matrixOfFn_get,seed,Int.cast_sub,Int.cast_min]
  push_cast
  apply (le_sub_iff_add_le).mpr
  apply le_min
  · change _≤(((j-i).val:ℝ)*70000)
    unfold Lenses.B18Actual.LensWindows.seam at step
    by_cases ji : j < i <;> simp only [ji,ite_true,ite_false,unit] at step ⊢ <;> norm_num at step ⊢ <;> linarith only [step.2,count]
  · unfold Lenses.B18Actual.LensWindows.seam at opp
    by_cases ij : j < i
    · have ji:=not_lt_of_ge ij.le
      simp only [ij,ite_true,ji,ite_false,unit] at opp ⊢;push_cast at opp ⊢;linarith only [opp]
    · simp only [ij,ite_false,unit]
      split at opp <;> (push_cast at opp ⊢;norm_num [unit] at opp ⊢;linarith only [opp])

theorem window (x : Fin 18→ℝ) (M : Matrix) (ok : valid x M) (a : Chord) :
    holds x ⟨a,lower M a,upper M a⟩ := by
  have h:=ok (src a.val) (dst a.val)
  have h':=ok (dst a.val) (src a.val)
  simp only [holds,lower,upper,Int.cast_sub,Int.cast_add,turn_tick]
  constructor <;> linarith only [h,h']

theorem tighten_sound (x : Fin 18→ℝ) (M : Matrix) (ok : valid x M) (a b : Fin 18) (fee : Int)
    (cut : (x b-x a)*1000000≤(fee:ℝ)) : valid x (tighten M a b fee) := by
  intro i j
  rw [val,tighten,matrixOfFn_get,Int.cast_min,Int.cast_add,Int.cast_add]
  exact le_min (ok i j) (by linarith only [ok i a,cut,ok b j])

theorem add_sound (x : Fin 18→ℝ) (M : Matrix) (ok : valid x M) (s : Window)
    (h : holds x s) : valid x (add M s) := by
  have tick:=turn_tick x s.arc
  rcases h with ⟨lo,hi⟩
  apply tighten_sound
  · apply tighten_sound _ _ ok
    push_cast;linarith only [tick,hi]
  · push_cast;linarith only [tick,lo]

def Context (x : Fin 18→ℝ) (xs : List Window) := ∀s∈xs,holds x s

theorem cut_cases (x : Fin 18→ℝ) (M : Matrix) (ok : valid x M) (a : Chord) (t : Int) :
    holds x ⟨a,lower M a,t⟩ ∨ holds x ⟨a,t,upper M a⟩ := by
  rcases window x M ok a with ⟨lo,hi⟩
  rcases le_total (time x a*1000000) (t:ℝ) with side|side
  · exact Or.inl ⟨lo,side⟩
  · exact Or.inr ⟨side,hi⟩

end
end DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseBounds
