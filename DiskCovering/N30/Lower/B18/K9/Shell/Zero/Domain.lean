module

public import DiskCovering.N30.Lower.B18.K9.Shell.PhaseChart
public import DiskCovering.N30.Lower.B18.Planar.Phases.Sites
public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Layout

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZero

open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NinePhaseChart
open DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual

def span (w : List Nat) (s n : Nat) := ((w.drop s).take n).sum
def fans (w : List Nat) := [span w 0 3,span w 3 3,span w 6 3]
def num (base : Nat) (v : List Nat) := v.foldl (fun n i=>base*n+i) 0
def circ (w : List Nat) := num 5 w
def evenFans (w : List Nat) := fans w==[6,6,6]

inductive Mode where
  | short | long | even | uneven | zero | four
  deriving Inhabited, DecidableEq, BEq

/-- Complete zero-ear price domains. Every word consists of nine original
receiver advances summing to eighteen, before this finite predicate is applied. -/
def mode (w : List Nat) : Option Mode :=
  let z:=w.count 0
  let h:=w.count 4
  let k:=w.count 3
  if w.count 1+z=1 ∧ 1≤k+h then some .short
  else if z=0 ∧ h=1 ∧ k=0 then some .long
  else if z=0 ∧ h=0 ∧ k≥2 then
    if poses.any (fun p=>evenFans (viewed w p)) then some .even else some .uneven
  else if z=1 ∧ h=0 ∧ (w.idxOf 0)%3=0 ∧ 3≤k ∧ k≤5 then some .zero
  else if z=0 ∧ h=1 ∧ (w.idxOf 4)%3≠0 ∧ k=1 then some .four
  else none

def order (m : Mode) (w : List Nat) : List Nat :=
  match m with
  | .short=>[0,5^9-circ w]
  | .long=>[9-w.idxOf 4,5^9-circ w]
  | .even=>[if evenFans w then 1 else 0,5^9-circ w]
  | .uneven=>fans w++[circ w]
  | .zero=>(if w.head?=some 0 then 1 else 0)::(fans w++[circ w])
  | .four=>(if w.getD 1 0=4 then 1 else 0)::(fans w++[circ w])

def poseFor (mode : Mode) (w : List Nat) :=
  poses.foldl (fun best candidate=>
    if num 2000001 (order mode (viewed w best))<num 2000001 (order mode (viewed w candidate)) then candidate else best)
    (⟨0,false⟩:Pose)

def group (m : Mode) (w : List Nat) : List Nat :=
  match m with
  | .short=>
    let low:=w.foldl min 4
    [w.idxOf low,low,span w 0 3]
  | .long=>[w.idxOf 4,span w 0 (w.idxOf 4)]
  | .even=>w.take 3
  | .uneven=>fans w++w.take 3
  | .zero=>[0,0]++fans w++[w.count 1]
  | .four=>[1,w.getD 0 0]++fans w++[w.count 3]

def words (a : Fin 5) := (NineUnequal.tails 8 (18-a.val)).map (a.val::·)

theorem member (w : List Nat) (size : w.length=9) (sum : w.sum=18) (cap : ∀v∈w,v≤4) :
    ∃a,w∈words a := by
  rcases w with _|⟨h,t⟩
  · simp at size
  have hi:=cap h (by simp)
  have n : t.length=8:=by simp at size;omega
  have s : t.sum=18-h:=by simp at sum;omega
  have on:=NineUnequal.tail_mem t (fun v hv=>cap v (by simp [hv]))
  rw [n,s] at on
  exact ⟨⟨h,by omega⟩,List.mem_map.mpr ⟨t,on,rfl⟩⟩

end DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZero
