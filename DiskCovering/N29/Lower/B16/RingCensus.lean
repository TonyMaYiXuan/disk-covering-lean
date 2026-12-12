module

public import DiskCovering.N29.Lower.B16.RingData
public import DiskCovering.N29.Lower.B16.RingSpan
public import DiskCovering.N29.Lower.B16.RingRead
meta import DiskCovering.N29.Lower.B16.RingData
meta import DiskCovering.N29.Lower.B16.RingSpan
meta import DiskCovering.N29.Lower.B16.RingRead

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full original side)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim diskEdges ownerShell positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf
open scoped BigOperators
abbrev Action := Bool×S
abbrev Id := Fin 150

def move (a : Action) (j : S) := if a.1 then a.2-j else a.2+j
def spelling (g : S→ℕ) (a : Action) :=
  (List.finRange 9).foldl (fun value j => 10 * value + g (move a j)) 0

def key (g : S→ℕ) :=
  (List.finRange 9).foldl (fun value j => min (min value (spelling g (false,j))) (spelling g (true,j)))
    (spelling g (false,0))

attribute [local irreducible] ringKeys
def digit (i : Id) (j : S) := (ringKeys.get i / 10^(8-j.val))%10
def locate (g : S→ℕ) :=
  let original := key g
  (List.finRange 150).find? fun i => decide (ringKeys.get i=original)
def ok (g : S→ℕ) : Bool := match locate g with
  | none => false
  | some i => decide (∃ a : Action,∀ j : S,digit i j=g (move a j))

attribute [local irreducible] locate

private theorem match_of_ok {g : S→ℕ} (found : ok g=true) :
    ∃ i : Id,∃ a : Action,∀ j : S,digit i j=g (move a j) := by
  unfold ok at found
  split at found
  · contradiction
  · rename_i i _
    exact ⟨i,of_decide_eq_true found⟩

def candidates : ℕ→ℕ→List (List ℕ)
  | 0,m => if m=0 then [[]] else []
  | k+1,m => (List.range 4).flatMap (fun a =>
      if a+1≤m then (candidates k (m-(a+1))).map ((a+1)::·) else [])

private theorem complete (l : List ℕ) (h : ∀ k∈l,0<k ∧ k≤4) : l∈candidates l.length l.sum := by
  induction l with
  | nil => simp [candidates]
  | cons x xs ih =>
    have lo := h x (by simp)
    have tail := ih (fun k hk => h k (by simp [hk]))
    simp only [List.length_cons,List.sum_cons,candidates,List.mem_flatMap]
    refine ⟨x-1,List.mem_range.mpr (by omega),?_⟩
    rw [show x-1+1=x by omega,ite_eq_left (show x≤x+xs.sum by omega),show x+xs.sum-x=xs.sum by omega]
    exact List.mem_map.mpr ⟨xs,tail,rfl⟩

def fromDigits (l : List ℕ) (j : S) := l[j.val]?.getD 0
def scan := (candidates 9 16).all fun l =>
  let g := fromDigits l
  if (∀ j : S,g j+g (j+1)≤5) then ok g else true

theorem database : scan=true := by native_decide

noncomputable section
theorem row (T : Frame) (bal : Local T) (H : Compatible T) :
    ∃ i : Id,∃ a : Action,∀ j : S,digit i j=multiplicity T (move a j) := by
  let g := multiplicity T
  let l := List.ofFn g
  have included := complete l (fun k hk => by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hk
    exact ⟨positive T bal j,at_most_four T H j⟩)
  have len : l.length=9 := by simp [l]
  have mass : l.sum=16 := by simpa only [l,List.sum_ofFn] using total T
  rw [len,mass] at included
  have eq : fromDigits l=g := by
    funext j
    simp only [fromDigits,l,List.getElem?_ofFn,dite_eq_left j.isLt,Option.getD_some]
  have found := List.all_eq_true.mp database l included
  change (if (∀ j : S,fromDigits l j+fromDigits l (j+1)≤5) then ok (fromDigits l) else true)=true at found
  rw [eq,ite_eq_left (consecutive T H)] at found
  exact match_of_ok found

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n}

/-- The complete labeled annulus supplies the actual ordered SSO tour,
all physical short-rod cuts and its nine original multiplicities in one
of the 150 surviving canonical rows. -/
structure Worded (A : Full D Q v o) (hb : (positiveOwners d).card=16) where
  frame : Frame
  bound : Bound A hb frame
  transfers : Local frame
  paths : Compatible frame
  around : ∀ s : O,∃ flip,read frame s 16=Residual.Twelve.Receiver.BridgeLeaf.ringTour (frame.side s) flip
  readout : ∀ s : O,Nonempty (Readout frame s)
  index : Id
  action : Action
  digits : ∀ j,digit index j=multiplicity frame (move action j)

theorem physical (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (A : Full D Q v o)
    (hb : (positiveOwners d).card=16) (hi : Function.Injective o)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) : Nonempty (Worded A hb) := by
  obtain ⟨T,B⟩ := bind A hb hi L
  have p := transitions A hb B L dis
  have h := compatible M hu A hb B L dis
  obtain ⟨i,a,eq⟩ := row T p h
  exact ⟨⟨T,B,p,h,tour T p,readout T p,i,a,eq⟩⟩

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
