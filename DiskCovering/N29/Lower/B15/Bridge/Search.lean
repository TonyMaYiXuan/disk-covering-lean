module

public import DiskCovering.N29.Lower.B15.Bridge.Templates
meta import DiskCovering.N29.Lower.B15.Bridge.Templates

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
open Geometry.Basic (length)
abbrev Mask := Fin 8
abbrev Word := List Mask
abbrev Pose := Fin 4 × Bool × Shell × Fin 6

def bit (m : Mask) (j : Deep) : Bool := m.val.testBit j.val
def dd (tri : Bool) (i j : Deep) : Bool := decide (i≠j ∧ (tri=true ∨ i=1 ∨ j=1))
def rimPair (i j : Shell) : Bool := decide (i+1=j ∨ j+1=i)
def ss (tri : Bool) (i j : Shell) : Bool := rimPair i j || (tri && decide ((i=0 ∧ j=2) ∨ (i=2 ∧ j=0)))
def tag (m : Word) (i : Shell) : Mask := m[i.val]?.getD 0
def shared (x y : Mask) := ((List.finRange 3).filter fun j => bit x j && bit y j).length
def degree (tri : Bool) (j : Deep) := 6-((List.finRange 3).filter (dd tri j)).length
def commonShell (tri : Bool) (i j : Shell) := ((List.finRange 10).filter (fun k => ss tri i k && ss tri j k)).length
def needShell (tri : Bool) (i j : Shell) := (if rimPair i j then 1 else 2)-commonShell tri i j
def room (l : Word) (f : Mask→Bool) (needed : Nat) : Bool :=
  let k := (l.filter f).length
  decide (k≤needed ∧ needed≤k+(10-l.length))

def admissible (tri : Bool) (m : Word) : Bool :=
  ((List.finRange 3).all fun i => room m (bit · i) (degree tri i)) &&
  ((List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    !(dd tri i j) || room m (fun b => bit b i && bit b j) (if tri then 1 else 2)) &&
  ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    !(ss tri i j && decide (i.val<m.length ∧ j.val<m.length)) ||
      decide (shared (tag m i) (tag m j)=needShell tri i j))

def full (tri : Bool) (m : Word) : Bool :=
  (List.finRange 10).all fun i => (List.finRange 3).all fun j =>
    !(bit (tag m i) j) || decide
      (((List.finRange 10).filter fun k => ss tri i k && bit (tag m k) j).length+
       ((List.finRange 3).filter fun k => dd tri j k && bit (tag m i) k).length=2)

def expand (tri : Bool) : Nat→List Word
  | 0 => [[]]
  | n+1 => (expand tri n).flatMap fun l => ((List.finRange 8).map (fun v => l++[v])).filter (admissible tri)

def encoded (m : Word) := m.foldr (fun u v => u.val+8*v) 0
def selected (tri : Bool) (m : Word) : Option Pose := do
  let (_,_,p) ← maps.toList.find? (fun x => decide (x.1=tri ∧ x.2.1=encoded m))
  return p

def motion (P : Pose) (i : Vertex) : Vertex :=
  if h : i.val<10 then
    let j : Shell := ⟨i.val,h⟩
    sx (if P.2.1 then P.2.2.1-j else P.2.2.1+j)
  else dx ((permutations.get P.2.2.2).get ⟨i.val-10,by omega⟩)

def edge (tri : Bool) (m : Word) (x y : Vertex) : Bool :=
  if hx : x.val<10 then
    let i : Shell := ⟨x.val,hx⟩
    if hy : y.val<10 then ss tri i ⟨y.val,hy⟩
    else bit (tag m i) ⟨y.val-10,by omega⟩
  else
    let i : Deep := ⟨x.val-10,by omega⟩
    if hy : y.val<10 then bit (tag m ⟨y.val,hy⟩) i
    else dd tri i ⟨y.val-10,by omega⟩

def namedEdge (P : Pose) (x y : Vertex) : Bool :=
  x != y && ((templates.get P.1).toArray.any fun f =>
    let inside := fun k => decide (k=motion P f.1 ∨ k=motion P f.2.1 ∨ k=motion P f.2.2)
    inside x && inside y)

def describes (tri : Bool) (m : Word) (P : Pose) : Prop :=
  ∀ x y : Vertex,edge tri m x y=namedEdge P x y
instance (tri : Bool) (m : Word) (P : Pose) : Decidable (describes tri m P) := by unfold describes;infer_instance

def rowOK (tri : Bool) (m : Word) : Bool := !full tri m ||
    match selected tri m with | none => false | some p => decide (describes tri m p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem chart : ∀ tri,(expand tri 10).all (rowOK tri)=true := by native_decide

private theorem inside (tri : Bool) (m : Word) (ok : ∀ k,0<k → k≤m.length → admissible tri (m.take k)=true) :
    m∈expand tri m.length := by
  induction m using List.reverseRecOn with
  | nil => simp [expand]
  | append_singleton l x ih =>
    have init : ∀ k,0<k → k≤l.length → admissible tri (l.take k)=true := by
      intro k pos lim
      have h := ok k pos (by simp;omega)
      simpa [List.take_append_of_le_length lim] using h
    have fin := ok (l.length+1) (by omega) (by simp)
    simp only [List.length_append,List.length_singleton,expand,List.mem_flatMap]
    refine ⟨l,ih init,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x,by simp,rfl⟩,?_⟩⟩
    have len : (l ++ [x]).length = l.length + 1 := by simp
    rw [←len, List.take_length] at fin
    exact fin

theorem lookup (tri : Bool) (m : Word) (len : m.length=10)
    (h : ∀ k,0<k → k≤m.length → admissible tri (m.take k)=true)
    (last : full tri m=true) : ∃ p : Pose,describes tri m p := by
  have inc := inside tri m h
  rw [len] at inc
  have ok := List.all_eq_true.mp (chart tri) m inc
  cases eq : selected tri m with
  | none => simp [rowOK,last,eq] at ok
  | some p => exact ⟨p,of_decide_eq_true (by simpa [rowOK,last,eq] using ok)⟩

end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
