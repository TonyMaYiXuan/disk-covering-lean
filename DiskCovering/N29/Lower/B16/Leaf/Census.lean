module

public import DiskCovering.N29.Lower.B16.Leaf.Feasible
public import DiskCovering.N29.Lower.B16.Leaf.Source

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census
open Geometry.Basic (length)
open scoped Fin.NatCast Classical BigOperators
noncomputable section
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot prevOwner)
abbrev Id := Fin 570
def originals := (Exact.Certificate.PackedData.decode wordRaw).getD #[]
def tariffs := (Exact.Certificate.PackedData.decode tagsRaw).getD #[]
def originalWord (i : Id) (j : Run) := (originals.getD i.val (-1)).toNat / 18^(10-j.val) % 18
def tag (i : Id) := tariffs.getD i.val (-2)

def key (g : Run→ℕ) := ∑ j,g j*18^(10-j.val)
def routes := routeBlocks.map (fun b => (Exact.Certificate.PackedData.decode b).getD #[])
def field (i : ℕ) : ℤ := (routes.getD (i/2048) #[]).getD (i%2048) 0
def binary (code : ℕ) : ℕ→ℕ→ℕ→ℤ
  | 0,_,_ => 0
  | n+1,lo,hi => if lo<hi then
      let m := (lo+hi)/2
      let v := field (2*m)
      if (code:ℤ)=v then field (2*m+1) else
        if (code:ℤ)<v then binary code n lo m else binary code n (m+1) hi
    else 0
def address (g : Run→ℕ) := binary (key g) 18 0 4032
def offsets := (Exact.Certificate.PackedData.decode offsetsRaw).getD #[]
def edges := (Exact.Certificate.PackedData.decode hopsRaw).getD #[]
def offset (k : ℕ) := (offsets.getD k 0).toNat
def width (k : ℕ) := offset (k+1)-offset k
def code (k : ℕ) (i : Fin (width k)) := (edges.getD (offset k+i.val) 0).toNat
def slot (k : ℕ) (i : Fin (width k)) : Slot := ((code k i/112:ℕ):Slot)
def endOwner (F : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Rows) (s : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.S) (j : Slot) :=
  if DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.edge F (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner s) (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer j) then j else prevOwner j
def guard (F : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Rows) (k : ℕ) (i : Fin (width k)) : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Guard :=
  let n := code k i%112
  let a := slot k i
  let b := slot k (finRotate _ i)
  if n=0 then .forward else if n=1 then .backward else
    let x : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.S := ((if n<12 then n-2 else (n-12)/10:ℕ):DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.S)
    let y : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.S := if n<12 then x else ((n-12:ℕ):DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.S)
    .rod (decide (12≤n)) x y (endOwner F x a) (endOwner F y b)
def reject (g : Run→ℕ) (k : ℕ) := let F := centers g
  decide (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Check (width k) F (slot k) (guard F k))

theorem reject_sound (g : Run→ℕ) (k : ℕ) (test : reject g k=true) (u : Slot→ℝ)
    (sound : ∀ i j c,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Admissible (centers g) i j c → u j-u i≤(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.cost i j c:ℝ)) : False := by
  unfold reject at test
  dsimp only at test
  obtain ⟨legal,strict⟩ := of_decide_eq_true test
  let p := fun i => u (slot k i)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => sound _ _ _ (legal i))
  change (∑ i : Fin (width k), (p (finRotate _ i)-p i))≤_ at H
  rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate _) p,sub_self] at H
  have C : ((∑ i,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.cost (slot k i) (slot k (finRotate _ i)) (guard (centers g) k i):ℚ):ℝ)<0 :=
    by exact_mod_cast strict
  push_cast at C;exact C.not_ge H

def destination (g : Run→ℕ) : Bool :=
  let ref := address g
  if ref<0 then reject g (-1-ref).toNat
  else if h : 0<ref ∧ ref.toNat≤570 then
    let i : Id := ⟨ref.toNat-1,by omega⟩
    decide (∀ j,g j=originalWord i j)
  else false


def back (g : Run→ℕ) := decide (key (reflected g)<key g)
def checkWord (g : Run→ℕ) := «matches» g (back g) && destination (sourceFor g (back g))

def minimum (j : Run) : ℕ := if j=1 then 2 else if 3≤j.val then 1 else 0
def asWord (l : List ℕ) (j : Run) := minimum j+l[j.val]?.getD 0

def choices : ℕ→ℕ→List (List ℕ)
  | 0,m => if m=0 then [[]] else []
  | k+1,m => (List.range (m+1)).flatMap (fun a => (choices k (m-a)).map (a::·))

private theorem has_choice (l : List ℕ) : l∈choices l.length l.sum := by
  induction l with
  | nil => simp [choices]
  | cons x xs ih =>
    simp only [List.length_cons,List.sum_cons,choices,List.mem_flatMap]
    refine ⟨x,List.mem_range.mpr (by omega),?_⟩
    rw [show x+xs.sum-x=xs.sum by omega];exact List.mem_map.mpr ⟨xs,ih,rfl⟩


def family := (choices 11 6).all (fun l => checkWord (asWord l))

theorem covered {g : Run→ℕ} (H : family=true) (len : (∑ j,g j)=16)
    (leaf : 2≤g 1) (pos : ∀ e : Fin 8,0<g (ordinary e)) : checkWord g=true := by
  have low (j : Run) : minimum j≤g j := by
    by_cases one : j=1
    · simpa [one,minimum] using leaf
    by_cases rest : 3≤j.val
    · let e : Fin 8 := ⟨j.val-3,by omega⟩
      have eq : ordinary e=j := Fin.ext (by dsimp [ordinary,e];omega)
      have h := pos e
      rw [eq] at h
      simpa [minimum,one,rest] using (show 1≤g j by omega)
    · simp [minimum,one,rest]
  let l := List.ofFn (fun j => g j-minimum j)
  have same : asWord l=g := by
    funext j
    have lt : j.val<l.length := by simpa only [l,List.length_ofFn] using j.isLt
    rw [asWord,List.getElem?_eq_getElem lt,Option.getD_some]
    have term : l[j.val]=g j-minimum j := List.getElem_ofFn lt
    rw [term,Nat.add_sub_of_le (low j)]
  have total : l.sum+(∑ j,minimum j)=16 := by
    rw [show l.sum=∑ j : Run, (g j-minimum j) from List.sum_ofFn,←Finset.sum_add_distrib]
    simpa only [Nat.sub_add_cancel (low _)] using len
  have ten : (∑ j,minimum j)=10 := by decide
  have incl := has_choice l
  rw [show l.length=11 by simp [l],show l.sum=6 by omega] at incl
  exact same ▸ List.all_eq_true.mp H l incl

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census
