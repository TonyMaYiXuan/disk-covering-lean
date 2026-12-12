module

public import DiskCovering.N30.Lower.B18.Caps.SharedBank
public import DiskCovering.N30.Lower.B18.Caps.Balanced

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels

/-- Nine positive receivers follow the distinguished zero shell. -/
def ternary : Nat → List (List Nat)
  | 0=>[[]]
  | n+1=>[1,2,3].flatMap (fun s=>(ternary n).map (s::·))

theorem ternary_complete (p : List Nat) (letters : ∀u∈p,u=1 ∨ u=2 ∨ u=3) :
    p∈ternary p.length := by
  induction p with
  | nil=>simp [ternary]
  | cons a xs ih=>
    have hd:=letters a (by simp)
    have tail:=ih (fun u hu=>letters u (List.mem_cons_of_mem _ hu))
    apply List.mem_flatMap.mpr
    exact ⟨a,by rcases hd with rfl|rfl|rfl <;> simp,List.mem_map.mpr ⟨xs,tail,rfl⟩⟩

def step (w : Cut) (i : Nat) := w.steps.getD i 0
def near (wide : Bool) (w : Cut) : Bool :=
  (List.range 10).all fun i=>
    if step w i=3 ∧ i≠w.ear then
      if wide then
        decide (min ((count w i+36-start w-2)%18) ((start w+36-count w i-3)%18) ≤ 1)
      else
        decide (step w w.ear≠3 ∧
          ((i=(if w.ear=1 then 9 else w.ear-1) ∧ w.offset=0) ∨
           (i=(if w.ear=9 then 1 else w.ear+1) ∧ w.offset=step w w.ear-2)))
    else true

def words (wide : Bool) : List Cut :=
  (ternary 9).flatMap fun tail=>
    let p:=0::tail
    if p.sum=18 ∧ p.count 3≤(if wide then 3 else 2) then
      (List.range 10).flatMap fun e=>
        ((List.range (p.getD e 0-1)).map (fun off=>(⟨p,e,off⟩ : Cut))).filter (near wide)
    else []

theorem word_of_original (wide : Bool) (p : List Nat) (len : p.length=9)
    (letters : ∀u∈p,u=1 ∨ u=2 ∨ u=3) (total : (0::p).sum=18)
    (threes : (0::p).count 3≤(if wide then 3 else 2)) (e off : Nat)
    (erange : e<10) (slot : off<(0::p).getD e 0-1) (distance : near wide ⟨0::p,e,off⟩=true) :
    (⟨0::p,e,off⟩ : Cut)∈words wide := by
  have domain:=ternary_complete p letters
  rw [len] at domain
  unfold words
  apply List.mem_flatMap.mpr
  refine ⟨p,domain,?_⟩
  dsimp only
  rw [ite_eq_left ⟨total,threes⟩]
  apply List.mem_flatMap.mpr
  exact ⟨e,List.mem_range.mpr erange,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨off,List.mem_range.mpr slot,rfl⟩,distance⟩⟩

def narrow := words false
def broad := words true

structure Family where
  center : Center
  wide : Bool
  triple : Nat
  earWidth : Nat
  offset : Nat
  prices : Array Nat

def selected (f : Family) (w : Cut) := decide (w.steps.count 3=f.triple ∧ step w w.ear=f.earWidth ∧ w.offset=f.offset)
def inputs (f : Family) := (if f.wide then broad else narrow).filter (selected f)
def atCut (f : Family) (j : Nat) := ((inputs f)[j]?).getD ⟨[],0,0⟩
def choice (f : Family) (j : Nat) := f.prices.getD j DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.indexed.val.size

def word (w : Cut) : K10.B18Actual.TenOuter.Word where
  width i:=step w i.val-(if i.val=w.ear then 1 else 0)
  skip i j:=decide (i.val=w.ear ∧ j.val=w.offset)

def frame (w : Cut) : K10.B18Actual.TenFaceMap.Frame := ⟨Fin.ofNat 18 (start w),0,false⟩

def valid (f : Family) (w : Cut) (k : Nat) :=
  decide (k<DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.indexed.val.size) &&
    (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.supports (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.entry k) (faces f.center w) &&
      K10.B18Actual.TenFaceMap.fits (frame w) (faces f.center w) (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.assembled f.center (word w)))

def check (f : Family) :=
  let xs:=inputs f
  decide (0<xs.length ∧ xs.length=f.prices.size) &&
    (List.range xs.length).all (fun j=>valid f (atCut f j) (choice f j))

abbrev Block := {rows : List Family // rows.all check=true}

theorem all_original {f : Family} (ok : check f=true) (w : Cut) (inside : w∈words f.wide)
    (tags : w.steps.count 3=f.triple ∧ step w w.ear=f.earWidth ∧ w.offset=f.offset) :
    ∃k,valid f w k=true := by
  have layout : w∈(if f.wide then broad else narrow):=by cases h : f.wide <;> simpa [h,broad,narrow] using inside
  have member : w∈inputs f:=List.mem_filter.mpr ⟨layout,by simpa only [selected,decide_eq_true_eq] using tags⟩
  obtain ⟨i,eq⟩:=List.mem_iff_get.mp member
  have tested:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i.val (List.mem_range.mpr i.isLt)
  have original : atCut f i.val=w:=by simpa [atCut,List.getElem?_eq_getElem i.isLt] using eq
  exact ⟨choice f i.val,original ▸ tested⟩

end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords
