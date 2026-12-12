module

public import DiskCovering.N29.Lower.B15.Bridge.WordFeasible
public import DiskCovering.N29.Lower.B15.Bridge.WordData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census
open Geometry.Basic (length)
open scoped Fin.NatCast BigOperators Classical
noncomputable section

def key (g : Run→ℕ) := ∑ j,g j*3^(11-j.val)
def interleavePairs (ks vs : Array ℤ) : Array ℤ := Id.run do
  let n := min ks.size vs.size
  let mut out := Array.emptyWithCapacity (2 * n)
  for i in [:n] do
    out := out.push (ks[i]!)
    out := out.push (vs[i]!)
  return out
def entries := interleavePairs ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode wordKeys).getD #[]) ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode wordVals).getD #[])
def field (i : ℕ) := entries.getD i 0
def originalKeys := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode sourceKeys).getD #[]
def originalClasses := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode sourceClasses).getD #[]
abbrev Id := Fin 507
def originalWord (i : Id) (j : Run) := (originalKeys.getD i.val (-1)).toNat / 3^(11-j.val) % 3
def price (i : Id) := originalClasses.getD i.val (-2)

def binary (code : ℕ) : ℕ→ℕ→ℕ→ℤ
  | 0,_,_ => 0
  | n+1,lo,hi => if lo<hi then
      let m := (lo+hi)/2
      let v := field (2*m)
      if (code:ℤ)=v then field (2*m+1) else
        if (code:ℤ)<v then binary code n lo m else binary code n (m+1) hi
    else 0
def address (g : Run→ℕ) := binary (key g) 13 0 2142
def offsets := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode cutOffsets).getD #[]
def edges := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode cutHops).getD #[]
def offset (k : ℕ) := (offsets.getD k 0).toNat
def width (k : ℕ) := offset (k+1)-offset k
def code (k : ℕ) (i : Fin (width k)) := (edges.getD (offset k+i.val) 0).toNat
def slot (k : ℕ) (i : Fin (width k)) : Slot := ((code k i/134:ℕ):Slot)
def endOwner (F : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.Rows) (s : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.S) (j : Slot) :=
  if DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.edge F (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.inner s) (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.outer j) then j else prevOwner j
def guard (F : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.Rows) (k : ℕ) (i : Fin (width k)) : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.Guard :=
  let n := code k i%134
  let a := slot k i
  let b := slot k (finRotate _ i)
  if n=0 then .forward else if n=1 then .backward else
    let x : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.S := ((if n<13 then n-2 else (n-13)/11:ℕ):DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.S)
    let y : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.S := if n<13 then x else ((n-13:ℕ):DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.S)
    .rod (decide (13≤n)) x y (endOwner F x a) (endOwner F y b)
def reject (g : Run→ℕ) (k : ℕ) := let F := centers g
  decide (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.Check (width k) F (slot k) (guard F k))

theorem reject_sound (g : Run→ℕ) (k : ℕ) (test : reject g k=true) (u : Slot→ℝ)
    (sound : ∀ i j c,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.Admissible (centers g) i j c → u j-u i≤(DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.cost i j c:ℝ)) : False := by
  unfold reject at test
  dsimp only at test
  obtain ⟨legal,strict⟩ := of_decide_eq_true test
  let p := fun i => u (slot k i)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => sound _ _ _ (legal i))
  change (∑ i : Fin (width k), (p (finRotate _ i)-p i))≤_ at H
  rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate _) p,sub_self] at H
  have C : ((∑ i,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.cost (slot k i) (slot k (finRotate _ i)) (guard (centers g) k i):ℚ):ℝ)<0 :=
    by exact_mod_cast strict
  push_cast at C;exact C.not_ge H


def destination (g : Run→ℕ) : Bool :=
  let ref := address g
  if ref<0 then reject g (-1-ref).toNat
  else if h : 0<ref ∧ ref.toNat≤507 then
    let i : Id := ⟨ref.toNat-1,by omega⟩
    decide (∀ j,g j=originalWord i j) && decide (price i=(-1) ∨ 0≤price i ∧ price i<208)
  else false

def back (g : Run→ℕ) := decide (key (reflected g)<key g)
def checkWord (g : Run→ℕ) := if 9≤(Finset.univ.image (switchSlot g)).card then
    «matches» g (back g) && destination (sourceFor g (back g)) else true

def choices : ℕ→ℕ→List (List ℕ)
  | 0,m => if m=0 then [[]] else []
  | k+1,m => (List.range (min 2 m+1)).flatMap (fun a => (choices k (m-a)).map (a::·))

theorem included (l : List ℕ) (cap : ∀ a∈l,a≤2) : l∈choices l.length l.sum := by
  induction l with
  | nil => simp [choices]
  | cons x xs ih =>
    simp only [List.length_cons,List.sum_cons,choices,List.mem_flatMap]
    refine ⟨x,List.mem_range.mpr (by have := cap x (by simp);omega),?_⟩
    rw [show x+xs.sum-x=xs.sum by omega]
    exact List.mem_map.mpr ⟨xs,ih (fun a h => cap a (List.mem_cons_of_mem _ h)),rfl⟩

def ofTail (h : Fin 3) (l : List ℕ) (i : Run) := if i=0 then h.val else if i=1 then 2 else l[i.val-2]?.getD 0
def family (h : Fin 3) := (choices 10 (13-h.val)).all (fun l => checkWord (ofTail h l))

theorem checked_word (allWords : ∀ h,family h=true) (g : Run→ℕ) (sum : (∑ j,g j)=15) (leaf : g 1=2)
    (cap : ∀ j,g j≤2) (many : 9≤(Finset.univ.image (switchSlot g)).card) :
    «matches» g (back g)=true ∧ destination (sourceFor g (back g))=true := by
  let h : Fin 3 := ⟨g 0,by have := cap 0;omega⟩
  let l := List.ofFn (fun j : Fin 10 => g (switchRun j))
  have same : ofTail h l=g := by
    funext j
    fin_cases j <;> simp [ofTail,h,l,switchRun,leaf]
  have len : l.length=10 := List.length_ofFn
  have mass : l.sum=13-h.val := by
    have total : g 0+g 1+l.sum=∑ i,g i := by
      simp [l,Fin.sum_univ_succ,List.ofFn_succ,switchRun]
      omega
    dsimp [h];omega
  have cap' (x) (m : x∈l) : x≤2 := by
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp m;exact eq ▸ cap (switchRun j)
  have member := included l cap'
  rw [len,mass] at member
  have ok := List.all_eq_true.mp (allWords h) l member
  rw [same] at ok
  simpa only [checkWord,ite_eq_left many,Bool.and_eq_true] using ok

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census
