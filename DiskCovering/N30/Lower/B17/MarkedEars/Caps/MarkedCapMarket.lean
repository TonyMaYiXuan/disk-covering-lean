module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Ten.Complete.Ear10CompleteBank
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Complete.Ear11CompleteBank

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket
open Rings.RingMesh DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket
open DiskCovering.N30.Lower.B17.BareCollar
open scoped Fin.NatCast
variable {k : Nat} [NeZero k]

abbrev Index := Std.HashMap (List Nat) (List Nat)

def index (rs : List Price) : Index:=rs.zipIdx.foldl (fun ix (r,i)=>
  ix.insert r.widths (i::ix.getD r.widths [])) {}

structure Prices where
  short : Array Price
  tips : Array Price
  full : Array Price
  direct : Index
  atTip : Index
  endRows : Index

def book (cs ts fs : List Price) : Prices:=⟨cs.toArray,ts.toArray,fs.toArray,index cs,index ts,index fs⟩
def ten := book Certificates.Ten.All.Ear10AllBank.bank.val Certificates.Ten.Tips.Ear10TipsBank.bank.val Certificates.Ten.Complete.Ear10CompleteBank.prices
def eleven := book Certificates.Eleven.All.Ear11AllBank.bank.val Certificates.Eleven.Tips.Ear11TipsBank.bank.val Certificates.Eleven.Complete.Ear11CompleteBank.prices

def digits (v : List Nat) : Code k:=⟨fun j=>(v.getD j.val 0:Fin 4),some (0,0)⟩
def spelling (w : Code k) := List.ofFn (advance w)
def canonical (w : Code k) := decide (spelling w≤spelling (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect w))
def domain (k : Nat) [NeZero k] := (Unmarked.ZeroMarket.digits k 17).filter (fun v=>v.getD 0 0==2 && canonical (digits (k:=k) v))

structure Local (k : Nat) [NeZero k] where
  letters : List Nat
  code : Code k
  wordPass : Bool
  /-- A real consecutive SSS at this index can consume its given tariff. -/
  tips : List Nat
  endings : List Nat

def prepare (prices : Prices) (b h : ℚ) (ds : List Nat) : Local k :=
  let w:=digits (k:=k) ds
  let request (rs : Array Price) (key : Index) := (key.getD ds []).filter fun i=>
    rs[i]?.any (fun r=>DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits w r)
  let tips:=(request prices.tips prices.atTip).filterMap fun i=> do
    let r←prices.tips[i]?
    if 0<r.tip ∧ (r.baseTax:ℚ)/r.taxUnit≤b ∧ (r.collarTax:ℚ)/r.taxUnit≤h then return r.tip-1 else none
  ⟨ds,w,!(request prices.short prices.direct).isEmpty,tips,prices.endRows.getD ds []⟩

def tipPositions (fs : Cells) (s : Motion k) := (List.finRange k).filterMap fun j=>
  if shellCell s j.val∈fs then some j.val else none

def twoWays (w : Code k) : Bool:=decide (∀i,w.step i=w.step (-i))
def checks (prices : Prices) (fs : Cells) (s : Motion k) (b h : ℚ) (c : Local k)
    (tips reverse : List Nat) (ts : Unit→List Leaves.K9.LeafNineTariff.Triangle) : Bool:=
  c.wordPass || c.tips.any (fun j=>tips.contains j || (twoWays c.code && reverse.contains j)) ||
  (!decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s c.code)) ||
  c.endings.any (fun i=>prices.full[i]?.any (fun r=>
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits c.code r && decide (r.tip=0 ∧ (r.baseTax:ℚ)/r.taxUnit≤b ∧ (r.collarTax:ℚ)/r.taxUnit≤h) &&
    (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.geometry (k:=k) r && DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.valid k r (ts ()))))

def checkFrame (prices : Prices) (fs : Cells) (b h : ℚ) (cs : List (Local k)) (s : Motion k) : Bool:=
  let tips:=tipPositions fs s
  let rev:=tipPositions fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)
  let triangles:=fun (_:Unit)=>DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.faces fs s (DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.best fs s)
  cs.all (fun c=>checks prices fs s b h c tips rev triangles)

def check (prices : Prices) (fs : Cells) : Bool:=
  let rank:=find k fs
  let b:=debit (bare rank).val
  let h:=joint rank
  if fs.card≠24-k then false else
    if (shellCaps k fs).Nonempty ∧ licit k fs ∧ h<277/100 then
      let ws:= (domain k).map (prepare prices b h)
      (Unmarked.ZeroMarket.rotations k).all (checkFrame prices fs b h ws)
    else true

def rowTen (m : Fin 1976) :=check (k:=10) ten (Unmarked.ZeroTaxAtlas.ten m)
def rowEleven (m : Fin 664) :=check (k:=11) eleven (Unmarked.ZeroTaxAtlas.eleven m)

omit [NeZero k] in
theorem frames (s : Motion k) : s∈Unmarked.ZeroMarket.rotations k:=by
  refine List.mem_flatMap.mpr ⟨s.start,List.mem_finRange _,?_⟩
  cases s with
  | mk a b=>cases b <;> simp

theorem decode_spelling {w : Code k} (tag : w.ear=some (0,0)) : digits (spelling w)=w:=by
  cases w with
  | mk steps e=>
    change e=some (0,0) at tag
    subst e
    have same:(fun j : Fin k=>((List.ofFn (advance ⟨steps,some (0,0)⟩)).getD j.val 0:Fin 4))=steps:=by
      funext i
      simp [advance,List.getD_eq_getElem?_getD,i.isLt]
    simpa only [digits,spelling,Rings.RingMesh.Code.mk.injEq,and_true] using same

theorem in_domain (w : Code k) (tag : w.ear=some (0,0)) (total : (∑j,advance w j)=17)
    (bound : ∀j,advance w j≤2) (two : advance w 0=2) (canon : canonical w=true) :
    spelling w∈domain k:=by
  let v:=spelling w
  have inDigits:v∈Unmarked.ZeroMarket.digits k 17:=by
    have small : ∀d∈v,d≤2:=by intro d dm;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp dm;exact bound j
    simpa only [v,spelling,List.length_ofFn,List.sum_ofFn,total] using Unmarked.ZeroMarket.digits_mem v small
  have z : (spelling w).getD 0 0=2:=by
    have lim:0<k:=NeZero.pos _
    simpa [spelling,List.getD_eq_getElem?_getD,List.getElem?_ofFn,lim] using two
  exact List.mem_filter.mpr ⟨inDigits,by simp only [z,beq_self_eq_true,Bool.true_and,decode_spelling tag,canon]⟩

end DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket
