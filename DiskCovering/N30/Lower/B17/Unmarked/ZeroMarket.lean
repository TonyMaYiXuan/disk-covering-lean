module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapCatalog

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows Leaves.K9.LeafNineTariff
open scoped BigOperators Fin.NatCast
abbrev Key := Nat×List Nat
abbrev Book := Std.HashMap Key (List Nat)
abbrev Trial (k : ℕ) := Motion k×Nat

def signature (ws : List Nat) := ws.foldl (fun z d=>4*z+d) 0
def cellNumber (f : Cell) : Nat := ∑v∈f,2^v
def addresses (fs : List Cell) := (fs.map cellNumber).mergeSort
def book (rates : List Rate) : Book :=
  rates.zipIdx.foldl (fun acc (r,i)=>
    let key:Key:=(signature r.widths,addresses (r.caps.map DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.names))
    acc.insert key (i::acc.getD key [])) {}

def digits : Nat→Nat→List (List Nat)
  | 0,n=>if n=0 then [[]] else []
  | k+1,n=>(List.range (min 2 n+1)).flatMap fun d=>
    if n-d≤2*k then (digits k (n-d)).map (d::·) else []

theorem digits_mem (ws : List Nat) (bound : ∀d∈ws,d≤2) : ws∈digits ws.length ws.sum:=by
  induction ws with
  | nil=>decide
  | cons d ws ih=>
    have small:=bound d (by simp)
    have rest : ∀v∈ws,v≤2:=fun v vm=>bound v (by simp [vm])
    have boundSum (v : List Nat) (small : ∀d∈v,d≤2) : v.sum≤2*v.length:=by
      induction v with
      | nil=>decide
      | cons a v ih=>
        have lo:=small a (by simp)
        have tail:=ih (fun x h=>small x (by simp [h]))
        simp only [List.sum_cons,List.length_cons]
        omega
    have total:=boundSum ws rest
    apply List.mem_flatMap.mpr
    refine ⟨d,List.mem_range.mpr (by simp only [List.sum_cons];omega),?_⟩
    simp only [List.sum_cons,Nat.add_sub_cancel_left,ite_eq_left total]
    exact List.mem_map.mpr ⟨ws,ih rest,rfl⟩

variable {k : ℕ} [NeZero k]
def digitCode (ws : List Nat) : Code k:=⟨fun i=>(ws.getD i.val 0:Fin 4),none⟩
def rotations (k : ℕ) : List (Motion k):=(List.finRange k).flatMap (fun a=>[⟨a,false⟩,⟨a,true⟩])
def movingWord (w : Code k) (s : Motion k) := List.ofFn (fun j : Fin k=>advance w (s.site j))
def opposite (s : Motion k) (f : Cell) : Cell:=f.image fun (v : ℕ)=>(s.rimEquiv.symm (v:Fin k)).val
def subsets (cs : List Cell) : List (List Cell):=
  [[]]++cs.map (fun f=>[f])++cs.zipIdx.flatMap (fun (f,i)=>(cs.drop (i+1)).map (fun g=>[f,g]))

def alignments (w : Code k) : List (Motion k×Nat):=
  let raw:=(rotations k).map (fun s=>(s,signature (movingWord w s)))
  let best:=raw.foldl (fun a r=>min a r.2) (4^k)
  raw.filter (fun t=>t.2==best)

def requests (index : Book) (cs : List Cell) (axes : List (Motion k×Nat)) : List (Trial k) :=
  axes.flatMap fun (s,n)=>(subsets (cs.map (opposite s))).flatMap fun request=>
    (index.getD (n,addresses request) []).map fun i=>(s,i)

def strip (fs : Cells) (w : Code k) (s : Motion k) (r : Rate) (b j : ℚ) : Bool:=
  decide ((∀i,advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code r) i=advance w (s.site i)) ∧
    (∀t∈r.caps,lift s t∈fs) ∧ (r.baseTax:ℚ)/10000≤b ∧ (r.collarTax:ℚ)/10000≤j)

def available (rates : Array Rate) (fs : Cells) (w : Code k) (b j : ℚ) (a : Trial k) : Bool:=
  rates[a.2]?.any (fun r=>strip fs w a.1 r b j)

def offer (catalog : List Rate) (index : Book) (fs : Cells) (w : Code k)
    (b j : ℚ) (cs : List Cell) (axes : List (Motion k×Nat)) : Bool:=
  (requests index cs axes).any (available catalog.toArray fs w b j)

theorem offer_sound (catalog : List Rate) (index : Book) (fs : Cells) (w : Code k)
    (cs : List Cell) (axes : List (Motion k×Nat))
    (ok : offer catalog index fs w (DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare (find k fs)).val)
      (DiskCovering.N30.Lower.B17.BareCollar.joint (find k fs)) cs axes=true) :
    ∃s : Motion k,∃r∈catalog,fits fs w s r:=by
  obtain ⟨a,_,p⟩:=List.any_eq_true.mp ok
  unfold available at p
  cases hit:catalog.toArray[a.2]? with
  | none=>simp [hit] at p
  | some r=>
    have accepted:strip fs w a.1 r (DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare (find k fs)).val) (DiskCovering.N30.Lower.B17.BareCollar.joint (find k fs))=true:=by simpa [hit] using p
    have src:catalog[a.2]?=some r:=by simpa using hit
    exact ⟨a.1,r,List.mem_of_getElem? src,of_decide_eq_true accepted⟩

end DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
