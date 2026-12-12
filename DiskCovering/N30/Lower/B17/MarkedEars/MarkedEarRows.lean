module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarBudget
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows
open DiskCovering.Geometry.Basic (length sqNorm)
open Leaves.K9.LeafNineTariff Classification.UnifiedKernels Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur
open scoped Fin.NatCast

structure Price where
  widths : List Nat
  tip : Nat
  baseTax : Nat
  collarTax : Nat
  mode : Nat
  rods : List Nat
  pins : List Int
  factors : List Int
  taxUnit : Nat
  deriving Inhabited

def own (j : ℕ):=17+j%17
def shell (k j : ℕ):=34+j%k
def Price.endAt (r : Price) (i : ℕ):=(r.widths.take i).sum
def Price.receiver (r : Price) (k j : ℕ):=((List.range k).find? (fun i=>decide (r.endAt i≤j ∧ j<r.endAt (i+1)))).getD k
def Price.rims (r : Price) (k : ℕ): List Triangle :=
  (List.range k).map fun j=>(shell k j,shell k (j+1),own (r.endAt (j+1)))
def Price.outside (r : Price) (k : ℕ) : List Triangle :=
  [(17,18,19),(17,19,34)]++((List.range 17).drop 2).map fun j=>(shell k (r.receiver k j),own j,own (j+1))
def Price.tipFaces (r : Price) (k : ℕ) : List Triangle :=
  if r.tip=0 then [] else let j:=r.tip-1;[(shell k (j+k-1),shell k j,shell k (j+1))]
def Price.mesh (r : Price) (k : ℕ) : Source :=
  ⟨34+k,r.rims k++r.outside k++r.tipFaces k,[],false,0⟩
def Price.word {k : Nat} [NeZero k] (r : Price) : Rings.RingMesh.Code k :=
  ⟨fun i=>(r.widths.getD i.val 0:Fin 4),some (0,0)⟩

structure Condition where
  atoms : Terms 88
  budget : ℚ
  tight : Bool

def Price.areaRows (r : Price) (k : ℕ) : List Condition :=
  let owners:=(List.range 17).map own
  let shells:=(List.range k).map (shell k)
  let q:ℚ:=(r.baseTax:ℚ)/r.taxUnit
  let h:ℚ:=(r.collarTax:ℚ)/r.taxUnit
  let a:=cycle 1 shells
  let mixed:=(r.rims k).flatMap fun f=>faceCycle 1 (f.1,f.2.2,f.2.1)
  [⟨cycle 1 owners,41*maximum-max (1/3) h,false⟩,
   ⟨a,((24-k:Nat):ℚ)*maximum-q,false⟩,
   ⟨cycle 1 (owners.erase (own 1)),40*maximum-max (1/3) h,false⟩]++
   (if r.collarTax=0 then [] else [⟨a++mixed,24*maximum-h,false⟩])++
   (if r.tip=0 then [] else [⟨cycle 1 (shells.erase (shell k (r.tip-1))),((23-k:Nat):ℚ)*maximum-q,false⟩])

def leg (coef : ℚ) (a b : Nat) : ℚ×Atom 88:=(coef,.rod (node a) (node b))
def Price.softRows (r : Price) (k : Nat) : List Condition :=
  if r.mode=0 then [] else (List.range 17).flatMap fun j=>
    let v:=if j=0 then own 2 else if j=1 then own 0 else shell k (r.receiver k j)
    let a:=own j
    let b:=own (j+1)
    let four:Condition:=⟨[leg (-1) j v,leg (-1) a b,leg 6 j a,leg 1 j b,leg 1 v a,leg 1 v b],6,false⟩
    if r.mode=2 then [four,⟨[leg 1 j a,leg (-1) j b],0,true⟩,⟨[leg 1 j a,leg (-1) j v],0,false⟩] else [four]
def Price.conditions (r : Price) (k : Nat):=r.areaRows k++r.softRows k

def Price.systemOn (r : Price) (k : Nat) (s : Source) : List (Row 88):=
  ((s.edges.zip r.rods).map (fun (a,c)=>rodRow (node a.1) (node a.2) ((c:ℚ)/1024) 1))++
  (r.pins.zipIdx.map (fun (d,i)=>pinRow (node i) ((d:ℚ)/2^44)))++
  (((r.conditions k).zip r.factors).map (fun (b,p)=>⟨b.atoms,(p:ℚ)/1024,0,b.budget,b.tight⟩))

def checkOn (k : Nat) (s : Source) (r : Price) : Bool:=
  decide (r.widths.length=k ∧ r.widths.sum=17 ∧ (r.widths.head?=some 2 ∨ r.widths.head?=some 3) ∧ (∀a∈r.widths,a≤3) ∧
    r.tip≤k ∧ r.mode≤2 ∧ r.rods.length=s.edges.length ∧ r.pins.length=17 ∧
    r.factors.length=(r.conditions k).length) && Classification.UnifiedKernels.HermitianBudget.check U Ears.EarPartition.target (r.systemOn k s) Unmarked.ZeroCapRows.objective

abbrev check (k : Nat) (r : Price) := checkOn k (r.mesh k) r

theorem soundOn (k : Nat) (s : Source) (r : Price) (ok : checkOn k s r=true) (z : Fin 88→Point)
    (edge : ∀e∈s.edges,sqDist (z (node e.1)) (z (node e.2))≤(U:ℝ)^2)
    (unit : ∀i : Nat,i<17→sqNorm (z (node i))=1)
    (actual : ∀b∈r.conditions k,eval z b.atoms≤(b.budget:ℝ)*(U:ℝ)^2 ∧
      (b.tight=true → eval z b.atoms=(b.budget:ℝ)*(U:ℝ)^2))
    (floor : (Ears.EarPartition.target:ℝ)≤eval z Unmarked.ZeroCapRows.objective) : False:=by
  obtain ⟨info,pass⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,_,_,_,_,_,pins,_⟩:=of_decide_eq_true info
  apply Classification.UnifiedKernels.HermitianBudget.sound U Ears.EarPartition.target _ _ pass z _ floor
  intro t mem
  simp only [Price.systemOn,List.mem_append,List.mem_map] at mem
  rcases mem with (⟨⟨e,w⟩,em,rfl⟩|⟨⟨d,i⟩,im,rfl⟩)|⟨⟨b,f⟩,bm,rfl⟩
  · simpa [Realizes,rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using edge e (List.of_mem_zip em).1
  · have room:= (List.mem_zipIdx' im).1
    rw [pins] at room
    exact pin_at_unit _ _ _ _ (unit i room)
  · simpa [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using actual b (List.of_mem_zip bm).1

abbrev sound (k : Nat) (r : Price) := soundOn k (r.mesh k) r

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows
