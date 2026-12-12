module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount
public import DiskCovering.N30.Lower.B17.Rings.RingTariff
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalTerms
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows
open DiskCovering.Geometry.Basic (length sqNorm)

def readScaledList {α : Type} (readAt : Nat → Nat → Nat → Exact.Certificate.CompactStream.Reader α) :
    Exact.Certificate.CompactStream.Reader (List α) := fun c => do
  let (hdr, c) ← Exact.Certificate.CompactStream.readInt c
  if hdr < 0 then
    if hdr != -1 then none else
      let (rm, c) ← Exact.Certificate.CompactStream.readNat c
      let (psh, c) ← Exact.Certificate.CompactStream.readNat c
      let (fm, c) ← Exact.Certificate.CompactStream.readNat c
      let (n, c) ← Exact.Certificate.CompactStream.readNat c
      Exact.Certificate.CompactStream.readMany (readAt rm psh fm) n c
  else
    Exact.Certificate.CompactStream.readMany (readAt 1 0 1) hdr.toNat c
open Leaves.K9.LeafNineTariff Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur

/-- A rate is shared by every central disk realizing the same marked pure-shell
triangles, width word and two lower bounds on the normalized face deficit. -/
structure Rate where
  widths : List ℕ
  caps : List Triangle
  baseTax : ℕ
  collarTax : ℕ
  weights : List ℕ
  pins : List ℤ
  prices : List ℕ

def Rate.cumulative (r : Rate) (j : ℕ) := (r.widths.take j).sum
def own (j : ℕ) := 17+j%17
def shell (k j : ℕ) := 34+j%k
def rimRows (k : ℕ) (r : Rate) : List Triangle :=
  (List.range k).map fun i=>(shell k i,shell k (i+1),own (r.cumulative (i+1)))
def ownerRows (k : ℕ) (r : Rate) : List Triangle :=
  (List.range 17).map fun j=>
    let i:=((List.range k).find? (fun i=>decide (r.cumulative i≤j ∧ j<r.cumulative (i+1)))).getD k
    (shell k i,own j,own (j+1))
def capRow (k : ℕ) (t : Triangle) : Triangle := (shell k t.1,shell k t.2.1,shell k t.2.2)
def shape (k : ℕ) (r : Rate) : Source :=
  ⟨34+k,rimRows k r ++ ownerRows k r ++ r.caps.map (capRow k),[],false,0⟩

abbrev Block := Terms 88 × ℚ

def shellPolygon (k : ℕ) := cycle 1 ((List.range k).map (shell k))
def ownerPolygon := cycle 1 ((List.range 17).map own)

def blocks (k : ℕ) (r : Rate) : List Block:=
  let tq:ℚ:=(r.baseTax:ℚ)/10000
  let tp:ℚ:=(r.collarTax:ℚ)/10000
  let out:Block:=(ownerPolygon,41*maximum-max (1/3) tp)
  let shellArea:=shellPolygon k
  let sh:Block:=(shellArea,((24-k:ℕ):ℚ)*maximum-tq)
  let cut:Block:=(shellArea++(r.caps.map (capRow k)).flatMap (faceCycle (-1)),
    ((24-k-r.caps.length:ℕ):ℚ)*maximum-tq)
  let flanks:=(rimRows k r).flatMap (fun t=>faceCycle 1 (t.1,t.2.2,t.2.1))
  let joined:Block:=(shellArea++flanks,24*maximum-tp)
  if k=10 then [out,sh,cut,joined] else if r.caps.isEmpty then [out,sh,joined] else [out,sh,joined,cut]

def pinEdges := (List.range 17).map (fun i=>(node i,node ((i+1)%17)))
def objective := Classification.UnifiedKernels.OriginalTerms.polygon (1/2) pinEdges

def costRows (k : ℕ) (r : Rate) : List (Row 88):=
  (((shape k r).edges.zip r.weights).map (fun (e,w)=>rodRow (node e.1) (node e.2) ((w:ℚ)/1024) 1))++
    (r.pins.zipIdx.map (fun (d,i)=>pinRow (node i) ((d:ℚ)/2^44)))++
    ((blocks k r).zip r.prices).map (fun (b,p)=>⟨b.1,(p:ℚ)/1024,0,b.2,false⟩)

def check (k : ℕ) (r : Rate) : Bool:=
  decide (r.widths.length=k ∧ r.widths.sum=17 ∧ (∀w∈r.widths,w≤3) ∧
    r.weights.length=(shape k r).edges.length ∧ r.pins.length=17 ∧ (blocks k r).length=r.prices.length) &&
    Classification.UnifiedKernels.HermitianBudget.check U BareCollar.ChordFloor.lower (costRows k r) objective

theorem cost_rows (k : ℕ) (r : Rate) (pins : r.pins.length=17) (z : Fin 88→Point)
    (rods : ∀e∈(shape k r).edges,sqDist (z (node e.1)) (z (node e.2))≤(U:ℝ)^2)
    (unit : ∀i : ℕ,i<17→sqNorm (z (node i))=1)
    (areas : ∀b∈blocks k r,eval z b.1≤(b.2:ℝ)*(U:ℝ)^2)
    : ∀t∈costRows k r,Realizes U z t:=by
  intro t tm
  simp only [costRows,List.mem_append,List.mem_map] at tm
  rcases tm with (⟨⟨e,w⟩,em,rfl⟩|⟨⟨d,i⟩,im,rfl⟩)|⟨⟨b,p⟩,bm,rfl⟩
  · have h:=rods _ (List.of_mem_zip em).1
    simpa [Realizes,rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using h
  · have hi: i<17:=by have h:=(List.mem_zipIdx' im).1;rw [pins] at h;exact h
    exact pin_at_unit _ _ _ _ (unit i hi)
  · have h:=areas _ (List.of_mem_zip bm).1
    simpa [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using h

theorem sound (k : ℕ) (r : Rate) (ok : check k r=true) (z : Fin 88→Point)
    (rods : ∀e∈(shape k r).edges,sqDist (z (node e.1)) (z (node e.2))≤(U:ℝ)^2)
    (unit : ∀i : ℕ,i<17→sqNorm (z (node i))=1)
    (areas : ∀b∈blocks k r,eval z b.1≤(b.2:ℝ)*(U:ℝ)^2)
    (floor : (BareCollar.ChordFloor.lower:ℝ)≤eval z objective) : False:=by
  obtain ⟨data,fit⟩:=Bool.and_eq_true_iff.mp ok
  have ls:=of_decide_eq_true data
  exact Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ fit z (cost_rows k r ls.2.2.2.2.1 z rods unit areas) floor

end DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows
