module

public import DiskCovering.N30.Lower.B15.Phases.Tangent
public import DiskCovering.N30.Lower.B15.Annulus.WordDomain
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Phases
open Geometry.Basic (length)

open B16.Individual.Hermitian
open DiskCovering.N30.Lower.B15.Annulus (Site)

structure Certificate where
  word : List Nat
  weights : List Nat
  diagonal : List Int
  core : Nat
  tax : ℚ
  cost : Int
  anchor : Fin 15 → ℚ
  pairs : List Pair
  physicalBits : Nat
  physicalData : Exact.Certificate.CompactStream.Payload
  phaseBits : Nat
  phaseData : Exact.Certificate.CompactStream.Payload

def toSite (i : Fin 15) : Site := ⟨i.val,by omega⟩
def Certificate.anchorAngle (c : Certificate) (p : Pair) : ℚ := c.anchor p.j-c.anchor p.i

def Certificate.rods (c : Certificate) : List (Incidence 73) :=
  (((DiskCovering.N30.Lower.B15.Annulus.sourceVectors c.word).zip c.weights).zipIdx).map fun e =>
    ⟨e.2,e.1.1,4*(e.1.2 : Int)⟩

def Certificate.diag (c : Certificate) (i : Fin 15) : Int := c.diagonal.getD i.val 0
def Certificate.trace (c : Certificate) : Int := ((List.finRange 15).map c.diag).sum
def diagAtom (c : Certificate) (i : Fin 15) : Atom 73 := ⟨toSite i,toSite i,-4*c.diag i,0⟩
def rawAtom (p : Pair) : Atom 73 := ⟨toSite p.i,toSite p.j,-4*p.re,-4*p.im⟩

def Certificate.spatial (c : Certificate) : System 73 :=
  ⟨c.rods,DiskCovering.N30.Lower.B15.Annulus.areas (DiskCovering.N30.Lower.B15.Annulus.cutCycle c.word) c.core ++
    (List.finRange 15).map (diagAtom c) ++ c.pairs.map rawAtom⟩

def constantVector : Energy.Graph.IntegerGram.Vector 15 := [(0,1)]
def Pair.diffVector (p : Pair) : Energy.Graph.IntegerGram.Vector 15 :=
  if p.i=0 then [(p.j,1)] else [(p.j,1),(p.i,-1)]

def Pair.form (p : Pair) : Energy.Graph.IntegerGram.Form 15 :=
  [((0,0),p.base)] ++
  Energy.Graph.IntegerGram.scale p.slope (Energy.Graph.IntegerGram.outer constantVector p.diffVector ++
    Energy.Graph.IntegerGram.outer p.diffVector constantVector) ++
  Energy.Graph.IntegerGram.scale (p.realCurve+p.imagCurve) (Energy.Graph.IntegerGram.outer p.diffVector p.diffVector)

def Certificate.angleForm (c : Certificate) : Energy.Graph.IntegerGram.Form 15 :=
  [((0,0),c.trace-c.cost)] ++ c.pairs.flatMap Pair.form

def scalarColumn : StateT Exact.Certificate.CompactStream.Cursor Option (Energy.Graph.IntegerGram.Vector 15) := do
  let n ← Exact.Certificate.CompactStream.readNat
  let mut xs := []
  for _ in List.range n do
    let j ← Exact.Certificate.CompactStream.readNat
    let v ← Exact.Certificate.CompactStream.readInt
    if h : j<15 then xs := (⟨j,h⟩,v)::xs else failure
  return xs

def Certificate.physicalCols (c : Certificate) : Option (List (Energy.Graph.IntegerGram.Vector 146)) := do
  let cs ← Exact.Certificate.CompactStream.parse c.physicalData (Exact.Certificate.CompactStream.readList DiskCovering.N30.Lower.B15.Annulus.readGramColumnCS)
  return cs.flatMap fun t => [t.1,t.2]

def Certificate.angleCols (c : Certificate) : Option (List (Energy.Graph.IntegerGram.Vector 15)) :=
  Exact.Certificate.CompactStream.parse c.phaseData (Exact.Certificate.CompactStream.readList scalarColumn)

def Certificate.budget (c : Certificate) : ℚ :=
  DiskCovering.N30.Lower.B15.Annulus.radiusCap^2 * ((c.rods.map (fun e => (e.weight : ℚ))).sum / 4 +
    (c.core : ℚ)*(17*DiskCovering.N30.Lower.B15.Annulus.tri-c.tax))

def check (c : Certificate) : Bool :=
  decide (((c.word=DiskCovering.N30.Lower.B15.Annulus.firstResidual ∧ c.tax=0) ∨ (c.word=DiskCovering.N30.Lower.B15.Annulus.secondResidual ∧ c.tax=1/4)) ∧
    c.diagonal.length=15 ∧ c.weights.length=(DiskCovering.N30.Lower.B15.Annulus.sourceVectors c.word).length ∧
    (c.rods.all fun e => decide (0≤e.weight))=true ∧ c.budget<(c.cost : ℚ)) &&
  ((c.pairs.all fun p => p.check (c.anchorAngle p)) &&
  (Energy.Graph.IntegerGram.check (2^(2*c.physicalBits)) c.spatial.form (c.physicalCols.getD []) &&
   Energy.Graph.IntegerGram.check (2^(2*c.phaseBits)) c.angleForm (c.angleCols.getD [])))

end DiskCovering.N30.Lower.B15.Phases
