module

public import DiskCovering.N27.Lower.B16.PhaseClosure.SupportPhaseBatchMapsData
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesFormat
public import DiskCovering.N27.Lower.Classification.Bundle00

@[expose] public section

/-! Exact original B16 remaining keys and routes, derived once from the
same 5636 compact map records consumed by the actual support reduction.
The original word order is retained. Routes below 5636 name an original
map row; larger routes name the offset in the remaining-key array.
The original routesCheck and family gates still verify every word. -/
namespace DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData

def generate (k : Nat) : Array Nat × Array Nat :=
  let entries := ((DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportPhaseBatchMapsData.rows.toList.zipIdx).filter
    (fun ri => decide (ri.1.shell=k))).map (fun ri => (ri.1.wordIndex,ri.2))
  let index := Residual.PhaseClosure.CompactSourcesFormat.keyIndex 5636 entries.toArray
  (List.range (Classification.SupportWordData.table 16 k).size).foldl
    (fun state wi =>
      let hit := index[wi]?.getD 5636
      if hit<5636 then (state.1,state.2.push hit)
      else (state.1.push wi,state.2.push (5636+state.1.size))) (#[],#[])

def actual9 := generate 9
def actual10 := generate 10
def remaining9 : Array Nat := actual9.1
def remaining10 : Array Nat := actual10.1
def route9 : Array Nat := actual9.2
def route10 : Array Nat := actual10.2

def remaining (k : Nat) : Array Nat :=
  if k=9 then remaining9 else if k=10 then remaining10 else #[]

def route (k : Nat) : Array Nat :=
  if k=9 then route9 else if k=10 then route10 else #[]

end DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData
