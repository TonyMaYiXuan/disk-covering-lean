module

public import DiskCovering.N27.Lower.B15.Residual.B15SupportCensus
public import DiskCovering.N27.Lower.PhaseClosure.CompactSourcesCodec
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

/-! Compact original B15 support dispatch.

The original 1,979 canonical rows and 70,446 rooted keys are retained.
Identical finite maps occupy one pool entry.  Owner images are obtained
from the same global frame, and each face image is rebuilt from the
source's required arms and its one center map.  The existing `Case.check`
and forty-nine complete-domain gates remain the mathematical consumer.
Successful decoding alone asserts no graph coverage or continuous bound.
-/
namespace DiskCovering.N27.Residual.B15SupportCensus.Compact
open PhaseClosure.CompactSourcesCodec
open B15SupportRelabel

def relabel : Parser B15SupportRelabel.Data := do
  pure ⟨← bool, ← fin 15, ← bool, ← fin 9⟩

def shellMap : Parser (Fin 9 → Fin 9) := do
  let values ← fixedList 9 (fin 9)
  pure (fun i => values.getD i.val 0)

/-- The source center map is global; only its nine shell images are stored. -/
def centers (r : B15SupportRelabel.Data) (shell : Fin 9 → Fin 9)
    (i : Fin 24) : Fin 24 :=
  if h : i.val < 15 then (B15SupportRelabel.owner r ⟨i.val,h⟩).castAdd 9
  else Fin.natAdd 15 (shell ⟨i.val-15,by have hi := i.isLt; omega⟩)

/-- These are precisely the mapped required arms at this original hub.
The pure source-map gate checks both membership and a common actual clique.
Inactive positive-scope hubs get the harmless zero triple. -/
def imageList (d : Data) (center : Fin 24 → Fin 24) (f : Nat) : List (Fin 24) :=
  d.geometry.rods.zipIdx.filterMap fun row =>
    if row.1.1 = Hub.face f ∧ (d.positiveScope = false ∨ 0 < d.weights.getD row.2 0) then
      if h : row.1.2 < 24 then some (center ⟨row.1.2,h⟩) else none
    else none

@[noinline] def imagesTable (d : Data) (center : Fin 24 → Fin 24) :
    FiniteTable.FiniteMatrix (Fin 24) 9 3 :=
  let values := Array.ofFn (fun f : Fin 9 => imageList d center f.val)
  FiniteTable.materialize (fun f j =>
    let row := values[f.val]'(by simp [values])
    row.getD j.val (row.headD 0))

def caseValue : Parser Case := do
  match ← nat with
  | 0 => pure .gap
  | 1 =>
      let id ← fin 574
      let r ← relabel
      let shell ← shellMap
      let centerVec := Vector.ofFn (centers r shell)
      let center := centerVec.get
      pure (.source id r center (imagesTable (B15Ordinary.Compact.Sources.data id) center).get)
  | 2 => return .survivor (← fin 15) (← relabel)
  | _ => reject

def prefixCodes (differences : List Nat) : Array Nat :=
  (differences.foldl (fun (state : Nat × Array Nat) d =>
    let code := state.1+d
    (code,state.2.push code)) (0,#[])).2

/-- Typed indices reject bad pool references.  The original format gate
checks all key lengths, strict ordering and packed-frame bounds. -/
def document : Parser Table := do
  let version ← nat
  if version ≠ 1 then reject else
    let pool ← array caseValue
    let indices ← array (fin pool.size)
    let differences ← list nat
    let orbits ← array nat
    let cases := indices.map (fun i => pool[i.val]'i.isLt)
    let table : Table := ⟨cases,prefixCodes differences,orbits⟩
    if table.formatCheck then pure table else reject

def decode (text : String) : Option Table := parseCompressed document text

end DiskCovering.N27.Residual.B15SupportCensus.Compact
