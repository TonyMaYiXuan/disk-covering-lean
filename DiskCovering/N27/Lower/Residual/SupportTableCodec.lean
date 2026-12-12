module

public import DiskCovering.N27.Lower.Residual.SourceGraphMap
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

/-!
Shared storage for the original ordinary support tables.  A table is still
consumed by its original complete-domain Boolean gate and soundness theorem.
This decoder only reconstructs finite data.  Owner images use the same
stored frame as the source anchors; face images use the same center map and
exactly `Data.Required` rods, preserving the full/positive distinction.
-/
namespace DiskCovering.N27.Lower.Residual.SupportTableCodec
open PhaseClosure.CompactSourcesCodec

def finiteMap (n : Nat) (hn : 0 < n) : Parser (Fin n → Fin n) := do
  let values ← fixedList n (fin n)
  pure (fun i => values.getD i.val ⟨0,hn⟩)

def centers {B K : Nat} (owner : Fin B → Fin B) (shell : Fin K → Fin K)
    (i : Fin (B+K)) : Fin (B+K) :=
  if h : i.val < B then (owner ⟨i.val,h⟩).castAdd K
  else Fin.natAdd B (shell ⟨i.val-B,by have hi := i.isLt; omega⟩)

def imageList {N : Nat} (d : Data) (center : Fin N → Fin N) (f : Nat) : List (Fin N) :=
  d.geometry.rods.zipIdx.filterMap fun row =>
    if row.1.1 = Hub.face f ∧ (d.positiveScope = false ∨ 0 < d.weights.getD row.2 0) then
      if h : row.1.2 < N then some (center ⟨row.1.2,h⟩) else none
    else none

@[noinline] def imagesTable {N K : Nat} (hN : 0 < N) (d : Data)
    (center : Fin N → Fin N) : DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix (Fin N) K 3 :=
  let values := Array.ofFn (fun f : Fin K => imageList d center f.val)
  DiskCovering.Exact.Certificate.FiniteTable.materialize (fun f j =>
    let row := values[f.val]'(by simp [values])
    row.getD j.val (row.headD ⟨0,hN⟩))

def prefixCodes (differences : List Nat) : Array Nat :=
  (differences.foldl (fun (state : Nat × Array Nat) d =>
    let code := state.1+d
    (code,state.2.push code)) (0,#[])).2

/-- Every original row retains its index in the reference array. -/
def poolDocument {α : Type} (row : Parser α) :
    Parser (Array α × Array Nat × Array Nat) := do
  let version ← nat
  if version ≠ 1 then reject else
    let pool ← array row
    let refs ← array (fin pool.size)
    let differences ← list nat
    let orbits ← array nat
    pure (refs.map (fun i => pool[i.val]'i.isLt),prefixCodes differences,orbits)

/-- Ordered-word tables need only their original keys and frame references. -/
def keyDocument : Parser (Array Nat × Array Nat) := do
  let version ← nat
  if version ≠ 2 then reject else
    let differences ← list nat
    let orbits ← array nat
    pure (prefixCodes differences,orbits)

end DiskCovering.N27.Lower.Residual.SupportTableCodec
