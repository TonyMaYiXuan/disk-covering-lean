module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
public import DiskCovering.N27.Lower.Residual.PhysicalNetwork

@[expose] public section

/-! One shared source identity table.  Only source geometry, exact weights
and full/positive scope live here; no theorem is stored in the data.
Repeated faces and weight vectors are interned once, and every reference
is range checked by the pure parser before constructing a source.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesFormat
open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec

def emptyData : Data := ⟨⟨0, 0, []⟩, [], 0, false⟩

def reference {α : Type} (a : Array α) : Parser α := do
  let i ← nat
  match a[i]? with
  | some x => pure x
  | none => reject

structure Store where
  sources : Array Data
  first : Array (Nat × Nat)
  second : Array (Nat × Nat)
  «prefix» : Array (Nat × Nat)
  wheel : Array (Nat × Nat)
  prefixMoment : Array Bool
  ordinary16 : Array (Nat × Nat)
  ordinary17 : Array (Nat × Nat)
  support : Array Nat
  deriving Inhabited

def readData (faces : Array (List (List Nat))) (weights : Array (List Nat)) : Parser Data := do
  let b ← nat
  let n ← nat
  let f ← reference faces
  let w ← reference weights
  let denominator ← nat
  let positive ← bool
  pure ⟨⟨b, n, f⟩, w, denominator, positive⟩

def readSourcePair (size : Nat) : Parser (Nat × Nat) := do
  let a ← fin size
  let b ← fin size
  pure (a.val, b.val)

def readKeyed (size : Nat) : Parser (Nat × Nat) := do
  let key ← nat
  let ref ← fin size
  pure (key, ref.val)

def parser : Parser Store := do
  let version ← nat
  if version ≠ 1 then reject else do
    let faces ← array (list (list nat))
    let weights ← array (list nat)
    let sources ← array (readData faces weights)
    let first ← array (readSourcePair sources.size)
    let second ← array (readSourcePair sources.size)
    let «prefix» ← array (readSourcePair sources.size)
    let wheel ← array (readSourcePair sources.size)
    let prefixMoment ← array bool
    let ordinary16 ← array (readKeyed sources.size)
    let ordinary17 ← array (readKeyed sources.size)
    let support ← array (do pure (← fin sources.size).val)
    pure ⟨sources, first, second, «prefix», wheel, prefixMoment, ordinary16, ordinary17, support⟩

def decode (code : String) : Option Store := parseCompressed parser code

def source (s : Store) (i : Nat) : Data := s.sources[i]?.getD emptyData

def familySource (s : Store) (rows : Array (Nat × Nat)) (i : Nat) : Data :=
  source s ((rows[i]?.getD (s.sources.size, s.sources.size)).1)

def familyAuxiliary (s : Store) (rows : Array (Nat × Nat)) (i : Nat) : Data :=
  source s ((rows[i]?.getD (s.sources.size, s.sources.size)).2)

/-- A missing key has the out-of-range sentinel and is rejected by Option
lookup.  Every retained original key is checked after this construction. -/
def keyIndex (missing : Nat) (rows : Array (Nat × Nat)) : Array Nat :=
  let size := rows.foldl (fun size row => max size (row.1+1)) 0
  rows.foldl (fun index row => index.set! row.1 row.2) (Array.replicate size missing)

/-- Checked lookup preserves the original natural key without reduction modulo
an array size.  The bound theorem is used by the complete finite provider. -/
def indexedSource (sources : Array Data) (index : Array Nat) (key : Nat) : Option Data :=
  if h : key < index.size then sources[index[key]'h]? else none

theorem indexedSource_some_lt (sources : Array Data) (index : Array Nat)
    (key : Nat) (d : Data) (h : indexedSource sources index key = some d) :
    key < index.size := by
  by_cases hk : key < index.size
  · exact hk
  · simp [indexedSource,hk] at h

def sourceCheck (s : Store) : Bool :=
  s.sources.all DiskCovering.N27.Lower.Residual.Data.check &&
  decide (s.first.size = 847 ∧ s.second.size = 2508 ∧ s.prefix.size = 1155 ∧
    s.wheel.size = 6 ∧ s.prefixMoment.size = 1155 ∧
    s.ordinary16.size = 6485 ∧ s.ordinary17.size = 5234 ∧ s.support.size = 194)

end DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesFormat
