module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N12.Lower.Energy.Catalog
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N12.Lower.Energy.Catalog

@[expose] public section
/-! Strict decoding of the original face rows and Farkas indices.
All chunks of a family share one format gate. Reading a chunk requires
that gate's success proof; malformed data have no default table value. -/

namespace DiskCovering.N12.Lower.Energy.Metric.CatalogInput
open Geometry.Basic (length)
open Exact.Certificate.CompactData

private def readFace (vertices : ℕ) : Reader Face := fun cursor => do
  let (a,cursor) ← readNat cursor
  let (b,cursor) ← readNat cursor
  let (c,cursor) ← readNat cursor
  if a < b ∧ b < c ∧ c < vertices then
    some (⟨a,b,c⟩,cursor)
  else none

private def readEntry (vertices faces certificates : ℕ) : Reader CatalogEntry :=
  fun cursor => do
    let (rows,cursor) ← readMany (readFace vertices) faces cursor
    let (tag,cursor) ← readNat cursor
    if tag ≤ certificates then
      some (⟨rows,if tag = 0 then none else some (tag-1)⟩,cursor)
    else none

@[no_expose] def decode (vertices faces certificates count : ℕ) (payload : Payload) :
    Option (List CatalogEntry) :=
  parse payload (readMany (readEntry vertices faces certificates) count)

def getDecoded (chunks : List (Option (List CatalogEntry)))
    (checked : chunks.all Option.isSome = true) (i : Fin chunks.length) :
    List CatalogEntry :=
  (chunks.get i).get ((List.all_eq_true.mp checked) _ (List.get_mem chunks i))

private theorem rejects_bad_inputs :
    ([⟨4,"-1 1 2 0"⟩, ⟨4,"0 1 3 0"⟩, ⟨4,"0 1 2 2"⟩,
      ⟨3,"0 1 2"⟩, ⟨5,"0 1 2 0 0"⟩] : List Payload).all
      (fun payload => (decode 3 1 1 1 payload).isNone) = true := by
  native_decide

end DiskCovering.N12.Lower.Energy.Metric.CatalogInput
