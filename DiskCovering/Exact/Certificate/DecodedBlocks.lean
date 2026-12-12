module

public import Mathlib.Data.List.Basic

@[expose] public section

/-! Generic bridge for multi-block catalogs that pair heavy checked blocks with a
lightweight projection decoder (for example source data or original keys), avoiding
re-running full block arithmetic inside the catalog module. -/
namespace DiskCovering.Exact.Certificate.IndexedBlocks

/-- Package a decoded block together with the fact that full decoding succeeded,
allowing catalogs to verify lightweight projections separately. -/
structure DecodedBlock {Code α : Type*} (decodeFull : Code → Option (List α)) where
  code : Code
  rows : List α
  rows_eq : rows = (decodeFull code).getD []
  valid : (decodeFull code).isSome = true

/-- Lift a per-block projection equivalence between heavy `decodeFull` and lightweight
`decodeLight` across a list of decoded blocks. -/
theorem decodedBlocks_map_project {Code α β : Type*}
    {decodeFull : Code → Option (List α)} {decodeLight : Code → Option (List β)}
    {project : α → β}
    (hcompat : ∀ c, (decodeFull c).isSome = true →
      ((decodeFull c).getD []).map project = (decodeLight c).getD [])
    (bs : List (DecodedBlock decodeFull)) :
    (bs.map DecodedBlock.rows).flatten.map project =
      (bs.map DecodedBlock.code).flatMap (fun c => (decodeLight c).getD []) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatMap_cons, ih]
      congr 1
      rw [b.rows_eq]
      exact hcompat b.code b.valid

end DiskCovering.Exact.Certificate.IndexedBlocks
