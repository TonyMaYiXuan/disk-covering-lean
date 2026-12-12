module

public import DiskCovering.Exact.Certificate.IndexedBlocks

@[expose] public section

namespace DiskCovering.Exact.Certificate.IndexedBlocks

/-- Keep the checked blocks in their original order. This list is also
available to consumers that locate an original row by key or membership. -/
def flattenCheckedLists {α : Type*} (accept : α → Bool)
    (blocks : List {rows : List α // rows.all accept = true}) :
    {rows : List α // rows.all accept = true} := by
  let lists := blocks.map Subtype.val
  refine ⟨lists.flatten, ?_⟩
  rw [List.all_flatten]
  apply List.all_eq_true.mpr
  intro rows member
  obtain ⟨block, _, rfl⟩ := List.mem_map.mp member
  exact block.property

/-- Index the original concatenation of the checked lists. -/
def ofCheckedLists {α : Type*} (accept : α → Bool)
    (blocks : List {rows : List α // rows.all accept = true}) :
    Checked (fun row => accept row = true) :=
  let table := flattenCheckedLists accept blocks
  ofRows _ table.val.get
    (fun i => List.all_eq_true.mp table.property _ (List.get_mem _ i))

/-- Projecting the original concatenation and then indexing it gives the same
field as projecting the assembled table's checked row. -/
theorem ofCheckedLists_getElem?_map {α β : Type*} (accept : α → Bool)
    (blocks : List {rows : List α // rows.all accept = true}) (project : α → β)
    (i : Fin (ofCheckedLists accept blocks).val.size) :
    ((blocks.map Subtype.val).flatten.map project)[i.val]? =
      some (project ((ofCheckedLists accept blocks).val.get i)) := by
  have hi : i.val < (blocks.map Subtype.val).flatten.length := i.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- The list and indexed views retain the same original block lengths. -/
theorem flattenCheckedLists_length {α : Type*} (accept : α → Bool)
    (blocks : List {rows : List α // rows.all accept = true}) :
    (flattenCheckedLists accept blocks).val.length =
      (blocks.map (List.length ∘ Subtype.val)).sum := by
  change ((blocks.map Subtype.val).flatten).length = _
  rw [List.length_flatten, List.map_map]

/-- Count the assembled table by adding the original block lengths. -/
theorem ofCheckedLists_size {α : Type*} (accept : α → Bool)
    (blocks : List {rows : List α // rows.all accept = true}) :
    (ofCheckedLists accept blocks).val.size =
      (blocks.map (List.length ∘ Subtype.val)).sum := by
  change ((blocks.map Subtype.val).flatten).length = _
  rw [List.length_flatten, List.map_map]

/-- Relate the indexed table size to a named flattened list without unfolding block rows. -/
theorem ofCheckedLists_size_eq {α : Type*} (accept : α → Bool)
    (blocks : List {rows : List α // rows.all accept = true})
    (table : Checked (fun row => accept row = true))
    (htable : table = ofCheckedLists accept blocks)
    (flat : List α) (hflat : flat = (blocks.map Subtype.val).flatten) :
    table.val.size = flat.length := by
  subst htable; subst hflat; rfl

/-- Bind a fixed-index entry lookup directly to the flattened list without unfolding block rows. -/
theorem ofCheckedLists_get_cast {α : Type*} (accept : α → Bool)
    (blocks : List {rows : List α // rows.all accept = true})
    (table : Checked (fun row => accept row = true))
    (htable : table = ofCheckedLists accept blocks)
    (flat : List α) (hflat : flat = (blocks.map Subtype.val).flatten)
    {n : Nat} (hlen : table.val.size = n)
    (entryFn : Fin n → α) (hentryFn : ∀ i, entryFn i = table.val.get (i.cast hlen.symm))
    (i : Fin n) (hi : i.val < flat.length) :
    entryFn i = flat.get ⟨i.val, hi⟩ := by
  rw [hentryFn i]
  subst htable; subst hflat; rfl

/-- Bind any projected source table entry `lhs` to the corresponding indexed table entry
without triggering `whnf` comparisons on concrete block lists or `Fin` proofs. -/
theorem ofCheckedLists_project_getElem? {α β : Type*} (accept : α → Bool)
    (blocks : List {rows : List α // rows.all accept = true})
    (table : Checked (fun row => accept row = true))
    (htable : table = ofCheckedLists accept blocks)
    (flat : List α) (hflat : flat = (blocks.map Subtype.val).flatten)
    (project : α → β) (target : List β) (hmap : flat.map project = target)
    {n : Nat} (hlen : table.val.size = n)
    (entryFn : Fin n → α) (hentryFn : ∀ i, entryFn i = table.val.get (i.cast hlen.symm))
    (i : Fin n) (lhs : β) (hlhs : some lhs = target[i.val]?) :
    lhs = project (entryFn i) := by
  rw [hentryFn i]
  subst htable; subst hflat
  have h := ofCheckedLists_getElem?_map accept blocks project (i.cast hlen.symm)
  rw [hmap, Fin.val_cast] at h
  exact Option.some.inj (hlhs.trans h)

end DiskCovering.Exact.Certificate.IndexedBlocks
