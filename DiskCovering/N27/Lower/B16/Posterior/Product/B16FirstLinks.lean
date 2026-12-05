module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Prefix000
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Prefix001
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Prefix002
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Prefix003
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Prefix004
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Prefix005
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Prefix006
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Path000
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Path001
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Path002
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLinks.Path003

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstLinks

open PhaseClosure

def prefixBank : Array (FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Prefix000.bank ++
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Prefix001.bank ++
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Prefix002.bank ++
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Prefix003.bank ++
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Prefix004.bank ++
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Prefix005.bank ++
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Prefix006.bank

open CompactSourcesFormat

private theorem masks_pre {n : Nat} (d a : B16PrefixPath.Source n)
    (u : B16PrefixPath.Arms d) (v : B16PrefixPath.Arms a)
    (sources : ∀ i, PairedSourceFamily.Excluded 15 (d i) (a i))
    (rows : Array (B16CompactMaps.Row n))
    (ok : rows.toList.all (B16PrefixPath.mapCheck d a u v) = true) :
    FiniteExitBank.masks (B16PrefixPath.pre d a u v sources rows ok) =
      rows.map (B16PrefixPath.mask d a) := by
  apply Array.toList_inj.mp
  simp only [FiniteExitBank.masks, Array.toList_map, B16PrefixPath.pre, List.map_map]
  change rows.toList.attach.map (B16PrefixPath.mask d a ∘ Subtype.val) = _
  exact List.attach_map_val

private theorem masks_append (a b : Array (FiniteExitBank.Entry 15)) :
    FiniteExitBank.masks (a ++ b) = FiniteExitBank.masks a ++ FiniteExitBank.masks b :=
  Array.map_append ..

private def rowsPrefix000 : Array (B16CompactMaps.Row 847) :=
  Prefix000.part00Rows ++ Prefix000.part01Rows ++ Prefix000.part02Rows ++ Prefix000.part03Rows ++ Prefix000.part04Rows ++ Prefix000.part05Rows ++ Prefix000.part06Rows ++ Prefix000.part07Rows ++ Prefix000.part08Rows ++ Prefix000.part09Rows

private theorem masksPrefix000 :
    FiniteExitBank.masks Prefix000.bank =
      rowsPrefix000.map (B16PrefixPath.mask CompactSources.firstData CompactSources.firstAuxiliary) := by
  simp only [Prefix000.bank, rowsPrefix000, Prefix000.part00, Prefix000.part01, Prefix000.part02, Prefix000.part03, Prefix000.part04, Prefix000.part05, Prefix000.part06, Prefix000.part07, Prefix000.part08, Prefix000.part09,
    masks_append, Array.map_append, masks_pre]

private def rowsPrefix001 : Array (B16CompactMaps.Row 847) :=
  Prefix001.part00Rows ++ Prefix001.part01Rows ++ Prefix001.part02Rows ++ Prefix001.part03Rows ++ Prefix001.part04Rows ++ Prefix001.part05Rows ++ Prefix001.part06Rows ++ Prefix001.part07Rows ++ Prefix001.part08Rows ++ Prefix001.part09Rows

private theorem masksPrefix001 :
    FiniteExitBank.masks Prefix001.bank =
      rowsPrefix001.map (B16PrefixPath.mask CompactSources.firstData CompactSources.firstAuxiliary) := by
  simp only [Prefix001.bank, rowsPrefix001, Prefix001.part00, Prefix001.part01, Prefix001.part02, Prefix001.part03, Prefix001.part04, Prefix001.part05, Prefix001.part06, Prefix001.part07, Prefix001.part08, Prefix001.part09,
    masks_append, Array.map_append, masks_pre]

private def rowsPrefix002 : Array (B16CompactMaps.Row 847) :=
  Prefix002.part00Rows ++ Prefix002.part01Rows ++ Prefix002.part02Rows ++ Prefix002.part03Rows ++ Prefix002.part04Rows ++ Prefix002.part05Rows ++ Prefix002.part06Rows ++ Prefix002.part07Rows ++ Prefix002.part08Rows ++ Prefix002.part09Rows ++ Prefix002.part10Rows

private theorem masksPrefix002 :
    FiniteExitBank.masks Prefix002.bank =
      rowsPrefix002.map (B16PrefixPath.mask CompactSources.firstData CompactSources.firstAuxiliary) := by
  simp only [Prefix002.bank, rowsPrefix002, Prefix002.part00, Prefix002.part01, Prefix002.part02, Prefix002.part03, Prefix002.part04, Prefix002.part05, Prefix002.part06, Prefix002.part07, Prefix002.part08, Prefix002.part09, Prefix002.part10,
    masks_append, Array.map_append, masks_pre]

private def rowsPrefix003 : Array (B16CompactMaps.Row 847) :=
  Prefix003.part00Rows ++ Prefix003.part01Rows ++ Prefix003.part02Rows ++ Prefix003.part03Rows ++ Prefix003.part04Rows ++ Prefix003.part05Rows ++ Prefix003.part06Rows ++ Prefix003.part07Rows ++ Prefix003.part08Rows ++ Prefix003.part09Rows

private theorem masksPrefix003 :
    FiniteExitBank.masks Prefix003.bank =
      rowsPrefix003.map (B16PrefixPath.mask CompactSources.firstData CompactSources.firstAuxiliary) := by
  simp only [Prefix003.bank, rowsPrefix003, Prefix003.part00, Prefix003.part01, Prefix003.part02, Prefix003.part03, Prefix003.part04, Prefix003.part05, Prefix003.part06, Prefix003.part07, Prefix003.part08, Prefix003.part09,
    masks_append, Array.map_append, masks_pre]

private def rowsPrefix004 : Array (B16CompactMaps.Row 847) :=
  Prefix004.part00Rows ++ Prefix004.part01Rows ++ Prefix004.part02Rows ++ Prefix004.part03Rows ++ Prefix004.part04Rows ++ Prefix004.part05Rows ++ Prefix004.part06Rows ++ Prefix004.part07Rows ++ Prefix004.part08Rows ++ Prefix004.part09Rows ++ Prefix004.part10Rows

private theorem masksPrefix004 :
    FiniteExitBank.masks Prefix004.bank =
      rowsPrefix004.map (B16PrefixPath.mask CompactSources.firstData CompactSources.firstAuxiliary) := by
  simp only [Prefix004.bank, rowsPrefix004, Prefix004.part00, Prefix004.part01, Prefix004.part02, Prefix004.part03, Prefix004.part04, Prefix004.part05, Prefix004.part06, Prefix004.part07, Prefix004.part08, Prefix004.part09, Prefix004.part10,
    masks_append, Array.map_append, masks_pre]

private def rowsPrefix005 : Array (B16CompactMaps.Row 847) :=
  Prefix005.part00Rows ++ Prefix005.part01Rows ++ Prefix005.part02Rows ++ Prefix005.part03Rows ++ Prefix005.part04Rows ++ Prefix005.part05Rows ++ Prefix005.part06Rows ++ Prefix005.part07Rows ++ Prefix005.part08Rows ++ Prefix005.part09Rows

private theorem masksPrefix005 :
    FiniteExitBank.masks Prefix005.bank =
      rowsPrefix005.map (B16PrefixPath.mask CompactSources.firstData CompactSources.firstAuxiliary) := by
  simp only [Prefix005.bank, rowsPrefix005, Prefix005.part00, Prefix005.part01, Prefix005.part02, Prefix005.part03, Prefix005.part04, Prefix005.part05, Prefix005.part06, Prefix005.part07, Prefix005.part08, Prefix005.part09,
    masks_append, Array.map_append, masks_pre]

private def rowsPrefix006 : Array (B16CompactMaps.Row 847) :=
  Prefix006.part00Rows ++ Prefix006.part01Rows ++ Prefix006.part02Rows ++ Prefix006.part03Rows ++ Prefix006.part04Rows ++ Prefix006.part05Rows ++ Prefix006.part06Rows ++ Prefix006.part07Rows ++ Prefix006.part08Rows ++ Prefix006.part09Rows ++ Prefix006.part10Rows

private theorem masksPrefix006 :
    FiniteExitBank.masks Prefix006.bank =
      rowsPrefix006.map (B16PrefixPath.mask CompactSources.firstData CompactSources.firstAuxiliary) := by
  simp only [Prefix006.bank, rowsPrefix006, Prefix006.part00, Prefix006.part01, Prefix006.part02, Prefix006.part03, Prefix006.part04, Prefix006.part05, Prefix006.part06, Prefix006.part07, Prefix006.part08, Prefix006.part09, Prefix006.part10,
    masks_append, Array.map_append, masks_pre]

private def prefixRows : Array (B16CompactMaps.Row 847) :=
rowsPrefix000 ++ rowsPrefix001 ++ rowsPrefix002 ++ rowsPrefix003 ++ rowsPrefix004 ++ rowsPrefix005 ++ rowsPrefix006

@[noinline] private def prefixMasks (store : Store) : Array Nat :=
  prefixRows.map (B16PrefixPath.mask
    (fun i => familySource store store.first i.val)
    (fun i => familyAuxiliary store store.first i.val))

private theorem prefixMasks_eq : prefixMasks CompactSources.actual = FiniteExitBank.masks prefixBank := by
  change prefixRows.map (B16PrefixPath.mask CompactSources.firstData CompactSources.firstAuxiliary) = _
  simp only [prefixRows, prefixBank, masks_append, Array.map_append, masksPrefix000, masksPrefix001, masksPrefix002, masksPrefix003, masksPrefix004, masksPrefix005, masksPrefix006]

/-- Decode the source store once and reuse it for all original prefix rows. -/
@[no_expose] def prefixMasksFast : Array Nat :=
  prefixMasks CompactSources.actual

theorem prefixMasksFast_eq : prefixMasksFast = FiniteExitBank.masks prefixBank :=
  prefixMasks_eq

def pathBank : Array (FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Path000.bank ++
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Path001.bank ++
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Path002.bank ++
  DiskCovering.N27.Posterior.Product.B16FirstLinks.Path003.bank

end DiskCovering.N27.Posterior.Product.B16FirstLinks
