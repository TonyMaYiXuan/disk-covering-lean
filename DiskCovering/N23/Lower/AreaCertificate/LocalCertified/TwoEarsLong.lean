module

public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock000
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock001
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock002
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock003
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock004
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock005
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock006
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock007
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock008
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock009
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock010
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock011
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock012
public import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock013
public import DiskCovering.N23.Lower.AreaCertificate.LocalCatalog.TwoEarsLong
public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock000
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock001
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock002
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock003
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock004
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock005
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock006
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock007
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock008
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock009
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock010
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock011
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock012
meta import DiskCovering.N23.Lower.AreaCertificate.LocalChecks.TwoEarsLongBlock013
meta import DiskCovering.N23.Lower.AreaCertificate.LocalCatalog.TwoEarsLong
meta import DiskCovering.Exact.Certificate.IndexedListBlocks

@[expose] public section

namespace DiskCovering.N23.AreaCertificate.Catalog.TwoEarsLong

def blocks : List {ms : List LocalPrice.Model //
    ms.all (LocalPrice.modelCheck LocalLawData.oneLong) = true} := [TwoEarsLongBlock000.checkedRows, TwoEarsLongBlock001.checkedRows, TwoEarsLongBlock002.checkedRows, TwoEarsLongBlock003.checkedRows, TwoEarsLongBlock004.checkedRows, TwoEarsLongBlock005.checkedRows, TwoEarsLongBlock006.checkedRows, TwoEarsLongBlock007.checkedRows, TwoEarsLongBlock008.checkedRows, TwoEarsLongBlock009.checkedRows, TwoEarsLongBlock010.checkedRows, TwoEarsLongBlock011.checkedRows, TwoEarsLongBlock012.checkedRows, TwoEarsLongBlock013.checkedRows]

def allRows := IndexedBlocks.flattenCheckedLists
  (LocalPrice.modelCheck LocalLawData.oneLong) blocks

def actual : List LocalPrice.Model := allRows.val

theorem all_checked : actual.all (LocalPrice.modelCheck LocalLawData.oneLong) = true :=
  allRows.property

/-- Only model parameters and their face projection are evaluated here. -/
theorem source_binding : actual.map LocalPrice.Model.source = sources := by
  native_decide

theorem certified_of_mem (s : Source) (hs : s ∈ sources) : AreaCertificate.CertifiedSource s := by
  rw [← source_binding] at hs
  obtain ⟨m, hm, hs⟩ := List.mem_map.mp hs
  rw [← hs]
  exact LocalPrice.certified_source (List.all_eq_true.mp all_checked m hm)

attribute [irreducible] blocks actual

end DiskCovering.N23.AreaCertificate.Catalog.TwoEarsLong
