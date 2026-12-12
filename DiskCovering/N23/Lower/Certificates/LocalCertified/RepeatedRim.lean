module

public import DiskCovering.N23.Lower.Certificates.LocalChecks.RepeatedRimChunk000
public import DiskCovering.N23.Lower.Certificates.LocalChecks.RepeatedRimChunk001
public import DiskCovering.N23.Lower.Certificates.LocalChecks.RepeatedRimChunk002
public import DiskCovering.N23.Lower.Certificates.LocalChecks.RepeatedRimChunk003
public import DiskCovering.N23.Lower.Certificates.LocalChecks.RepeatedRimChunk004
public import DiskCovering.N23.Lower.Certificates.LocalCatalog.RepeatedRim
public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N23.Lower.Certificates.LocalChecks.RepeatedRimChunk000
meta import DiskCovering.N23.Lower.Certificates.LocalChecks.RepeatedRimChunk001
meta import DiskCovering.N23.Lower.Certificates.LocalChecks.RepeatedRimChunk002
meta import DiskCovering.N23.Lower.Certificates.LocalChecks.RepeatedRimChunk003
meta import DiskCovering.N23.Lower.Certificates.LocalChecks.RepeatedRimChunk004
meta import DiskCovering.N23.Lower.Certificates.LocalCatalog.RepeatedRim
meta import DiskCovering.Exact.Certificate.IndexedListBlocks

@[expose] public section

namespace DiskCovering.N23.Lower.Certificates.LocalCertified.AreaCertificate.Catalog.RepeatedRim
open LocalCatalog.AreaCertificate.Catalog.RepeatedRim (sources)
open DiskCovering.N23.Lower.Certificates.AreaCertificate (CertifiedSource Source)

def blocks : List {ms : List DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.Model //
    ms.all (DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.modelCheck LocalData.AreaCertificate.LocalLawData.repeated) = true} := [LocalChecks.AreaCertificate.RepeatedRimBlock000.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock001.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock002.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock003.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock004.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock005.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock006.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock007.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock008.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock009.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock010.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock011.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock012.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock013.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock014.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock015.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock016.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock017.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock018.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock019.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock020.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock021.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock022.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock023.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock024.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock025.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock026.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock027.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock028.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock029.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock030.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock031.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock032.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock033.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock034.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock035.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock036.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock037.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock038.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock039.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock040.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock041.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock042.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock043.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock044.checkedRows, LocalChecks.AreaCertificate.RepeatedRimBlock045.checkedRows]

def allRows := Exact.Certificate.IndexedBlocks.flattenCheckedLists
  (DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.modelCheck LocalData.AreaCertificate.LocalLawData.repeated) blocks

def actual : List DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.Model := allRows.val

theorem all_checked : actual.all (DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.modelCheck LocalData.AreaCertificate.LocalLawData.repeated) = true :=
  allRows.property

/-- Only model parameters and their face projection are evaluated here. -/
theorem source_binding : actual.map DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.Model.source = sources := by
  native_decide

theorem certified_of_mem (s : Source) (hs : s ∈ sources) : DiskCovering.N23.Lower.Certificates.AreaCertificate.CertifiedSource s := by
  rw [← source_binding] at hs
  obtain ⟨m, hm, hs⟩ := List.mem_map.mp hs
  rw [← hs]
  exact DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.certified_source (List.all_eq_true.mp all_checked m hm)

attribute [irreducible] blocks actual

end DiskCovering.N23.Lower.Certificates.LocalCertified.AreaCertificate.Catalog.RepeatedRim
