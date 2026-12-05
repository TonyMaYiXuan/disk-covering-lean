module

public import DiskCovering.N23.Lower.AreaCertificate.Checks.EightWheelBlock000
public import DiskCovering.N23.Lower.AreaCertificate.Checks.EightWheelBlock001
public import DiskCovering.N23.Lower.AreaCertificate.Catalog.EightWheel
meta import DiskCovering.N23.Lower.AreaCertificate.Checks.EightWheelBlock000
meta import DiskCovering.N23.Lower.AreaCertificate.Checks.EightWheelBlock001
meta import DiskCovering.N23.Lower.AreaCertificate.Catalog.EightWheel

@[expose] public section

namespace DiskCovering.N23.AreaCertificate.Catalog.EightWheel

def actual : List Record := EightWheelBlock000.entries ++ EightWheelBlock001.entries

theorem actual_checked : actual.all AreaCertificate.check = true := by
  simp only [actual, List.all_append, EightWheelBlock000.checked, EightWheelBlock001.checked, Bool.and_self]

/-- Only light decoding/projection is evaluated here, not the matrix gates. -/
theorem source_binding : actual.map Record.source = sources := by
  native_decide

theorem certified_of_mem (s : Source) (hs : s ∈ sources) : CertifiedSource s := by
  rw [← source_binding] at hs
  obtain ⟨record, hrecord, hsource⟩ := List.mem_map.mp hs
  exact ⟨record, List.all_eq_true.mp actual_checked record hrecord, hsource⟩

attribute [irreducible] actual

end DiskCovering.N23.AreaCertificate.Catalog.EightWheel
