module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock015
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock015

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock015_binding :
    (Decode.rows DBMBlock015.code).map (List.map Record.source) = some dBMBlock015 := by
  native_decide

theorem dBMBlock015_certified (s : Source) (hs : s ∈ dBMBlock015) : CertifiedSource s := by
  have h := dBMBlock015_binding
  rw [DBMBlock015.block_sound.1] at h
  have he : DBMBlock015.rows.map Record.source = dBMBlock015 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock015.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
