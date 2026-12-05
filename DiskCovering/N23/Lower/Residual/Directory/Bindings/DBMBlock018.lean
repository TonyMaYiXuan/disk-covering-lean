module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock018
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock018

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock018_binding :
    (Decode.rows DBMBlock018.code).map (List.map Record.source) = some dBMBlock018 := by
  native_decide

theorem dBMBlock018_certified (s : Source) (hs : s ∈ dBMBlock018) : CertifiedSource s := by
  have h := dBMBlock018_binding
  rw [DBMBlock018.block_sound.1] at h
  have he : DBMBlock018.rows.map Record.source = dBMBlock018 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock018.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
