module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock013
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock013

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock013_binding :
    (Decode.rows DBMBlock013.code).map (List.map Record.source) = some dBMBlock013 := by
  native_decide

theorem dBMBlock013_certified (s : Source) (hs : s ∈ dBMBlock013) : CertifiedSource s := by
  have h := dBMBlock013_binding
  rw [DBMBlock013.block_sound.1] at h
  have he : DBMBlock013.rows.map Record.source = dBMBlock013 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock013.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
