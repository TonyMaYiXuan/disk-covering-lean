module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock023
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock023

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock023_binding :
    (Decode.rows DBMBlock023.code).map (List.map Record.source) = some dBMBlock023 := by
  native_decide

theorem dBMBlock023_certified (s : Source) (hs : s ∈ dBMBlock023) : CertifiedSource s := by
  have h := dBMBlock023_binding
  rw [DBMBlock023.block_sound.1] at h
  have he : DBMBlock023.rows.map Record.source = dBMBlock023 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock023.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
