module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock022
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock022

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock022_binding :
    (Decode.rows DBMBlock022.code).map (List.map Record.source) = some dBMBlock022 := by
  native_decide

theorem dBMBlock022_certified (s : Source) (hs : s ∈ dBMBlock022) : CertifiedSource s := by
  have h := dBMBlock022_binding
  rw [DBMBlock022.block_sound.1] at h
  have he : DBMBlock022.rows.map Record.source = dBMBlock022 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock022.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
