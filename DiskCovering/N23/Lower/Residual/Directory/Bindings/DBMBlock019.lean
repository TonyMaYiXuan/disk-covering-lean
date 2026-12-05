module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock019
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock019

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock019_binding :
    (Decode.rows DBMBlock019.code).map (List.map Record.source) = some dBMBlock019 := by
  native_decide

theorem dBMBlock019_certified (s : Source) (hs : s ∈ dBMBlock019) : CertifiedSource s := by
  have h := dBMBlock019_binding
  rw [DBMBlock019.block_sound.1] at h
  have he : DBMBlock019.rows.map Record.source = dBMBlock019 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock019.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
