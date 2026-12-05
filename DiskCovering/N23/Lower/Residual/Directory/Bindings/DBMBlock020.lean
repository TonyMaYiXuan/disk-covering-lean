module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock020
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock020

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock020_binding :
    (Decode.rows DBMBlock020.code).map (List.map Record.source) = some dBMBlock020 := by
  native_decide

theorem dBMBlock020_certified (s : Source) (hs : s ∈ dBMBlock020) : CertifiedSource s := by
  have h := dBMBlock020_binding
  rw [DBMBlock020.block_sound.1] at h
  have he : DBMBlock020.rows.map Record.source = dBMBlock020 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock020.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
