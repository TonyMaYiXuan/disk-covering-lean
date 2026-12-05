module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock008
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock008

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock008_binding :
    (Decode.rows DBMBlock008.code).map (List.map Record.source) = some dBMBlock008 := by
  native_decide

theorem dBMBlock008_certified (s : Source) (hs : s ∈ dBMBlock008) : CertifiedSource s := by
  have h := dBMBlock008_binding
  rw [DBMBlock008.block_sound.1] at h
  have he : DBMBlock008.rows.map Record.source = dBMBlock008 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock008.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
