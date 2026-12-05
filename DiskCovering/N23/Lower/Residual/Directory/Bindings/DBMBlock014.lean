module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock014
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock014

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock014_binding :
    (Decode.rows DBMBlock014.code).map (List.map Record.source) = some dBMBlock014 := by
  native_decide

theorem dBMBlock014_certified (s : Source) (hs : s ∈ dBMBlock014) : CertifiedSource s := by
  have h := dBMBlock014_binding
  rw [DBMBlock014.block_sound.1] at h
  have he : DBMBlock014.rows.map Record.source = dBMBlock014 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock014.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
