module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock021
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock021

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock021_binding :
    (Decode.rows DBMBlock021.code).map (List.map Record.source) = some dBMBlock021 := by
  native_decide

theorem dBMBlock021_certified (s : Source) (hs : s ∈ dBMBlock021) : CertifiedSource s := by
  have h := dBMBlock021_binding
  rw [DBMBlock021.block_sound.1] at h
  have he : DBMBlock021.rows.map Record.source = dBMBlock021 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock021.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
