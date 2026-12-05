module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock012
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock012

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock012_binding :
    (Decode.rows DBMBlock012.code).map (List.map Record.source) = some dBMBlock012 := by
  native_decide

theorem dBMBlock012_certified (s : Source) (hs : s ∈ dBMBlock012) : CertifiedSource s := by
  have h := dBMBlock012_binding
  rw [DBMBlock012.block_sound.1] at h
  have he : DBMBlock012.rows.map Record.source = dBMBlock012 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock012.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
