module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock024
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock024

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock024_binding :
    (Decode.rows DBMBlock024.code).map (List.map Record.source) = some dBMBlock024 := by
  native_decide

theorem dBMBlock024_certified (s : Source) (hs : s ∈ dBMBlock024) : CertifiedSource s := by
  have h := dBMBlock024_binding
  rw [DBMBlock024.block_sound.1] at h
  have he : DBMBlock024.rows.map Record.source = dBMBlock024 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock024.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
