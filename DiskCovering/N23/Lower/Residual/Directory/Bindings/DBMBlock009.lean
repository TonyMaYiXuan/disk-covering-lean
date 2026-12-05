module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock009
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock009

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock009_binding :
    (Decode.rows DBMBlock009.code).map (List.map Record.source) = some dBMBlock009 := by
  native_decide

theorem dBMBlock009_certified (s : Source) (hs : s ∈ dBMBlock009) : CertifiedSource s := by
  have h := dBMBlock009_binding
  rw [DBMBlock009.block_sound.1] at h
  have he : DBMBlock009.rows.map Record.source = dBMBlock009 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock009.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
