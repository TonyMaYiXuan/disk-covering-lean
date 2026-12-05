module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock010
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock010

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock010_binding :
    (Decode.rows DBMBlock010.code).map (List.map Record.source) = some dBMBlock010 := by
  native_decide

theorem dBMBlock010_certified (s : Source) (hs : s ∈ dBMBlock010) : CertifiedSource s := by
  have h := dBMBlock010_binding
  rw [DBMBlock010.block_sound.1] at h
  have he : DBMBlock010.rows.map Record.source = dBMBlock010 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock010.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
