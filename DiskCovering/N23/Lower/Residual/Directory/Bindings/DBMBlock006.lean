module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock006
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock006

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock006_binding :
    (Decode.rows DBMBlock006.code).map (List.map Record.source) = some dBMBlock006 := by
  native_decide

theorem dBMBlock006_certified (s : Source) (hs : s ∈ dBMBlock006) : CertifiedSource s := by
  have h := dBMBlock006_binding
  rw [DBMBlock006.block_sound.1] at h
  have he : DBMBlock006.rows.map Record.source = dBMBlock006 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock006.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
