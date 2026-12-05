module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock004
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock004

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock004_binding :
    (Decode.rows DBMBlock004.code).map (List.map Record.source) = some dBMBlock004 := by
  native_decide

theorem dBMBlock004_certified (s : Source) (hs : s ∈ dBMBlock004) : CertifiedSource s := by
  have h := dBMBlock004_binding
  rw [DBMBlock004.block_sound.1] at h
  have he : DBMBlock004.rows.map Record.source = dBMBlock004 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock004.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
