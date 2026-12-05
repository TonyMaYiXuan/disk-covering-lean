module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock002
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock002

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock002_binding :
    (Decode.rows DBMBlock002.code).map (List.map Record.source) = some dBMBlock002 := by
  native_decide

theorem dBMBlock002_certified (s : Source) (hs : s ∈ dBMBlock002) : CertifiedSource s := by
  have h := dBMBlock002_binding
  rw [DBMBlock002.block_sound.1] at h
  have he : DBMBlock002.rows.map Record.source = dBMBlock002 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock002.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
