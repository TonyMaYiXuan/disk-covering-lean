module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock001
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock001

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock001_binding :
    (Decode.rows DBMBlock001.code).map (List.map Record.source) = some dBMBlock001 := by
  native_decide

theorem dBMBlock001_certified (s : Source) (hs : s ∈ dBMBlock001) : CertifiedSource s := by
  have h := dBMBlock001_binding
  rw [DBMBlock001.block_sound.1] at h
  have he : DBMBlock001.rows.map Record.source = dBMBlock001 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock001.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
