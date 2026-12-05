module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock016
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock016

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock016_binding :
    (Decode.rows DBMBlock016.code).map (List.map Record.source) = some dBMBlock016 := by
  native_decide

theorem dBMBlock016_certified (s : Source) (hs : s ∈ dBMBlock016) : CertifiedSource s := by
  have h := dBMBlock016_binding
  rw [DBMBlock016.block_sound.1] at h
  have he : DBMBlock016.rows.map Record.source = dBMBlock016 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock016.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
