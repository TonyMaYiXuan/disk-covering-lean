module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock007
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock007

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock007_binding :
    (Decode.rows DBMBlock007.code).map (List.map Record.source) = some dBMBlock007 := by
  native_decide

theorem dBMBlock007_certified (s : Source) (hs : s ∈ dBMBlock007) : CertifiedSource s := by
  have h := dBMBlock007_binding
  rw [DBMBlock007.block_sound.1] at h
  have he : DBMBlock007.rows.map Record.source = dBMBlock007 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock007.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
