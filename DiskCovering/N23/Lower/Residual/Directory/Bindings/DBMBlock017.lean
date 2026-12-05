module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock017
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock017

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock017_binding :
    (Decode.rows DBMBlock017.code).map (List.map Record.source) = some dBMBlock017 := by
  native_decide

theorem dBMBlock017_certified (s : Source) (hs : s ∈ dBMBlock017) : CertifiedSource s := by
  have h := dBMBlock017_binding
  rw [DBMBlock017.block_sound.1] at h
  have he : DBMBlock017.rows.map Record.source = dBMBlock017 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock017.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
