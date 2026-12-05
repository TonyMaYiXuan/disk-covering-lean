module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.DBMBlock011
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.DBMBlock011

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock011_binding :
    (Decode.rows DBMBlock011.code).map (List.map Record.source) = some dBMBlock011 := by
  native_decide

theorem dBMBlock011_certified (s : Source) (hs : s ∈ dBMBlock011) : CertifiedSource s := by
  have h := dBMBlock011_binding
  rw [DBMBlock011.block_sound.1] at h
  have he : DBMBlock011.rows.map Record.source = dBMBlock011 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp DBMBlock011.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
