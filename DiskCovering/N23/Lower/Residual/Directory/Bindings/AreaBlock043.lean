module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock043
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock043

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock043_binding :
    (Decode.rows AreaBlock043.code).map (List.map Record.source) = some areaBlock043 := by
  native_decide

theorem areaBlock043_certified (s : Source) (hs : s ∈ areaBlock043) : CertifiedSource s := by
  have h := areaBlock043_binding
  rw [AreaBlock043.block_sound.1] at h
  have he : AreaBlock043.rows.map Record.source = areaBlock043 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock043.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
