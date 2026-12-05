module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock040
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock040

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock040_binding :
    (Decode.rows AreaBlock040.code).map (List.map Record.source) = some areaBlock040 := by
  native_decide

theorem areaBlock040_certified (s : Source) (hs : s ∈ areaBlock040) : CertifiedSource s := by
  have h := areaBlock040_binding
  rw [AreaBlock040.block_sound.1] at h
  have he : AreaBlock040.rows.map Record.source = areaBlock040 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock040.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
