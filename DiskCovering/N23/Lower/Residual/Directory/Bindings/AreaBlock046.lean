module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock046
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock046

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock046_binding :
    (Decode.rows AreaBlock046.code).map (List.map Record.source) = some areaBlock046 := by
  native_decide

theorem areaBlock046_certified (s : Source) (hs : s ∈ areaBlock046) : CertifiedSource s := by
  have h := areaBlock046_binding
  rw [AreaBlock046.block_sound.1] at h
  have he : AreaBlock046.rows.map Record.source = areaBlock046 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock046.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
