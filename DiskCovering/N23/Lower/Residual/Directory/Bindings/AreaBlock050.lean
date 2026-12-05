module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock050
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock050

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock050_binding :
    (Decode.rows AreaBlock050.code).map (List.map Record.source) = some areaBlock050 := by
  native_decide

theorem areaBlock050_certified (s : Source) (hs : s ∈ areaBlock050) : CertifiedSource s := by
  have h := areaBlock050_binding
  rw [AreaBlock050.block_sound.1] at h
  have he : AreaBlock050.rows.map Record.source = areaBlock050 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock050.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
