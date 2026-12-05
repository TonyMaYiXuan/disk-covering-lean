module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock035
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock035

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock035_binding :
    (Decode.rows AreaBlock035.code).map (List.map Record.source) = some areaBlock035 := by
  native_decide

theorem areaBlock035_certified (s : Source) (hs : s ∈ areaBlock035) : CertifiedSource s := by
  have h := areaBlock035_binding
  rw [AreaBlock035.block_sound.1] at h
  have he : AreaBlock035.rows.map Record.source = areaBlock035 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock035.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
