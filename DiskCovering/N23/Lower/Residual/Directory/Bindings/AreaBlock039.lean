module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock039
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock039

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock039_binding :
    (Decode.rows AreaBlock039.code).map (List.map Record.source) = some areaBlock039 := by
  native_decide

theorem areaBlock039_certified (s : Source) (hs : s ∈ areaBlock039) : CertifiedSource s := by
  have h := areaBlock039_binding
  rw [AreaBlock039.block_sound.1] at h
  have he : AreaBlock039.rows.map Record.source = areaBlock039 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock039.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
