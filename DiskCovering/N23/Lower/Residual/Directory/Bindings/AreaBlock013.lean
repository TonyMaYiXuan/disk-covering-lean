module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock013
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock013

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock013_binding :
    (Decode.rows AreaBlock013.code).map (List.map Record.source) = some areaBlock013 := by
  native_decide

theorem areaBlock013_certified (s : Source) (hs : s ∈ areaBlock013) : CertifiedSource s := by
  have h := areaBlock013_binding
  rw [AreaBlock013.block_sound.1] at h
  have he : AreaBlock013.rows.map Record.source = areaBlock013 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock013.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
