module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock003
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock003

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock003_binding :
    (Decode.rows AreaBlock003.code).map (List.map Record.source) = some areaBlock003 := by
  native_decide

theorem areaBlock003_certified (s : Source) (hs : s ∈ areaBlock003) : CertifiedSource s := by
  have h := areaBlock003_binding
  rw [AreaBlock003.block_sound.1] at h
  have he : AreaBlock003.rows.map Record.source = areaBlock003 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock003.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
