module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock018
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock018

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock018_binding :
    (Decode.rows AreaBlock018.code).map (List.map Record.source) = some areaBlock018 := by
  native_decide

theorem areaBlock018_certified (s : Source) (hs : s ∈ areaBlock018) : CertifiedSource s := by
  have h := areaBlock018_binding
  rw [AreaBlock018.block_sound.1] at h
  have he : AreaBlock018.rows.map Record.source = areaBlock018 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock018.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
