module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock022
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock022

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock022_binding :
    (Decode.rows AreaBlock022.code).map (List.map Record.source) = some areaBlock022 := by
  native_decide

theorem areaBlock022_certified (s : Source) (hs : s ∈ areaBlock022) : CertifiedSource s := by
  have h := areaBlock022_binding
  rw [AreaBlock022.block_sound.1] at h
  have he : AreaBlock022.rows.map Record.source = areaBlock022 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock022.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
