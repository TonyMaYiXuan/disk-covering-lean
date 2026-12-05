module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock019
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock019

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock019_binding :
    (Decode.rows AreaBlock019.code).map (List.map Record.source) = some areaBlock019 := by
  native_decide

theorem areaBlock019_certified (s : Source) (hs : s ∈ areaBlock019) : CertifiedSource s := by
  have h := areaBlock019_binding
  rw [AreaBlock019.block_sound.1] at h
  have he : AreaBlock019.rows.map Record.source = areaBlock019 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock019.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
