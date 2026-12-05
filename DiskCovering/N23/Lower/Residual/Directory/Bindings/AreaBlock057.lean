module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock057
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock057

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock057_binding :
    (Decode.rows AreaBlock057.code).map (List.map Record.source) = some areaBlock057 := by
  native_decide

theorem areaBlock057_certified (s : Source) (hs : s ∈ areaBlock057) : CertifiedSource s := by
  have h := areaBlock057_binding
  rw [AreaBlock057.block_sound.1] at h
  have he : AreaBlock057.rows.map Record.source = areaBlock057 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock057.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
