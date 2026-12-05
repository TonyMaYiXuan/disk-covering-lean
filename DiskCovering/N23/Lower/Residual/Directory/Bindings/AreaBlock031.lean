module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock031
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock031

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock031_binding :
    (Decode.rows AreaBlock031.code).map (List.map Record.source) = some areaBlock031 := by
  native_decide

theorem areaBlock031_certified (s : Source) (hs : s ∈ areaBlock031) : CertifiedSource s := by
  have h := areaBlock031_binding
  rw [AreaBlock031.block_sound.1] at h
  have he : AreaBlock031.rows.map Record.source = areaBlock031 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock031.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
