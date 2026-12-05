module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock052
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock052

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock052_binding :
    (Decode.rows AreaBlock052.code).map (List.map Record.source) = some areaBlock052 := by
  native_decide

theorem areaBlock052_certified (s : Source) (hs : s ∈ areaBlock052) : CertifiedSource s := by
  have h := areaBlock052_binding
  rw [AreaBlock052.block_sound.1] at h
  have he : AreaBlock052.rows.map Record.source = areaBlock052 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock052.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
