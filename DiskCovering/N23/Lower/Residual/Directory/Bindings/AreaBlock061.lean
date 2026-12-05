module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock061
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock061

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock061_binding :
    (Decode.rows AreaBlock061.code).map (List.map Record.source) = some areaBlock061 := by
  native_decide

theorem areaBlock061_certified (s : Source) (hs : s ∈ areaBlock061) : CertifiedSource s := by
  have h := areaBlock061_binding
  rw [AreaBlock061.block_sound.1] at h
  have he : AreaBlock061.rows.map Record.source = areaBlock061 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock061.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
