module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock055
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock055

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock055_binding :
    (Decode.rows AreaBlock055.code).map (List.map Record.source) = some areaBlock055 := by
  native_decide

theorem areaBlock055_certified (s : Source) (hs : s ∈ areaBlock055) : CertifiedSource s := by
  have h := areaBlock055_binding
  rw [AreaBlock055.block_sound.1] at h
  have he : AreaBlock055.rows.map Record.source = areaBlock055 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock055.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
