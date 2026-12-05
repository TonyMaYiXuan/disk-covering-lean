module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock004
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock004

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock004_binding :
    (Decode.rows AreaBlock004.code).map (List.map Record.source) = some areaBlock004 := by
  native_decide

theorem areaBlock004_certified (s : Source) (hs : s ∈ areaBlock004) : CertifiedSource s := by
  have h := areaBlock004_binding
  rw [AreaBlock004.block_sound.1] at h
  have he : AreaBlock004.rows.map Record.source = areaBlock004 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock004.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
