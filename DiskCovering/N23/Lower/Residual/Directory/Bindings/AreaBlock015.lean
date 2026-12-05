module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock015
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock015

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock015_binding :
    (Decode.rows AreaBlock015.code).map (List.map Record.source) = some areaBlock015 := by
  native_decide

theorem areaBlock015_certified (s : Source) (hs : s ∈ areaBlock015) : CertifiedSource s := by
  have h := areaBlock015_binding
  rw [AreaBlock015.block_sound.1] at h
  have he : AreaBlock015.rows.map Record.source = areaBlock015 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock015.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
