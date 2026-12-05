module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock012
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock012

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock012_binding :
    (Decode.rows AreaBlock012.code).map (List.map Record.source) = some areaBlock012 := by
  native_decide

theorem areaBlock012_certified (s : Source) (hs : s ∈ areaBlock012) : CertifiedSource s := by
  have h := areaBlock012_binding
  rw [AreaBlock012.block_sound.1] at h
  have he : AreaBlock012.rows.map Record.source = areaBlock012 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock012.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
