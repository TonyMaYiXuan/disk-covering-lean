module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock009
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock009

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock009_binding :
    (Decode.rows AreaBlock009.code).map (List.map Record.source) = some areaBlock009 := by
  native_decide

theorem areaBlock009_certified (s : Source) (hs : s ∈ areaBlock009) : CertifiedSource s := by
  have h := areaBlock009_binding
  rw [AreaBlock009.block_sound.1] at h
  have he : AreaBlock009.rows.map Record.source = areaBlock009 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock009.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
