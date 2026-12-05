module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock062
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock062

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock062_binding :
    (Decode.rows AreaBlock062.code).map (List.map Record.source) = some areaBlock062 := by
  native_decide

theorem areaBlock062_certified (s : Source) (hs : s ∈ areaBlock062) : CertifiedSource s := by
  have h := areaBlock062_binding
  rw [AreaBlock062.block_sound.1] at h
  have he : AreaBlock062.rows.map Record.source = areaBlock062 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock062.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
