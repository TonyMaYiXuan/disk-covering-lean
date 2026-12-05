module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock042
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock042

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock042_binding :
    (Decode.rows AreaBlock042.code).map (List.map Record.source) = some areaBlock042 := by
  native_decide

theorem areaBlock042_certified (s : Source) (hs : s ∈ areaBlock042) : CertifiedSource s := by
  have h := areaBlock042_binding
  rw [AreaBlock042.block_sound.1] at h
  have he : AreaBlock042.rows.map Record.source = areaBlock042 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock042.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
