module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock051
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock051

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock051_binding :
    (Decode.rows AreaBlock051.code).map (List.map Record.source) = some areaBlock051 := by
  native_decide

theorem areaBlock051_certified (s : Source) (hs : s ∈ areaBlock051) : CertifiedSource s := by
  have h := areaBlock051_binding
  rw [AreaBlock051.block_sound.1] at h
  have he : AreaBlock051.rows.map Record.source = areaBlock051 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock051.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
