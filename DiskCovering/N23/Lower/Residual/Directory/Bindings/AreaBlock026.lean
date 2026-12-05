module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock026
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock026

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock026_binding :
    (Decode.rows AreaBlock026.code).map (List.map Record.source) = some areaBlock026 := by
  native_decide

theorem areaBlock026_certified (s : Source) (hs : s ∈ areaBlock026) : CertifiedSource s := by
  have h := areaBlock026_binding
  rw [AreaBlock026.block_sound.1] at h
  have he : AreaBlock026.rows.map Record.source = areaBlock026 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock026.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
