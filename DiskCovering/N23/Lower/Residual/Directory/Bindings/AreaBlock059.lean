module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock059
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock059

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock059_binding :
    (Decode.rows AreaBlock059.code).map (List.map Record.source) = some areaBlock059 := by
  native_decide

theorem areaBlock059_certified (s : Source) (hs : s ∈ areaBlock059) : CertifiedSource s := by
  have h := areaBlock059_binding
  rw [AreaBlock059.block_sound.1] at h
  have he : AreaBlock059.rows.map Record.source = areaBlock059 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock059.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
