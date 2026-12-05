module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock023
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock023

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock023_binding :
    (Decode.rows AreaBlock023.code).map (List.map Record.source) = some areaBlock023 := by
  native_decide

theorem areaBlock023_certified (s : Source) (hs : s ∈ areaBlock023) : CertifiedSource s := by
  have h := areaBlock023_binding
  rw [AreaBlock023.block_sound.1] at h
  have he : AreaBlock023.rows.map Record.source = areaBlock023 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock023.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
