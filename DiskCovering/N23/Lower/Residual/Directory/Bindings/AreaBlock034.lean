module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock034
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock034

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock034_binding :
    (Decode.rows AreaBlock034.code).map (List.map Record.source) = some areaBlock034 := by
  native_decide

theorem areaBlock034_certified (s : Source) (hs : s ∈ areaBlock034) : CertifiedSource s := by
  have h := areaBlock034_binding
  rw [AreaBlock034.block_sound.1] at h
  have he : AreaBlock034.rows.map Record.source = areaBlock034 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock034.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
