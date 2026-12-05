module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock044
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock044

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock044_binding :
    (Decode.rows AreaBlock044.code).map (List.map Record.source) = some areaBlock044 := by
  native_decide

theorem areaBlock044_certified (s : Source) (hs : s ∈ areaBlock044) : CertifiedSource s := by
  have h := areaBlock044_binding
  rw [AreaBlock044.block_sound.1] at h
  have he : AreaBlock044.rows.map Record.source = areaBlock044 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock044.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
