module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock054
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock054

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock054_binding :
    (Decode.rows AreaBlock054.code).map (List.map Record.source) = some areaBlock054 := by
  native_decide

theorem areaBlock054_certified (s : Source) (hs : s ∈ areaBlock054) : CertifiedSource s := by
  have h := areaBlock054_binding
  rw [AreaBlock054.block_sound.1] at h
  have he : AreaBlock054.rows.map Record.source = areaBlock054 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock054.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
