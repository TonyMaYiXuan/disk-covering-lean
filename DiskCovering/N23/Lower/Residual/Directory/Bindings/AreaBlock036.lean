module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock036
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock036

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock036_binding :
    (Decode.rows AreaBlock036.code).map (List.map Record.source) = some areaBlock036 := by
  native_decide

theorem areaBlock036_certified (s : Source) (hs : s ∈ areaBlock036) : CertifiedSource s := by
  have h := areaBlock036_binding
  rw [AreaBlock036.block_sound.1] at h
  have he : AreaBlock036.rows.map Record.source = areaBlock036 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock036.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
