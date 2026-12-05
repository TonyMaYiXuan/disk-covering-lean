module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock008
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock008

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock008_binding :
    (Decode.rows AreaBlock008.code).map (List.map Record.source) = some areaBlock008 := by
  native_decide

theorem areaBlock008_certified (s : Source) (hs : s ∈ areaBlock008) : CertifiedSource s := by
  have h := areaBlock008_binding
  rw [AreaBlock008.block_sound.1] at h
  have he : AreaBlock008.rows.map Record.source = areaBlock008 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock008.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
