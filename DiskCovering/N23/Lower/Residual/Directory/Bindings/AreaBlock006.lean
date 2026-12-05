module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock006
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock006

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock006_binding :
    (Decode.rows AreaBlock006.code).map (List.map Record.source) = some areaBlock006 := by
  native_decide

theorem areaBlock006_certified (s : Source) (hs : s ∈ areaBlock006) : CertifiedSource s := by
  have h := areaBlock006_binding
  rw [AreaBlock006.block_sound.1] at h
  have he : AreaBlock006.rows.map Record.source = areaBlock006 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock006.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
