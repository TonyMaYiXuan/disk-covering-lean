module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock000
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock000

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock000_binding :
    (Decode.rows AreaBlock000.code).map (List.map Record.source) = some areaBlock000 := by
  native_decide

theorem areaBlock000_certified (s : Source) (hs : s ∈ areaBlock000) : CertifiedSource s := by
  have h := areaBlock000_binding
  rw [AreaBlock000.block_sound.1] at h
  have he : AreaBlock000.rows.map Record.source = areaBlock000 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock000.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
