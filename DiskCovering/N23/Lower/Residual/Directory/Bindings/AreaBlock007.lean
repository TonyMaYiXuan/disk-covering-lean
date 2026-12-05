module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock007
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock007

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock007_binding :
    (Decode.rows AreaBlock007.code).map (List.map Record.source) = some areaBlock007 := by
  native_decide

theorem areaBlock007_certified (s : Source) (hs : s ∈ areaBlock007) : CertifiedSource s := by
  have h := areaBlock007_binding
  rw [AreaBlock007.block_sound.1] at h
  have he : AreaBlock007.rows.map Record.source = areaBlock007 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock007.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
