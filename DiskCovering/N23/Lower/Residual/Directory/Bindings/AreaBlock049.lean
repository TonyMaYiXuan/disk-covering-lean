module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock049
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock049

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock049_binding :
    (Decode.rows AreaBlock049.code).map (List.map Record.source) = some areaBlock049 := by
  native_decide

theorem areaBlock049_certified (s : Source) (hs : s ∈ areaBlock049) : CertifiedSource s := by
  have h := areaBlock049_binding
  rw [AreaBlock049.block_sound.1] at h
  have he : AreaBlock049.rows.map Record.source = areaBlock049 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock049.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
