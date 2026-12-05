module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock047
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock047

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock047_binding :
    (Decode.rows AreaBlock047.code).map (List.map Record.source) = some areaBlock047 := by
  native_decide

theorem areaBlock047_certified (s : Source) (hs : s ∈ areaBlock047) : CertifiedSource s := by
  have h := areaBlock047_binding
  rw [AreaBlock047.block_sound.1] at h
  have he : AreaBlock047.rows.map Record.source = areaBlock047 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock047.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
