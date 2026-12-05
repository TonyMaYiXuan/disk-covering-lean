module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock037
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock037

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock037_binding :
    (Decode.rows AreaBlock037.code).map (List.map Record.source) = some areaBlock037 := by
  native_decide

theorem areaBlock037_certified (s : Source) (hs : s ∈ areaBlock037) : CertifiedSource s := by
  have h := areaBlock037_binding
  rw [AreaBlock037.block_sound.1] at h
  have he : AreaBlock037.rows.map Record.source = areaBlock037 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock037.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
