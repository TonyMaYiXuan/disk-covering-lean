module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock025
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock025

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock025_binding :
    (Decode.rows AreaBlock025.code).map (List.map Record.source) = some areaBlock025 := by
  native_decide

theorem areaBlock025_certified (s : Source) (hs : s ∈ areaBlock025) : CertifiedSource s := by
  have h := areaBlock025_binding
  rw [AreaBlock025.block_sound.1] at h
  have he : AreaBlock025.rows.map Record.source = areaBlock025 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock025.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
