module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock024
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock024

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock024_binding :
    (Decode.rows AreaBlock024.code).map (List.map Record.source) = some areaBlock024 := by
  native_decide

theorem areaBlock024_certified (s : Source) (hs : s ∈ areaBlock024) : CertifiedSource s := by
  have h := areaBlock024_binding
  rw [AreaBlock024.block_sound.1] at h
  have he : AreaBlock024.rows.map Record.source = areaBlock024 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock024.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
