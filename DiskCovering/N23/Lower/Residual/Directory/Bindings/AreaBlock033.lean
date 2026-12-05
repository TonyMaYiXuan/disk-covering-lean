module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock033
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock033

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock033_binding :
    (Decode.rows AreaBlock033.code).map (List.map Record.source) = some areaBlock033 := by
  native_decide

theorem areaBlock033_certified (s : Source) (hs : s ∈ areaBlock033) : CertifiedSource s := by
  have h := areaBlock033_binding
  rw [AreaBlock033.block_sound.1] at h
  have he : AreaBlock033.rows.map Record.source = areaBlock033 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock033.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
