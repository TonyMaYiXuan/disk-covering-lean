module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock029
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock029

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock029_binding :
    (Decode.rows AreaBlock029.code).map (List.map Record.source) = some areaBlock029 := by
  native_decide

theorem areaBlock029_certified (s : Source) (hs : s ∈ areaBlock029) : CertifiedSource s := by
  have h := areaBlock029_binding
  rw [AreaBlock029.block_sound.1] at h
  have he : AreaBlock029.rows.map Record.source = areaBlock029 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock029.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
