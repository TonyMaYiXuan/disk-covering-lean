module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock016
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock016

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock016_binding :
    (Decode.rows AreaBlock016.code).map (List.map Record.source) = some areaBlock016 := by
  native_decide

theorem areaBlock016_certified (s : Source) (hs : s ∈ areaBlock016) : CertifiedSource s := by
  have h := areaBlock016_binding
  rw [AreaBlock016.block_sound.1] at h
  have he : AreaBlock016.rows.map Record.source = areaBlock016 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock016.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
