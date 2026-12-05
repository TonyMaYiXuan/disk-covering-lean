module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock021
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock021

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock021_binding :
    (Decode.rows AreaBlock021.code).map (List.map Record.source) = some areaBlock021 := by
  native_decide

theorem areaBlock021_certified (s : Source) (hs : s ∈ areaBlock021) : CertifiedSource s := by
  have h := areaBlock021_binding
  rw [AreaBlock021.block_sound.1] at h
  have he : AreaBlock021.rows.map Record.source = areaBlock021 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock021.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
