module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock002
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock002

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock002_binding :
    (Decode.rows AreaBlock002.code).map (List.map Record.source) = some areaBlock002 := by
  native_decide

theorem areaBlock002_certified (s : Source) (hs : s ∈ areaBlock002) : CertifiedSource s := by
  have h := areaBlock002_binding
  rw [AreaBlock002.block_sound.1] at h
  have he : AreaBlock002.rows.map Record.source = areaBlock002 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock002.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
