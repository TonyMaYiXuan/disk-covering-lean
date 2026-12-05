module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock011
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock011

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock011_binding :
    (Decode.rows AreaBlock011.code).map (List.map Record.source) = some areaBlock011 := by
  native_decide

theorem areaBlock011_certified (s : Source) (hs : s ∈ areaBlock011) : CertifiedSource s := by
  have h := areaBlock011_binding
  rw [AreaBlock011.block_sound.1] at h
  have he : AreaBlock011.rows.map Record.source = areaBlock011 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock011.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
