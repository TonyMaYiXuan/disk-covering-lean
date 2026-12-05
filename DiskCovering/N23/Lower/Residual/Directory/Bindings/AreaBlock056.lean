module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock056
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock056

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock056_binding :
    (Decode.rows AreaBlock056.code).map (List.map Record.source) = some areaBlock056 := by
  native_decide

theorem areaBlock056_certified (s : Source) (hs : s ∈ areaBlock056) : CertifiedSource s := by
  have h := areaBlock056_binding
  rw [AreaBlock056.block_sound.1] at h
  have he : AreaBlock056.rows.map Record.source = areaBlock056 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock056.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
