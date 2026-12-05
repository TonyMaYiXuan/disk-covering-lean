module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.ReusedAreaBlock000
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.ReusedAreaBlock000

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem reusedAreaBlock000_binding :
    (Decode.rows ReusedAreaBlock000.code).map (List.map Record.source) = some reusedAreaBlock000 := by
  native_decide

theorem reusedAreaBlock000_certified (s : Source) (hs : s ∈ reusedAreaBlock000) : CertifiedSource s := by
  have h := reusedAreaBlock000_binding
  rw [ReusedAreaBlock000.block_sound.1] at h
  have he : ReusedAreaBlock000.rows.map Record.source = reusedAreaBlock000 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp ReusedAreaBlock000.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
