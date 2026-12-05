module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.AreaBlock028
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.AreaBlock028

@[expose] public section

namespace DiskCovering.N23.Residual.Directory

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock028_binding :
    (Decode.rows AreaBlock028.code).map (List.map Record.source) = some areaBlock028 := by
  native_decide

theorem areaBlock028_certified (s : Source) (hs : s ∈ areaBlock028) : CertifiedSource s := by
  have h := areaBlock028_binding
  rw [AreaBlock028.block_sound.1] at h
  have he : AreaBlock028.rows.map Record.source = areaBlock028 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp AreaBlock028.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Residual.Directory
