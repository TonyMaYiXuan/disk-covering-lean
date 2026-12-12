module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk007
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk007

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock042_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock042.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock042 := by
  native_decide

theorem areaBlock042_certified (s : Source) (hs : s ∈ areaBlock042) : CertifiedSource s := by
  have h := areaBlock042_binding
  rw [Checks.AreaBlock042.block_sound.1] at h
  have he : Checks.AreaBlock042.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock042 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock042.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock043_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock043.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock043 := by
  native_decide

theorem areaBlock043_certified (s : Source) (hs : s ∈ areaBlock043) : CertifiedSource s := by
  have h := areaBlock043_binding
  rw [Checks.AreaBlock043.block_sound.1] at h
  have he : Checks.AreaBlock043.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock043 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock043.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock044_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock044.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock044 := by
  native_decide

theorem areaBlock044_certified (s : Source) (hs : s ∈ areaBlock044) : CertifiedSource s := by
  have h := areaBlock044_binding
  rw [Checks.AreaBlock044.block_sound.1] at h
  have he : Checks.AreaBlock044.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock044 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock044.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock045_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock045.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock045 := by
  native_decide

theorem areaBlock045_certified (s : Source) (hs : s ∈ areaBlock045) : CertifiedSource s := by
  have h := areaBlock045_binding
  rw [Checks.AreaBlock045.block_sound.1] at h
  have he : Checks.AreaBlock045.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock045 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock045.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock046_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock046.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock046 := by
  native_decide

theorem areaBlock046_certified (s : Source) (hs : s ∈ areaBlock046) : CertifiedSource s := by
  have h := areaBlock046_binding
  rw [Checks.AreaBlock046.block_sound.1] at h
  have he : Checks.AreaBlock046.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock046 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock046.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock047_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock047.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock047 := by
  native_decide

theorem areaBlock047_certified (s : Source) (hs : s ∈ areaBlock047) : CertifiedSource s := by
  have h := areaBlock047_binding
  rw [Checks.AreaBlock047.block_sound.1] at h
  have he : Checks.AreaBlock047.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock047 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock047.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
