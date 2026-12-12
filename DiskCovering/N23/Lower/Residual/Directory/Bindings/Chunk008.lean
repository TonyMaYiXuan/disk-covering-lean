module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk008
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk008

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock048_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock048.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock048 := by
  native_decide

theorem areaBlock048_certified (s : Source) (hs : s ∈ areaBlock048) : CertifiedSource s := by
  have h := areaBlock048_binding
  rw [Checks.AreaBlock048.block_sound.1] at h
  have he : Checks.AreaBlock048.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock048 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock048.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock049_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock049.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock049 := by
  native_decide

theorem areaBlock049_certified (s : Source) (hs : s ∈ areaBlock049) : CertifiedSource s := by
  have h := areaBlock049_binding
  rw [Checks.AreaBlock049.block_sound.1] at h
  have he : Checks.AreaBlock049.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock049 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock049.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock050_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock050.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock050 := by
  native_decide

theorem areaBlock050_certified (s : Source) (hs : s ∈ areaBlock050) : CertifiedSource s := by
  have h := areaBlock050_binding
  rw [Checks.AreaBlock050.block_sound.1] at h
  have he : Checks.AreaBlock050.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock050 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock050.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock051_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock051.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock051 := by
  native_decide

theorem areaBlock051_certified (s : Source) (hs : s ∈ areaBlock051) : CertifiedSource s := by
  have h := areaBlock051_binding
  rw [Checks.AreaBlock051.block_sound.1] at h
  have he : Checks.AreaBlock051.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock051 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock051.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock052_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock052.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock052 := by
  native_decide

theorem areaBlock052_certified (s : Source) (hs : s ∈ areaBlock052) : CertifiedSource s := by
  have h := areaBlock052_binding
  rw [Checks.AreaBlock052.block_sound.1] at h
  have he : Checks.AreaBlock052.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock052 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock052.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock053_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock053.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock053 := by
  native_decide

theorem areaBlock053_certified (s : Source) (hs : s ∈ areaBlock053) : CertifiedSource s := by
  have h := areaBlock053_binding
  rw [Checks.AreaBlock053.block_sound.1] at h
  have he : Checks.AreaBlock053.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock053 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock053.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
