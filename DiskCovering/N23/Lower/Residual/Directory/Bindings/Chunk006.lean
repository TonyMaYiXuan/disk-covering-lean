module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk006
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk006

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock036_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock036.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock036 := by
  native_decide

theorem areaBlock036_certified (s : Source) (hs : s ∈ areaBlock036) : CertifiedSource s := by
  have h := areaBlock036_binding
  rw [Checks.AreaBlock036.block_sound.1] at h
  have he : Checks.AreaBlock036.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock036 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock036.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock037_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock037.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock037 := by
  native_decide

theorem areaBlock037_certified (s : Source) (hs : s ∈ areaBlock037) : CertifiedSource s := by
  have h := areaBlock037_binding
  rw [Checks.AreaBlock037.block_sound.1] at h
  have he : Checks.AreaBlock037.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock037 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock037.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock038_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock038.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock038 := by
  native_decide

theorem areaBlock038_certified (s : Source) (hs : s ∈ areaBlock038) : CertifiedSource s := by
  have h := areaBlock038_binding
  rw [Checks.AreaBlock038.block_sound.1] at h
  have he : Checks.AreaBlock038.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock038 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock038.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock039_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock039.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock039 := by
  native_decide

theorem areaBlock039_certified (s : Source) (hs : s ∈ areaBlock039) : CertifiedSource s := by
  have h := areaBlock039_binding
  rw [Checks.AreaBlock039.block_sound.1] at h
  have he : Checks.AreaBlock039.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock039 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock039.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock040_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock040.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock040 := by
  native_decide

theorem areaBlock040_certified (s : Source) (hs : s ∈ areaBlock040) : CertifiedSource s := by
  have h := areaBlock040_binding
  rw [Checks.AreaBlock040.block_sound.1] at h
  have he : Checks.AreaBlock040.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock040 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock040.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock041_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock041.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock041 := by
  native_decide

theorem areaBlock041_certified (s : Source) (hs : s ∈ areaBlock041) : CertifiedSource s := by
  have h := areaBlock041_binding
  rw [Checks.AreaBlock041.block_sound.1] at h
  have he : Checks.AreaBlock041.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock041 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock041.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
