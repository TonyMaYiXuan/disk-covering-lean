module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk002
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk002

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock012_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock012.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock012 := by
  native_decide

theorem areaBlock012_certified (s : Source) (hs : s ∈ areaBlock012) : CertifiedSource s := by
  have h := areaBlock012_binding
  rw [Checks.AreaBlock012.block_sound.1] at h
  have he : Checks.AreaBlock012.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock012 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock012.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock013_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock013.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock013 := by
  native_decide

theorem areaBlock013_certified (s : Source) (hs : s ∈ areaBlock013) : CertifiedSource s := by
  have h := areaBlock013_binding
  rw [Checks.AreaBlock013.block_sound.1] at h
  have he : Checks.AreaBlock013.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock013 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock013.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock014_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock014.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock014 := by
  native_decide

theorem areaBlock014_certified (s : Source) (hs : s ∈ areaBlock014) : CertifiedSource s := by
  have h := areaBlock014_binding
  rw [Checks.AreaBlock014.block_sound.1] at h
  have he : Checks.AreaBlock014.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock014 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock014.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock015_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock015.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock015 := by
  native_decide

theorem areaBlock015_certified (s : Source) (hs : s ∈ areaBlock015) : CertifiedSource s := by
  have h := areaBlock015_binding
  rw [Checks.AreaBlock015.block_sound.1] at h
  have he : Checks.AreaBlock015.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock015 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock015.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock016_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock016.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock016 := by
  native_decide

theorem areaBlock016_certified (s : Source) (hs : s ∈ areaBlock016) : CertifiedSource s := by
  have h := areaBlock016_binding
  rw [Checks.AreaBlock016.block_sound.1] at h
  have he : Checks.AreaBlock016.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock016 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock016.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock017_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock017.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock017 := by
  native_decide

theorem areaBlock017_certified (s : Source) (hs : s ∈ areaBlock017) : CertifiedSource s := by
  have h := areaBlock017_binding
  rw [Checks.AreaBlock017.block_sound.1] at h
  have he : Checks.AreaBlock017.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock017 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock017.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
