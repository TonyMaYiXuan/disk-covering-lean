module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk000
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk000

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock000_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock000.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock000 := by
  native_decide

theorem areaBlock000_certified (s : Source) (hs : s ∈ areaBlock000) : CertifiedSource s := by
  have h := areaBlock000_binding
  rw [Checks.AreaBlock000.block_sound.1] at h
  have he : Checks.AreaBlock000.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock000 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock000.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock001_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock001.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock001 := by
  native_decide

theorem areaBlock001_certified (s : Source) (hs : s ∈ areaBlock001) : CertifiedSource s := by
  have h := areaBlock001_binding
  rw [Checks.AreaBlock001.block_sound.1] at h
  have he : Checks.AreaBlock001.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock001 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock001.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock002_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock002.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock002 := by
  native_decide

theorem areaBlock002_certified (s : Source) (hs : s ∈ areaBlock002) : CertifiedSource s := by
  have h := areaBlock002_binding
  rw [Checks.AreaBlock002.block_sound.1] at h
  have he : Checks.AreaBlock002.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock002 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock002.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock003_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock003.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock003 := by
  native_decide

theorem areaBlock003_certified (s : Source) (hs : s ∈ areaBlock003) : CertifiedSource s := by
  have h := areaBlock003_binding
  rw [Checks.AreaBlock003.block_sound.1] at h
  have he : Checks.AreaBlock003.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock003 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock003.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock004_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock004.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock004 := by
  native_decide

theorem areaBlock004_certified (s : Source) (hs : s ∈ areaBlock004) : CertifiedSource s := by
  have h := areaBlock004_binding
  rw [Checks.AreaBlock004.block_sound.1] at h
  have he : Checks.AreaBlock004.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock004 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock004.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock005_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock005.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock005 := by
  native_decide

theorem areaBlock005_certified (s : Source) (hs : s ∈ areaBlock005) : CertifiedSource s := by
  have h := areaBlock005_binding
  rw [Checks.AreaBlock005.block_sound.1] at h
  have he : Checks.AreaBlock005.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock005 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock005.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
