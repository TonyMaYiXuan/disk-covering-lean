module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk010
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk010

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock060_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock060.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock060 := by
  native_decide

theorem areaBlock060_certified (s : Source) (hs : s ∈ areaBlock060) : CertifiedSource s := by
  have h := areaBlock060_binding
  rw [Checks.AreaBlock060.block_sound.1] at h
  have he : Checks.AreaBlock060.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock060 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock060.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock061_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock061.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock061 := by
  native_decide

theorem areaBlock061_certified (s : Source) (hs : s ∈ areaBlock061) : CertifiedSource s := by
  have h := areaBlock061_binding
  rw [Checks.AreaBlock061.block_sound.1] at h
  have he : Checks.AreaBlock061.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock061 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock061.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock062_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock062.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock062 := by
  native_decide

theorem areaBlock062_certified (s : Source) (hs : s ∈ areaBlock062) : CertifiedSource s := by
  have h := areaBlock062_binding
  rw [Checks.AreaBlock062.block_sound.1] at h
  have he : Checks.AreaBlock062.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock062 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock062.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock063_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock063.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock063 := by
  native_decide

theorem areaBlock063_certified (s : Source) (hs : s ∈ areaBlock063) : CertifiedSource s := by
  have h := areaBlock063_binding
  rw [Checks.AreaBlock063.block_sound.1] at h
  have he : Checks.AreaBlock063.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock063 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock063.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock000_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock000.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock000 := by
  native_decide

theorem dBMBlock000_certified (s : Source) (hs : s ∈ dBMBlock000) : CertifiedSource s := by
  have h := dBMBlock000_binding
  rw [Checks.DBMBlock000.block_sound.1] at h
  have he : Checks.DBMBlock000.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock000 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock000.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock001_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock001.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock001 := by
  native_decide

theorem dBMBlock001_certified (s : Source) (hs : s ∈ dBMBlock001) : CertifiedSource s := by
  have h := dBMBlock001_binding
  rw [Checks.DBMBlock001.block_sound.1] at h
  have he : Checks.DBMBlock001.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock001 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock001.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
