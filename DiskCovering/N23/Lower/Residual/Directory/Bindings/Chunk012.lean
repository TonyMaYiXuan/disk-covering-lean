module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk012
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk012

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock008_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock008.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock008 := by
  native_decide

theorem dBMBlock008_certified (s : Source) (hs : s ∈ dBMBlock008) : CertifiedSource s := by
  have h := dBMBlock008_binding
  rw [Checks.DBMBlock008.block_sound.1] at h
  have he : Checks.DBMBlock008.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock008 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock008.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock009_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock009.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock009 := by
  native_decide

theorem dBMBlock009_certified (s : Source) (hs : s ∈ dBMBlock009) : CertifiedSource s := by
  have h := dBMBlock009_binding
  rw [Checks.DBMBlock009.block_sound.1] at h
  have he : Checks.DBMBlock009.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock009 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock009.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock010_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock010.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock010 := by
  native_decide

theorem dBMBlock010_certified (s : Source) (hs : s ∈ dBMBlock010) : CertifiedSource s := by
  have h := dBMBlock010_binding
  rw [Checks.DBMBlock010.block_sound.1] at h
  have he : Checks.DBMBlock010.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock010 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock010.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock011_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock011.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock011 := by
  native_decide

theorem dBMBlock011_certified (s : Source) (hs : s ∈ dBMBlock011) : CertifiedSource s := by
  have h := dBMBlock011_binding
  rw [Checks.DBMBlock011.block_sound.1] at h
  have he : Checks.DBMBlock011.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock011 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock011.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock012_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock012.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock012 := by
  native_decide

theorem dBMBlock012_certified (s : Source) (hs : s ∈ dBMBlock012) : CertifiedSource s := by
  have h := dBMBlock012_binding
  rw [Checks.DBMBlock012.block_sound.1] at h
  have he : Checks.DBMBlock012.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock012 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock012.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock013_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock013.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock013 := by
  native_decide

theorem dBMBlock013_certified (s : Source) (hs : s ∈ dBMBlock013) : CertifiedSource s := by
  have h := dBMBlock013_binding
  rw [Checks.DBMBlock013.block_sound.1] at h
  have he : Checks.DBMBlock013.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock013 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock013.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
