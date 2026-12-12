module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk001
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk001

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock006_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock006.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock006 := by
  native_decide

theorem areaBlock006_certified (s : Source) (hs : s ∈ areaBlock006) : CertifiedSource s := by
  have h := areaBlock006_binding
  rw [Checks.AreaBlock006.block_sound.1] at h
  have he : Checks.AreaBlock006.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock006 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock006.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock007_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock007.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock007 := by
  native_decide

theorem areaBlock007_certified (s : Source) (hs : s ∈ areaBlock007) : CertifiedSource s := by
  have h := areaBlock007_binding
  rw [Checks.AreaBlock007.block_sound.1] at h
  have he : Checks.AreaBlock007.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock007 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock007.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock008_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock008.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock008 := by
  native_decide

theorem areaBlock008_certified (s : Source) (hs : s ∈ areaBlock008) : CertifiedSource s := by
  have h := areaBlock008_binding
  rw [Checks.AreaBlock008.block_sound.1] at h
  have he : Checks.AreaBlock008.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock008 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock008.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock009_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock009.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock009 := by
  native_decide

theorem areaBlock009_certified (s : Source) (hs : s ∈ areaBlock009) : CertifiedSource s := by
  have h := areaBlock009_binding
  rw [Checks.AreaBlock009.block_sound.1] at h
  have he : Checks.AreaBlock009.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock009 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock009.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock010_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock010.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock010 := by
  native_decide

theorem areaBlock010_certified (s : Source) (hs : s ∈ areaBlock010) : CertifiedSource s := by
  have h := areaBlock010_binding
  rw [Checks.AreaBlock010.block_sound.1] at h
  have he : Checks.AreaBlock010.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock010 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock010.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock011_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock011.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock011 := by
  native_decide

theorem areaBlock011_certified (s : Source) (hs : s ∈ areaBlock011) : CertifiedSource s := by
  have h := areaBlock011_binding
  rw [Checks.AreaBlock011.block_sound.1] at h
  have he : Checks.AreaBlock011.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock011 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock011.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
