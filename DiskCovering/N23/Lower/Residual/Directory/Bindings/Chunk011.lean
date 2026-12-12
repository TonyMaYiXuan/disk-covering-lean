module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk011
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk011

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock002_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock002.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock002 := by
  native_decide

theorem dBMBlock002_certified (s : Source) (hs : s ∈ dBMBlock002) : CertifiedSource s := by
  have h := dBMBlock002_binding
  rw [Checks.DBMBlock002.block_sound.1] at h
  have he : Checks.DBMBlock002.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock002 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock002.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock003_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock003.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock003 := by
  native_decide

theorem dBMBlock003_certified (s : Source) (hs : s ∈ dBMBlock003) : CertifiedSource s := by
  have h := dBMBlock003_binding
  rw [Checks.DBMBlock003.block_sound.1] at h
  have he : Checks.DBMBlock003.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock003 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock003.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock004_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock004.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock004 := by
  native_decide

theorem dBMBlock004_certified (s : Source) (hs : s ∈ dBMBlock004) : CertifiedSource s := by
  have h := dBMBlock004_binding
  rw [Checks.DBMBlock004.block_sound.1] at h
  have he : Checks.DBMBlock004.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock004 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock004.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock005_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock005.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock005 := by
  native_decide

theorem dBMBlock005_certified (s : Source) (hs : s ∈ dBMBlock005) : CertifiedSource s := by
  have h := dBMBlock005_binding
  rw [Checks.DBMBlock005.block_sound.1] at h
  have he : Checks.DBMBlock005.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock005 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock005.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock006_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock006.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock006 := by
  native_decide

theorem dBMBlock006_certified (s : Source) (hs : s ∈ dBMBlock006) : CertifiedSource s := by
  have h := dBMBlock006_binding
  rw [Checks.DBMBlock006.block_sound.1] at h
  have he : Checks.DBMBlock006.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock006 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock006.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock007_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock007.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock007 := by
  native_decide

theorem dBMBlock007_certified (s : Source) (hs : s ∈ dBMBlock007) : CertifiedSource s := by
  have h := dBMBlock007_binding
  rw [Checks.DBMBlock007.block_sound.1] at h
  have he : Checks.DBMBlock007.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock007 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock007.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
