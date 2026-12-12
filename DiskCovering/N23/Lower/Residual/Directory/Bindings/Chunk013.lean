module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk013
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk013

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock014_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock014.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock014 := by
  native_decide

theorem dBMBlock014_certified (s : Source) (hs : s ∈ dBMBlock014) : CertifiedSource s := by
  have h := dBMBlock014_binding
  rw [Checks.DBMBlock014.block_sound.1] at h
  have he : Checks.DBMBlock014.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock014 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock014.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock015_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock015.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock015 := by
  native_decide

theorem dBMBlock015_certified (s : Source) (hs : s ∈ dBMBlock015) : CertifiedSource s := by
  have h := dBMBlock015_binding
  rw [Checks.DBMBlock015.block_sound.1] at h
  have he : Checks.DBMBlock015.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock015 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock015.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock016_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock016.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock016 := by
  native_decide

theorem dBMBlock016_certified (s : Source) (hs : s ∈ dBMBlock016) : CertifiedSource s := by
  have h := dBMBlock016_binding
  rw [Checks.DBMBlock016.block_sound.1] at h
  have he : Checks.DBMBlock016.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock016 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock016.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock017_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock017.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock017 := by
  native_decide

theorem dBMBlock017_certified (s : Source) (hs : s ∈ dBMBlock017) : CertifiedSource s := by
  have h := dBMBlock017_binding
  rw [Checks.DBMBlock017.block_sound.1] at h
  have he : Checks.DBMBlock017.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock017 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock017.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock018_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock018.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock018 := by
  native_decide

theorem dBMBlock018_certified (s : Source) (hs : s ∈ dBMBlock018) : CertifiedSource s := by
  have h := dBMBlock018_binding
  rw [Checks.DBMBlock018.block_sound.1] at h
  have he : Checks.DBMBlock018.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock018 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock018.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock019_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock019.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock019 := by
  native_decide

theorem dBMBlock019_certified (s : Source) (hs : s ∈ dBMBlock019) : CertifiedSource s := by
  have h := dBMBlock019_binding
  rw [Checks.DBMBlock019.block_sound.1] at h
  have he : Checks.DBMBlock019.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock019 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock019.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
