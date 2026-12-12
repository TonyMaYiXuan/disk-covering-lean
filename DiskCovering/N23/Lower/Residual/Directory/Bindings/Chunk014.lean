module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk014
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk014

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock020_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock020.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock020 := by
  native_decide

theorem dBMBlock020_certified (s : Source) (hs : s ∈ dBMBlock020) : CertifiedSource s := by
  have h := dBMBlock020_binding
  rw [Checks.DBMBlock020.block_sound.1] at h
  have he : Checks.DBMBlock020.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock020 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock020.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock021_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock021.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock021 := by
  native_decide

theorem dBMBlock021_certified (s : Source) (hs : s ∈ dBMBlock021) : CertifiedSource s := by
  have h := dBMBlock021_binding
  rw [Checks.DBMBlock021.block_sound.1] at h
  have he : Checks.DBMBlock021.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock021 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock021.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock022_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock022.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock022 := by
  native_decide

theorem dBMBlock022_certified (s : Source) (hs : s ∈ dBMBlock022) : CertifiedSource s := by
  have h := dBMBlock022_binding
  rw [Checks.DBMBlock022.block_sound.1] at h
  have he : Checks.DBMBlock022.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock022 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock022.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock023_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock023.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock023 := by
  native_decide

theorem dBMBlock023_certified (s : Source) (hs : s ∈ dBMBlock023) : CertifiedSource s := by
  have h := dBMBlock023_binding
  rw [Checks.DBMBlock023.block_sound.1] at h
  have he : Checks.DBMBlock023.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock023 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock023.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem dBMBlock024_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock024.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some dBMBlock024 := by
  native_decide

theorem dBMBlock024_certified (s : Source) (hs : s ∈ dBMBlock024) : CertifiedSource s := by
  have h := dBMBlock024_binding
  rw [Checks.DBMBlock024.block_sound.1] at h
  have he : Checks.DBMBlock024.rows.map DiskCovering.N23.Lower.Residual.Record.source = dBMBlock024 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.DBMBlock024.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem reusedAreaBlock000_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.ReusedAreaBlock000.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some reusedAreaBlock000 := by
  native_decide

theorem reusedAreaBlock000_certified (s : Source) (hs : s ∈ reusedAreaBlock000) : CertifiedSource s := by
  have h := reusedAreaBlock000_binding
  rw [Checks.ReusedAreaBlock000.block_sound.1] at h
  have he : Checks.ReusedAreaBlock000.rows.map DiskCovering.N23.Lower.Residual.Record.source = reusedAreaBlock000 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.ReusedAreaBlock000.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
