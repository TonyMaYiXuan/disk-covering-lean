module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk003
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk003

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock018_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock018.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock018 := by
  native_decide

theorem areaBlock018_certified (s : Source) (hs : s ∈ areaBlock018) : CertifiedSource s := by
  have h := areaBlock018_binding
  rw [Checks.AreaBlock018.block_sound.1] at h
  have he : Checks.AreaBlock018.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock018 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock018.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock019_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock019.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock019 := by
  native_decide

theorem areaBlock019_certified (s : Source) (hs : s ∈ areaBlock019) : CertifiedSource s := by
  have h := areaBlock019_binding
  rw [Checks.AreaBlock019.block_sound.1] at h
  have he : Checks.AreaBlock019.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock019 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock019.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock020_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock020.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock020 := by
  native_decide

theorem areaBlock020_certified (s : Source) (hs : s ∈ areaBlock020) : CertifiedSource s := by
  have h := areaBlock020_binding
  rw [Checks.AreaBlock020.block_sound.1] at h
  have he : Checks.AreaBlock020.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock020 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock020.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock021_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock021.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock021 := by
  native_decide

theorem areaBlock021_certified (s : Source) (hs : s ∈ areaBlock021) : CertifiedSource s := by
  have h := areaBlock021_binding
  rw [Checks.AreaBlock021.block_sound.1] at h
  have he : Checks.AreaBlock021.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock021 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock021.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock022_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock022.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock022 := by
  native_decide

theorem areaBlock022_certified (s : Source) (hs : s ∈ areaBlock022) : CertifiedSource s := by
  have h := areaBlock022_binding
  rw [Checks.AreaBlock022.block_sound.1] at h
  have he : Checks.AreaBlock022.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock022 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock022.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock023_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock023.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock023 := by
  native_decide

theorem areaBlock023_certified (s : Source) (hs : s ∈ areaBlock023) : CertifiedSource s := by
  have h := areaBlock023_binding
  rw [Checks.AreaBlock023.block_sound.1] at h
  have he : Checks.AreaBlock023.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock023 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock023.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
