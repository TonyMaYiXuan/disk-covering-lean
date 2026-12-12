module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk004
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk004

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock024_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock024.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock024 := by
  native_decide

theorem areaBlock024_certified (s : Source) (hs : s ∈ areaBlock024) : CertifiedSource s := by
  have h := areaBlock024_binding
  rw [Checks.AreaBlock024.block_sound.1] at h
  have he : Checks.AreaBlock024.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock024 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock024.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock025_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock025.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock025 := by
  native_decide

theorem areaBlock025_certified (s : Source) (hs : s ∈ areaBlock025) : CertifiedSource s := by
  have h := areaBlock025_binding
  rw [Checks.AreaBlock025.block_sound.1] at h
  have he : Checks.AreaBlock025.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock025 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock025.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock026_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock026.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock026 := by
  native_decide

theorem areaBlock026_certified (s : Source) (hs : s ∈ areaBlock026) : CertifiedSource s := by
  have h := areaBlock026_binding
  rw [Checks.AreaBlock026.block_sound.1] at h
  have he : Checks.AreaBlock026.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock026 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock026.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock027_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock027.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock027 := by
  native_decide

theorem areaBlock027_certified (s : Source) (hs : s ∈ areaBlock027) : CertifiedSource s := by
  have h := areaBlock027_binding
  rw [Checks.AreaBlock027.block_sound.1] at h
  have he : Checks.AreaBlock027.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock027 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock027.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock028_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock028.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock028 := by
  native_decide

theorem areaBlock028_certified (s : Source) (hs : s ∈ areaBlock028) : CertifiedSource s := by
  have h := areaBlock028_binding
  rw [Checks.AreaBlock028.block_sound.1] at h
  have he : Checks.AreaBlock028.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock028 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock028.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock029_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock029.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock029 := by
  native_decide

theorem areaBlock029_certified (s : Source) (hs : s ∈ areaBlock029) : CertifiedSource s := by
  have h := areaBlock029_binding
  rw [Checks.AreaBlock029.block_sound.1] at h
  have he : Checks.AreaBlock029.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock029 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock029.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
