module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk005
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk005

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock030_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock030.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock030 := by
  native_decide

theorem areaBlock030_certified (s : Source) (hs : s ∈ areaBlock030) : CertifiedSource s := by
  have h := areaBlock030_binding
  rw [Checks.AreaBlock030.block_sound.1] at h
  have he : Checks.AreaBlock030.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock030 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock030.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock031_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock031.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock031 := by
  native_decide

theorem areaBlock031_certified (s : Source) (hs : s ∈ areaBlock031) : CertifiedSource s := by
  have h := areaBlock031_binding
  rw [Checks.AreaBlock031.block_sound.1] at h
  have he : Checks.AreaBlock031.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock031 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock031.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock032_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock032.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock032 := by
  native_decide

theorem areaBlock032_certified (s : Source) (hs : s ∈ areaBlock032) : CertifiedSource s := by
  have h := areaBlock032_binding
  rw [Checks.AreaBlock032.block_sound.1] at h
  have he : Checks.AreaBlock032.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock032 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock032.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock033_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock033.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock033 := by
  native_decide

theorem areaBlock033_certified (s : Source) (hs : s ∈ areaBlock033) : CertifiedSource s := by
  have h := areaBlock033_binding
  rw [Checks.AreaBlock033.block_sound.1] at h
  have he : Checks.AreaBlock033.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock033 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock033.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock034_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock034.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock034 := by
  native_decide

theorem areaBlock034_certified (s : Source) (hs : s ∈ areaBlock034) : CertifiedSource s := by
  have h := areaBlock034_binding
  rw [Checks.AreaBlock034.block_sound.1] at h
  have he : Checks.AreaBlock034.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock034 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock034.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock035_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock035.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock035 := by
  native_decide

theorem areaBlock035_certified (s : Source) (hs : s ∈ areaBlock035) : CertifiedSource s := by
  have h := areaBlock035_binding
  rw [Checks.AreaBlock035.block_sound.1] at h
  have he : Checks.AreaBlock035.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock035 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock035.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
