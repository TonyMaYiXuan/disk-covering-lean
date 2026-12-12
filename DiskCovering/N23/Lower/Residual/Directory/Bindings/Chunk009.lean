module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.N23.Lower.Residual.Directory.Certified
public import DiskCovering.N23.Lower.Residual.Checks.Chunk009
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.N23.Lower.Residual.Directory.Certified
meta import DiskCovering.N23.Lower.Residual.Checks.Chunk009

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory.Bindings

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock054_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock054.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock054 := by
  native_decide

theorem areaBlock054_certified (s : Source) (hs : s ∈ areaBlock054) : CertifiedSource s := by
  have h := areaBlock054_binding
  rw [Checks.AreaBlock054.block_sound.1] at h
  have he : Checks.AreaBlock054.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock054 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock054.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock055_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock055.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock055 := by
  native_decide

theorem areaBlock055_certified (s : Source) (hs : s ∈ areaBlock055) : CertifiedSource s := by
  have h := areaBlock055_binding
  rw [Checks.AreaBlock055.block_sound.1] at h
  have he : Checks.AreaBlock055.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock055 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock055.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock056_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock056.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock056 := by
  native_decide

theorem areaBlock056_certified (s : Source) (hs : s ∈ areaBlock056) : CertifiedSource s := by
  have h := areaBlock056_binding
  rw [Checks.AreaBlock056.block_sound.1] at h
  have he : Checks.AreaBlock056.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock056 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock056.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock057_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock057.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock057 := by
  native_decide

theorem areaBlock057_certified (s : Source) (hs : s ∈ areaBlock057) : CertifiedSource s := by
  have h := areaBlock057_binding
  rw [Checks.AreaBlock057.block_sound.1] at h
  have he : Checks.AreaBlock057.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock057 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock057.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock058_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock058.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock058 := by
  native_decide

theorem areaBlock058_certified (s : Source) (hs : s ∈ areaBlock058) : CertifiedSource s := by
  have h := areaBlock058_binding
  rw [Checks.AreaBlock058.block_sound.1] at h
  have he : Checks.AreaBlock058.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock058 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock058.block_sound.2.2 r hr, hrs⟩

/-- Pure decoding/projection gate; the area/DBM gate is not evaluated here. -/
theorem areaBlock059_binding :
    (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock059.code).map (List.map DiskCovering.N23.Lower.Residual.Record.source) = some areaBlock059 := by
  native_decide

theorem areaBlock059_certified (s : Source) (hs : s ∈ areaBlock059) : CertifiedSource s := by
  have h := areaBlock059_binding
  rw [Checks.AreaBlock059.block_sound.1] at h
  have he : Checks.AreaBlock059.rows.map DiskCovering.N23.Lower.Residual.Record.source = areaBlock059 := Option.some.inj h
  rw [← he] at hs
  obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
  exact ⟨r, List.all_eq_true.mp Checks.AreaBlock059.block_sound.2.2 r hr, hrs⟩

end DiskCovering.N23.Lower.Residual.Directory.Bindings
