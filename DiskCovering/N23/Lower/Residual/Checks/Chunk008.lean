module

public import DiskCovering.N23.Lower.Residual.Data.Chunk008
public import DiskCovering.N23.Lower.Residual.Certificate
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.N23.Lower.Residual.Data.Chunk008
meta import DiskCovering.N23.Lower.Residual.Certificate
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock048
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock048.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock048.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock048.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock048.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock048.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock048

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock049
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock049.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock049.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock049.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock049.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock049.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock049

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock050
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock050.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock050.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock050.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock050.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock050.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock050

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock051
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock051.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock051.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock051.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock051.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock051.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock051

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock052
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock052.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock052.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock052.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock052.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock052.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock052

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock053
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock053.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock053.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock053.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock053.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock053.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock053
