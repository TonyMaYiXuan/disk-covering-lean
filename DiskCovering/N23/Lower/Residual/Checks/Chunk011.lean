module

public import DiskCovering.N23.Lower.Residual.Data.Chunk011
public import DiskCovering.N23.Lower.Residual.Certificate
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.N23.Lower.Residual.Data.Chunk011
meta import DiskCovering.N23.Lower.Residual.Certificate
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock002
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock002.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock002.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock002.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock002.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock002.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock002

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock003
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock003.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock003.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock003.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock003.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock003.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock003

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock004
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock004.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock004.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock004.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock004.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock004.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock004

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock005
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock005.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock005.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock005.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock005.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock005.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock005

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock006
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock006.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock006.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock006.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock006.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock006.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock006

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock007
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock007.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock007.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock007.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock007.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock007.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock007
