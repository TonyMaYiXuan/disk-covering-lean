module

public import DiskCovering.N23.Lower.Residual.Data.Chunk002
public import DiskCovering.N23.Lower.Residual.Certificate
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.N23.Lower.Residual.Data.Chunk002
meta import DiskCovering.N23.Lower.Residual.Certificate
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock012
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock012.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock012.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock012.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock012.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock012.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock012

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock013
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock013.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock013.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock013.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock013.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock013.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock013

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock014
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock014.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock014.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock014.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock014.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock014.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock014

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock015
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock015.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock015.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock015.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock015.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock015.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock015

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock016
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock016.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock016.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock016.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock016.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock016.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock016

namespace DiskCovering.N23.Lower.Residual.Checks.AreaBlock017
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.AreaBlock017.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock017.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.AreaBlock017.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.AreaBlock017.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.AreaBlock017.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.AreaBlock017
