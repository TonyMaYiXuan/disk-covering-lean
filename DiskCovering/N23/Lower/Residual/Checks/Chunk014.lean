module

public import DiskCovering.N23.Lower.Residual.Data.Chunk014
public import DiskCovering.N23.Lower.Residual.Certificate
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.N23.Lower.Residual.Data.Chunk014
meta import DiskCovering.N23.Lower.Residual.Certificate
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock020
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock020.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock020.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock020.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock020.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock020.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock020

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock021
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock021.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock021.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock021.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock021.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock021.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock021

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock022
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock022.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock022.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock022.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock022.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock022.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock022

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock023
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock023.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock023.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock023.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock023.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock023.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock023

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock024
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock024.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock024.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock024.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock024.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock024.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock024

namespace DiskCovering.N23.Lower.Residual.Checks.ReusedAreaBlock000
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 1 Data.ReusedAreaBlock000.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.ReusedAreaBlock000.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.ReusedAreaBlock000.code = some rows ∧
    rows.length = 1 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 1 Data.ReusedAreaBlock000.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.ReusedAreaBlock000.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.ReusedAreaBlock000
