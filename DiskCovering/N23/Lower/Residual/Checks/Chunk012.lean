module

public import DiskCovering.N23.Lower.Residual.Data.Chunk012
public import DiskCovering.N23.Lower.Residual.Certificate
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.N23.Lower.Residual.Data.Chunk012
meta import DiskCovering.N23.Lower.Residual.Certificate
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock008
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock008.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock008.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock008.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock008.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock008.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock008

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock009
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock009.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock009.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock009.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock009.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock009.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock009

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock010
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock010.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock010.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock010.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock010.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock010.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock010

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock011
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock011.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock011.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock011.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock011.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock011.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock011

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock012
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock012.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock012.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock012.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock012.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock012.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock012

namespace DiskCovering.N23.Lower.Residual.Checks.DBMBlock013
open DiskCovering.Geometry.Basic (length)

theorem checked : checkPayload 8 Data.DBMBlock013.code = true := by native_decide

def rows : List Record := (DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock013.code).getD []

theorem block_sound : DiskCovering.N23.Lower.Residual.Decode.rows Data.DBMBlock013.code = some rows ∧
    rows.length = 8 ∧ rows.all DiskCovering.N23.Lower.Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 8 Data.DBMBlock013.code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all DiskCovering.N23.Lower.Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : Exact.Certificate.IndexedBlocks.DecodedBlock DiskCovering.N23.Lower.Residual.Decode.rows where
  code := Data.DBMBlock013.code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Lower.Residual.Checks.DBMBlock013
