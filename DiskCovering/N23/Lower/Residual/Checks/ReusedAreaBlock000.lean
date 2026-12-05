module

public import DiskCovering.N23.Lower.Residual.Data.ReusedAreaBlock000
public import DiskCovering.N23.Lower.Residual.Certificate
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.N23.Lower.Residual.Data.ReusedAreaBlock000
meta import DiskCovering.N23.Lower.Residual.Certificate
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N23.Residual.ReusedAreaBlock000

theorem checked : checkPayload 1 code = true := by native_decide

def rows : List Record := (Decode.rows code).getD []

theorem block_sound : Decode.rows code = some rows ∧
    rows.length = 1 ∧ rows.all Residual.check = true := by
  obtain ⟨decoded, hdecode, hlen, hchecked⟩ := checkPayload_sound 1 code checked
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, hdecode, Option.getD_some]
  · simpa only [rows, hdecode, Option.getD_some] using hlen
  · simpa only [rows, hdecode, Option.getD_some] using hchecked

def checkedRows : {data : List Record // data.all Residual.check = true} :=
  ⟨rows, block_sound.2.2⟩

def decodedBlock : IndexedBlocks.DecodedBlock Decode.rows where
  code := code
  rows := rows
  rows_eq := rfl
  valid := by rw [block_sound.1]; rfl

attribute [irreducible] rows checkedRows decodedBlock

end DiskCovering.N23.Residual.ReusedAreaBlock000
