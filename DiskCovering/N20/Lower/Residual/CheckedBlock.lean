module

public import DiskCovering.N20.Lower.Classification.AngularDerivation
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N20.Lower.Residual.Forest
open Geometry.Basic (length)

open DiskCovering.Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks
open Classification.AngularDomain (rowCheckAt)

def decodeRows (p : Payload) : Option (List RawRecord) :=
  parse p (readList readRawRecord)

def checkRows (offset : Nat) (rows : Array RawRecord) : Bool :=
  (List.finRange rows.size).all fun i =>
    let row := rows[i]
    recordCheck offset rows i.val row && rowCheckAt (row.boundary-1) row

def checkBlock (p : Payload) (offset count : Nat) : Bool :=
  match decodeRows p with
  | none => false
  | some rows => decide (rows.length = count) && checkRows offset rows.toArray

structure SourceBlock (count : Nat) where
  block : DecodedBlock decodeRows
  length_eq : block.rows.length = count
  checked : ∀ row ∈ block.rows, RowExcluded row
  angular : ∀ row ∈ block.rows, rowCheckAt (row.boundary-1) row = true

def sourceBlock (p : Payload) (offset count : Nat) (h : checkBlock p offset count = true) :
    SourceBlock count := by
  cases hd : decodeRows p with
  | none => simp [checkBlock, hd] at h
  | some rs =>
    have pass : rs.length = count ∧ checkRows offset rs.toArray = true := by
      simpa only [checkBlock, hd, Bool.and_eq_true, decide_eq_true_eq] using h
    have both (row : RawRecord) (hm : row ∈ rs) :
        RowExcluded row ∧ rowCheckAt (row.boundary-1) row = true := by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
      let j : Fin rs.toArray.size := ⟨i, by simpa using hi⟩
      have hc := List.all_eq_true.mp pass.2 j (List.mem_finRange j)
      have heq : rs.toArray[j] = row := by simpa [j] using he
      change (recordCheck offset rs.toArray j.val rs.toArray[j] &&
        rowCheckAt (rs.toArray[j].boundary-1) rs.toArray[j]) = true at hc
      rw [heq] at hc
      have hrow := Bool.and_eq_true_iff.mp hc
      exact ⟨excluded_of_recordCheck offset rs.toArray j row hrow.1, hrow.2⟩
    exact ⟨⟨p, rs, by simp [hd], by simp [hd]⟩, pass.1,
      (fun row hm => (both row hm).1), (fun row hm => (both row hm).2)⟩

end DiskCovering.N20.Lower.Residual.Forest
