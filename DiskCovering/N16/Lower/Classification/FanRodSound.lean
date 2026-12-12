module

public import DiskCovering.N16.Lower.Classification.FanFinite
public import DiskCovering.N16.Lower.Classification.RodTable

@[expose] public section

/-! The bounded finite fan paths denote rods of the actual auxiliary table. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)



/-- Every checked fan rod is an auxiliary-table rod. The check's own face
index bound ensures that its fallback face cannot occur. -/
theorem fanRodEdge_auxiliary (B : ℕ) (faces : List Face) (u v : ℕ)
    (h : fanRodEdge B faces u v = true) :
    (u,v) ∈ auxiliary B faces ∨ (v,u) ∈ auxiliary B faces := by
  let a := min u v
  let b := max u v
  have hnorm : (a,b) ∈ auxiliary B faces ∨ (b,a) ∈ auxiliary B faces := by
    change (decide (a < B ∧ B ≤ b ∧ b < B+16) &&
      (b-B == a || b-B == (a+1)%B) ||
      decide (B ≤ a ∧ a < B+16 ∧ B+16 ≤ b ∧ b < B+16+faces.length) &&
        (Face.sites ((faces[b-(B+16)]?).getD (0,0,0))).contains (a-B)) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, List.contains_iff_mem] at h
    rcases h with ⟨⟨ha, hBb, hb16⟩, howner | hnext⟩ |
      ⟨⟨hBa, ha16, hface, hfaceUpper⟩, hmember⟩
    · left
      have he : b = B+a := by omega
      rw [he]
      exact auxiliary_owner_mem B faces ⟨a, ha⟩
    · left
      have he : b = B+(a+1)%B := by omega
      rw [he]
      exact auxiliary_next_owner_mem B faces ⟨a, ha⟩
    · right
      let k := b-(B+16)
      have hk : k < faces.length := by dsimp [k]; omega
      have hrow : a-B ∈ Face.sites (faces.get ⟨k,hk⟩) := by
        simpa [k, List.get_eq_getElem, hk] using hmember
      have hh := auxiliary_witness_mem B faces ⟨k, hk⟩ (a-B) hrow
      have hbEq : B+16+k = b := by dsimp [k]; omega
      have haEq : B+(a-B) = a := by omega
      simpa [hbEq,haEq] using hh
  rcases le_total u v with huv | hvu
  · simpa [a,b,min_eq_left huv,max_eq_right huv] using hnorm
  · simpa [a,b,min_eq_right hvu,max_eq_left hvu,or_comm] using hnorm

end DiskCovering.N16.Lower.Classification
