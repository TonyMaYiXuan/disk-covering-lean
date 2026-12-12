module

public import DiskCovering.N16.Lower.Classification.FanFinite
public import DiskCovering.N16.Lower.Classification.CyclicAngleReindex
public import DiskCovering.N16.Lower.Classification.RodTable
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-! The two core sizes share one face-to-rod transport. The outer site
rotation names the actual anchor at the right end of each owner arc. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

theorem fan_source_from_actual_rows (ρ : ℝ) (s : TwoCoreInput ρ)
    (key : FanKey) (hB : key.boundary = s.B) (first : Fin s.B)
    (site : ℕ → Fin 16)
    (houter : ∀ i < s.B, (site i).val = (first.val+i)%s.B)
    (hsite_range : ∀ f ∈ fanFaces key, ∀ v ∈ faceVertices f, v < 16)
    (hfaces : ∀ f ∈ fanFaces key, ∃ h : Fin s.faces.length,
      ∀ v ∈ faceVertices f, (site v).val ∈ faceVertices (s.faces.get h)) :
    ∃ (source : ℕ → ℕ) (start : ℕ), start < s.B ∧
      (∀ i < s.B, source i =
        twoCoreTurnAnchorIndex s.B (cyclicTurnIndex s.B start i false)) ∧
      (∀ e ∈ auxiliary key.boundary (fanFaces key),
        (source e.1,source e.2) ∈ auxiliary s.B s.faces ∨
        (source e.2,source e.1) ∈ auxiliary s.B s.faces) := by
  classical
  let B := s.B
  have hBpos : 0 < B := Nat.zero_lt_of_lt first.isLt
  let rotation := fun i : ℕ => (first.val+i)%B
  let faces := fanFaces key
  let row (k : ℕ) : ℕ :=
    if hk : k < faces.length then
      (Classical.choose (hfaces faces[k] (List.getElem_mem hk))).val
    else 0
  let source (n : ℕ) : ℕ :=
    if n < B then rotation n
    else if n < B+16 then B+(site (n-B)).val
    else B+16+row (n-(B+16))
  let start := (finRotate B first).val
  have hanchor (i : ℕ) (hi : i < B) : source i = rotation i := by simp [source,hi]
  have hsite (i : ℕ) (hi : i < 16) : source (B+i) = B+(site i).val := by
    simp [source,show ¬ B+i < B by omega,show B+i < B+16 by omega]
  have hrow (k : ℕ) : source (B+16+k) = B+16+row k := by
    simp [source,show ¬ B+16+k < B by omega,show ¬ B+16+k < B+16 by omega]
  have hanchorIndex (i : ℕ) (hi : i < B) :
      rotation i = twoCoreTurnAnchorIndex B (cyclicTurnIndex B start i false) := by
    rw [cyclicTurnIndex_forward_mod B start i (finRotate B first).isLt hi]
    have hstart : start = (first.val+1)%B := finRotate_val first
    rw [hstart,Nat.mod_add_mod,show first.val+1+i = (first.val+i)+1 by omega]
    have hsucc : (first.val+i+1)%B = (rotation i+1)%B := by
      dsimp [rotation]
      rw [Nat.mod_add_mod]
    rw [hsucc]
    have hlt : rotation i < B := Nat.mod_lt _ hBpos
    by_cases hn : rotation i+1 < B
    · simp [twoCoreTurnAnchorIndex,Nat.mod_eq_of_lt hn]
    · have he : rotation i+1 = B := by omega
      rw [he,Nat.mod_self]
      simp [twoCoreTurnAnchorIndex,show rotation i = B-1 by omega]
  refine ⟨source,start,(finRotate B first).isLt,
    fun i hi => (hanchor i hi).trans (hanchorIndex i hi),?_⟩
  intro e he
  left
  have he' : e ∈ auxiliary B faces := by simpa only [faces,B,hB] using he
  rcases mem_auxiliary.mp he' with ⟨i, rfl | rfl⟩ | ⟨k, v, hv, rfl⟩
  · rw [hanchor i i.isLt, hsite i (lt_of_lt_of_le i.isLt s.boundary_le), houter i i.isLt]
    exact auxiliary_owner_mem B s.faces ⟨rotation i, Nat.mod_lt _ hBpos⟩
  · have hn : (i.val+1)%B < B := Nat.mod_lt _ hBpos
    rw [hanchor i i.isLt, hsite _ (lt_of_lt_of_le hn s.boundary_le), houter _ hn]
    have hnext : (first.val + (i.val+1)%B)%B = (rotation i+1)%B := by
      rw [Nat.add_mod_mod]
      dsimp [rotation]
      rw [Nat.mod_add_mod]
      congr 1
    rw [hnext]
    exact auxiliary_next_owner_mem B s.faces ⟨rotation i, Nat.mod_lt _ hBpos⟩
  · have hmem : faces[k] ∈ fanFaces key := List.getElem_mem k.isLt
    have hv' : v ∈ faceVertices faces[k] := by
      simpa [Face.sites, faceVertices] using hv
    let witness := Classical.choose (hfaces faces[k] hmem)
    have hw := Classical.choose_spec (hfaces faces[k] hmem)
    have hbind : row k = witness.val := dite_eq_left k.isLt
    rw [hsite v (hsite_range faces[k] hmem v hv'), hrow k, hbind]
    exact auxiliary_witness_mem B s.faces witness (site v).val
      (by simpa [Face.sites, faceVertices, witness] using hw v hv')

end
end DiskCovering.N16.Lower.Classification
