module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortOwnerBinding
public import DiskCovering.N16.Lower.Classification.TwoCoreOwnerBlock

@[expose] public section

/-! The four arcs of a real three-step chord are measured on the original
boundary order, including when that order crosses its zero anchor. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

/-- A genuine two- or three-step BB face bounds the same block's actual
width and supplies the exact cosine identity needed by Q and W. -/
theorem twoCoreOwnerBlock_short_bounds (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (d : ℕ) (hd : d = 2 ∨ d = 3) (h : Fin s.faces.length)
    (hleft : i.val ∈ faceVertices (s.faces.get h))
    (hright : ((finRotate s.B)^[d] i).val ∈ faceVertices (s.faces.get h)) :
    let right := (finRotate s.B)^[d] i
    let width := ∑ j ∈ twoCoreOwnerBlockSet ρ s i (d+1), twoCoreArc ρ s j
    0 ≤ width ∧ width ≤ 1 ∧ width < 1-21143/100000 ∧
      width ≤ 21143/100000 ∧
      Real.cos (s.boundary.angle ⟨right.val+1,by omega⟩ -
        s.boundary.angle ⟨i.val,by omega⟩) = Real.cos (2*Real.pi*width) := by
  let right := (finRotate s.B)^[d] i
  let cap := twoCoreOwnerBlockSet ρ s i (d+1)
  let width := ∑ j ∈ cap, twoCoreArc ρ s j
  have hB : 11 ≤ s.B := by rcases s.counts with hh | hh <;> omega
  have hm : d+1 < s.B := by rcases hd with hh | hh <;> omega
  have hnext : next right = (finRotate s.B)^[d+1] i := by
    have he (x : Fin s.B) : next x = finRotate s.B x := by
      apply Fin.ext
      rw [finRotate_val]
      rfl
    calc
      next right = finRotate s.B right := he right
      _ = (finRotate s.B)^[d+1] i :=
        (Function.iterate_succ_apply' (finRotate s.B) d i).symm
  have hforward : width = twoCoreForwardTurn ρ s i (next right) := by
    rw [hnext]
    exact twoCoreOwnerBlock_forward ρ s i (d+1) (by omega) hm
  have hb := twoCoreForwardTurn_bounds ρ s i (next right)
  have h0 : 0 ≤ width := by rw [hforward]; exact hb.1
  have h1 : width ≤ 1 := by rw [hforward]; exact hb.2
  have hcap : cap.card = d+1 := twoCoreOwnerBlock_card ρ s i (d+1) (by omega)
  have hsmall : width ≤ ((d+1 : ℕ) : ℝ)*(9974/100000 : ℝ) := by
    calc
      width ≤ ∑ _j ∈ cap, (9974/100000 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (twoCoreArc_bounds ρ s j).2
      _ = _ := by simp [hcap]
  have hbranch : width < 1-21143/100000 := by
    rcases hd with hh | hh <;> simp [hh] at hsmall <;> linarith
  have hangle : Real.cos (s.boundary.angle ⟨right.val+1,by omega⟩ -
      s.boundary.angle ⟨i.val,by omega⟩) = Real.cos (2*Real.pi*width) := by
    calc
      _ = Real.cos (s.boundary.angle ⟨(next right).val,by omega⟩ -
          s.boundary.angle ⟨i.val,by omega⟩) := twoCore_next_anchor_cos ρ s i right
      _ = Real.cos (2*Real.pi*(twoCoreForwardTurn ρ s i (next right))) :=
        twoCoreForwardTurn_cos ρ s i (next right)
      _ = _ := by rw [hforward]
  have hwidth : width ≤ 21143/100000 := le_of_lt
    (twoCore_shared_face_short_width ρ s i right h hleft hright width h0 h1 hbranch hangle)
  exact ⟨h0,h1,hbranch,hwidth,hangle⟩

abbrev twoCoreShortCapOwner (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :=
  twoCoreOwnerBlock ρ s i 4

abbrev twoCoreShortCap (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :=
  twoCoreOwnerBlockSet ρ s i 4

theorem twoCoreShortCap_card (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    (twoCoreShortCap ρ s i).card = 4 := by
  have hB : 11 ≤ s.B := by rcases s.counts with hh | hh <;> omega
  exact twoCoreOwnerBlock_card ρ s i 4 (by omega)

theorem twoCoreShortCap_forward (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    (∑ j ∈ twoCoreShortCap ρ s i, twoCoreArc ρ s j) =
      twoCoreForwardTurn ρ s i (next ((finRotate s.B)^[3] i)) := by
  have hB : 11 ≤ s.B := by rcases s.counts with hh | hh <;> omega
  have he : next ((finRotate s.B)^[3] i) = (finRotate s.B)^[4] i := by
    have hnext (x : Fin s.B) : next x = finRotate s.B x := by
      apply Fin.ext
      rw [finRotate_val]
      rfl
    calc
      _ = finRotate s.B ((finRotate s.B)^[3] i) := hnext _
      _ = (finRotate s.B)^[4] i :=
        (Function.iterate_succ_apply' (finRotate s.B) 3 i).symm
  rw [he]
  exact twoCoreOwnerBlock_forward ρ s i 4 (by omega) (by omega)

end
end DiskCovering.N16.Lower.Classification
