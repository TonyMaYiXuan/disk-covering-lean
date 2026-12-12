module

public import DiskCovering.N16.Lower.Classification.TwoCoreGuardLink

@[expose] public section

/-! Actual ear endpoints that are guards have adjacent supported core
edges. The joining BBI face is retained as the original input row. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

theorem TwoCoreSupportedCycle.ear_guards_adjacent {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2))
    (i j : Fin n) (hi : c.guardIndex i = start)
    (hj : c.guardIndex j = (finRotate s.B)^[2] start) :
    ∃ (h : Fin s.faces.length) (x : Fin 16),
      s.B ≤ x.val ∧
      faceVertices (s.faces.get h) = {(twoCoreOwnerAfter ρ s start 0).val,
        (twoCoreOwnerAfter ρ s start 2).val,x.val} ∧
      ((next i = j ∧ x = twoCoreInnerSite ρ s n hn j) ∨
       (next j = i ∧ x = twoCoreInnerSite ρ s n hn i)) := by
  classical
  obtain ⟨h,⟨x,hx,hface⟩,_⟩ :=
    twoCore_ear_base_actual_BBI ρ s (twoCore_no_three_step_chord ρ s) start chord
  let left := twoCoreBoundaryOwner ρ s start
  let right := twoCoreBoundaryOwner ρ s ((finRotate s.B)^[2] start)
  have hleft : left.val ∈ faceVertices (s.faces.get h) := by
    rw [hface]
    simp [left,twoCoreBoundaryOwner,twoCoreOwnerAfter]
  have hright : right.val ∈ faceVertices (s.faces.get h) := by
    rw [hface]
    simp [right,twoCoreBoundaryOwner,twoCoreOwnerAfter]
  have hxface : x.val ∈ faceVertices (s.faces.get h) := by rw [hface]; simp
  have hxleft : x ≠ left := by intro he; have hh := congrArg Fin.val he; dsimp [left,twoCoreBoundaryOwner] at hh; omega
  have hxright : x ≠ right := by intro he; have hh := congrArg Fin.val he; dsimp [right,twoCoreBoundaryOwner] at hh; omega
  have hxl : x ∈ s.link left :=
    (s.link_members left x).mpr ⟨hxleft,s.faces.get h,List.get_mem s.faces h,hleft,hxface⟩
  have hxr : x ∈ s.link right :=
    (s.link_members right x).mpr ⟨hxright,s.faces.get h,List.get_mem s.faces h,hright,hxface⟩
  have hxi := c.inner_link_at_guard i x hx (by simpa [hi,left] using hxl)
  have hxj := c.inner_link_at_guard j x hx (by simpa [hj,right] using hxr)
  have hij : i ≠ j := by
    intro he
    have heq : start = (finRotate s.B)^[2] start := by simpa [hi,hj] using congrArg c.guardIndex he
    have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
    have hne := twoCoreOwnerAfter_ne ρ s start (a := 0) (b := 2) (by omega) (by omega) (by decide)
    apply hne
    simpa [twoCoreOwnerAfter] using congrArg (twoCoreBoundaryOwner ρ s) heq
  have hsite := twoCoreInnerSite_injective ρ s n hn
  have hnext : (next : Fin n → Fin n) = finRotate n := by
    funext k
    apply Fin.ext
    rw [finRotate_val]
    rfl
  have hnext_inj : Function.Injective (next : Fin n → Fin n) := by
    rw [hnext]
    exact (finRotate n).injective
  refine ⟨h,x,hx,hface,?_⟩
  rcases hxi with ha | ha <;> rcases hxj with hb | hb
  · exact False.elim (hij (hsite (ha.symm.trans hb)))
  · right
    exact ⟨hsite (hb.symm.trans ha),ha⟩
  · left
    exact ⟨hsite (ha.symm.trans hb),hb⟩
  · exact False.elim (hij (hnext_inj (hsite (ha.symm.trans hb))))

end
end DiskCovering.N16.Lower.Classification
