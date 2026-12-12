module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic

@[expose] public section

/-! A free edge in every nonempty subfamily makes the face-boundary vectors
linearly independent over any field. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIndependence

open scoped BigOperators

theorem boundaries_linearIndependent {β ε K : Type*} [Fintype β] [DecidableEq β]
    [Field K] (touch : β → ε → Prop) [DecidableRel touch]
    (hfree : ∀ s : Finset β, s.Nonempty →
      ∃ e, (s.filter (fun f => touch f e)).card = 1) :
    LinearIndependent K (fun f : β => fun e : ε => if touch f e then (1 : K) else 0) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff hzero f
  by_contra hcf
  let s : Finset β := Finset.univ.filter (fun g => coeff g ≠ 0)
  have hs : s.Nonempty := ⟨f, by simp [s, hcf]⟩
  obtain ⟨e, he⟩ := hfree s hs
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp he
  have hgmem : g ∈ s.filter (fun f => touch f e) := by rw [hg]; simp
  have hgnonzero : coeff g ≠ 0 := by
    have hgins := (Finset.mem_filter.mp hgmem).1
    simpa [s] using hgins
  have heval := congrFun hzero e
  have hsum : (∑ a ∈ s, if touch a e then coeff a else 0) = 0 := by
    calc
      (∑ a ∈ s, if touch a e then coeff a else 0) =
          ∑ a : β, if touch a e then coeff a else 0 := by
            apply Finset.sum_subset (Finset.subset_univ s)
            intro a _ ha
            have ha0 : coeff a = 0 := by simpa [s] using ha
            simp [ha0]
      _ = 0 := by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heval
  rw [← Finset.sum_filter, hg] at hsum
  have hgzero : coeff g = 0 := by simpa using hsum
  exact hgnonzero hgzero

end DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIndependence
