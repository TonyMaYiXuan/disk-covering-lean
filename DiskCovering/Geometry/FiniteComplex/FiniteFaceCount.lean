module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

/-! Finite double counting for a triangular face family.  This module makes
no assertion that the supplied edges or faces arise geometrically. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteFaceCount

open scoped BigOperators

theorem sum_face_incidences {α : Type*} [Fintype α] [DecidableEq α]
    (edges faces : Finset (Finset α))
    (hedge : ∀ e ∈ edges, e.card = 2)
    (hface : ∀ f ∈ faces, f.card = 3)
    (hpair : ∀ f ∈ faces, ∀ e, e ⊆ f → e.card = 2 → e ∈ edges) :
    (∑ e ∈ edges, (faces.filter (fun f => e ⊆ f)).card) = 3 * faces.card := by
  classical
  have hfilter (f : Finset α) (hf : f ∈ faces) :
      edges.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨he, hef⟩
      exact ⟨hef, hedge e he⟩
    · rintro ⟨hef, hecard⟩
      exact ⟨hpair f hf e hef hecard, hef⟩
  calc
    (∑ e ∈ edges, (faces.filter (fun f => e ⊆ f)).card) =
        ∑ e ∈ edges, ∑ f ∈ faces, if e ⊆ f then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro e he
          simp
    _ = ∑ f ∈ faces, ∑ e ∈ edges, if e ⊆ f then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ f ∈ faces, (f.powersetCard 2).card := by
      apply Finset.sum_congr rfl
      intro f hf
      simp [← hfilter f hf]
    _ = ∑ _f ∈ faces, 3 := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.card_powersetCard, hface f hf]
      decide
    _ = 3 * faces.card := by simp [Nat.mul_comm]

/-- Combine triangular incidence and the integer Euler relation.  Boundary
edges have one incident face and all remaining edges have two. -/
theorem face_count_from_euler {α : Type*} [Fintype α] [DecidableEq α]
    (vertices : ℕ) (edges faces boundary : Finset (Finset α))
    (hedge : ∀ e ∈ edges, e.card = 2)
    (hface : ∀ f ∈ faces, f.card = 3)
    (hpair : ∀ f ∈ faces, ∀ e, e ⊆ f → e.card = 2 → e ∈ edges)
    (hboundary : boundary ⊆ edges)
    (hinc : ∀ e ∈ edges, (faces.filter (fun f => e ⊆ f)).card =
      if e ∈ boundary then 1 else 2)
    (heuler : (vertices : ℤ) - (edges.card : ℤ) + (faces.card : ℤ) = 1) :
    faces.card + boundary.card + 2 = 2 * vertices := by
  classical
  have hdouble : (∑ e ∈ edges, ((faces.filter (fun f => e ⊆ f)).card : ℤ)) =
      3 * (faces.card : ℤ) := by
    exact_mod_cast sum_face_incidences edges faces hedge hface hpair
  have hinter : edges ∩ boundary = boundary := Finset.inter_eq_right.mpr hboundary
  have hboundSum : (∑ e ∈ edges, (if e ∈ boundary then (1 : ℤ) else 0)) =
      (boundary.card : ℤ) := by
    simp [hinter]
  have hincsum : (∑ e ∈ edges, ((faces.filter (fun f => e ⊆ f)).card : ℤ)) =
      2 * (edges.card : ℤ) - (boundary.card : ℤ) := by
    calc
      (∑ e ∈ edges, ((faces.filter (fun f => e ⊆ f)).card : ℤ)) =
          ∑ e ∈ edges, ((2 : ℤ) - if e ∈ boundary then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro e he
            rw [hinc e he]
            split_ifs <;> norm_num
      _ = _ := by
        rw [Finset.sum_sub_distrib, hboundSum]
        simp [mul_comm]
  have hresult : (faces.card : ℤ) + (boundary.card : ℤ) + 2 = 2 * vertices := by
    linarith
  exact_mod_cast hresult

end DiskCovering.Geometry.FiniteComplex.FiniteFaceCount
