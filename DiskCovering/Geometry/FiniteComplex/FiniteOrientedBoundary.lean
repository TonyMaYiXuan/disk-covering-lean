module

public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-! Positive signed area forces a free edge in a finite oriented face
family.  The assumptions explicitly require that the same directed edge
cannot occur in two different faces. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary
open DiskCovering.Geometry.Basic (cross)

open scoped BigOperators

def incidentFaces {α β : Type*} [DecidableEq α] [DecidableEq β]
    (faces : Finset β) (edges : β → Finset (α × α)) (e : α × α) : Finset β :=
  faces.filter (fun f => e ∈ edges f ∨ e.swap ∈ edges f)

/-- If all faces have positive shoelace area and no directed edge is shared
twice, some undirected edge occurs in exactly one face. -/
theorem exists_free_edge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (faces : Finset β) (edges : β → Finset (α × α)) (point : α → Point)
    (hne : faces.Nonempty)
    (hpositive : ∀ f ∈ faces, 0 < ∑ e ∈ edges f, cross (point e.1) (point e.2))
    (hunique : ∀ f ∈ faces, ∀ g ∈ faces, ∀ e,
      e ∈ edges f → e ∈ edges g → f = g) :
    ∃ e ∈ faces.biUnion edges, (incidentFaces faces edges e).card = 1 := by
  classical
  by_contra hnot
  have hnotfree (e : α × α) (he : e ∈ faces.biUnion edges) :
      (incidentFaces faces edges e).card ≠ 1 := by
    intro hc
    exact hnot ⟨e, he, hc⟩
  have hreverse (e : α × α) (he : e ∈ faces.biUnion edges) :
      e.swap ∈ faces.biUnion edges := by
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he
    have hfinc : f ∈ incidentFaces faces edges e := by
      simp [incidentFaces, hf, hef]
    have hother : ∃ g ∈ incidentFaces faces edges e, g ≠ f := by
      by_contra hn
      push Not at hn
      have hle : (incidentFaces faces edges e).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        exact (hn a ha).trans (hn b hb).symm
      have hpos : 0 < (incidentFaces faces edges e).card := Finset.card_pos.mpr ⟨f, hfinc⟩
      have hc : (incidentFaces faces edges e).card = 1 := by omega
      exact hnotfree e he hc
    obtain ⟨g, hginc, hgf⟩ := hother
    have hg := Finset.mem_filter.mp hginc
    rcases hg.2 with hsame | hswap
    · exact False.elim (hgf (hunique g hg.1 f hf e hsame hef))
    · exact Finset.mem_biUnion.mpr ⟨g, hg.1, hswap⟩
  have hdisj : (↑faces : Set β).PairwiseDisjoint edges := by
    intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro e hef heg
    exact hfg (hunique f hf g hg e hef heg)
  have hzero : (∑ e ∈ faces.biUnion edges, cross (point e.1) (point e.2)) = 0 := by
    apply Finset.sum_involution (fun e _ => e.swap)
    · intro e he
      dsimp [cross]
      ring
    · intro e he hval hswap
      have heq : e.2 = e.1 := by
        simpa using congrArg Prod.fst hswap
      apply hval
      rw [heq]
      dsimp [cross]
      ring
    · intro e he
      exact Prod.swap_swap e
    · intro e he
      exact hreverse e he
  have hsumpos : 0 < ∑ f ∈ faces, ∑ e ∈ edges f, cross (point e.1) (point e.2) :=
    Finset.sum_pos hpositive hne
  rw [Finset.sum_biUnion hdisj] at hzero
  rw [hzero] at hsumpos
  exact (lt_irrefl _) hsumpos

end DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary
