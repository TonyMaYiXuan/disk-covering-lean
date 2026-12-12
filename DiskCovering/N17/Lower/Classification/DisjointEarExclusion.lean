module

public import DiskCovering.N17.Lower.Geometry.FiniteArcBudget
public import DiskCovering.N17.Lower.Classification.ActualWeakScalar

@[expose] public section

/-! Direct complete-domain exclusion of two disjoint ear blocks.

An actual ear bounds three consecutive responsibility arcs by 2037/10000.
Two disjoint ears leave at most six other arcs when B≤12, hence the full
responsibility sum is ≤1233/1250<1.  Unlike the older weighted F certificate,
this theorem does not use windingCheck or any scalar price.  The Boolean
checker only binds the two blocks to actual face rows and checks disjointness.
-/

namespace DiskCovering.N17.Lower.Classification.DisjointEar

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.ActualScalar DiskCovering.N17.Lower.Classification.CollarChains
open scoped BigOperators

/-- Structural input only; no price evaluations or winding certificate. -/
def check (w : Word) (m n : ℕ) : Bool :=
  decide (w.outer ≤ 12) &&
  (DiskCovering.N17.Lower.Classification.WeakScalar.Primitive.earArc m).check w &&
  (DiskCovering.N17.Lower.Classification.WeakScalar.Primitive.earArc n).check w &&
  decide ((DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w m).Nodup ∧
    (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w n).Nodup ∧
    Disjoint (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w m).toFinset
      (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w n).toFinset)

/-- The B≤12 two-ear obstruction needs no inner winding information,
no F/G price, and no sign assumption on core increments. -/
private theorem two_triples_impossible {α : Type*} [DecidableEq α]
    (whole s t : Finset α) (a : α → ℝ)
    (hcount : whole.card ≤ 12) (hs3 : s.card = 3) (ht3 : t.card = 3)
    (hs : s ⊆ whole) (ht : t ⊆ whole) (hdis : Disjoint s t)
    (hcap : ∀ i ∈ whole, a i ≤ (193 / 2000 : ℝ))
    (hsum : (∑ i ∈ whole, a i) = 1)
    (hleft : (∑ i ∈ s, a i) ≤ (2037 / 10000 : ℝ))
    (hright : (∑ i ∈ t, a i) ≤ (2037 / 10000 : ℝ)) : False := by
  have h := DiskCovering.N17.Lower.Geometry.FiniteArcBudget.two_blocks whole s t a (193/2000) (2037/10000)
    (2037/10000) hs ht hdis hcap hleft hright
  rw [hsum, hs3, ht3] at h
  have hn : (whole.card : ℝ) ≤ 12 := by exact_mod_cast hcount
  norm_num only [Nat.cast_ofNat] at h
  linarith


noncomputable section

variable {w : Word} {ρ : ℝ} (X : Realization w ρ)

/-- Continuous soundness on the same physical nodes, unit anchors, and
unwrapped responsibility partition as the actual covering. -/
theorem excludes (X : Realization w ρ) (m n : ℕ) (hc : check w m n = true) : False := by
  classical
  have hh := hc
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hb : w.outer ≤ 12 := by tauto
  have hm : (DiskCovering.N17.Lower.Classification.WeakScalar.Primitive.earArc m).check w = true := by tauto
  have hn : (DiskCovering.N17.Lower.Classification.WeakScalar.Primitive.earArc n).check w = true := by tauto
  have hmn : (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w m).Nodup ∧
      (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w n).Nodup ∧
      Disjoint (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w m).toFinset
        (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w n).toFinset := by tauto
  have one (k : ℕ) (hk : (DiskCovering.N17.Lower.Classification.WeakScalar.Primitive.earArc k).check w = true)
      (hnd : (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w k).Nodup) :
      (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w k).toFinset.card = 3 ∧
      (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w k).toFinset ⊆ (List.range w.outer).toFinset ∧
      (∑ j ∈ (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w k).toFinset, X.arc j) ≤
        (2037/10000 : ℝ) := by
    have hk' : k < w.outer ∧ DiskCovering.N17.Lower.Classification.WeakScalar.earFace w k ∈ w.mixedFaces ∧
        ∀ j ∈ DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w k,
          j ∈ faceVertices (DiskCovering.N17.Lower.Classification.WeakScalar.earFace w k) := of_decide_eq_true hk
    refine ⟨?_, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup hnd]
      rfl
    · intro j hj
      apply List.mem_toFinset.mpr
      apply List.mem_range.mpr
      have hj' := List.mem_toFinset.mp hj
      simp only [DiskCovering.N17.Lower.Classification.WeakScalar.earOwners, List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl | rfl
      · exact Nat.mod_lt _ X.outer_pos
      · exact hk'.1
      · exact Nat.mod_lt _ X.outer_pos
    · rw [← CollarChains.Realization.sumOn_toFinset _ hnd]
      exact (X.ear_arc_bound hk'.1 hk'.2.1 hk'.2.2).le
  obtain ⟨hm3, hms, hmb⟩ := one m hm hmn.1
  obtain ⟨hn3, hns, hnb⟩ := one n hn hmn.2.1
  apply two_triples_impossible
    (List.range w.outer).toFinset
    (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w m).toFinset
    (DiskCovering.N17.Lower.Classification.WeakScalar.earOwners w n).toFinset X.arc
  · rw [List.toFinset_card_of_nodup (List.nodup_range), List.length_range]
    exact hb
  · exact hm3
  · exact hn3
  · exact hms
  · exact hns
  · exact hmn.2.2
  · intro j hj
    exact (X.arc_bounds (List.mem_range.mp (List.mem_toFinset.mp hj))).2
  · rw [← CollarChains.Realization.sumOn_toFinset _ (List.nodup_range)]
    exact X.arc_sum
  · exact hmb
  · exact hnb

end
end DiskCovering.N17.Lower.Classification.DisjointEar
