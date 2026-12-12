module

public import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi

@[expose] public section

namespace DiskCovering.Geometry.Basic
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses)

def CoversOn {n : ℕ} (c : Fin n → Point) (s : Finset (Fin n)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ p, inUnitDisk p → ∃ i ∈ s, sqDist p (c i) ≤ r^2

def PrivateOn {n : ℕ} (c : Fin n → Point) (s : Finset (Fin n)) (r : ℝ) : Prop :=
  ∀ i ∈ s, ∃ p, inUnitDisk p ∧ sqDist p (c i) ≤ r^2 ∧
    ∀ j ∈ s, j ≠ i → r^2 < sqDist p (c j)

theorem coversOn_univ {n : ℕ} {c : Fin n → Point} {r : ℝ} (h : covers n c r) :
    CoversOn c Finset.univ r := by
  refine ⟨h.1, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := h.2 p hp
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- Every finite cover has a genuine irredundant subcover. Private points are
derived from failure of coverage after erasing a disk; they are not extra
geometric assumptions. -/
theorem exists_irredundant_subcover {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : covers n c r) :
    ∃ s : Finset (Fin n), s.Nonempty ∧ s.card ≤ n ∧ CoversOn c s r ∧ PrivateOn c s r := by
  classical
  let families := Finset.univ.powerset.filter (fun s => CoversOn c s r)
  have hfull : Finset.univ ∈ families := by
    simp only [families, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.refl _, coversOn_univ h⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image families Finset.card ⟨_, hfull⟩
  have hc : CoversOn c s r := (Finset.mem_filter.mp hs).2
  have hne : s.Nonempty := by
    have hz : inUnitDisk (0,0) := by norm_num [inUnitDisk, sqDist]
    obtain ⟨i, hi, _⟩ := hc.2 (0,0) hz
    exact ⟨i, hi⟩
  refine ⟨s, hne, ?_, hc, ?_⟩
  · simpa using Finset.card_le_card (Finset.subset_univ s)
  · intro i hi
    have hnot : ¬ CoversOn c (s.erase i) r := by
      intro he
      have hm : s.erase i ∈ families := by
        simp only [families, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.subset_univ _, he⟩
      have hl := hmin (s.erase i) hm
      have hecard := Finset.card_erase_lt_of_mem hi
      omega
    have hpoint : ¬ ∀ p, inUnitDisk p → ∃ j ∈ s.erase i, sqDist p (c j) ≤ r^2 := by
      intro he
      exact hnot ⟨hc.1, he⟩
    push Not at hpoint
    obtain ⟨p, hp, ho⟩ := hpoint
    obtain ⟨j, hj, hdist⟩ := hc.2 p hp
    have hji : j = i := by
      by_contra hn
      have hd := ho j (Finset.mem_erase.mpr ⟨hn, hj⟩)
      linarith
    refine ⟨p, hp, by simpa [hji] using hdist, ?_⟩
    intro j hj hne
    exact ho j (Finset.mem_erase.mpr ⟨hne, hj⟩)

noncomputable def restrictCenters {n : ℕ} (c : Fin n → Point) (s : Finset (Fin n)) :
    Fin s.card → Point := fun i => c ((s.equivFin).symm i).1

theorem covers_restrict {n : ℕ} {c : Fin n → Point} {s : Finset (Fin n)} {r : ℝ}
    (h : CoversOn c s r) : covers s.card (restrictCenters c s) r := by
  refine ⟨h.1, ?_⟩
  intro p hp
  obtain ⟨i, hi, hd⟩ := h.2 p hp
  refine ⟨s.equivFin ⟨i, hi⟩, ?_⟩
  simpa [restrictCenters] using hd

theorem private_restrict {n : ℕ} {c : Fin n → Point} {s : Finset (Fin n)} {r : ℝ}
    (h : PrivateOn c s r) : PrivateWitnesses (restrictCenters c s) r := by
  intro i
  let j := s.equivFin.symm i
  obtain ⟨p, hp, hd, ho⟩ := h j.1 j.2
  refine ⟨p, hp, hd, ?_⟩
  intro k hki
  apply ho (s.equivFin.symm k).1 (s.equivFin.symm k).2
  intro he
  apply hki
  exact s.equivFin.symm.injective (Subtype.ext he)

end DiskCovering.Geometry.Basic
