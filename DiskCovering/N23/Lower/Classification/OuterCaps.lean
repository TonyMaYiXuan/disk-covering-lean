module

public import DiskCovering.N23.Lower.Classification.ClusterBudget
meta import DiskCovering.Geometry.Radial.BoundaryPathSpan
meta import DiskCovering.N23.Lower.Classification.ClusterBudget

@[expose] public section

/-! At B=14 every actual OOO face is a three-consecutive-owner ear.
The finite checks below contain only fourteen cyclic positions and triples
of positions.  Real face uniqueness and circle coverage then bound the
number of ears; no list of guessed Voronoi diagrams is used. -/
namespace DiskCovering.N23.Lower.Classification
open DiskCovering.Geometry.Basic (length length_vsub_swap vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.BoundaryPathSpan
open scoped BigOperators Classical
noncomputable section

private def earWindow {b : ℕ} (a : Fin b) : Finset (Fin b) :=
  {a, finRotate b a, finRotate b (finRotate b a)}

private theorem ear_window_check : ∀ b : Fin 16, b.val = 14 →
    ∀ a c d : Fin b.val, a ≠ c → c ≠ d → a ≠ d →
      cyclicSpan a c ≤ 2 → cyclicSpan c d ≤ 2 → cyclicSpan a d ≤ 2 →
      ∃ i, ({a,c,d} : Finset (Fin b.val)) = earWindow i := by
  native_decide

private theorem ear_overlap_check : ∀ b : Fin 16, b.val = 14 →
    ∀ a c : Fin b.val, 2 ≤ (earWindow a ∩ earWindow c).card →
      ∃ i, i ∈ earWindow a ∧ finRotate b.val i ∈ earWindow a ∧
        i ∈ earWindow c ∧ finRotate b.val i ∈ earWindow c := by
  native_decide

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

def outerIndices (f : D.Face) : Finset (Fin D.B) :=
  Finset.univ.filter (fun i => D.boundary.owner i ∈ f.val)

theorem mem_outerIndices (f : D.Face) (i : Fin D.B) :
    i ∈ D.outerIndices f ↔ D.boundary.owner i ∈ f.val := by
  simp only [outerIndices, Finset.mem_filter, Finset.mem_univ, true_and]

theorem outerIndices_image (f : D.Face) (hf : f ∈ D.outerFaces) :
    (D.outerIndices f).image D.boundary.owner = f.val := by
  ext a
  constructor
  · rintro ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (D.mem_outerIndices f i).mp hi
  · intro ha
    obtain ⟨i, rfl⟩ := (D.owner_iff a).mp ((D.mem_outerFaces f).mp hf ha)
    exact Finset.mem_image.mpr ⟨i, (D.mem_outerIndices f i).mpr ha, rfl⟩

theorem outerIndices_card (f : D.Face) (hf : f ∈ D.outerFaces) :
    (D.outerIndices f).card = 3 := by
  rw [← Finset.card_image_of_injective _ D.owner_injective,
    D.outerIndices_image f hf, f.card]

theorem outerIndices_witness (f : D.Face) {j : Fin D.B}
    (hj : j ∈ D.outerIndices f) :
    length (vsub (D.center (D.boundary.owner j)) (D.witness f)) ≤ D.rho := by
  rw [length_vsub_swap]
  exact D.witness_rod_length f ((D.mem_outerIndices f j).mp hj)

private theorem b14_outer_window (hB : D.B = 14) (f : D.Face)
    (hf : f ∈ D.outerFaces) : ∃ a, D.outerIndices f = earWindow a := by
  have hsub := (D.mem_outerFaces f).mp hf
  obtain ⟨a, ha⟩ := (D.owner_iff (f.labels 0)).mp (hsub (f.labels_mem 0))
  obtain ⟨b, hb⟩ := (D.owner_iff (f.labels 1)).mp (hsub (f.labels_mem 1))
  obtain ⟨c, hc⟩ := (D.owner_iff (f.labels 2)).mp (hsub (f.labels_mem 2))
  have hab : a ≠ b := by
    intro he
    exact f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1)
      (ha.symm.trans ((congrArg D.boundary.owner he).trans hb))
  have hbc : b ≠ c := by
    intro he
    exact f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2)
      (hb.symm.trans ((congrArg D.boundary.owner he).trans hc))
  have hac : a ≠ c := by
    intro he
    exact f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2)
      (ha.symm.trans ((congrArg D.boundary.owner he).trans hc))
  have hp (x y : Fin 3) (hxy : x ≠ y) :
      VoronoiAdjacent D.center (f.labels x) (f.labels y) :=
    f.edge_is_voronoi_adjacent D.normalizedCover.no_three_collinear x y hxy
  have h₁ : cyclicSpan a b ≤ 2 := by
    simpa only [hB] using D.owner_one_edge_span (by rw [ha, hb]; exact hp 0 1 (by decide))
  have h₂ : cyclicSpan b c ≤ 2 := by
    simpa only [hB] using D.owner_one_edge_span (by rw [hb, hc]; exact hp 1 2 (by decide))
  have h₃ : cyclicSpan a c ≤ 2 := by
    simpa only [hB] using D.owner_one_edge_span (by rw [ha, hc]; exact hp 0 2 (by decide))
  obtain ⟨i, hi⟩ := ear_window_check
    ⟨D.B, by have h := D.boundary_le_fifteen; omega⟩ hB a b c hab hbc hac h₁ h₂ h₃
  refine ⟨i, ?_⟩
  rw [← hi]
  ext j
  simp only [D.mem_outerIndices, f.mem_iff_labels, ← ha, ← hb, ← hc,
    D.owner_injective.eq_iff, Finset.mem_insert, Finset.mem_singleton]

/-- The original labels of a B14 cap, with its middle owner explicit.
This head lemma exposes the finite window without unfolding its checker. -/
theorem b14_outer_face_consecutive (hB : D.B=14) (f : D.Face)
    (hf : f∈D.outerFaces) :
    ∃ i : Fin D.B, f.val={D.boundary.owner i,
      D.boundary.owner (finRotate D.B i),
      D.boundary.owner (finRotate D.B (finRotate D.B i))} := by
  obtain ⟨i,hi⟩ := D.b14_outer_window hB f hf
  refine ⟨i,?_⟩
  rw [← D.outerIndices_image f hf,hi]
  simp only [earWindow,Finset.image_insert,Finset.image_singleton]

/-- Two distinct actual ears share at most one owner.  If the cyclic windows
share an outer edge, the original boundary-edge uniqueness identifies them. -/
theorem b14_outer_inter_le_one (hB : D.B = 14) (f g : D.Face)
    (hf : f ∈ D.outerFaces) (hg : g ∈ D.outerFaces) (hfg : f ≠ g) :
    (D.outerIndices f ∩ D.outerIndices g).card ≤ 1 := by
  by_contra hn
  obtain ⟨a, ha⟩ := D.b14_outer_window hB f hf
  obtain ⟨b, hb⟩ := D.b14_outer_window hB g hg
  have hi : 2 ≤ (earWindow a ∩ earWindow b).card := by rw [← ha, ← hb]; omega
  obtain ⟨i, hif, hnf, hig, hng⟩ := ear_overlap_check
    ⟨D.B, by have h := D.boundary_le_fifteen; omega⟩ hB a b hi
  rw [← ha] at hif hnf
  rw [← hb] at hig hng
  have he (s : D.Face) (h₀ : i ∈ D.outerIndices s)
      (h₁ : finRotate D.B i ∈ D.outerIndices s) : s = D.boundaryFace i := by
    apply D.boundaryFace_unique i s ((D.mem_outerIndices s i).mp h₀)
    rw [D.boundary.next_eq_finRotate]
    exact (D.mem_outerIndices s _).mp h₁
  exact hfg ((he f hif hnf).trans (he g hig hng).symm)

theorem b14_outer_faces_equal (hB : D.B = 14) (f g : D.Face)
    (hf : f ∈ D.outerFaces) (hg : g ∈ D.outerFaces) : f = g := by
  by_contra hfg
  have hI := D.b14_outer_inter_le_one hB f g hf hg hfg
  have hf3 := D.outerIndices_card f hf
  have hg3 := D.outerIndices_card g hg
  by_cases hzero : (D.outerIndices f ∩ D.outerIndices g).card = 0
  · have hd : Disjoint (D.outerIndices f) (D.outerIndices g) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)
    exact D.b14_no_disjoint_triples hB _ _ hf3 hg3 hd (D.witness f) (D.witness g)
      (fun _ hj => D.outerIndices_witness f hj)
      (fun _ hj => D.outerIndices_witness g hj)
  · have hone : (D.outerIndices f ∩ D.outerIndices g).card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
    have ham : a ∈ D.outerIndices f ∩ D.outerIndices g := by rw [ha]; simp
    have hunion : (D.outerIndices f ∪ D.outerIndices g).card = 5 := by
      have hh := Finset.card_union_add_card_inter (D.outerIndices f) (D.outerIndices g)
      omega
    apply D.b14_no_five_cluster hB _ hunion (D.center (D.boundary.owner a))
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact D.face_edge_length f ((D.mem_outerIndices f j).mp hj)
        ((D.mem_outerIndices f a).mp (Finset.mem_inter.mp ham).1)
    · exact D.face_edge_length g ((D.mem_outerIndices g j).mp hj)
        ((D.mem_outerIndices g a).mp (Finset.mem_inter.mp ham).2)

/-- This bound is proved before passing to any representative or ear code. -/
theorem b14_capCount_le_one (hB : D.B = 14) : D.capCount ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro f hf g hg
  exact D.b14_outer_faces_equal hB f g hf hg

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
