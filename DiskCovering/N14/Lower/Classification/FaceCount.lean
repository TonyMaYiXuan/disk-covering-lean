module

public import DiskCovering.N14.Lower.Classification.BoundaryIncidence

@[expose] public section

/-! Exact face counting for the actual clipped Voronoi diagram.  The
incidences below range over `voronoiEdges` and `PreparedCover.faces` themselves.
Boundary incidences are obtained from the physical owner switches; all other
pairs have exactly two incident actual faces.  No proposed mesh, maximal
planar graph, or enumeration of abstract triangulations is used. -/

namespace DiskCovering.N14.Lower.Classification

open scoped BigOperators
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

private theorem count_filter_as_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 :=
  Finset.card_filter p s

private theorem unordered_pair_eq {α : Type*} [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (h : ({a, b} : Finset α) = {c, d}) :
    (a = c ∧ b = d) ∨ (b = c ∧ a = d) := by
  have ha : a = c ∨ a = d := by
    have hm : a ∈ ({c, d} : Finset α) := by rw [← h]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hb : b = c ∨ b = d := by
    have hm : b ∈ ({c, d} : Finset α) := by rw [← h]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨hb, ha⟩
  · exact (hab (ha.trans hb.symm)).elim

namespace ActualBoundaryData

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

/-- The actual unordered pair at a selected physical boundary switch. -/
def outerEdge (k : Fin D.boundaryCount) : Finset (Fin D.prepared.m) :=
  {D.cycle.owner k, D.cycle.owner (D.cycle.next k)}

def outerEdges : Finset (Finset (Fin D.prepared.m)) :=
  Finset.univ.image D.outerEdge

theorem outerEdge_injective (hρ : ρ < radiusMajorant) :
    Function.Injective D.outerEdge := by
  intro i j hij
  have hcount : 3 ≤ D.boundaryCount := by
    have := D.ten_le_boundaryCount hρ
    omega
  have hne := D.cycle.neighbor_labels_ne (by omega : 2 ≤ D.boundaryCount) i
  rcases unordered_pair_eq hne hij with h | h
  · exact D.cycle.owner_injective h.1
  · have hji : D.cycle.next i = j := D.cycle.owner_injective h.1
    have hij' : i = D.cycle.next j := D.cycle.owner_injective h.2
    exact (D.cycle.next_next_ne_self hcount i (by rw [hji, ← hij'])).elim

theorem outerEdges_card (hρ : ρ < radiusMajorant) :
    D.outerEdges.card = D.boundaryCount := by
  classical
  rw [outerEdges, Finset.card_image_of_injective _ (D.outerEdge_injective hρ)]
  simp

theorem outerEdge_mem (hρ : ρ < radiusMajorant) (k : Fin D.boundaryCount) :
    D.outerEdge k ∈ voronoiEdges D.prepared.center := by
  have hcount : 2 ≤ D.boundaryCount := by
    have := D.ten_le_boundaryCount hρ
    omega
  apply (pair_mem_voronoiEdges_iff D.prepared.center _ _).2
  exact ⟨D.cycle.neighbor_labels_ne hcount k, D.cycle.switch k,
    D.cycle.switch_cells k⟩

theorem outerEdges_subset (hρ : ρ < radiusMajorant) :
    D.outerEdges ⊆ voronoiEdges D.prepared.center := by
  classical
  intro e he
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  exact D.outerEdge_mem hρ k

private theorem outerEdge_face_count (hρ : ρ < radiusMajorant)
    (k : Fin D.boundaryCount) :
    (D.prepared.toPreparedCover.faces.filter
      (fun f => D.outerEdge k ⊆ f)).card = 1 := by
  classical
  let C := D.prepared.toPreparedCover
  obtain ⟨f, hf, hunique⟩ := D.outer_edge_unique_face hρ k
  have hset : C.faces.filter (fun s => D.outerEdge k ⊆ s) = {f.val} := by
    ext s
    constructor
    · intro hs
      obtain ⟨hface, hsub⟩ := Finset.mem_filter.mp hs
      have he : (⟨s, hface⟩ : C.Face) = f := by
        apply hunique
        exact ⟨hsub (by simp [outerEdge]), hsub (by simp [outerEdge])⟩
      exact Finset.mem_singleton.mpr (congrArg Subtype.val he)
    · intro hs
      have he : s = f.val := Finset.mem_singleton.mp hs
      subst s
      refine Finset.mem_filter.mpr ⟨f.prop, ?_⟩
      intro v hv
      simp only [outerEdge, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hf.1
      · exact hf.2
  change (C.faces.filter (fun s => D.outerEdge k ⊆ s)).card = 1
  rw [hset]
  simp

private theorem otherEdge_face_count (hρ : ρ < radiusMajorant)
    (e : Finset (Fin D.prepared.m)) (he : e ∈ voronoiEdges D.prepared.center)
    (houter : e ∉ D.outerEdges) :
    (D.prepared.toPreparedCover.faces.filter (fun f => e ⊆ f)).card = 2 := by
  classical
  let C := D.prepared.toPreparedCover
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp
    ((mem_voronoiEdges_iff D.prepared.center e).mp he).1
  have hadj : VoronoiAdjacent D.prepared.center i j :=
    (pair_mem_voronoiEdges_iff D.prepared.center i j).mp he
  have hnot : ∀ k : Fin D.boundaryCount,
      ¬ ((i = D.cycle.owner k ∧ j = D.cycle.owner (D.cycle.next k)) ∨
         (j = D.cycle.owner k ∧ i = D.cycle.owner (D.cycle.next k))) := by
    intro k hk
    apply houter
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp [outerEdge, Finset.pair_comm]
  obtain ⟨f, g, hfg, hif, hjf, hig, hjg⟩ := D.other_pair_two_faces hρ hadj hnot
  have hfgval : f.val ≠ g.val := fun heq => hfg (Subtype.ext heq)
  have hset : C.faces.filter (fun s => ({i, j} : Finset _) ⊆ s) =
      {f.val, g.val} := by
    ext s
    constructor
    · intro hs
      obtain ⟨hface, hsub⟩ := Finset.mem_filter.mp hs
      have hsi : i ∈ s := hsub (by simp)
      have hsj : j ∈ s := hsub (by simp)
      have hall := DiskCovering.N14.Lower.Geometry.BoundaryPairFaces.all_faces_of_two C hij f g hfg
        hif hjf hig hjg ⟨s, hface⟩ hsi hsj
      rcases hall with heq | heq
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl (congrArg Subtype.val heq)
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (congrArg Subtype.val heq)
    · intro hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨f.prop, by simpa only [Finset.insert_subset_iff,
          Finset.singleton_subset_iff] using And.intro hif hjf⟩
      · exact Finset.mem_filter.mpr ⟨g.prop, by simpa only [Finset.insert_subset_iff,
          Finset.singleton_subset_iff] using And.intro hig hjg⟩
  change (C.faces.filter (fun s => ({i, j} : Finset _) ⊆ s)).card = 2
  rw [hset]
  simp [hfgval]

private theorem face_edge_count (f : D.prepared.toPreparedCover.Face) :
    ((voronoiEdges D.prepared.center).filter (fun e => e ⊆ f.val)).card = 3 := by
  classical
  let C := D.prepared.toPreparedCover
  have hset : (voronoiEdges D.prepared.center).filter (fun e => e ⊆ f.val) =
      f.val.powersetCard 2 := by
    ext e
    constructor
    · intro he
      obtain ⟨hedge, hsub⟩ := Finset.mem_filter.mp he
      exact Finset.mem_powersetCard.mpr
        ⟨hsub, ((mem_voronoiEdges_iff D.prepared.center e).mp hedge).1⟩
    · intro he
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he
      refine Finset.mem_filter.mpr ⟨?_, hsub⟩
      apply (mem_voronoiEdges_iff D.prepared.center e).mpr
      exact ⟨hcard, C.faceWitness f,
        fun i hi => C.faceWitness_nearest f (hsub hi)⟩
  rw [hset, Finset.card_powersetCard, f.card]
  norm_num

/-- Three incidences per actual face, two per interior pair and one per
actual cyclic boundary pair. The equation includes the complete edge set. -/
theorem face_edge_incidence (hρ : ρ < radiusMajorant) :
    3 * D.prepared.toPreparedCover.faces.card + D.boundaryCount =
      2 * (voronoiEdges D.prepared.center).card := by
  classical
  let C := D.prepared.toPreparedCover
  let E := voronoiEdges D.prepared.center
  have hdouble :
      (∑ f ∈ C.faces, (E.filter (fun e => e ⊆ f)).card) =
      ∑ e ∈ E, (C.faces.filter (fun f => e ⊆ f)).card := by
    simp_rw [count_filter_as_sum]
    exact Finset.sum_comm
  have hfaces : (∑ f ∈ C.faces, (E.filter (fun e => e ⊆ f)).card) =
      3 * C.faces.card := by
    calc
      _ = ∑ _f ∈ C.faces, 3 := by
        apply Finset.sum_congr rfl
        intro f hf
        exact D.face_edge_count ⟨f, hf⟩
      _ = 3 * C.faces.card := by simp [Nat.mul_comm]
  have houterSet : E.filter (fun e => e ∈ D.outerEdges) = D.outerEdges := by
    ext e
    constructor
    · exact fun he => (Finset.mem_filter.mp he).2
    · exact fun he => Finset.mem_filter.mpr ⟨D.outerEdges_subset hρ he, he⟩
  have houterSum : (∑ e ∈ E, if e ∈ D.outerEdges then 1 else 0) =
      D.boundaryCount := by
    rw [← count_filter_as_sum, houterSet, D.outerEdges_card hρ]
  have hdegrees :
      (∑ e ∈ E, ((C.faces.filter (fun f => e ⊆ f)).card +
        if e ∈ D.outerEdges then 1 else 0)) = 2 * E.card := by
    calc
      _ = ∑ _e ∈ E, 2 := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases ho : e ∈ D.outerEdges
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ho
          rw [D.outerEdge_face_count hρ]
          have hm : D.outerEdge k ∈ D.outerEdges :=
            Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
          simp [hm]
        · rw [D.otherEdge_face_count hρ e he ho]
          simp [ho]
      _ = 2 * E.card := by simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib, houterSum, ← hdouble, hfaces] at hdegrees
  exact hdegrees

/-- Euler and the actual incidence count give the exact number of faces.
This is the face count used to exhaust the B10/B11 diagrams. -/
theorem face_card (hρ : ρ < radiusMajorant) :
    D.prepared.toPreparedCover.faces.card + D.boundaryCount + 2 =
      2 * D.prepared.m := by
  have heuler := D.prepared.toPreparedCover.euler
  have hinc := D.face_edge_incidence hρ
  omega

theorem face_card_ten (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10) (hm : D.prepared.m = 14) :
    D.prepared.toPreparedCover.faces.card = 16 := by
  have h := D.face_card hρ
  omega

theorem face_card_eleven (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 11) :
    D.prepared.toPreparedCover.faces.card = 15 := by
  have h := D.face_card hρ
  have hi := D.three_le_innerCount hρ
  have hm := D.prepared.within_budget
  have hsum := D.boundary_add_inner
  omega

end ActualBoundaryData
end
end DiskCovering.N14.Lower.Classification
