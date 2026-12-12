module

public import DiskCovering.N16.Lower.Classification.ActualDirectedBoundary
public import DiskCovering.N16.Lower.Classification.EulerFace

@[expose] public section

/-! Bind the reduced boundary of the actual positive face set to exactly the
real cyclic boundary-owner edges. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

noncomputable section

private theorem VoronoiFace.positive_edge_not_reverse {m : ℕ}
    {centers : Fin m → Point} (f : VoronoiFace centers) (e : Fin m × Fin m)
    (he : e ∈ f.positiveEdges) : e.swap ∉ f.positiveEdges := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let c := f.positiveThird
  have hd := f.positive_labels
  have hab : a ≠ b := hd.1
  have hbc : b ≠ c := hd.2.1
  have hac : a ≠ c := hd.2.2.1
  have he' : e = (a,b) ∨ e = (b,c) ∨ e = (c,a) := by
    simpa [VoronoiFace.positiveEdges, a, b, c] using he
  rcases he' with h | h | h <;> subst e <;>
    simp [VoronoiFace.positiveEdges, a, b, c,
      hab, hab.symm, hbc, hbc.symm, hac, hac.symm]

private theorem positive_face_pair_mem {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) (e : Fin m × Fin m) (he : e ∈ f.positiveEdges) :
    f.val ∈ voronoiPairFaces centers e.1 e.2 := by
  obtain ⟨_, _, _, _, hi, hj, _, _⟩ := f.positive_edge_side hnoThree e he
  simp [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces,
    f.prop, hi, hj]

/-- A retained directed edge occurs in exactly one actual triangular face. -/
private theorem actual_boundary_incident_one {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (e : Fin m × Fin m)
    (he : e ∈ actualDirectedBoundary (Finset.univ : Finset (VoronoiFace centers))) :
    (voronoiPairFaces centers e.1 e.2).card = 1 := by
  classical
  have hkeep := Finset.mem_filter.mp he
  obtain ⟨f, _, hef⟩ := Finset.mem_biUnion.mp hkeep.1
  have hne := (f.positive_edge_side hnoThree e hef).1
  apply Finset.card_eq_one.mpr
  refine ⟨f.val, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · exact positive_face_pair_mem hnoThree f e hef
  · intro s hs
    have hs' : s ∈ voronoiFaces centers ∧ e.1 ∈ s ∧ e.2 ∈ s := by
      simpa [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces] using hs
    let g : VoronoiFace centers := ⟨s, hs'.1⟩
    rcases (g.positive_edge_iff_pair e hne).mpr ⟨hs'.2.1, hs'.2.2⟩ with hg | hg
    · exact congrArg Subtype.val
        (positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary g f e hg hef)
    · exact (hkeep.2 (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hg⟩)).elim

/-- A site pair incident with one face appears once, in its genuine positive
direction, in the reduced boundary. -/
private theorem incident_one_actual_boundary {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (e : Fin m × Fin m) (hne : e.1 ≠ e.2)
    (hone : (voronoiPairFaces centers e.1 e.2).card = 1) :
    e ∈ actualDirectedBoundary (Finset.univ : Finset (VoronoiFace centers)) ∨
      e.swap ∈ actualDirectedBoundary (Finset.univ : Finset (VoronoiFace centers)) := by
  classical
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hone
  have hsmem : s ∈ voronoiPairFaces centers e.1 e.2 := by rw [hs]; simp
  have hs' : s ∈ voronoiFaces centers ∧ e.1 ∈ s ∧ e.2 ∈ s := by
    simpa [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces] using hsmem
  let f : VoronoiFace centers := ⟨s, hs'.1⟩
  have hunique (d : Fin m × Fin m) (hd : d ∈ f.positiveEdges)
      (hpairs : d.1 = e.1 ∧ d.2 = e.2 ∨ d.1 = e.2 ∧ d.2 = e.1) :
      d ∈ actualDirectedBoundary (Finset.univ : Finset (VoronoiFace centers)) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, hd⟩, ?_⟩
    intro hrev
    obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hrev
    have hgm := positive_face_pair_mem hnoThree g d.swap hg
    have hgm' : g.val ∈ voronoiPairFaces centers e.1 e.2 := by
      rcases hpairs with h | h
      · simpa [h.1, h.2, voronoiPairFaces,
          Geometry.UnitDiskVoronoi.voronoiPairFaces, and_comm] using hgm
      · simpa [h.1, h.2] using hgm
    rw [hs] at hgm'
    have hraw : g.val = f.val := by
      change g.val = s
      exact Finset.mem_singleton.mp hgm'
    have hgf : g = f := Subtype.ext hraw
    subst g
    exact f.positive_edge_not_reverse d hd hg
  rcases (f.positive_edge_iff_pair e hne).mpr ⟨hs'.2.1, hs'.2.2⟩ with h | h
  · exact Or.inl (hunique e h (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (hunique e.swap h (Or.inr ⟨rfl, rfl⟩))

/-- The two possible orientations of a retained actual face edge project
exactly to the unordered edge set of the real boundary-owner cycle. -/
theorem CyclicBoundaryOwnerWalk.actual_boundary_edge_support
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (u v : Fin m) :
    ((u,v) ∈ actualDirectedBoundary (Finset.univ : Finset (VoronoiFace centers)) ∨
      (v,u) ∈ actualDirectedBoundary (Finset.univ : Finset (VoronoiFace centers))) ↔
      ({u,v} : Finset (Fin m)) ∈ model.boundaryEdges := by
  classical
  by_cases hne : u ≠ v
  · constructor
    · intro h
      have hone : (voronoiPairFaces centers u v).card = 1 := by
        rcases h with h | h
        · exact actual_boundary_incident_one model.centers_injective hnoThree
            hnoFour hnoBoundary (u,v) h
        · have hr := actual_boundary_incident_one model.centers_injective hnoThree
            hnoFour hnoBoundary (v,u) h
          simpa [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces,
            and_comm] using hr
      by_contra hb
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hone
      have hsmem : s ∈ voronoiPairFaces centers u v := by rw [hs]; simp
      have hs' : s ∈ voronoiFaces centers ∧ u ∈ s ∧ v ∈ s := by
        simpa [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces] using hsmem
      let f : VoronoiFace centers := ⟨s, hs'.1⟩
      have hcommon : ∃ p, VoronoiCell centers u p ∧ VoronoiCell centers v p :=
        ⟨f.witness, f.witness_mem hnoThree u hs'.2.1, f.witness_mem hnoThree v hs'.2.2⟩
      have hnot : ∀ p, sqNorm p = 1 →
          ¬ (VoronoiCell centers u p ∧ VoronoiCell centers v p) := by
        intro p hp hc
        exact hb ((model.pair_mem_boundaryEdges_iff hnoBoundary hne).mpr ⟨p, hp, hc⟩)
      have htwo := pair_faces_eq_two_of_no_boundary centers model.centers_injective
        model.centers_in_disk hnoThree hnoFour hnoBoundary hne hcommon hnot
      omega
    · intro hb
      obtain ⟨p, hp, hi, hj⟩ := (model.pair_mem_boundaryEdges_iff hnoBoundary hne).mp hb
      have hone := model.boundary_pair_faces_eq_one hnoThree hnoFour hnoBoundary hne hp hi hj
      exact incident_one_actual_boundary hnoThree (u,v) hne hone
  · have huv : u = v := not_ne_iff.mp hne
    subst v
    have hloop : (u,u) ∉ actualDirectedBoundary
        (Finset.univ : Finset (VoronoiFace centers)) := by
      intro he
      exact (actualDirectedBoundary_simple hnoThree _).1 (u,u) he rfl
    have hb : ({u,u} : Finset (Fin m)) ∉ model.boundaryEdges := by
      intro he
      have hedge := model.boundaryEdges_subset_voronoiEdges he
      have hc := ((mem_voronoiEdges_iff centers _).mp hedge).1
      simp at hc
    constructor
    · intro h
      rcases h with h | h <;> exact (hloop h).elim
    · intro h
      exact (hb h).elim

end
end DiskCovering.N16.Lower.Classification
