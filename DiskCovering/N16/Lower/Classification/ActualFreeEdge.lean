module

public import DiskCovering.N16.Lower.Classification.OrientedFaces

@[expose] public section

/-! The positive-area free-edge theorem instantiated on the real Voronoi
faces, with their genuine site labels and circumcenter witnesses. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular cross vsub)

open DiskCovering.N16.Root

theorem VoronoiFace.positive_edge_side {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) (e : Fin m × Fin m) (he : e ∈ f.positiveEdges) :
    e.1 ≠ e.2 ∧ ∃ k, e.1 ≠ k ∧ e.2 ≠ k ∧ e.1 ∈ f.val ∧ e.2 ∈ f.val ∧ k ∈ f.val ∧
      0 < cross (vsub (centers e.2) (centers e.1)) (vsub (centers k) (centers e.1)) := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let c := f.positiveThird
  have hd := f.positive_labels
  have hab : a ≠ b := hd.1
  have hbc : b ≠ c := hd.2.1
  have hac : a ≠ c := hd.2.2.1
  have ha : a ∈ f.val := hd.2.2.2.1
  have hb : b ∈ f.val := hd.2.2.2.2.1
  have hc : c ∈ f.val := hd.2.2.2.2.2
  have harea : 0 < cross (vsub (centers b) (centers a))
      (vsub (centers c) (centers a)) := f.positive_orientation hnoThree
  have hcyc1 : cross (vsub (centers c) (centers b)) (vsub (centers a) (centers b)) =
      cross (vsub (centers b) (centers a)) (vsub (centers c) (centers a)) := by
    dsimp [cross, vsub]
    ring
  have hcyc2 : cross (vsub (centers a) (centers c)) (vsub (centers b) (centers c)) =
      cross (vsub (centers b) (centers a)) (vsub (centers c) (centers a)) := by
    dsimp [cross, vsub]
    ring
  have he' : e = (a,b) ∨ e = (b,c) ∨ e = (c,a) := by
    simpa [VoronoiFace.positiveEdges, a, b, c] using he
  rcases he' with h | h | h
  · subst e
    exact ⟨hab, c, hac, hbc, ha, hb, hc, harea⟩
  · subst e
    exact ⟨hbc, a, hab.symm, hac.symm, hb, hc, ha, by rw [hcyc1]; exact harea⟩
  · subst e
    exact ⟨hac.symm, b, hbc.symm, hab, hc, ha, hb, by rw [hcyc2]; exact harea⟩

/-- Distinct actual faces cannot contain the same positively oriented edge. -/
theorem positive_actual_edge_unique {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f g : VoronoiFace centers) (e : Fin m × Fin m)
    (hf : e ∈ f.positiveEdges) (hg : e ∈ g.positiveEdges) : f = g := by
  by_contra hfg
  obtain ⟨hij, k, hik, hjk, hif, hjf, hkf, hsidef⟩ :=
    f.positive_edge_side hnoThree e hf
  obtain ⟨_, l, hil, hjl, hig, hjg, hlg, hsideg⟩ :=
    g.positive_edge_side hnoThree e hg
  have hopposite := f.distinct_shared_pair_opposite hinj hnoThree hnoFour hnoBoundary
    g hfg hij hik hjk hil hjl hif hjf hkf hig hjg hlg
  exact (not_lt_of_ge (le_of_lt (mul_pos hsidef hsideg))) hopposite

/-- A triangle contains both distinct sites exactly when one orientation of
their pair is among its three positively oriented edges. -/
theorem VoronoiFace.positive_edge_iff_pair {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) (e : Fin m × Fin m) (hne : e.1 ≠ e.2) :
    (e ∈ f.positiveEdges ∨ e.swap ∈ f.positiveEdges) ↔
      e.1 ∈ f.val ∧ e.2 ∈ f.val := by
  classical
  have hd := f.positive_labels
  have hval := f.eq_three_members hd.1 hd.2.2.1 hd.2.1
    hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  have hmem (x : Fin m) : x ∈ f.val ↔
      x = f.labels 0 ∨ x = f.positiveSecond ∨ x = f.positiveThird := by
    rw [hval]
    simp
  rcases e with ⟨i,j⟩
  change i ≠ j at hne
  change ((i,j) ∈ f.positiveEdges ∨ (j,i) ∈ f.positiveEdges) ↔
    i ∈ f.val ∧ j ∈ f.val
  rw [hmem i, hmem j]
  simp only [positiveEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · tauto
  · rintro ⟨hi, hj⟩
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj
    all_goals try { exact (hne (hi.trans hj.symm)).elim }
    all_goals subst i
    all_goals subst j
    all_goals simp only [true_and, and_true, true_or, or_true]

/-- Every nonempty subset of the actual three-center face set has an actual
site pair that occurs in exactly one of those faces. -/
theorem actual_faces_have_free_edge {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (VoronoiFace centers)) (hne : faces.Nonempty) :
    ∃ i j : Fin m, i ≠ j ∧
      (faces.filter (fun f => i ∈ f.val ∧ j ∈ f.val)).card = 1 := by
  classical
  have hpositive : ∀ f ∈ faces, 0 < ∑ e ∈ f.positiveEdges,
      cross (centers e.1) (centers e.2) := by
    intro f _
    exact f.positive_edges_area hnoThree
  have hunique : ∀ f ∈ faces, ∀ g ∈ faces, ∀ e,
      e ∈ f.positiveEdges → e ∈ g.positiveEdges → f = g := by
    intro f hf g hg e he1 he2
    exact positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g e he1 he2
  obtain ⟨e, he, hcount⟩ := Geometry.FiniteComplex.FiniteOrientedBoundary.exists_free_edge
    faces VoronoiFace.positiveEdges centers hne hpositive hunique
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he
  have hdist := (f.positive_edge_side hnoThree e hef).1
  refine ⟨e.1, e.2, hdist, ?_⟩
  have heq : Geometry.FiniteComplex.FiniteOrientedBoundary.incidentFaces faces VoronoiFace.positiveEdges e =
      faces.filter (fun f => e.1 ∈ f.val ∧ e.2 ∈ f.val) := by
    ext g
    simp only [Geometry.FiniteComplex.FiniteOrientedBoundary.incidentFaces, Finset.mem_filter]
    rw [g.positive_edge_iff_pair e hdist]
  simpa [heq] using hcount

end DiskCovering.N16.Lower.Classification
