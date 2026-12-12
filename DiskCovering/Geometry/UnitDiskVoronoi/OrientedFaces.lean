module

public import DiskCovering.Geometry.UnitDiskVoronoi.FaceSides
public import DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary

@[expose] public section

/-! Positive orientations of the actual extracted Voronoi faces. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (PerturbationCurve cross vsub)

noncomputable section

def VoronoiFace.originalOrientation {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) : ℝ :=
  cross (vsub (centers (f.labels 1)) (centers (f.labels 0)))
    (vsub (centers (f.labels 2)) (centers (f.labels 0)))

def VoronoiFace.positiveSecond {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) : Fin m := by
  classical
  exact if 0 < f.originalOrientation then f.labels 1 else f.labels 2

def VoronoiFace.positiveThird {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) : Fin m := by
  classical
  exact if 0 < f.originalOrientation then f.labels 2 else f.labels 1

def VoronoiFace.positiveEdges {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) : Finset (Fin m × Fin m) :=
  {(f.labels 0, f.positiveSecond), (f.positiveSecond, f.positiveThird),
    (f.positiveThird, f.labels 0)}

theorem VoronoiFace.positive_labels {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) :
    f.labels 0 ≠ f.positiveSecond ∧
    f.positiveSecond ≠ f.positiveThird ∧
    f.labels 0 ≠ f.positiveThird ∧
    f.labels 0 ∈ f.val ∧ f.positiveSecond ∈ f.val ∧ f.positiveThird ∈ f.val := by
  classical
  have h01 : f.labels 0 ≠ f.labels 1 := f.labels.injective.ne (by decide)
  have h02 : f.labels 0 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  have h12 : f.labels 1 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  by_cases h : 0 < f.originalOrientation
  · simp [positiveSecond, positiveThird, h, h01, h02, h12, f.labels_mem]
  · simp [positiveSecond, positiveThird, h, h01, h02, Ne.symm h12, f.labels_mem]

theorem VoronoiFace.positive_orientation {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) :
    0 < cross (vsub (centers f.positiveSecond) (centers (f.labels 0)))
      (vsub (centers f.positiveThird) (centers (f.labels 0))) := by
  classical
  have hne : f.originalOrientation ≠ 0 := by
    apply hnoThree (f.labels 0) (f.labels 1) (f.labels 2)
      (f.labels.injective.ne (by decide))
      (f.labels.injective.ne (by decide))
      (f.labels.injective.ne (by decide))
  by_cases h : 0 < f.originalOrientation
  · simp only [positiveSecond, positiveThird, h, ite_true]
    exact h
  · have hnegative : f.originalOrientation < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
    have hswap : cross (vsub (centers (f.labels 2)) (centers (f.labels 0)))
        (vsub (centers (f.labels 1)) (centers (f.labels 0))) = -f.originalOrientation := by
      dsimp [originalOrientation, cross, vsub]
      ring
    simp only [positiveSecond, positiveThird, h, ite_false]
    rw [hswap]
    linarith

/-- The shoelace sum of each oriented actual face is strictly positive. -/
theorem VoronoiFace.positive_edges_area {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) :
    0 < ∑ e ∈ f.positiveEdges, cross (centers e.1) (centers e.2) := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let c := f.positiveThird
  have hd := f.positive_labels
  have hab : a ≠ b := hd.1
  have hbc : b ≠ c := hd.2.1
  have hac : a ≠ c := hd.2.2.1
  have hABBC : (a,b) ≠ (b,c) := fun h => hab (congrArg Prod.fst h)
  have hABCA : (a,b) ≠ (c,a) := fun h => hac (congrArg Prod.fst h)
  have hBCCA : (b,c) ≠ (c,a) := fun h => hbc (congrArg Prod.fst h)
  have hsum : (∑ e ∈ f.positiveEdges, cross (centers e.1) (centers e.2)) =
      cross (centers a) (centers b) + cross (centers b) (centers c) +
        cross (centers c) (centers a) := by
    simp [positiveEdges, a, b, c, hABBC, hABCA, hBCCA, add_assoc]
  have hshoelace : cross (centers a) (centers b) + cross (centers b) (centers c) +
      cross (centers c) (centers a) =
        cross (vsub (centers b) (centers a)) (vsub (centers c) (centers a)) := by
    dsimp [cross, vsub]
    ring
  rw [hsum, hshoelace]
  exact f.positive_orientation hnoThree

end
end DiskCovering.Geometry.UnitDiskVoronoi


/-! The positive-area free-edge theorem instantiated on the real Voronoi
faces, with their genuine site labels and circumcenter witnesses. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve cross vsub)

theorem VoronoiFace.positive_edge_side {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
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
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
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
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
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
  obtain ⟨e, he, hcount⟩ := FiniteComplex.FiniteOrientedBoundary.exists_free_edge
    faces VoronoiFace.positiveEdges centers hne hpositive hunique
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he
  have hdist := (f.positive_edge_side hnoThree e hef).1
  refine ⟨e.1, e.2, hdist, ?_⟩
  have heq : FiniteComplex.FiniteOrientedBoundary.incidentFaces faces VoronoiFace.positiveEdges e =
      faces.filter (fun f => e.1 ∈ f.val ∧ e.2 ∈ f.val) := by
    ext g
    simp only [FiniteComplex.FiniteOrientedBoundary.incidentFaces, Finset.mem_filter]
    rw [g.positive_edge_iff_pair e hdist]
  simpa [heq] using hcount

end DiskCovering.Geometry.UnitDiskVoronoi
