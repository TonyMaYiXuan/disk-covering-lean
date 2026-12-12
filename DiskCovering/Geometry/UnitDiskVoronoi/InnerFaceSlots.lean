module

public import DiskCovering.Geometry.UnitDiskVoronoi.AngleBoundary
public import DiskCovering.Geometry.UnitDiskVoronoi.FiniteComplex
public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFanFive
public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFanEdges

@[expose] public section

/-! Exact finite triangle slots for actual inner Voronoi faces.
The site list must cover precisely the actual inner sites in the consuming
application; every present slot is in bijection with an original face,
and its signed incidence is the original positive geometric orientation.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve sqNorm)

open scoped BigOperators

noncomputable section

/-- The finite triangle slot carries the actual Voronoi face with the same
three center labels; if present, its state records the real positive edge
orientation. -/
noncomputable def actualInnerFaceState {m n t : ℕ} (centers : Fin m → Point)
    (site : Fin n → Fin m) (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (j : Fin t) : Fin 3 := by
  classical
  let tri := slots j
  by_cases h : ∃ f : VoronoiFace centers,
      f ∈ innerVoronoiFaces centers ∧
        f.val = (FiniteComplex.FiniteTriangleFan.vertices tri).image site
  · let f := Classical.choose h
    exact if (site tri.1, site tri.2.1) ∈ f.positiveEdges then 1 else 2
  · exact 0

theorem actualInnerFaceState_present {m n t : ℕ} (centers : Fin m → Point)
    (site : Fin n → Fin m) (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (j : Fin t) : actualInnerFaceState centers site slots j ≠ 0 ↔
      ∃ f : VoronoiFace centers, f ∈ innerVoronoiFaces centers ∧
        f.val = (FiniteComplex.FiniteTriangleFan.vertices (slots j)).image site := by
  classical
  by_cases h : ∃ f : VoronoiFace centers, f ∈ innerVoronoiFaces centers ∧
      f.val = (FiniteComplex.FiniteTriangleFan.vertices (slots j)).image site
  · simp only [actualInnerFaceState, dite_eq_left h]
    split <;> simp [h]
  · simp [actualInnerFaceState, h]

theorem actualInnerFaceState_unique {m n t : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (j : Fin t) (h : actualInnerFaceState centers site slots j ≠ 0) :
    ∃! f : VoronoiFace centers, f ∈ innerVoronoiFaces centers ∧
      f.val = (FiniteComplex.FiniteTriangleFan.vertices (slots j)).image site := by
  obtain ⟨f, hf, hval⟩ := (actualInnerFaceState_present centers site slots j).mp h
  refine ⟨f, ⟨hf, hval⟩, ?_⟩
  intro g hg
  exact Subtype.ext (hg.2.trans hval.symm)

theorem actualInnerFaceState_of_face {m n t : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (j : Fin t) (f : VoronoiFace centers) (hf : f ∈ innerVoronoiFaces centers)
    (hval : f.val = (FiniteComplex.FiniteTriangleFan.vertices (slots j)).image site) :
    actualInnerFaceState centers site slots j =
      if (site (slots j).1, site (slots j).2.1) ∈ f.positiveEdges then 1 else 2 := by
  classical
  have hex : ∃ g : VoronoiFace centers, g ∈ innerVoronoiFaces centers ∧
      g.val = (FiniteComplex.FiniteTriangleFan.vertices (slots j)).image site := ⟨f, hf, hval⟩
  have heq : Classical.choose hex = f := by
    have hs := Classical.choose_spec hex
    exact Subtype.ext (hs.2.trans hval.symm)
  simp [actualInnerFaceState, hex, heq]

/-- Transport the positive orientation of an actual face back to the
selected inner-site indices, without choosing new geometric points. -/
noncomputable def actualFaceFrame {m n : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (f : VoronoiFace centers)
    (hcover : ∀ v ∈ f.val, ∃ i, site i = v) : FiniteComplex.FiniteTriangleFan.Triangle n := by
  classical
  have h := f.positive_labels
  exact (Classical.choose (hcover (f.labels 0) h.2.2.2.1),
    Classical.choose (hcover f.positiveSecond h.2.2.2.2.1),
    Classical.choose (hcover f.positiveThird h.2.2.2.2.2))

theorem actualFaceFrame_binding {m n : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (f : VoronoiFace centers)
    (hcover : ∀ v ∈ f.val, ∃ i, site i = v) :
    let t := actualFaceFrame site f hcover
    site t.1 = f.labels 0 ∧ site t.2.1 = f.positiveSecond ∧
      site t.2.2 = f.positiveThird := by
  classical
  dsimp [actualFaceFrame]
  exact ⟨Classical.choose_spec (hcover (f.labels 0) f.positive_labels.2.2.2.1),
    Classical.choose_spec (hcover f.positiveSecond f.positive_labels.2.2.2.2.1),
    Classical.choose_spec (hcover f.positiveThird f.positive_labels.2.2.2.2.2)⟩

theorem actualFaceFrame_distinct {m n : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (f : VoronoiFace centers)
    (hcover : ∀ v ∈ f.val, ∃ i, site i = v) :
    let t := actualFaceFrame site f hcover
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  obtain ⟨h0, h1, h2⟩ := actualFaceFrame_binding site f hcover
  have h := f.positive_labels
  exact ⟨fun e => h.1 (h0.symm.trans ((congrArg site e).trans h1)),
    fun e => h.2.2.1 (h0.symm.trans ((congrArg site e).trans h2)),
    fun e => h.2.1 (h1.symm.trans ((congrArg site e).trans h2))⟩

theorem actualFaceFrame_vertices {m n : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (f : VoronoiFace centers)
    (hcover : ∀ v ∈ f.val, ∃ i, site i = v) :
    f.val = (FiniteComplex.FiniteTriangleFan.vertices (actualFaceFrame site f hcover)).image site := by
  classical
  obtain ⟨h0, h1, h2⟩ := actualFaceFrame_binding site f hcover
  have h := f.positive_labels
  have hf := f.eq_three_members h.1 h.2.2.1 h.2.1
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  rw [hf]
  simp [FiniteComplex.FiniteTriangleFan.vertices, h0, h1, h2]

theorem actualFaceFrame_matches_slot {m n t : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n) (j : Fin t)
    (f : VoronoiFace centers) (hcover : ∀ v ∈ f.val, ∃ i, site i = v)
    (hval : f.val = (FiniteComplex.FiniteTriangleFan.vertices (slots j)).image site) :
    let t := actualFaceFrame site f hcover
    FiniteComplex.FiniteTriangleFan.vertices (slots j) = {t.1, t.2.1, t.2.2} := by
  classical
  apply Finset.image_injective hsite
  rw [← hval, actualFaceFrame_vertices site f hcover]
  rfl

theorem actualFaceFrame_edges {m n : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (f : VoronoiFace centers)
    (hcover : ∀ v ∈ f.val, ∃ i, site i = v) :
    let t := actualFaceFrame site f hcover
    f.positiveEdges =
      (FiniteComplex.FiniteTriangleFan.frameEdges t.1 t.2.1 t.2.2).image
        (fun e => (site e.1, site e.2)) := by
  classical
  obtain ⟨h0, h1, h2⟩ := actualFaceFrame_binding site f hcover
  simp [FiniteComplex.FiniteTriangleFan.frameEdges, VoronoiFace.positiveEdges, h0, h1, h2]

theorem actualFaceFrame_edge_mem {m n : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (f : VoronoiFace centers) (hcover : ∀ v ∈ f.val, ∃ i, site i = v)
    (u v : Fin n) :
    let t := actualFaceFrame site f hcover
    (site u, site v) ∈ f.positiveEdges ↔
      (u,v) ∈ FiniteComplex.FiniteTriangleFan.frameEdges t.1 t.2.1 t.2.2 := by
  classical
  rw [actualFaceFrame_edges site f hcover]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hab, heq⟩ := Finset.mem_image.mp h
    have ha : a = u := hsite (congrArg Prod.fst heq)
    have hb : b = v := hsite (congrArg Prod.snd heq)
    simpa [ha,hb] using hab
  · intro h
    exact Finset.mem_image.mpr ⟨(u,v), h, rfl⟩

/-- A checked finite frame identity is exactly the signed contribution of
the same actual Voronoi face; the center map is injective. -/
theorem actualInnerFaceState_edge_match {m n t : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n) (j : Fin t)
    (f : VoronoiFace centers) (hf : f ∈ innerVoronoiFaces centers)
    (hcover : ∀ v ∈ f.val, ∃ i, site i = v)
    (hval : f.val = (FiniteComplex.FiniteTriangleFan.vertices (slots j)).image site)
    (u v : Fin n)
    (hmatch : let t := actualFaceFrame site f hcover
      FiniteComplex.FiniteTriangleFan.frameEdgeMatch (slots j) t.1 t.2.1 t.2.2 u v) :
    FiniteComplex.FiniteTriangleFan.orientation (actualInnerFaceState centers site slots j) *
        FiniteComplex.FiniteTriangleFan.edgeSign (slots j) u v =
      (if (site u,site v) ∈ f.positiveEdges then (1 : ℤ) else 0) -
        (if (site v,site u) ∈ f.positiveEdges then 1 else 0) := by
  classical
  have hdist := actualFaceFrame_distinct site f hcover
  have hverts := actualFaceFrame_matches_slot site hsite slots j f hcover hval
  have hgate := hmatch hdist.1 hdist.2.1 hdist.2.2 hverts
  have h01 := actualFaceFrame_edge_mem site hsite f hcover (slots j).1 (slots j).2.1
  have huv := actualFaceFrame_edge_mem site hsite f hcover u v
  have hvu := actualFaceFrame_edge_mem site hsite f hcover v u
  dsimp only at h01 huv hvu
  rw [actualInnerFaceState_of_face site slots j f hf hval]
  dsimp [FiniteComplex.FiniteTriangleFan.frameState] at hgate
  simpa only [← h01, ← huv, ← hvu] using hgate

/-- Every actual III face has one and only one of the complete triangle
slots, provided the selected site list covers all non-boundary sites. -/
theorem inner_face_unique_slot {m n t : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, site i = v)
    (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (hslots : ∀ s : Finset (Fin n), s.card = 3 →
      ∃! j, FiniteComplex.FiniteTriangleFan.vertices (slots j) = s)
    (f : VoronoiFace centers) (hf : f ∈ innerVoronoiFaces centers) :
    ∃! j, f.val = (FiniteComplex.FiniteTriangleFan.vertices (slots j)).image site := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i => site i ∈ f.val)
  have himage : s.image site = f.val := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      have hnot : ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q :=
        (Finset.mem_filter.mp hf).2 v hv
      obtain ⟨i, hi⟩ := hcover v hnot
      refine Finset.mem_image.mpr ⟨i, ?_, hi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hi] using hv⟩
  have hcard : s.card = 3 := by
    have hc := Finset.card_image_of_injective s hsite
    rw [himage, f.card] at hc
    exact hc.symm
  obtain ⟨j, hj, hu⟩ := hslots s hcard
  refine ⟨j, ?_, ?_⟩
  · change f.val = (FiniteComplex.FiniteTriangleFan.vertices (slots j)).image site
    rw [hj, himage]
  · intro k hk
    apply hu k
    apply Finset.image_injective hsite
    exact hk.symm.trans himage.symm

/-- A present finite slot selects its uniquely identified actual III face. -/
noncomputable def actualInnerSlotFace {m n t : ℕ} (centers : Fin m → Point)
    (site : Fin n → Fin m) (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (j : {j // actualInnerFaceState centers site slots j ≠ 0}) : VoronoiFace centers :=
  Classical.choose ((actualInnerFaceState_present centers site slots j.val).mp j.property)

theorem actualInnerSlotFace_spec {m n t : ℕ} (centers : Fin m → Point)
    (site : Fin n → Fin m) (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (j : {j // actualInnerFaceState centers site slots j ≠ 0}) :
    actualInnerSlotFace centers site slots j ∈ innerVoronoiFaces centers ∧
      (actualInnerSlotFace centers site slots j).val =
        (FiniteComplex.FiniteTriangleFan.vertices (slots j.val)).image site :=
  Classical.choose_spec ((actualInnerFaceState_present centers site slots j.val).mp j.property)

/-- Present finite slots and the actual III faces are the same finite family,
with no missing, repeated, or fabricated face. -/
noncomputable def actualInnerSlotsEquiv {m n t : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, site i = v)
    (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (hslots : ∀ s : Finset (Fin n), s.card = 3 →
      ∃! j, FiniteComplex.FiniteTriangleFan.vertices (slots j) = s) :
    {j // actualInnerFaceState centers site slots j ≠ 0} ≃
      {f : VoronoiFace centers // f ∈ innerVoronoiFaces centers} :=
  Equiv.ofBijective (fun j => ⟨actualInnerSlotFace centers site slots j,
    (actualInnerSlotFace_spec centers site slots j).1⟩) ⟨by
      intro j k h
      apply Subtype.ext
      have heq : actualInnerSlotFace centers site slots j = actualInnerSlotFace centers site slots k :=
        congrArg Subtype.val h
      have hj := actualInnerSlotFace_spec centers site slots j
      have hk := actualInnerSlotFace_spec centers site slots k
      obtain ⟨a, ha, hu⟩ := inner_face_unique_slot site hsite hcover slots hslots
        (actualInnerSlotFace centers site slots j) hj.1
      have hj' : j.val = a := hu j.val hj.2
      have hkval : (actualInnerSlotFace centers site slots j).val =
          (FiniteComplex.FiniteTriangleFan.vertices (slots k.val)).image site := by
        rw [heq]
        exact hk.2
      exact hj'.trans (hu k.val hkval).symm, by
      rintro ⟨f, hf⟩
      obtain ⟨j, hj, _⟩ := inner_face_unique_slot site hsite hcover slots hslots f hf
      have hp : actualInnerFaceState centers site slots j ≠ 0 :=
        (actualInnerFaceState_present centers site slots j).mpr ⟨f, hf, hj⟩
      let k : {j // actualInnerFaceState centers site slots j ≠ 0} := ⟨j, hp⟩
      refine ⟨k, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact (actualInnerSlotFace_spec centers site slots k).2.trans hj.symm⟩

/-- Summation over present slots is summation over the very same actual III
faces.  The only reindexing is the bijection proved above. -/
theorem sum_actualInnerSlots {m n t : ℕ} {centers : Fin m → Point}
    {A : Type*} [AddCommMonoid A]
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, site i = v)
    (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (hslots : ∀ s : Finset (Fin n), s.card = 3 →
      ∃! j, FiniteComplex.FiniteTriangleFan.vertices (slots j) = s)
    (w : VoronoiFace centers → A) :
    (∑ j : {j // actualInnerFaceState centers site slots j ≠ 0},
      w (actualInnerSlotFace centers site slots j)) =
      ∑ f ∈ innerVoronoiFaces centers, w f := by
  classical
  calc
    (∑ j : {j // actualInnerFaceState centers site slots j ≠ 0},
        w (actualInnerSlotFace centers site slots j)) =
        ∑ f : {f : VoronoiFace centers // f ∈ innerVoronoiFaces centers}, w f.val := by
          exact (actualInnerSlotsEquiv site hsite hcover slots hslots).sum_comp
            (fun f => w f.val)
    _ = ∑ f ∈ innerVoronoiFaces centers, w f :=
      Finset.sum_coe_sort (innerVoronoiFaces centers) w

/-- The coefficient seen by the finite fan is the signed incidence sum of
the actual Voronoi faces. -/
theorem actualInner_boundaryCoefficient {m n t : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, site i = v)
    (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (hslots : ∀ s : Finset (Fin n), s.card = 3 →
      ∃! j, FiniteComplex.FiniteTriangleFan.vertices (slots j) = s)
    (hframes : ∀ (j : Fin t) (p q r u v : Fin n),
      FiniteComplex.FiniteTriangleFan.frameEdgeMatch (slots j) p q r u v)
    (u v : Fin n) :
    FiniteComplex.FiniteTriangleFan.boundaryCoefficient slots (actualInnerFaceState centers site slots) u v =
      ∑ f ∈ innerVoronoiFaces centers,
        ((if (site u,site v) ∈ f.positiveEdges then (1 : ℤ) else 0) -
          (if (site v,site u) ∈ f.positiveEdges then 1 else 0)) := by
  classical
  let P : Fin t → Prop := fun j => actualInnerFaceState centers site slots j ≠ 0
  let T : Fin t → ℤ := fun j =>
    FiniteComplex.FiniteTriangleFan.orientation (actualInnerFaceState centers site slots j) *
      FiniteComplex.FiniteTriangleFan.edgeSign (slots j) u v
  let W : VoronoiFace centers → ℤ := fun f =>
    (if (site u,site v) ∈ f.positiveEdges then 1 else 0) -
      (if (site v,site u) ∈ f.positiveEdges then 1 else 0)
  have hsub : (∑ j : {j // P j}, T j.val) =
      ∑ j ∈ Finset.univ.filter P, T j := by
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := P) T)
  have hfilter : (∑ j ∈ Finset.univ.filter P, T j) = ∑ j, T j := by
    apply Finset.sum_subset (Finset.filter_subset P Finset.univ)
    intro j _ hj
    have hzero : actualInnerFaceState centers site slots j = 0 := by
      have hn : ¬ P j := by simpa using hj
      exact not_ne_iff.mp hn
    simp [T, FiniteComplex.FiniteTriangleFan.orientation, hzero]
  have hface : (∑ j : {j // P j}, T j.val) =
      ∑ j : {j // P j}, W (actualInnerSlotFace centers site slots j) := by
    apply Finset.sum_congr rfl
    intro j _
    let f := actualInnerSlotFace centers site slots j
    have hspec := actualInnerSlotFace_spec centers site slots j
    have hc : ∀ x ∈ f.val, ∃ i, site i = x := by
      intro x hx
      apply hcover x
      exact (Finset.mem_filter.mp hspec.1).2 x hx
    let frame := actualFaceFrame site f hc
    have hm := hframes j.val frame.1 frame.2.1 frame.2.2 u v
    exact actualInnerFaceState_edge_match site hsite slots j.val f hspec.1 hc hspec.2 u v hm
  change (∑ j, T j) = ∑ f ∈ innerVoronoiFaces centers, W f
  calc
    (∑ j, T j) = ∑ j : {j // P j}, T j.val := (hsub.trans hfilter).symm
    _ = ∑ j : {j // P j}, W (actualInnerSlotFace centers site slots j) := hface
    _ = ∑ f ∈ innerVoronoiFaces centers, W f :=
      sum_actualInnerSlots site hsite hcover slots hslots W

/-- The finite edge multiplicity counts the same actual III faces. -/
theorem actualInner_edgeMultiplicity {m n t : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, site i = v)
    (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (hslots : ∀ s : Finset (Fin n), s.card = 3 →
      ∃! j, FiniteComplex.FiniteTriangleFan.vertices (slots j) = s)
    (u v : Fin n) :
    FiniteComplex.FiniteTriangleFan.edgeMultiplicity slots (actualInnerFaceState centers site slots) u v =
      ((innerVoronoiFaces centers).filter
        (fun f => site u ∈ f.val ∧ site v ∈ f.val)).card := by
  classical
  let P : Fin t → Prop := fun j => actualInnerFaceState centers site slots j ≠ 0
  let T : Fin t → ℕ := fun j =>
    if P j ∧ u ∈ FiniteComplex.FiniteTriangleFan.vertices (slots j) ∧
      v ∈ FiniteComplex.FiniteTriangleFan.vertices (slots j) then 1 else 0
  let W : VoronoiFace centers → ℕ := fun f =>
    if site u ∈ f.val ∧ site v ∈ f.val then 1 else 0
  have hsub : (∑ j : {j // P j}, T j.val) =
      ∑ j ∈ Finset.univ.filter P, T j := by
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := P) T)
  have hfilter : (∑ j ∈ Finset.univ.filter P, T j) = ∑ j, T j := by
    apply Finset.sum_subset (Finset.filter_subset P Finset.univ)
    intro j _ hj
    have hn : ¬ P j := by simpa using hj
    simp [T, hn]
  have hface : (∑ j : {j // P j}, T j.val) =
      ∑ j : {j // P j}, W (actualInnerSlotFace centers site slots j) := by
    apply Finset.sum_congr rfl
    intro j _
    let f := actualInnerSlotFace centers site slots j
    have hs := (actualInnerSlotFace_spec centers site slots j).2
    have hmem (x : Fin n) : site x ∈ f.val ↔
        x ∈ FiniteComplex.FiniteTriangleFan.vertices (slots j.val) := by
      rw [hs, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, heq⟩
        have hix : i = x := hsite heq
        simpa [hix] using hi
      · intro hx
        exact ⟨x, hx, rfl⟩
    change T j.val = W f
    simp [T, W, j.property, hmem]
  change (∑ j, T j) =
    ((innerVoronoiFaces centers).filter
      (fun f => site u ∈ f.val ∧ site v ∈ f.val)).card
  calc
    (∑ j, T j) = ∑ j : {j // P j}, T j.val := (hsub.trans hfilter).symm
    _ = ∑ j : {j // P j}, W (actualInnerSlotFace centers site slots j) := hface
    _ = ∑ f ∈ innerVoronoiFaces centers, W f :=
      sum_actualInnerSlots site hsite hcover slots hslots W
    _ = ((innerVoronoiFaces centers).filter
        (fun f => site u ∈ f.val ∧ site v ∈ f.val)).card := by simp [W]

/-- The finite multiplicity inherits the genuine at-most-two Voronoi-face
incidence bound for every pair of distinct selected sites. -/
theorem actualInner_edgeMultiplicity_le_two {m n t : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, site i = v)
    (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (hslots : ∀ s : Finset (Fin n), s.card = 3 →
      ∃! j, FiniteComplex.FiniteTriangleFan.vertices (slots j) = s)
    (u v : Fin n) (hne : u ≠ v) :
    FiniteComplex.FiniteTriangleFan.edgeMultiplicity slots (actualInnerFaceState centers site slots) u v ≤ 2 := by
  classical
  rw [actualInner_edgeMultiplicity site hsite hcover slots hslots u v]
  let fs := (innerVoronoiFaces centers).filter
    (fun f => site u ∈ f.val ∧ site v ∈ f.val)
  have hsub : fs.image Subtype.val ⊆ voronoiPairFaces centers (site u) (site v) := by
    intro s hs
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
    have hp := (Finset.mem_filter.mp hf).2
    change f.val ∈ (UnitDiskVoronoi.voronoiFaces centers).filter
      (fun s => site u ∈ s ∧ site v ∈ s)
    exact Finset.mem_filter.mpr ⟨f.prop, hp⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcard
  exact hcard.trans (voronoiPairFaces_card_le_two centers hinj hnoThree hnoFour
    hnoBoundary (hsite.ne hne))

/-- Distinct actual faces cannot repeat one directed edge, so the signed
incidence sum of any edge lies between -1 and 1. -/
theorem actual_faces_signed_bounds {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (VoronoiFace centers)) (u v : Fin m) :
    -1 ≤ ∑ f ∈ faces, ((if (u,v) ∈ f.positiveEdges then (1 : ℤ) else 0) -
      (if (v,u) ∈ f.positiveEdges then 1 else 0)) ∧
    (∑ f ∈ faces, ((if (u,v) ∈ f.positiveEdges then (1 : ℤ) else 0) -
      (if (v,u) ∈ f.positiveEdges then 1 else 0))) ≤ 1 := by
  classical
  let p := faces.filter (fun f => (u,v) ∈ f.positiveEdges)
  let q := faces.filter (fun f => (v,u) ∈ f.positiveEdges)
  have hp : p.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro f hf g hg
    exact positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g (u,v)
      (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
  have hq : q.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro f hf g hg
    exact positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g (v,u)
      (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
  have hpsum : (∑ f ∈ faces, if (u,v) ∈ f.positiveEdges then (1 : ℤ) else 0) =
      (p.card : ℤ) := by simp [p]
  have hqsum : (∑ f ∈ faces, if (v,u) ∈ f.positiveEdges then (1 : ℤ) else 0) =
      (q.card : ℤ) := by simp [q]
  have hs : (∑ f ∈ faces, ((if (u,v) ∈ f.positiveEdges then (1 : ℤ) else 0) -
      (if (v,u) ∈ f.positiveEdges then 1 else 0))) = (p.card : ℤ) - q.card := by
    rw [Finset.sum_sub_distrib, hpsum, hqsum]
  have hp' : (p.card : ℤ) ≤ 1 := by exact_mod_cast hp
  have hq' : (q.card : ℤ) ≤ 1 := by exact_mod_cast hq
  rw [hs]
  constructor <;> omega

/-- A surviving directed boundary edge has signed incidence exactly one. -/
theorem actual_faces_signed_boundary {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (VoronoiFace centers)) (u v : Fin m)
    (he : (u,v) ∈ actualDirectedBoundary faces) :
    (∑ f ∈ faces, ((if (u,v) ∈ f.positiveEdges then (1 : ℤ) else 0) -
      (if (v,u) ∈ f.positiveEdges then 1 else 0))) = 1 := by
  classical
  let p := faces.filter (fun f => (u,v) ∈ f.positiveEdges)
  let q := faces.filter (fun f => (v,u) ∈ f.positiveEdges)
  have he' := Finset.mem_filter.mp he
  obtain ⟨f, hf, hfe⟩ := Finset.mem_biUnion.mp he'.1
  have hp : p = {f} := by
    ext g
    simp only [p, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hg
      exact positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary g f (u,v)
        hg.2 hfe
    · intro hg
      subst g
      exact ⟨hf, hfe⟩
  have hq : q = ∅ := by
    ext g
    simp only [Finset.notMem_empty, iff_false]
    intro hg
    have hg' := Finset.mem_filter.mp hg
    apply he'.2
    exact Finset.mem_biUnion.mpr ⟨g, hg'.1, hg'.2⟩
  have hpsum : (∑ f ∈ faces, if (u,v) ∈ f.positiveEdges then (1 : ℤ) else 0) =
      (p.card : ℤ) := by simp [p]
  have hqsum : (∑ f ∈ faces, if (v,u) ∈ f.positiveEdges then (1 : ℤ) else 0) =
      (q.card : ℤ) := by simp [q]
  rw [Finset.sum_sub_distrib, hpsum, hqsum, hp, hq]
  simp

/-- The finite fan gate receives its hypotheses from actual Voronoi faces
and the selected directed boundary circle, not from a separate certificate. -/
theorem actualInner_ringInput {m n t : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, site i = v)
    (slots : Fin t → FiniteComplex.FiniteTriangleFan.Triangle n)
    (hslots : ∀ s : Finset (Fin n), s.card = 3 →
      ∃! j, FiniteComplex.FiniteTriangleFan.vertices (slots j) = s)
    (hframes : ∀ (j : Fin t) (p q r u v : Fin n),
      FiniteComplex.FiniteTriangleFan.frameEdgeMatch (slots j) p q r u v)
    (hedges : ∀ i : Fin n,
      (site i, site (finRotate n i)) ∈ actualDirectedBoundary (innerVoronoiFaces centers)) :
    FiniteComplex.FiniteTriangleFan.RingInput slots (actualInnerFaceState centers site slots) := by
  constructor
  · intro i
    rw [actualInner_boundaryCoefficient site hsite hcover slots hslots hframes]
    exact actual_faces_signed_boundary hinj hnoThree hnoFour hnoBoundary
      (innerVoronoiFaces centers) (site i) (site (finRotate n i)) (hedges i)
  · intro u v hne
    refine ⟨actualInner_edgeMultiplicity_le_two hinj hnoThree hnoFour hnoBoundary
      site hsite hcover slots hslots u v hne, ?_⟩
    rw [actualInner_boundaryCoefficient site hsite hcover slots hslots hframes]
    exact actual_faces_signed_bounds hinj hnoThree hnoFour hnoBoundary
      (innerVoronoiFaces centers) (site u) (site v)

end
end DiskCovering.Geometry.UnitDiskVoronoi
