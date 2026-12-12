module

public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.Geometry.FiniteComplex.FiniteFaceCount
public import DiskCovering.Geometry.FiniteComplex.FiniteSubcomplexFilling

@[expose] public section

/-!
Euler counting for the actual central block.  All vertices, edges and
faces are restrictions of the original Voronoi objects.  The Euler
relation follows from connectedness, independent actual face boundaries,
and the proved fact that every closed block chain fills inside the same
block.  No triangulation, Euler equation or enumeration table is an input.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchEuler

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open UnitDiskVoronoi.VoronoiInteriorLink UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open UnitDiskVoronoi.VoronoiCycleFilling UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open scoped Classical BigOperators
noncomputable section

def edges {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    Finset (Finset (Fin n)) := (voronoiEdges c).filter (fun e => e ⊆ Q)

def faceSets {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    Finset (Finset (Fin n)) := (voronoiFaces c).filter (fun f => f ⊆ Q)

abbrev Vertex {n : ℕ} (Q : Finset (Fin n)) := ↥Q
abbrev PatchEdge {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :=
  {e : UnitDiskVoronoi.VoronoiCycleFilling.Edge c // e.val ⊆ Q}
abbrev PatchFace {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :=
  {f : VoronoiFace c // f.val ⊆ Q}

def src {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (e : PatchEdge c Q) : Vertex Q :=
  ⟨e.val.src, e.property (e.val.labels_mem 0)⟩

def dst {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (e : PatchEdge c Q) : Vertex Q :=
  ⟨e.val.dst, e.property (e.val.labels_mem 1)⟩

theorem src_ne_dst {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (e : PatchEdge c Q) : src e ≠ dst e := by
  intro he
  exact e.val.src_ne_dst (congrArg (fun a : Vertex Q => a.val) he)

theorem label_connected {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c) :
    FiniteComplex.FiniteCycleFilling.LabelConnected
      (src (c := c) (Q := originalBlock root)) dst := by
  intro x hx u v
  have hstep {a b : Vertex (originalBlock root)}
      (hab : (DiskCovering.Geometry.CentralPatch.CentralBlockGraph.graph c (originalBlock root)).Adj a b) : x a = x b := by
    let e : PatchEdge c (originalBlock root) :=
      ⟨edgeOfAdjacent hab, by
        simp [edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          ⟩
    have ha : a.val ∈ e.val.val := by simp [e, edgeOfAdjacent]
    have hb : b.val ∈ e.val.val := by simp [e, edgeOfAdjacent]
    rcases (e.val.mem_iff a.val).mp ha with ha | ha <;>
      rcases (e.val.mem_iff b.val).mp hb with hb | hb
    · have ha' : a = src e := Subtype.ext ha
      have hb' : b = src e := Subtype.ext hb
      rw [ha', hb']
    · have ha' : a = src e := Subtype.ext ha
      have hb' : b = dst e := Subtype.ext hb
      rw [ha', hb']
      exact hx e
    · have ha' : a = dst e := Subtype.ext ha
      have hb' : b = src e := Subtype.ext hb
      rw [ha', hb']
      exact (hx e).symm
    · have ha' : a = dst e := Subtype.ext ha
      have hb' : b = dst e := Subtype.ext hb
      rw [ha', hb']
  obtain ⟨p⟩ := (DiskCovering.Geometry.CentralPatch.CentralBlockGraph.connected root).preconnected u v
  have hp := Combinatorics.RootBlock.walk_rtc _ p
  clear p
  induction hp with
  | refl => rfl
  | tail hp hab ih => exact ih.trans (hstep hab)

def edgeEquiv {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    PatchEdge c Q ≃ ↥(edges c Q) where
  toFun e := ⟨e.val.val, Finset.mem_filter.mpr ⟨e.val.property, e.property⟩⟩
  invFun e := ⟨⟨e.val, (Finset.mem_filter.mp e.property).1⟩,
    (Finset.mem_filter.mp e.property).2⟩
  left_inv e := by apply Subtype.ext; rfl
  right_inv e := by apply Subtype.ext; rfl

def faceEquiv {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    PatchFace c Q ≃ ↥(faceSets c Q) where
  toFun f := ⟨f.val.val, Finset.mem_filter.mpr ⟨f.val.property, f.property⟩⟩
  invFun f := ⟨⟨f.val, (Finset.mem_filter.mp f.property).1⟩,
    (Finset.mem_filter.mp f.property).2⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv f := by apply Subtype.ext; rfl

theorem edge_card {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    Fintype.card (PatchEdge c Q) = (edges c Q).card :=
  (Fintype.card_congr (edgeEquiv c Q)).trans (Fintype.card_coe _)

theorem face_card {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    Fintype.card (PatchFace c Q) = (faceSets c Q).card :=
  (Fintype.card_congr (faceEquiv c Q)).trans (Fintype.card_coe _)

/-- The actual root block has Euler characteristic one. -/
theorem euler_card {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hdeep : deepSites c ⊆ originalBlock root) :
    (faceSets c (originalBlock root)).card + (originalBlock root).card =
      (edges c (originalBlock root)).card + 1 := by
  let : Nonempty (Vertex (originalBlock root)) := ⟨⟨root.val, origin_mem root⟩⟩
  let hends : ∀ e : Edge c, e.val ⊆ originalBlock root →
      e.src ∈ originalBlock root ∧ e.dst ∈ originalBlock root :=
    fun e he => ⟨he (e.labels_mem 0),he (e.labels_mem 1)⟩
  have hconn : FiniteComplex.FiniteCycleFilling.LabelConnected
      (FiniteComplex.FiniteCycleFilling.restrictedSrc UnitDiskVoronoi.VoronoiCycleFilling.Edge.src UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst
        (fun v => v ∈ originalBlock root) (fun e : Edge c => e.val ⊆ originalBlock root) hends)
      (FiniteComplex.FiniteCycleFilling.restrictedDst UnitDiskVoronoi.VoronoiCycleFilling.Edge.src UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst
        (fun v => v ∈ originalBlock root) (fun e : Edge c => e.val ⊆ originalBlock root) hends) := by
    change FiniteComplex.FiniteCycleFilling.LabelConnected (src (c := c) (Q := originalBlock root)) dst
    exact label_connected root
  have he := FiniteComplex.FiniteCycleFilling.restricted_euler UnitDiskVoronoi.VoronoiCycleFilling.Edge.src UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst
    (fun e : Edge c => e.src_ne_dst) faceBoundary (faceBoundary_linearIndependent h)
    (faceBoundary_closed h) (fun v => v ∈ originalBlock root)
    (fun e : Edge c => e.val ⊆ originalBlock root)
    (fun f : VoronoiFace c => f.val ⊆ originalBlock root) hends
    (by
      intro f hf e he
      have hn : ¬touch f e := fun ht => he (ht.trans hf)
      simp [faceBoundary,hn]) hconn
    (exists_patch_filling h (originalBlock root) (originalBlock_subset root) hdeep)
  simpa only [face_card,edge_card,Fintype.card_coe] using he

/-- The boundary as unordered pairs of the same original labels. -/
def boundaryPairs {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    Finset (Finset (Fin n)) := (rim c Q).image (fun e => {e.1, e.2})

theorem mem_boundaryPairs {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n)) (e : Edge c) :
    e.val ∈ boundaryPairs c Q ↔
      (e.src, e.dst) ∈ rim c Q ∨ (e.dst, e.src) ∈ rim c Q := by
  constructor
  · intro he
    obtain ⟨⟨a, b⟩, hab, hp⟩ := Finset.mem_image.mp he
    have hadj := (rim_endpoints h hab).2.2
    have heq : edgeOfAdjacent e.adjacent = edgeOfAdjacent hadj := by
      apply Subtype.ext
      simpa only [edgeOfAdjacent, ← e.val_eq] using hp.symm
    rcases edge_eq_or_swap e.adjacent hadj heq with hh | hh
    · exact Or.inl (by simpa only [hh.1, hh.2] using hab)
    · exact Or.inr (by simpa only [hh.1, hh.2] using hab)
  · rintro (he | he)
    · exact Finset.mem_image.mpr ⟨(e.src, e.dst), he, e.val_eq.symm⟩
    · exact Finset.mem_image.mpr ⟨(e.dst, e.src), he, by
        simp only [e.val_eq, Finset.pair_comm]⟩

theorem boundaryPairs_subset {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n)) :
    boundaryPairs c Q ⊆ edges c Q := by
  intro e he
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ha, hb, hadj⟩ := rim_endpoints h hab
  exact Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff c a b).mpr hadj,
    by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha hb⟩

theorem boundaryPairs_card {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} (D : Data c Q) :
    (boundaryPairs c Q).card = D.size := by
  have hedge (i : Fin D.size) :
      (D.vertex i, D.vertex (finRotate D.size i)) ∈ rim c Q := by
    rw [D.rim_complete]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hinj : Function.Injective
      (fun i : Fin D.size => ({D.vertex i, D.vertex (finRotate D.size i)} : Finset (Fin n))) := by
    intro i j hij
    exact D.vertex.injective (rim_order_of_edge_eq h (hedge i) (hedge j)
      (Subtype.ext hij)).1
  rw [boundaryPairs, D.rim_complete, Finset.image_image]
  change (Finset.univ.image (fun i : Fin D.size =>
    ({D.vertex i, D.vertex (finRotate D.size i)} : Finset (Fin n)))).card = D.size
  rw [Finset.card_image_of_injective _ hinj]
  simp

theorem edge_card_two {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    {e : Finset (Fin n)} (he : e ∈ edges c Q) : e.card = 2 :=
  ((mem_voronoiEdges_iff c e).mp (Finset.mem_filter.mp he).1).1

theorem face_card_three {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    {f : Finset (Fin n)} (hf : f ∈ faceSets c Q) : f.card = 3 :=
  ((mem_voronoiFaces_iff c f).mp (Finset.mem_filter.mp hf).1).1

theorem face_pair_mem_edges {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    {f : Finset (Fin n)} (hf : f ∈ faceSets c Q) (e : Finset (Fin n))
    (hef : e ⊆ f) (hecard : e.card = 2) : e ∈ edges c Q := by
  have hfm := Finset.mem_filter.mp hf
  obtain ⟨p, hp⟩ := ((mem_voronoiFaces_iff c f).mp hfm.1).2
  apply Finset.mem_filter.mpr
  exact ⟨(mem_voronoiEdges_iff c e).mpr ⟨hecard, p, fun i hi => hp i (hef hi)⟩,
    hef.trans hfm.2⟩

theorem pair_count_eq {n : ℕ} {c : Fin n → Point} (Q : Finset (Fin n))
    (e : Edge c) :
    ((faceSets c Q).filter (fun f => e.val ⊆ f)).card =
      (pairFaces c Q e.src e.dst).card := by
  have himage : (pairFaces c Q e.src e.dst).image Subtype.val =
      (faceSets c Q).filter (fun f => e.val ⊆ f) := by
    ext f
    constructor
    · intro hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
      have hm := mem_pairFaces.mp hg
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨g.property, hm.1⟩, ?_⟩
      rw [e.val_eq]
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hm.2
    · intro hf
      have hm := Finset.mem_filter.mp hf
      have hfm := Finset.mem_filter.mp hm.1
      let g : VoronoiFace c := ⟨f, hfm.1⟩
      refine Finset.mem_image.mpr ⟨g, ?_, rfl⟩
      exact mem_pairFaces.mpr ⟨hfm.2,
        hm.2 (e.labels_mem 0), hm.2 (e.labels_mem 1)⟩
  rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]

theorem original_edge_incidence {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card)
    (e : Finset (Fin n)) (he : e ∈ edges c (originalBlock root)) :
    ((faceSets c (originalBlock root)).filter (fun f => e ⊆ f)).card =
      if e ∈ boundaryPairs c (originalBlock root) then 1 else 2 := by
  let E : Edge c := ⟨e, (Finset.mem_filter.mp he).1⟩
  have heQ := (Finset.mem_filter.mp he).2
  obtain ⟨f, hsf, htf, hfQ⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face h root hroot hdeep hcard
    (heQ (E.labels_mem 0)) (heQ (E.labels_mem 1)) E.adjacent
  have hne : (pairFaces c (originalBlock root) E.src E.dst).Nonempty :=
    ⟨f, mem_pairFaces.mpr ⟨hfQ, hsf, htf⟩⟩
  have hc := pair_card h E.src_ne_dst hne
  simp only [← mem_boundaryPairs h (originalBlock root) E] at hc
  exact (pair_count_eq (originalBlock root) E).trans hc

/-- Counting the three edges of each actual triangle and the one or two
actual faces at each edge gives the usual disk face count. -/
theorem face_count {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card) (D : Data c (originalBlock root)) :
    (faceSets c (originalBlock root)).card + D.size + 2 =
      2 * (originalBlock root).card := by
  have heN := euler_card h root hdeep
  have heZ : ((faceSets c (originalBlock root)).card : ℤ) +
      ((originalBlock root).card : ℤ) = ((edges c (originalBlock root)).card : ℤ) + 1 := by
    exact_mod_cast heN
  have hc := FiniteComplex.FiniteFaceCount.face_count_from_euler (originalBlock root).card
    (edges c (originalBlock root)) (faceSets c (originalBlock root))
    (boundaryPairs c (originalBlock root))
    (fun _ he => edge_card_two he) (fun _ hf => face_card_three hf)
    (fun _ hf e hef hecard => face_pair_mem_edges hf e hef hecard)
    (boundaryPairs_subset h (originalBlock root))
    (original_edge_incidence h root hroot hdeep hcard) (by linarith)
  rwa [boundaryPairs_card h D] at hc

theorem edge_count {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card) (D : Data c (originalBlock root)) :
    (edges c (originalBlock root)).card + D.size + 3 =
      3 * (originalBlock root).card := by
  have hE := euler_card h root hdeep
  have hF := face_count h root hroot hdeep hcard D
  omega


end
end DiskCovering.Geometry.CentralPatch.CentralPatchEuler
