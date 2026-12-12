module

public import DiskCovering.N27.Lower.Classification.Bundle04

@[expose] public section

/-! Transport of the ORIGINAL face orientations to the bounded outer
gate. A finite clique is realized by its original Voronoi face. Positive
directions of those same faces, not a chosen abstract planar embedding,
give the orientability gate. -/
namespace DiskCovering.N27.Lower.Classification.ActualOuterFaceTransport

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

def vertices {n : ℕ} (t : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n) : Finset (Fin n) :=
  {t.1,t.2.1,t.2.2}

def Ordered {n : ℕ} (t : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2

theorem ordered_vertices_injective {n : ℕ} (a b : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n)
    (ha : Ordered a) (hb : Ordered b) (he : vertices a = vertices b) : a = b := by
  have hlo (t : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n) (ht : Ordered t)
      (v : Fin n) (hv : v ∈ vertices t) : t.1 ≤ v := by
    simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact le_rfl
    · exact ht.1.le
    · exact (ht.1.trans ht.2).le
  have hhi (t : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n) (ht : Ordered t)
      (v : Fin n) (hv : v ∈ vertices t) : v ≤ t.2.2 := by
    simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (ht.1.trans ht.2).le
    · exact ht.2.le
    · exact le_rfl
  have hfirst : a.1 = b.1 := le_antisymm
    (hlo a ha _ (by rw [he]; simp [vertices]))
    (hlo b hb _ (by rw [←he]; simp [vertices]))
  have hlast : a.2.2 = b.2.2 := le_antisymm
    (hhi b hb _ (by rw [←he]; simp [vertices]))
    (hhi a ha _ (by rw [he]; simp [vertices]))
  have hmid : a.2.1 = b.2.1 := by
    have hm : a.2.1 ∈ vertices b := by rw [←he]; simp [vertices]
    simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm
    · exact False.elim (ha.1.ne (hfirst.trans hm.symm))
    · exact hm
    · exact False.elim (ha.2.ne (hm.trans hlast.symm))
  exact Prod.ext hfirst (Prod.ext hmid hlast)

/-- On three distinct labels there are exactly two cyclic directions.
This statement concerns a genuine directed triangle, not just its parity. -/
theorem triangle_direction_choice {V : Type*} [DecidableEq V]
    (t : DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle V) (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (htab : t.a ≠ t.b) (htbc : t.b ≠ t.c) (htac : t.a ≠ t.c)
    (hv : t.vertices = {a,b,c}) :
    ∃ reverse : Bool, directedEdges t =
      if reverse then {(a,c),(c,b),(b,a)} else {(a,b),(b,c),(c,a)} := by
  rcases t with ⟨x,y,z⟩
  have hx : x = a ∨ x = b ∨ x = c := by
    have hm : x ∈ ({a,b,c} : Finset V) := by rw [←hv]; simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hy : y = a ∨ y = b ∨ y = c := by
    have hm : y ∈ ({a,b,c} : Finset V) := by rw [←hv]; simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hz : z = a ∨ z = b ∨ z = c := by
    have hm : z ∈ ({a,b,c} : Finset V) := by rw [←hv]; simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
  all_goals simp only [ne_eq] at htab htbc htac
  all_goals try contradiction
  · exact ⟨false, rfl⟩
  · refine ⟨true, ?_⟩
    ext e
    simp [directedEdges]
  · refine ⟨true, ?_⟩
    ext e
    simp [directedEdges, or_comm, or_left_comm]
  · refine ⟨false, ?_⟩
    ext e
    simp [directedEdges, or_comm, or_assoc]
  · refine ⟨false, ?_⟩
    ext e
    simp [directedEdges, or_comm, or_left_comm]
  · refine ⟨true, ?_⟩
    ext e
    simp [directedEdges, or_comm, or_assoc]

variable {R : ℝ} (C : ActualCompetitor R)

theorem face_orientation_choice {n : ℕ} (φ : Fin n → Fin C.siteCount)
    (hφ : Function.Injective φ) (t : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n) (ht : Ordered t)
    (f : C.Face) (hf : f.val = {φ t.1,φ t.2.1,φ t.2.2}) :
    ∃ reverse : Bool,
      (DiskCovering.N27.Lower.Classification.OuterFanGrammar.directed t reverse).image (fun e => (φ e.1,φ e.2)) =
        directedEdges (positiveTriangle f) := by
  have valid := positiveTriangle_valid C.prepared.normalizedCover f
  obtain ⟨reverse,hr⟩ := triangle_direction_choice (positiveTriangle f)
    (φ t.1) (φ t.2.1) (φ t.2.2)
    (hφ.ne ht.1.ne) (hφ.ne ht.2.ne) (hφ.ne (ht.1.trans ht.2).ne)
    valid.1.ne valid.2.1.ne valid.2.2.ne.symm
    ((positiveTriangle_vertices f).trans hf)
  refine ⟨reverse,?_⟩
  rw [hr]
  cases reverse <;> simp [DiskCovering.N27.Lower.Classification.OuterFanGrammar.directed]

theorem actual_orientable {n : ℕ} (φ : Fin n → Fin C.siteCount)
    (hφ : Function.Injective φ) (F : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Faces n)
    (horder : ∀ t ∈ F, Ordered t)
    (face : ↥F → C.Face)
    (hface : ∀ t : ↥F, (face t).val = {φ t.val.1,φ t.val.2.1,φ t.val.2.2}) :
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.orientable F = true := by
  let reverse (t : ↥F) := (face_orientation_choice C φ hφ t.val
    (horder t.val t.property) (face t) (hface t)).choose
  have hreverse (t : ↥F) :
      (DiskCovering.N27.Lower.Classification.OuterFanGrammar.directed t.val (reverse t)).image (fun e => (φ e.1,φ e.2)) =
        directedEdges (positiveTriangle (face t)) :=
    (face_orientation_choice C φ hφ t.val
      (horder t.val t.property) (face t) (hface t)).choose_spec
  let flips := F.filter (fun t => if ht : t ∈ F then reverse ⟨t,ht⟩ else false)
  have hflip (t : ↥F) : decide (t.val ∈ flips) = reverse t := by
    cases hr : reverse t <;> simp [flips,t.property,hr]
  apply DiskCovering.N27.Lower.Classification.OuterFanGrammar.orientable_of_directions F flips (Finset.filter_subset _ _)
  intro e
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haF,hae⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbF,hbe⟩ := Finset.mem_filter.mp hb
  let a' : ↥F := ⟨a,haF⟩
  let b' : ↥F := ⟨b,hbF⟩
  have haD : (φ e.1,φ e.2) ∈ directedEdges (positiveTriangle (face a')) := by
    rw [←hreverse a']
    apply Finset.mem_image.mpr
    exact ⟨e,by rw [←hflip a']; exact hae,rfl⟩
  have hbD : (φ e.1,φ e.2) ∈ directedEdges (positiveTriangle (face b')) := by
    rw [←hreverse b']
    apply Finset.mem_image.mpr
    exact ⟨e,by rw [←hflip b']; exact hbe,rfl⟩
  have he := directed_edge_unique C.prepared.normalizedCover (face a') (face b')
    (φ e.1,φ e.2) haD hbD
  have hv : ({φ a.1,φ a.2.1,φ a.2.2} : Finset (Fin C.siteCount)) =
      {φ b.1,φ b.2.1,φ b.2.2} := by rw [←hface a',←hface b',he]
  have hv' : vertices a = vertices b := by
    ext v
    have hm : φ v ∈ ({φ a.1,φ a.2.1,φ a.2.2} : Finset (Fin C.siteCount)) ↔
        φ v ∈ ({φ b.1,φ b.2.1,φ b.2.2} : Finset (Fin C.siteCount)) := by rw [hv]
    simpa only [vertices,Finset.mem_insert,Finset.mem_singleton,hφ.eq_iff] using hm
  exact ordered_vertices_injective a b (horder a haF) (horder b hbF) hv'

theorem cliques_have_original_faces {n : ℕ} (φ : Fin n → Fin C.siteCount)
    (G : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Graph n)
    (hG : ∀ e ∈ G, VoronoiAdjacent C.centers (φ e.1) (φ e.2))
    (t : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n) (ht : t ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangles G) :
    ∃ f : C.Face, f.val = {φ t.1,φ t.2.1,φ t.2.2} := by
  obtain ⟨hab,hbc,hedges⟩ := (Finset.mem_filter.mp ht).2
  have hac := hab.trans hbc
  have hAB := hG (DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge t.1 t.2.1) (hedges (by simp [DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges]))
  have hBC := hG (DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge t.2.1 t.2.2) (hedges (by simp [DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges]))
  have hAC := hG (DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge t.1 t.2.2) (hedges (by simp [DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges]))
  have hAB' : VoronoiAdjacent C.centers (φ t.1) (φ t.2.1) := by
    simpa only [DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge,min_eq_left hab.le,max_eq_right hab.le] using hAB
  have hBC' : VoronoiAdjacent C.centers (φ t.2.1) (φ t.2.2) := by
    simpa only [DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge,min_eq_left hbc.le,max_eq_right hbc.le] using hBC
  have hAC' : VoronoiAdjacent C.centers (φ t.1) (φ t.2.2) := by
    simpa only [DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge,min_eq_left hac.le,max_eq_right hac.le] using hAC
  exact C.clique_has_actual_face hAB' hBC' (((siteGraph C.centers).adj_comm _ _).mp hAC')

/-- In particular every selected subset of the original local clique
graph passes the orientability gate. This removes the nonorientable
seven-vertex false candidate using original physical face directions. -/
theorem actual_clique_subset_orientable {n : ℕ} (φ : Fin n → Fin C.siteCount)
    (hφ : Function.Injective φ) (G : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Graph n)
    (hG : ∀ e ∈ G, VoronoiAdjacent C.centers (φ e.1) (φ e.2))
    (F : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Faces n) (hF : F ⊆ DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangles G) :
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.orientable F = true := by
  let face (t : ↥F) := (cliques_have_original_faces C φ G hG t.val (hF t.property)).choose
  apply actual_orientable C φ hφ F
    (fun t ht => ⟨((Finset.mem_filter.mp (hF ht)).2).1,
      ((Finset.mem_filter.mp (hF ht)).2).2.1⟩) face
  intro t
  exact (cliques_have_original_faces C φ G hG t.val (hF t.property)).choose_spec

theorem labeled_faces_injective {n : ℕ} (φ : Fin n → Fin C.siteCount)
    (hφ : Function.Injective φ) (F : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Faces n)
    (horder : ∀ t ∈ F, Ordered t) (face : ↥F → C.Face)
    (hface : ∀ t : ↥F, (face t).val = {φ t.val.1,φ t.val.2.1,φ t.val.2.2}) :
    Function.Injective face := by
  intro a b he
  have hv : ({φ a.val.1,φ a.val.2.1,φ a.val.2.2} : Finset (Fin C.siteCount)) =
      {φ b.val.1,φ b.val.2.1,φ b.val.2.2} := by rw [←hface a,←hface b,he]
  have hv' : vertices a.val = vertices b.val := by
    ext v
    have hm : φ v ∈ ({φ a.val.1,φ a.val.2.1,φ a.val.2.2} : Finset (Fin C.siteCount)) ↔
        φ v ∈ ({φ b.val.1,φ b.val.2.1,φ b.val.2.2} : Finset (Fin C.siteCount)) := by rw [hv]
    simpa only [vertices,Finset.mem_insert,Finset.mem_singleton,hφ.eq_iff] using hm
  exact Subtype.ext (ordered_vertices_injective a.val b.val
    (horder a.val a.property) (horder b.val b.property) hv')

theorem original_face_contains_edge {n : ℕ} (φ : Fin n → Fin C.siteCount)
    (t : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n) (ht : Ordered t) (f : C.Face)
    (hf : f.val = {φ t.1,φ t.2.1,φ t.2.2})
    (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge n) (he : e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges t) :
    φ e.1 ∈ f.val ∧ φ e.2 ∈ f.val := by
  have hac := ht.1.trans ht.2
  rw [hf]
  simp only [DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;>
    simp [DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge,min_eq_left ht.1.le,max_eq_right ht.1.le,
      min_eq_left ht.2.le,max_eq_right ht.2.le,min_eq_left hac.le,max_eq_right hac.le]

theorem original_face_contains_edge_iff {n : ℕ} (φ : Fin n → Fin C.siteCount)
    (hφ : Function.Injective φ) (t : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n) (ht : Ordered t)
    (f : C.Face) (hf : f.val = {φ t.1,φ t.2.1,φ t.2.2})
    (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge n) (he : e.1 < e.2) :
    e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges t ↔ φ e.1 ∈ f.val ∧ φ e.2 ∈ f.val := by
  constructor
  · exact original_face_contains_edge C φ t ht f hf e
  · intro hh
    rw [hf] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton,hφ.eq_iff] at hh
    rcases e with ⟨x,y⟩
    rcases hh.1 with rfl | rfl | rfl <;> rcases hh.2 with rfl | rfl | rfl
    all_goals simp only at he
    all_goals try exact False.elim (lt_irrefl _ he)
    all_goals try exact False.elim (not_lt_of_ge ht.1.le he)
    all_goals try exact False.elim (not_lt_of_ge ht.2.le he)
    all_goals try exact False.elim (not_lt_of_ge (ht.1.trans ht.2).le he)
    all_goals simp [DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges,DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge,
      min_eq_left ht.1.le,max_eq_right ht.1.le,min_eq_left ht.2.le,max_eq_right ht.2.le,
      min_eq_left (ht.1.trans ht.2).le,max_eq_right (ht.1.trans ht.2).le]

/-- The finite clique count inherits the ORIGINAL global two-face bound
without assuming planarity of an abstract finite graph. -/
theorem actual_triangle_count_le_two {n : ℕ} (φ : Fin n → Fin C.siteCount)
    (hφ : Function.Injective φ) (G : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Graph n)
    (hG : ∀ e ∈ G, VoronoiAdjacent C.centers (φ e.1) (φ e.2))
    (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge n) (he : e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.allEdges n) :
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangles G) e ≤ 2 := by
  let T := (DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangles G).filter (fun t => e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges t)
  let face (t : ↥T) := (cliques_have_original_faces C φ G hG t.val
    (Finset.mem_filter.mp t.property).1).choose
  have hface (t : ↥T) : (face t).val = {φ t.val.1,φ t.val.2.1,φ t.val.2.2} :=
    (cliques_have_original_faces C φ G hG t.val
      (Finset.mem_filter.mp t.property).1).choose_spec
  have horder (t : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n) (ht : t ∈ T) : Ordered t := by
    have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    exact ⟨hh.1,hh.2.1⟩
  let P := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces C.centers Finset.univ (φ e.1) (φ e.2)
  have hmem (t : ↥T) : face t ∈ P := by
    have hh := original_face_contains_edge C φ t.val (horder t.val t.property)
      (face t) (hface t) e (Finset.mem_filter.mp t.property).2
    exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr ⟨Finset.subset_univ _,hh⟩
  let f : ↥T → ↥P := fun t => ⟨face t,hmem t⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact labeled_faces_injective C φ hφ T horder face hface (congrArg Subtype.val hab)
  have hc := Fintype.card_le_of_injective f hinj
  have hne : φ e.1 ≠ φ e.2 := hφ.ne ((Finset.mem_filter.mp he).2).ne
  have htwo := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card_le_two C.prepared.normalizedCover
    Finset.univ hne
  have hcard : T.card ≤ P.card := by simpa using hc
  exact hcard.trans htwo








end
end DiskCovering.N27.Lower.Classification.ActualOuterFaceTransport
