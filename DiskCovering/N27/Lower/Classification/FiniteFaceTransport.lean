module

public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.Classification.Bundle03

@[expose] public section

/-!
# Label-preserving finite face certificates

All vertices, faces, incidences and cut-vertex counts are transported by ONE
injective map into the actual competitor. The checker contains only finite
sets of natural-number labels. Its soundness invokes the continuous triangle
and quadrilateral theorems; names of faces or parent domains are not proofs.
-/
namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.Circle.QuadrilateralRegion
noncomputable section
open scoped Classical

structure FaceRealization {R : ℝ} (C : ActualCompetitor R) (n q : ℕ) where
  vertex : Fin n → Fin C.siteCount
  vertex_injective : Function.Injective vertex
  vertices : Fin q → Finset (Fin n)
  vertices_injective : Function.Injective vertices
  face : Fin q → C.Face
  face_labels : ∀f, (face f).val=(vertices f).image vertex

/-- A three-clique is realized by its derived actual common face. -/
noncomputable def FaceRealization.ofTriples {R : ℝ} (C : ActualCompetitor R)
    {n q : ℕ} (vertex : Fin n → Fin C.siteCount)
    (hinj : Function.Injective vertex) (triple : Fin q → Fin 3 → Fin n)
    (_ht : ∀f, Function.Injective (triple f))
    (hf : Function.Injective (fun f => ({triple f 0,triple f 1,triple f 2} : Finset (Fin n))))
    (he : ∀f a b, a≠b → VoronoiAdjacent C.centers (vertex (triple f a)) (vertex (triple f b))) :
    FaceRealization C n q where
  vertex := vertex
  vertex_injective := hinj
  vertices := fun f => {triple f 0,triple f 1,triple f 2}
  vertices_injective := hf
  face := fun f => C.cliqueFace (he f 0 1 (by decide))
    (he f 1 2 (by decide)) (he f 2 0 (by decide))
  face_labels := by
    intro f
    rw [C.cliqueFace_labels]
    simp

namespace FaceRealization
variable {R : ℝ} {C : ActualCompetitor R} {n q : ℕ} (I : FaceRealization C n q)

@[simp] theorem mem_vertex_image (A : Finset (Fin n)) (i : Fin n) :
    I.vertex i∈A.image I.vertex ↔ i∈A := by
  constructor
  · intro hi
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
    exact I.vertex_injective he ▸ hj
  · exact fun h => Finset.mem_image.mpr ⟨i,h,rfl⟩

@[simp] theorem mem_face_iff (f : Fin q) (i : Fin n) :
    I.vertex i∈(I.face f).val ↔ i∈I.vertices f := by
  rw [I.face_labels,I.mem_vertex_image]

theorem face_injective : Function.Injective I.face := by
  intro a b hab
  apply I.vertices_injective
  ext i
  rw [← I.mem_face_iff a i,← I.mem_face_iff b i,hab]

def subfamily (J : Finset (Fin q)) : Finset C.Face := J.image I.face

theorem incidence_card (J : Finset (Fin q)) (a b : Fin n) :
    ((I.subfamily J).filter (fun f => I.vertex a∈f.val ∧ I.vertex b∈f.val)).card=
      (J.filter (fun f => a∈I.vertices f ∧ b∈I.vertices f)).card := by
  have he : (I.subfamily J).filter (fun f => I.vertex a∈f.val ∧ I.vertex b∈f.val)=
      (J.filter (fun f => a∈I.vertices f ∧ b∈I.vertices f)).image I.face := by
    ext f
    simp only [subfamily,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨g,hg,rfl⟩,ha,hb⟩
      exact ⟨g,⟨hg,(I.mem_face_iff g a).mp ha,(I.mem_face_iff g b).mp hb⟩,rfl⟩
    · rintro ⟨g,⟨hg,ha,hb⟩,rfl⟩
      exact ⟨⟨g,hg,rfl⟩,(I.mem_face_iff g a).mpr ha,(I.mem_face_iff g b).mpr hb⟩
  rw [he,Finset.card_image_of_injective _ I.face_injective]

def innerVertices (J : Finset (Fin q)) (a b c d : Fin n) : Finset (Fin n) :=
  J.biUnion I.vertices \ {a,b,c,d}

theorem cut_vertices_image (J : Finset (Fin q)) (a b c d : Fin n) :
    C.cutVertices (I.subfamily J) (I.vertex a) (I.vertex b) (I.vertex c) (I.vertex d)=
      (I.innerVertices J a b c d).image I.vertex := by
  ext x
  simp only [DiskCovering.N27.Lower.Classification.ActualCompetitor.cutVertices,subfamily,innerVertices,
    Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨⟨f,⟨g,hg,rfl⟩,hx⟩,hnot⟩
    rw [I.face_labels] at hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨z,⟨⟨g,hg,hz⟩,?_⟩,rfl⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton,I.vertex_injective.eq_iff] using hnot
  · rintro ⟨z,⟨⟨f,hf,hz⟩,hnot⟩,rfl⟩
    refine ⟨⟨I.face f,⟨f,hf,rfl⟩,(I.mem_face_iff f z).mpr hz⟩,?_⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton,I.vertex_injective.eq_iff] using hnot

theorem cut_vertices_card (J : Finset (Fin q)) (a b c d : Fin n) :
    (C.cutVertices (I.subfamily J) (I.vertex a) (I.vertex b) (I.vertex c) (I.vertex d)).card=
      (I.innerVertices J a b c d).card := by
  rw [I.cut_vertices_image,Finset.card_image_of_injective _ I.vertex_injective]

theorem adjacent_of_pair {a b : Fin n} (hab : a≠b)
    (hpair : ∃f : Fin q, a∈I.vertices f ∧ b∈I.vertices f) :
    VoronoiAdjacent C.centers (I.vertex a) (I.vertex b) := by
  obtain ⟨f,ha,hb⟩ := hpair
  exact C.face_adjacency (I.face f) ((I.mem_face_iff f a).mpr ha)
    ((I.mem_face_iff f b).mpr hb) (fun h => hab (I.vertex_injective h))

/-- Finite cut data transports to the actual uncancelled face boundary,
including when the physical pair was initially named outside the template. -/
theorem cut_sound (J : Finset (Fin q)) (a b c d : Fin n)
    (hcut : ∀u v : Fin n, u≠v →
      (J.filter (fun f => u∈I.vertices f ∧ v∈I.vertices f)).card=1 →
        s(u,v)∈edges a b c d) :
    C.QuadCut (I.subfamily J) (I.vertex a) (I.vertex b) (I.vertex c) (I.vertex d) := by
  intro u v huv hcard
  have hpos : ((I.subfamily J).filter (fun f => u∈f.val ∧ v∈f.val)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨f,hf⟩ := hpos
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).1
  have hu := (Finset.mem_filter.mp hf).2.1
  have hv := (Finset.mem_filter.mp hf).2.2
  rw [I.face_labels] at hu hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  have hxy : x≠y := fun h => huv (congrArg I.vertex h)
  have he := hcut x y hxy ((I.incidence_card J x y) ▸ hcard)
  simp only [edges,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff] at he ⊢
  rcases he with h | h | h | h
  all_goals rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp

/-- The bounded-side rejection used by finite graph enumerators. -/
theorem reject_four_cycle_cut (J : Finset (Fin q)) (a b c d : Fin n)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (habE : ∃f, a∈I.vertices f ∧ b∈I.vertices f)
    (hbcE : ∃f, b∈I.vertices f ∧ c∈I.vertices f)
    (hcdE : ∃f, c∈I.vertices f ∧ d∈I.vertices f)
    (hdaE : ∃f, d∈I.vertices f ∧ a∈I.vertices f)
    (hcut : ∀u v : Fin n, u≠v →
      (J.filter (fun f => u∈I.vertices f ∧ v∈I.vertices f)).card=1 →
        s(u,v)∈edges a b c d)
    (hinner : 2≤(I.innerVertices J a b c d).card) : False := by
  apply C.four_cycle_cut_excluded (I.subfamily J)
    (I.adjacent_of_pair hab habE) (I.adjacent_of_pair hbc hbcE)
    (I.adjacent_of_pair hcd hcdE) (I.adjacent_of_pair had.symm hdaE)
    (fun h => hac (I.vertex_injective h)) (fun h => hbd (I.vertex_injective h))
    (I.cut_sound J a b c d hcut)
  rwa [I.cut_vertices_card]

/-- No finite nonempty actual face family is a closed two-dimensional cycle.
This is useful for rejecting K4 and other impossible small face templates. -/
theorem reject_closed_faces (J : Finset (Fin q)) (hJ : J.Nonempty)
    (hclosed : ∀a b : Fin n, a≠b →
      (J.filter (fun f => a∈I.vertices f ∧ b∈I.vertices f)).card≠1) : False := by
  obtain ⟨a,b,hab,hcard⟩ := actual_faces_have_free_edge
    C.prepared.general_position.injective C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three
    (I.subfamily J) (hJ.image I.face)
  have hcard' : ((I.subfamily J).filter (fun f => a ∈ f.val ∧ b ∈ f.val)).card = 1 := by
    convert hcard
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (hcard' ▸ Nat.zero_lt_one)
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).1
  have ha := (Finset.mem_filter.mp hf).2.1
  have hb := (Finset.mem_filter.mp hf).2.2
  rw [I.face_labels] at ha hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact hclosed x y (fun h => hab (congrArg I.vertex h)) ((I.incidence_card J x y) ▸ hcard')

end FaceRealization
end
end DiskCovering.N27.Lower.Classification
