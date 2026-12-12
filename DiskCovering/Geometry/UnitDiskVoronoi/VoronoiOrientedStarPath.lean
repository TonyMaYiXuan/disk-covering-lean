module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
public import DiskCovering.Geometry.FiniteComplex.FinitePathOrder

@[expose] public section

/-!
An ordered actual boundary star, retaining a bijective order of neighbours
and an injective, complete order of its original incident faces.  The
direction of the first actual boundary edge propagates through the whole
path by uniqueness of a directed edge in the complete Voronoi face set.
These orders determine the two copies of each endpoint when an annulus
is cut along an actual outer-to-shell edge.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath
open DiskCovering.Geometry.Basic (length)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation FiniteComplex.FiniteLinkEuler
open Radial.UnitDiskVoronoi.RadialBoundaryCycle Radial.UnitDiskVoronoi.RadialBoundaryVertices
open CentralPatch.CentralRootBlock CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount CentralPatch.CentralPatchBoundary
open scoped Classical
noncomputable section

theorem outgoing_unique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {t : Triangle V} (ht : t.Valid G) {v a b : V}
    (ha : (v,a) ∈ directedEdges t) (hb : (v,b) ∈ directedEdges t) : a = b := by
  have hab := ht.1.ne
  have hbc := ht.2.1.ne
  have hca := ht.2.2.ne
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha hb
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rcases hb with ⟨he,hb⟩ | ⟨he,hb⟩ | ⟨he,hb⟩
  all_goals simp_all

theorem following_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {t : Triangle V} (ht : t.Valid G) {v a b : V}
    (he : (v,a) ∈ directedEdges t) (hb : b ∈ t.vertices)
    (hbv : b ≠ v) (hba : b ≠ a) :
    (a,b) ∈ directedEdges t ∧ (b,v) ∈ directedEdges t := by
  have hab := ht.1.ne
  have hbc := ht.2.1.ne
  have hca := ht.2.2.ne
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    simp only [FiniteComplex.FiniteLinkEuler.Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
  all_goals first | contradiction | simp [directedEdges]

def Forward {n : ℕ} (c : Fin n → Point) (allowed : VoronoiFace c → Prop)
    (v a b : Fin n) : Prop :=
  ∃ f : VoronoiFace c, allowed f ∧ v ≠ a ∧ v ≠ b ∧ a ≠ b ∧
    f.val = {v,a,b} ∧ (v,a) ∈ directedEdges (positiveTriangle f)

theorem forward_last_edge {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {allowed : VoronoiFace c → Prop} {v a b : Fin n}
    (hf : Forward c allowed v a b) :
    ∃ f : VoronoiFace c, allowed f ∧ (b,v) ∈ directedEdges (positiveTriangle f) := by
  obtain ⟨f, hall, hva, hvb, hab, hverts, hedge⟩ := hf
  have hb : b ∈ (positiveTriangle f).vertices := by
    rw [positiveTriangle_vertices, hverts]
    simp
  exact ⟨f, hall, (following_edges (positiveTriangle_valid h f) hedge hb hvb.symm hab.symm).2⟩

theorem forward_or_reverse {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {allowed : VoronoiFace c → Prop}
    {v a b : Fin n} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (f : VoronoiFace c) (hall : allowed f) (hvf : v ∈ f.val)
    (haf : a ∈ f.val) (hbf : b ∈ f.val) :
    Forward c allowed v a b ∨ Forward c allowed v b a := by
  have hverts := face_vertices_of_three h f hva hvb hab hvf haf hbf
  rcases (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c) (positiveTriangle f)
    (positiveTriangle_valid h f) v a).mpr
      ⟨hva, by simpa only [positiveTriangle_vertices] using hvf,
        by simpa only [positiveTriangle_vertices] using haf⟩ with he | he
  · exact Or.inl ⟨f, hall, hva, hvb, hab, hverts, he⟩
  · have hb : b ∈ (positiveTriangle f).vertices := by
      simpa only [positiveTriangle_vertices] using hbf
    have hnext := (following_edges (positiveTriangle_valid h f) he hb hab.symm hvb.symm).1
    refine Or.inr ⟨f, hall, hvb, hva, hab.symm, ?_, hnext⟩
    rw [hverts]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

theorem forward_incoming_unique {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {allowed : VoronoiFace c → Prop} {v a b z : Fin n}
    (ha : Forward c allowed v a z) (hb : Forward c allowed v b z) : a = b := by
  obtain ⟨f, hfa, hva, hvz, haz, hfv, hfe⟩ := ha
  obtain ⟨g, hga, hvb, _, hbz, hgv, hge⟩ := hb
  have hzf : z ∈ (positiveTriangle f).vertices := by
    rw [positiveTriangle_vertices, hfv]; simp
  have hzg : z ∈ (positiveTriangle g).vertices := by
    rw [positiveTriangle_vertices, hgv]; simp
  have hflast := (following_edges (positiveTriangle_valid h f) hfe hzf hvz.symm haz.symm).2
  have hglast := (following_edges (positiveTriangle_valid h g) hge hzg hvz.symm hbz.symm).2
  have hfg := directed_edge_unique h f g (z,v) hflast hglast
  subst g
  exact outgoing_unique (positiveTriangle_valid h f) hfe hge

structure Data {n : ℕ} (c : Fin n → Point) (allowed : VoronoiFace c → Prop)
    (v first last : Fin n) where
  length : ℕ
  length_ge_two : 2 ≤ length
  vertex : Fin length ↪ Fin n
  vertex_ne : ∀ i, vertex i ≠ v
  first_eq : vertex ⟨0, by omega⟩ = first
  last_eq : vertex ⟨length-1, by omega⟩ = last
  face : Fin (length-1) ↪ VoronoiFace c
  face_allowed : ∀ i, allowed (face i)
  face_vertices : ∀ i, (face i).val =
    {v, vertex ⟨i.val, by have hi := i.isLt; omega⟩,
      vertex ⟨i.val+1, by have hi := i.isLt; omega⟩}
  face_direction : ∀ i,
    (v, vertex ⟨i.val, by have hi := i.isLt; omega⟩) ∈
      directedEdges (positiveTriangle (face i))
  face_complete : ∀ f : VoronoiFace c, allowed f → v ∈ f.val → ∃ i, face i = f

section Constructor

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}
variable (h : NormalizedCover c r) (allowed : VoronoiFace c → Prop) (v : Fin n)
variable {N : Type*} (G : SimpleGraph N) (label : N ↪ Fin n)
variable {a b : N} (P : FiniteComplex.FinitePathOrder.Data G a b)
variable (hne : ∀ x, label x ≠ v)
variable (hpair : ∀ x y, G.Adj x y ↔ x ≠ y ∧
  ∃ f : VoronoiFace c, allowed f ∧ v ∈ f.val ∧ label x ∈ f.val ∧ label y ∈ f.val)
variable (hcomplete : ∀ f : VoronoiFace c, allowed f → v ∈ f.val →
  ∀ x ∈ f.val, x ≠ v → ∃ j, label j = x)
variable (hfirst : ∀ f : VoronoiFace c, allowed f →
  (label a,v) ∉ directedEdges (positiveTriangle f))

include h hne hpair hfirst in
theorem path_forward (i : Fin (P.length-1)) :
    Forward c allowed v
      (label (P.vertex ⟨i.val, by have hi := i.isLt; omega⟩))
      (label (P.vertex ⟨i.val+1, by have hi := i.isLt; omega⟩)) := by
  apply P.forward (fun x y => Forward c allowed v (label x) (label y))
    ?_ ?_ ?_ i.val (by have hi := i.isLt; omega)
  · intro x y hxy
    obtain ⟨hneXY, f, hall, hvf, hxf, hyf⟩ := (hpair x y).mp hxy
    exact forward_or_reverse h (hne x).symm (hne y).symm
      (fun he => hneXY (label.injective he)) f hall hvf hxf hyf
  · intro x y z hx hy
    exact label.injective (forward_incoming_unique h hx hy)
  · intro x hx
    obtain ⟨f, hall, hf⟩ := forward_last_edge h hx
    exact hfirst f hall hf

def rawFace (i : Fin (P.length-1)) : VoronoiFace c :=
  Classical.choose (path_forward h allowed v G label P hne hpair hfirst i)

theorem rawFace_spec (i : Fin (P.length-1)) :
    allowed (rawFace h allowed v G label P hne hpair hfirst i) ∧
      (rawFace h allowed v G label P hne hpair hfirst i).val =
        {v,label (P.vertex ⟨i.val, by have hi := i.isLt; omega⟩),
          label (P.vertex ⟨i.val+1, by have hi := i.isLt; omega⟩)} ∧
      (v,label (P.vertex ⟨i.val, by have hi := i.isLt; omega⟩)) ∈
        directedEdges (positiveTriangle (rawFace h allowed v G label P hne hpair hfirst i)) := by
  have hh := Classical.choose_spec (path_forward h allowed v G label P hne hpair hfirst i)
  exact ⟨hh.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩

theorem rawFace_injective :
    Function.Injective (rawFace h allowed v G label P hne hpair hfirst) := by
  intro i j hij
  have hi := (rawFace_spec h allowed v G label P hne hpair hfirst i).2.2
  have hj := (rawFace_spec h allowed v G label P hne hpair hfirst j).2.2
  rw [← hij] at hj
  have he := outgoing_unique (positiveTriangle_valid h _) hi hj
  have hp := P.vertex.injective (label.injective he)
  have hv := congrArg Fin.val hp
  dsimp at hv
  exact Fin.ext hv

include hcomplete in
theorem rawFace_complete (f : VoronoiFace c) (hall : allowed f) (hvf : v ∈ f.val) :
    ∃ i, rawFace h allowed v G label P hne hpair hfirst i = f := by
  obtain ⟨x,y,hxy,hvx,hvy,hverts⟩ :=
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.faceTriangle f).exists_other_two
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c) (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.faceTriangle_valid h f) v
      (by simpa only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.faceTriangle_vertices] using hvf)
  have hfval : f.val = {v,x,y} := by
    simpa only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.faceTriangle_vertices] using hverts
  have hxf : x ∈ f.val := by rw [hfval]; simp
  have hyf : y ∈ f.val := by rw [hfval]; simp
  obtain ⟨x',hx'⟩ := hcomplete f hall hvf x hxf hvx.1.symm
  obtain ⟨y',hy'⟩ := hcomplete f hall hvf y hyf hvy.1.symm
  have hlink : G.Adj x' y' := (hpair x' y').mpr
    ⟨fun he => hxy (hx'.symm.trans ((congrArg label he).trans hy')),
      f, hall, hvf, by simpa only [hx'] using hxf, by simpa only [hy'] using hyf⟩
  have hxpos := (P.position x').isLt
  have hypos := (P.position y').isLt
  rcases (P.adjacent_iff x' y').mp hlink with hstep | hstep
  · let k : Fin (P.length-1) := ⟨(P.position x').val, by omega⟩
    have hk₀ : (⟨k.val, by have hh := k.isLt; omega⟩ : Fin P.length) = P.position x' := rfl
    have hk₁ : (⟨k.val+1, by have hh := k.isLt; omega⟩ : Fin P.length) = P.position y' :=
      Fin.ext hstep
    refine ⟨k, Subtype.ext ?_⟩
    rw [(rawFace_spec h allowed v G label P hne hpair hfirst k).2.1,
      hk₀, hk₁, P.vertex_position, P.vertex_position, hx', hy']
    exact hfval.symm
  · let k : Fin (P.length-1) := ⟨(P.position y').val, by omega⟩
    have hk₀ : (⟨k.val, by have hh := k.isLt; omega⟩ : Fin P.length) = P.position y' := rfl
    have hk₁ : (⟨k.val+1, by have hh := k.isLt; omega⟩ : Fin P.length) = P.position x' :=
      Fin.ext hstep
    refine ⟨k, Subtype.ext ?_⟩
    rw [(rawFace_spec h allowed v G label P hne hpair hfirst k).2.1,
      hk₀, hk₁, P.vertex_position, P.vertex_position, hx', hy', hfval]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

def of_path : Data c allowed v (label a) (label b) where
  length := P.length
  length_ge_two := P.length_ge_two
  vertex := ⟨fun i => label (P.vertex i), label.injective.comp P.vertex.injective⟩
  vertex_ne := fun i => hne (P.vertex i)
  first_eq := congrArg label P.first_eq
  last_eq := congrArg label P.last_eq
  face := ⟨rawFace h allowed v G label P hne hpair hfirst,
    rawFace_injective h allowed v G label P hne hpair hfirst⟩
  face_allowed := fun i => (rawFace_spec h allowed v G label P hne hpair hfirst i).1
  face_vertices := fun i => (rawFace_spec h allowed v G label P hne hpair hfirst i).2.1
  face_direction := fun i => (rawFace_spec h allowed v G label P hne hpair hfirst i).2.2
  face_complete := rawFace_complete h allowed v G label P hne hpair hcomplete hfirst

end Constructor

section ActualOuter

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}
variable (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
variable (i : Fin C.count)

def outerPath : FiniteComplex.FinitePathOrder.Data (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink c (C.owner i))
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.nextNeighbor C h hr i) (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prevNeighbor C h hr i) := by
  apply FiniteComplex.FinitePathOrder.of_endpoint_degrees _ _ _
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev_next_distinct C h hr i).symm
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.activeLink_connected C h hr i)
  · rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.link_degree h hr]
    apply ite_eq_left
    exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.boundaryTie_iff C h hr i _).mpr (Or.inr rfl)
  · rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.link_degree h hr]
    apply ite_eq_left
    exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.boundaryTie_iff C h hr i _).mpr (Or.inl rfl)
  · intro x hx hy
    rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.link_degree h hr]
    apply ite_eq_right
    intro hb
    rcases (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.boundaryTie_iff C h hr i x).mp hb with he | he
    · exact hy he
    · exact hx he

include h hr in
theorem outer_no_incoming (f : VoronoiFace c) :
    (C.owner (C.next i), C.owner i) ∉ directedEdges (positiveTriangle f) := by
  have he : (C.owner i, C.owner (C.next i)) ∈ rim c Finset.univ := by
    rw [Radial.BoundaryFaceOrientation.full_rim_eq_outer C h hr]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  intro hf
  exact (Finset.mem_filter.mp he).2
    (Finset.mem_biUnion.mpr ⟨f, by simp [faces], hf⟩)

/-- The actual outside boundary star with its positive order and exact
original face numbering. -/
def outer : Data c (fun _ => True) (C.owner i)
    (C.owner (C.next i)) (C.owner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev C i)) := by
  let label : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c (C.owner i) ↪ Fin n :=
    ⟨Subtype.val, Subtype.val_injective⟩
  apply of_path h (fun _ => True) (C.owner i)
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink c (C.owner i)) label (outerPath C h hr i)
  · exact fun x => x.property.1.symm
  · intro x y
    simpa [true_and, label] using DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_adj_iff x y
  · intro f _ hvf x hxf hxv
    exact ⟨⟨x, hxv.symm, f.witness, f.witness_mem h.no_three_collinear _ hvf,
      f.witness_mem h.no_three_collinear _ hxf⟩, rfl⟩
  · intro f _
    exact outer_no_incoming C h hr i f

end ActualOuter

section ActualInner

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}
variable (h : NormalizedCover c r) (root : InteriorVertex c)
variable (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
variable (hcard : 3 ≤ (originalBlock root).card)
variable (D : CentralPatch.CentralPatchBoundary.Data c (originalBlock root)) (i : Fin D.size)

def innerPath : FiniteComplex.FinitePathOrder.Data (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link c (originalBlock root) (D.vertex i))
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previousNeighbor h root D i) (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.nextNeighbor h root D i) :=
  FiniteComplex.FinitePathOrder.of_endpoint_degrees _ _ _
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.endpoints_ne h root D i)
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link_connected h root hroot hdeep hcard D i)
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.degree_previous h root D i)
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.degree_next h root D i)
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.degree_other h root hroot hdeep hcard D i)

include h in
theorem inner_no_incoming (f : VoronoiFace c) (hf : ¬ f.val ⊆ originalBlock root) :
    (D.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i), D.vertex i) ∉
      directedEdges (positiveTriangle f) := by
  intro hedge
  have he := D.inside_edge (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i)
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous] at he
  have hfi := directed_edge_unique h f (D.insideFace (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i))
    _ hedge he
  apply hf
  rw [hfi]
  exact D.inside_subset _

/-- The actual central boundary star facing the annulus, positively
ordered from the preceding rim vertex to the following rim vertex. -/
def inner : Data c (fun f => ¬ f.val ⊆ originalBlock root) (D.vertex i)
    (D.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i)) (D.vertex (finRotate D.size i)) := by
  let label : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.Neighbor c (originalBlock root) (D.vertex i) ↪ Fin n :=
    ⟨Subtype.val, Subtype.val_injective⟩
  apply of_path h (fun f => ¬ f.val ⊆ originalBlock root) (D.vertex i)
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link c (originalBlock root) (D.vertex i)) label
    (innerPath h root hroot hdeep hcard D i)
  · exact fun x => x.property.1.symm
  · intro x y
    simpa [label] using DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link_adj_iff x y
  · intro f hf hvf x hxf hxv
    exact ⟨⟨x, hxv.symm, f, hf, hvf, hxf⟩, rfl⟩
  · exact inner_no_incoming h root D i

end ActualInner


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath
