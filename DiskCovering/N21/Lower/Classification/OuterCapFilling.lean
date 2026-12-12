module

public import DiskCovering.N21.Lower.Classification.InnerPatch
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains

@[expose] public section

/-!
An outer chord and its original boundary walk are filled by actual faces.
The small-cap assertion is proved by propagation in the original convex
Voronoi links.  In particular, no Jordan disk, cap triangulation, or mixed
annulus is an input to the theorem below.

If a closed chain uses fewer boundary labels than there are real support
owners, a support owner outside the chain supplies a zero face.  The proved
connectedness of the entire inner skeleton propagates that zero to every
inner label.  The unique actual F₂ filling therefore contains only the
boundary labels of the chain.
-/

namespace DiskCovering.N21.Lower.Classification

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients Geometry.UnitDiskVoronoi.VoronoiWalkChains
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

theorem support_owner_outside_small_set (Q : Finset (Fin D.m))
    (hcard : Q.card<C.K) :
    ∃ i, D.boundary.owner (C.support i).owner∉Q := by
  classical
  by_contra! hall
  have hsub : C.supportOwners.image D.boundary.owner⊆Q := by
    intro a ha
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i,rfl⟩ := (C.mem_supportOwners o).mp ho
    exact hall i
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ D.owner_injective] at hle
  change C.K≤Q.card at hle
  omega

include C in
/-- Zero boundary coefficients at every edge incident to a physical inner
site imply zero coefficients at all its actual incident faces, once one
actual inner site has a zero face link. -/
theorem propagate_inner_face_zero (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (a : D.Face→ZMod 2)
    (hzero : ∀ v∈D.interiorSites, ∀ e : Edge D.center,
      v∈e.val → edgeCoefficient a e=0)
    {v₀ : Fin D.m} (hv₀ : v₀∈D.interiorSites)
    (hseed : ∀ f : D.Face, v₀∈f.val → a f=0) :
    ∀ v∈D.interiorSites, ∀ f : D.Face, v∈f.val → a f=0 := by
  obtain ⟨hsize,⟨S⟩⟩ := C.inner_skeleton_exists hR hB
  have along : ∀ {x y : Fin D.m}, (p : (siteGraph D.center).Walk x y) →
      (∀ z∈p.support,z∈D.interiorSites) →
      (∀ f : D.Face,x∈f.val → a f=0) →
      ∀ f : D.Face,y∈f.val → a f=0 := by
    intro x y p
    induction p with
    | nil => intro _ hs; exact hs
    | @cons x z y hxz p ih =>
      intro hp hs
      have hxI := hp x (by simp)
      have hzI := hp z (by simp)
      obtain ⟨f,hxf,hzf,_⟩ := S.inner_edge_has_face hsize hxI hzI hxz
      have hzseed : ∀ g : D.Face,z∈g.val → a g=0 :=
        incident_faces_zero_of_one_zero D.normalizedCover a z
          (hzero z hzI) f hzf (hs f hxf)
      exact ih (fun u hu=>hp u (by simp [hu])) hzseed
  intro v hv f hvf
  obtain ⟨p,hp⟩ := S.connected_walk hsize hv₀ hv
  exact along p hp hseed f hvf

/-- The filling of a sufficiently small original outer-label chain is
pure BBB.  This theorem concerns the original complete face family. -/
theorem outer_filling_support (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (Q : Finset (Fin D.m)) (hQ : Q⊆D.boundaryOwners)
    (hcard : Q.card<C.K) (a : D.Face→ZMod 2)
    (hzero : ∀ e : Edge D.center, ¬e.val⊆Q → edgeCoefficient a e=0) :
    ∀ f : D.Face, a f≠0 → f.val⊆Q := by
  classical
  have edge_zero_at (v : Fin D.m) (hv : v∉Q) :
      ∀ e : Edge D.center,v∈e.val → edgeCoefficient a e=0 := by
    intro e hve
    exact hzero e (fun he=>hv (he hve))
  have outer_zero (v : Fin D.m) (hvB : v∈D.boundaryOwners) (hvQ : v∉Q) :
      ∀ f : D.Face,v∈f.val → a f=0 := by
    apply boundary_site_faces_zero D.normalizedCover a v
    · exact hvB
    · exact edge_zero_at v hvQ
  have inner_off (v : Fin D.m) (hv : v∈D.interiorSites) : v∉Q :=
    fun hvQ=>(Finset.mem_sdiff.mp hv).2 (hQ hvQ)
  obtain ⟨i,hi⟩ := C.support_owner_outside_small_set Q hcard
  let o := D.boundary.owner (C.support i).owner
  have hoB : o∈D.boundaryOwners := (D.owner_iff o).mpr ⟨(C.support i).owner,rfl⟩
  have hfo : o∈(C.support i).outside.val := by rw [(C.support i).outside_eq]; simp [o]
  have hfv : C.cycle.vertex i∈(C.support i).outside.val := by
    rw [(C.support i).outside_eq]; simp
  have hvI : C.cycle.vertex i∈D.interiorSites :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior i⟩
  have hseed : ∀ f : D.Face,C.cycle.vertex i∈f.val → a f=0 :=
    incident_faces_zero_of_one_zero D.normalizedCover a (C.cycle.vertex i)
      (edge_zero_at _ (inner_off _ hvI)) (C.support i).outside hfv
      (outer_zero o hoB hi (C.support i).outside hfo)
  have inner_zero := C.propagate_inner_face_zero hR hB a
    (fun v hv=>edge_zero_at v (inner_off v hv)) hvI hseed
  intro f hf v hvf
  by_contra hvQ
  by_cases hvB : v∈D.boundaryOwners
  · exact hf (outer_zero v hvB hvQ f hvf)
  · exact hf (inner_zero v
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hvB⟩) f hvf)

/-- A closed original edge chain on the small boundary-label set has its
unique actual filling entirely on those labels. -/
theorem exists_outer_filling (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (Q : Finset (Fin D.m)) (hQ : Q⊆D.boundaryOwners)
    (hcard : Q.card<C.K) (cycle : Edge D.center→ZMod 2)
    (hclosed : (Geometry.FiniteComplex.FiniteCycleFilling.incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin cycle=0)
    (hsupport : ∀ e : Edge D.center,¬e.val⊆Q → cycle e=0) :
    ∃ a : D.Face→ZMod 2,
      (∑ f,a f • faceBoundary f)=cycle ∧
      (∀ f,a f≠0 → f.val⊆Q) ∧
      ∀ b : D.Face→ZMod 2,(∑ f,b f • faceBoundary f)=cycle → b=a := by
  obtain ⟨a,ha,hunique⟩ := existsUnique_actual_filling D.normalizedCover cycle hclosed
  refine ⟨a,ha,?_,hunique⟩
  apply C.outer_filling_support hR hB Q hQ hcard a
  intro e he
  rw [edgeCoefficient_of_filling a cycle ha]
  exact hsupport e he

/-- Applied directly to the chord followed by the original outer walk.
The walk and all its labels remain those of the actual Voronoi graph. -/
theorem exists_outer_walk_filling (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (Q : Finset (Fin D.m)) (hQ : Q⊆D.boundaryOwners)
    (hcard : Q.card<C.K) {v : Fin D.m}
    (p : (siteGraph D.center).Walk v v) (hp : ∀ z∈p.support,z∈Q) :
    ∃ a : D.Face→ZMod 2,
      (∑ f,a f • faceBoundary f)=walkChain p ∧
      (∀ f,a f≠0 → f.val⊆Q) ∧
      ∀ b : D.Face→ZMod 2,(∑ f,b f • faceBoundary f)=walkChain p → b=a :=
  C.exists_outer_filling hR hB Q hQ hcard (walkChain p)
    (closedWalk_cycle p) (walkChain_support Q p hp)

theorem six_le_support_count (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) : 6≤C.K := by
  rcases hB with hB | hB | hB
  · have hh := C.b12_resource_pairs hR hB
    dsimp [DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed12] at hh
    omega
  · have hh := C.b13_resource_pairs hR hB
    dsimp [DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed13] at hh
    omega
  · have hh := C.b14_resource_pairs hR hB
    dsimp [DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed14] at hh
    omega

include C in
theorem exists_outer_four_label_filling (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (Q : Finset (Fin D.m)) (hQ : Q⊆D.boundaryOwners)
    (hcard : Q.card≤4) {v : Fin D.m}
    (p : (siteGraph D.center).Walk v v) (hp : ∀ z∈p.support,z∈Q) :
    ∃ a : D.Face→ZMod 2,
      (∑ f,a f • faceBoundary f)=walkChain p ∧
      (∀ f,a f≠0 → f.val⊆Q) ∧
      ∀ b : D.Face→ZMod 2,(∑ f,b f • faceBoundary f)=walkChain p → b=a := by
  exact C.exists_outer_walk_filling hR hB Q hQ
    (by have := C.six_le_support_count hR hB; omega) p hp

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
