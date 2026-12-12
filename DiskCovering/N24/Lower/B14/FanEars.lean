module

public import DiskCovering.N24.Lower.B14.FanFaces

@[expose] public section

namespace DiskCovering.N24.Lower.B14.NoAttachment
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.N24.Lower.B14.Footprint DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

theorem vertex_next (s : Fin C.rim.size) (a : ℕ) : vertex D C s (a+1)=D.boundary.next (vertex D C s a) := by
  rw [(DiskCovering.N24.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)]
  exact Function.iterate_succ_apply' _ _ _

theorem forbidden (_hb : D.B=14) (v : Fin D.m) (vo : v∉unitBoundaryCells D.center)
    (x : Fin D.B) (ear : Ear D x) : ∀ f : VoronoiFace D.center,v∈f.val →
    ((D.boundary.owner x∈f.val ∧ D.boundary.owner (D.boundary.next x)∈f.val) ∨
     (D.boundary.owner (D.boundary.next x)∈f.val ∧ D.boundary.owner (D.boundary.next (D.boundary.next x))∈f.val)) →
      False := by
  obtain ⟨g,hg⟩ := ear
  intro f vf pair
  have unique (k : Fin D.B) (fa : D.boundary.owner k∈f.val) (fb : D.boundary.owner (D.boundary.next k)∈f.val)
      (ga : D.boundary.owner k∈g.val) (gb : D.boundary.owner (D.boundary.next k)∈g.val) : f=g :=
    directed_edge_unique D.normalizedCover f g _ (boundary_face_directed D.boundary D.normalizedCover D.rho_half k f fa fb)
      (boundary_face_directed D.boundary D.normalizedCover D.rho_half k g ga gb)
  have eq : f=g := by
    rcases pair with h|h
    · exact unique x h.1 h.2 (by rw [hg]; simp) (by rw [hg]; simp)
    · exact unique (D.boundary.next x) h.1 h.2 (by rw [hg]; simp) (by rw [hg]; simp)
  rw [eq,hg] at vf
  simp only [Finset.mem_insert,Finset.mem_singleton] at vf
  rcases vf with e|e|e <;> apply vo <;> rw [e] <;> exact D.boundary.owner_boundary _

/-- Read the actual fan as ordinary consecutive steps, replacing exactly
the two boundary edges of any existing original ear by its same-shell
back triangle. All other owner steps retain their original SOO face. -/
theorem exact_faces_of_ordered (hR : R≤comparisonRadius) (hb : D.B=14) (s : Fin C.rim.size)
    (o : Fin ((star D C s).length-2) → Fin D.B)
    (labels : ∀ j,D.boundary.owner (o j)=(star D C s).vertex (midIndex D C s j))
    (ord : OrderedFan D C s o) {v : ℕ} (hv : v<DiskCovering.N24.Lower.B14.OwnerFan.span D C s) :
    (Ear D (vertex D C s v) → v+2≤DiskCovering.N24.Lower.B14.OwnerFan.span D C s ∧ ActualStep D C s v (v+2)) ∧
    ((¬Ear D (vertex D C s v)) →
      (∀ p : Fin D.B,D.boundary.next p=vertex D C s v → ¬Ear D p) → ActualStep D C s v (v+1)) := by
  have cases := all_edges_of_ordered D C hb s o labels ord hv
  constructor
  · intro ear
    rcases cases with single|skip|back
    · obtain ⟨f,F⟩ := single
      have trivial := forbidden D hb (C.rim.vertex s) (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.vertex_internal C.root C.rim s)
        _ ear f (by rw [F]; simp)
      apply False.elim
      apply trivial (Or.inl ?_)
      rw [F,←vertex_next]; simp
    · exact ⟨skip.1,skip.2.1⟩
    · have same := unique_ear D hR hb back.2.2 ear
      have pred : D.boundary.next (vertex D C s (v-1))=vertex D C s v := by
        rw [←vertex_next,show v-1+1=v by omega]
      have bad := D.boundary.next_ne_self (by change 2≤D.B; omega) (vertex D C s (v-1))
      exact False.elim (bad (pred.trans same.symm))
  · intro no pred
    rcases cases with single|skip|back
    · exact single
    · exact False.elim (no skip.2.2)
    · exact False.elim ((pred (vertex D C s (v-1)) (by rw [←vertex_next,show v-1+1=v by omega])) back.2.2)

theorem exact_faces (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    (s : Fin C.rim.size) {v : ℕ} (hv : v<DiskCovering.N24.Lower.B14.OwnerFan.span D C s) :
    (Ear D (vertex D C s v) → v+2≤DiskCovering.N24.Lower.B14.OwnerFan.span D C s ∧ ActualStep D C s v (v+2)) ∧
    ((¬Ear D (vertex D C s v)) →
      (∀ p : Fin D.B,D.boundary.next p=vertex D C s v → ¬Ear D p) → ActualStep D C s v (v+1)) :=
  exact_faces_of_ordered D C hR hb s _ (ownerAt_label D C s ha) (increasing_fan D hR hb C s ha) hv

end
end DiskCovering.N24.Lower.B14.NoAttachment
