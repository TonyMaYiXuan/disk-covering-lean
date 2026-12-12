module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryPartition

@[expose] public section

/-!
The computed boundary of the cut complex.  Every copied directed edge
retains the same unique original face.  It is free precisely when the
original edge was free or when it is one of the two directions of the
actual cut edge.  This gives the boundary from the complete original face
family, rather than from a proposed polygon alone.
-/

namespace DiskCovering.N23.Lower.Geometry.VoronoiAnnulusCut
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut (Vertex innerStar outerStar)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

namespace Data
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.Data (CutPair collapse collapse_copy copy copy_inner copy_outer copy_pair_eq outerAfter)

variable {n : ℕ} {c : Fin n → Point} {allowed : VoronoiFace c → Prop}

def originalEdges (_D : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.Data c allowed) : Finset (Fin n × Fin n) :=
  allEdges (Finset.univ.filter allowed) (fun f => directedEdges (positiveTriangle f))

def originalBoundary (_D : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.Data c allowed) : Finset (Fin n × Fin n) :=
  boundaryEdges (Finset.univ.filter allowed) (fun f => directedEdges (positiveTriangle f))

variable (D : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.Data c allowed)

def directed (f : VoronoiFace c) : Finset (Vertex n × Vertex n) :=
  (directedEdges (positiveTriangle f)).image (fun e => (D.copy f e.1,D.copy f e.2))

def allEdges : Finset (Vertex n × Vertex n) :=
  DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges (Finset.univ.filter allowed) (directed D)

def boundary : Finset (Vertex n × Vertex n) :=
  boundaryEdges (Finset.univ.filter allowed) (directed D)

def collapseEdge (e : Vertex n × Vertex n) : Fin n × Fin n :=
  (D.collapse e.1,D.collapse e.2)

theorem copy_outer_initial (f : VoronoiFace c)
    (ho : D.outer ∈ f.val) (ha : D.outerFirst ∈ f.val) :
    D.copy f D.outer = Sum.inl D.outer := by
  have hs := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.initial_side D.outerStar D.outerCut D.outerCut_internal.1
    f trivial ho ha
  exact (D.copy_outer f).trans (ite_eq_right hs)

theorem copy_outer_terminal (f : VoronoiFace c)
    (ho : D.outer ∈ f.val) (ha : D.outerLast ∈ f.val) :
    D.copy f D.outer = Sum.inr 0 := by
  have hs := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.terminal_side D.outerStar D.outerCut D.outerCut_internal.2
    f trivial ho ha
  exact (D.copy_outer f).trans (ite_eq_left hs)

theorem copy_inner_initial (f : VoronoiFace c) (hf : allowed f)
    (hi : D.inner ∈ f.val) (ha : D.innerFirst ∈ f.val) :
    D.copy f D.inner = Sum.inl D.inner := by
  have hs := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.initial_side D.innerStar D.innerCut D.innerCut_internal.1
    f hf hi ha
  exact (D.copy_inner f).trans (ite_eq_right hs)

theorem copy_inner_terminal (f : VoronoiFace c) (hf : allowed f)
    (hi : D.inner ∈ f.val) (ha : D.innerLast ∈ f.val) :
    D.copy f D.inner = Sum.inr 1 := by
  have hs := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.terminal_side D.innerStar D.innerCut D.innerCut_internal.2
    f hf hi ha
  exact (D.copy_inner f).trans (ite_eq_left hs)

@[simp] theorem collapse_copy_pair (f : VoronoiFace c) (e : Fin n × Fin n) :
    (collapseEdge D) (D.copy f e.1,D.copy f e.2) = e := by
  cases e
  simp only [collapseEdge, collapse_copy]

@[simp] theorem collapse_swap (e : Vertex n × Vertex n) :
    (collapseEdge D) e.swap = ((collapseEdge D) e).swap := rfl

theorem mem_directed_copy (f : VoronoiFace c) (a b : Fin n) :
    (D.copy f a,D.copy f b) ∈ (directed D) f ↔
      (a,b) ∈ directedEdges (positiveTriangle f) := by
  constructor
  · intro he
    obtain ⟨e, he, hcopy⟩ := Finset.mem_image.mp he
    have hcollapse : e = (a,b) := by
      simpa only [collapseEdge, collapse_copy] using congrArg (collapseEdge D) hcopy
    rwa [← hcollapse]
  · exact fun he => Finset.mem_image.mpr ⟨(a,b),he,rfl⟩

theorem collapse_mem_directed {f : VoronoiFace c} {e : Vertex n × Vertex n}
    (he : e ∈ (directed D) f) : (collapseEdge D) e ∈ directedEdges (positiveTriangle f) := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  simpa only [collapse_copy_pair] using hd

theorem directed_unique {r : ℝ} (h : NormalizedCover c r)
    (f g : VoronoiFace c) {e : Vertex n × Vertex n}
    (hf : e ∈ (directed D) f) (hg : e ∈ (directed D) g) : f = g :=
  directed_edge_unique h f g ((collapseEdge D) e)
    ((collapse_mem_directed D) hf) ((collapse_mem_directed D) hg)

theorem collapse_injective_on_directed (f : VoronoiFace c) :
    Set.InjOn (collapseEdge D) ((directed D) f) := by
  intro e he d hd hed
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
  simp only [collapse_copy_pair] at hed
  subst b
  rfl

theorem collapse_injective {r : ℝ} (h : NormalizedCover c r) :
    Set.InjOn (collapseEdge D) (allEdges D) := by
  intro e he d hd hed
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he
  obtain ⟨g, hg, hdg⟩ := Finset.mem_biUnion.mp hd
  have hfg : f = g := by
    apply directed_edge_unique h f g ((collapseEdge D) e) ((collapse_mem_directed D) hef)
    simpa only [hed] using (collapse_mem_directed D) hdg
  subst g
  exact (collapse_injective_on_directed D) f hef hdg hed

theorem collapse_allEdges : (allEdges D).image (collapseEdge D) = (originalEdges D) := by
  ext e
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f, hf, hdf⟩ := Finset.mem_biUnion.mp hd
    exact Finset.mem_biUnion.mpr ⟨f,hf,(collapse_mem_directed D) hdf⟩
  · intro he
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_image.mpr
      ⟨(D.copy f e.1,D.copy f e.2),
        Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_image.mpr ⟨e,hef,rfl⟩⟩,
        (collapse_copy_pair D) f e⟩

theorem outerAfter_direction {r : ℝ} (h : NormalizedCover c r)
    (f : VoronoiFace c) (ho : D.outer ∈ f.val) (hi : D.inner ∈ f.val) :
    D.outerAfter f ↔ (D.outer,D.inner) ∈ directedEdges (positiveTriangle f) := by
  simpa only [outerAfter, D.outerCut_vertex] using
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.after_iff_direction D.outerStar h D.outerCut f trivial ho
      (by simpa only [D.outerCut_vertex] using hi)

theorem cut_edge_different_copies {r : ℝ} (h : NormalizedCover c r)
    (f g : VoronoiFace c)
    (hf : (D.outer,D.inner) ∈ directedEdges (positiveTriangle f))
    (hg : (D.inner,D.outer) ∈ directedEdges (positiveTriangle g)) :
    D.copy f D.outer ≠ D.copy g D.outer := by
  obtain ⟨_, _, hfo, hfi, _⟩ := directed_edge_owners h f hf
  obtain ⟨_, _, hgi, hgo, _⟩ := directed_edge_owners h g hg
  have hafter : D.outerAfter f := ((outerAfter_direction D) h f hfo hfi).mpr hf
  have hbefore : ¬ D.outerAfter g := by
    intro hh
    exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse h g hg
      (((outerAfter_direction D) h g hgo hgi).mp hh)
  simp only [copy_outer, ite_eq_left hafter, ite_eq_right hbefore]
  intro he
  cases he

theorem boundary_copy_iff {r : ℝ} (h : NormalizedCover c r)
    (f : VoronoiFace c) (hf : allowed f) {a b : Fin n}
    (he : (a,b) ∈ directedEdges (positiveTriangle f)) :
    (D.copy f a,D.copy f b) ∈ (boundary D) ↔
      (a,b) ∈ (originalBoundary D) ∨ D.CutPair a b := by
  obtain ⟨_, _, haf, hbf, hab, _⟩ := directed_edge_owners h f he
  have hcopy : (D.copy f a,D.copy f b) ∈ (allEdges D) :=
    Finset.mem_biUnion.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,
      ((mem_directed_copy D) f a b).mpr he⟩
  have horig : (a,b) ∈ (originalEdges D) :=
    Finset.mem_biUnion.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,he⟩
  constructor
  · intro hbound
    by_cases hcut : D.CutPair a b
    · exact Or.inr hcut
    apply Or.inl
    apply Finset.mem_filter.mpr
    refine ⟨horig, ?_⟩
    intro hrev
    obtain ⟨g, hg, hge⟩ := Finset.mem_biUnion.mp hrev
    obtain ⟨_, _, hbg, hag, _⟩ := directed_edge_owners h g hge
    have hcopies := D.copy_pair_eq f g hf (Finset.mem_filter.mp hg).2
      hab hcut haf hbf hag hbg
    apply (Finset.mem_filter.mp hbound).2
    change (D.copy f b,D.copy f a) ∈ (allEdges D)
    have hswap := congrArg Prod.swap hcopies
    dsimp only [Prod.swap] at hswap
    rw [hswap]
    exact Finset.mem_biUnion.mpr ⟨g,hg,((mem_directed_copy D) g b a).mpr hge⟩
  · intro hbase
    apply Finset.mem_filter.mpr
    refine ⟨hcopy, ?_⟩
    intro hrev
    obtain ⟨g, hg, hge⟩ := Finset.mem_biUnion.mp hrev
    change (D.copy f b, D.copy f a) ∈ (directed D) g at hge
    have hcollapsed : (b,a) ∈ directedEdges (positiveTriangle g) := by
      simpa only [collapseEdge, collapse_copy] using (collapse_mem_directed D) hge
    rcases hbase with hbase | hcut
    · exact (Finset.mem_filter.mp hbase).2 (Finset.mem_biUnion.mpr ⟨g,hg,hcollapsed⟩)
    · have hcopyg : (D.copy g b,D.copy g a) = (D.copy f b,D.copy f a) := by
        apply (collapse_injective_on_directed D) g
        · exact ((mem_directed_copy D) g b a).mpr hcollapsed
        · exact hge
        · simp only [collapseEdge, collapse_copy]
      rcases hcut with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (cut_edge_different_copies D) h f g he hcollapsed
          (congrArg Prod.snd hcopyg).symm
      · exact (cut_edge_different_copies D) h g f hcollapsed he
          (congrArg Prod.fst hcopyg)

/-- Boundary identification after collapsing endpoints.  The cut creates
exactly the two oriented copies of its chosen edge. -/
theorem collapse_boundary {r : ℝ} (h : NormalizedCover c r) :
    (boundary D).image (collapseEdge D) =
      (originalBoundary D) ∪ {(D.outer,D.inner),(D.inner,D.outer)} := by
  have cut_after := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.after_face_exists D.outerStar D.outerCut D.outerCut_internal.2
  have cut_before := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.before_face_exists D.outerStar D.outerCut D.outerCut_internal.1
  have hedge_exists (a b : Fin n) (hab : D.CutPair a b) :
      ∃ f : VoronoiFace c, allowed f ∧ (a,b) ∈ directedEdges (positiveTriangle f) := by
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨f, _, ho, hi, ha⟩ := cut_after
      rw [D.outerCut_vertex] at hi
      exact ⟨f,D.outer_incident_allowed f ho,((outerAfter_direction D) h f ho hi).mp ha⟩
    · obtain ⟨f, _, ho, hi, hb⟩ := cut_before
      rw [D.outerCut_vertex] at hi
      have hnot : (D.outer,D.inner) ∉ directedEdges (positiveTriangle f) := by
        intro he
        exact hb (((outerAfter_direction D) h f ho hi).mpr he)
      have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c)
        (positiveTriangle f) (positiveTriangle_valid h f) D.outer D.inner).mpr
          ⟨D.distinct,by simpa only [positiveTriangle_vertices] using ho,
            by simpa only [positiveTriangle_vertices] using hi⟩
      exact ⟨f,D.outer_incident_allowed f ho,hor.resolve_left hnot⟩
  ext e
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f, hf, hdf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hd).1
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hdf
    rw [(collapse_copy_pair D)]
    rcases ((boundary_copy_iff D) h f (Finset.mem_filter.mp hf).2 hab).mp hd with hb | hc
    · exact Finset.mem_union_left _ hb
    · apply Finset.mem_union_right
      simpa only [CutPair, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hc
  · intro he
    rcases Finset.mem_union.mp he with hb | hc
    · obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hb).1
      exact Finset.mem_image.mpr ⟨(D.copy f e.1,D.copy f e.2),
        ((boundary_copy_iff D) h f (Finset.mem_filter.mp hf).2 hef).mpr (Or.inl hb),
        (collapse_copy_pair D) f e⟩
    · have hc' : D.CutPair e.1 e.2 := by
        simpa only [CutPair, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] using hc
      obtain ⟨f, hf, hef⟩ := hedge_exists e.1 e.2 hc'
      exact Finset.mem_image.mpr ⟨(D.copy f e.1,D.copy f e.2),
        ((boundary_copy_iff D) h f hf hef).mpr (Or.inr hc'),(collapse_copy_pair D) f e⟩

theorem cut_directions_mem {r : ℝ} (h : NormalizedCover c r) :
    (D.outer,D.inner) ∈ (originalEdges D) ∧ (D.inner,D.outer) ∈ (originalEdges D) := by
  have retain (e : Fin n × Fin n)
      (he : e ∈ ({(D.outer,D.inner),(D.inner,D.outer)} : Finset (Fin n × Fin n))) :
      e ∈ (originalEdges D) := by
    have hb : e ∈ (boundary D).image (collapseEdge D) := by
      rw [(collapse_boundary D) h]
      exact Finset.mem_union_right _ he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
    rw [← (collapse_allEdges D)]
    exact Finset.mem_image.mpr ⟨d,(Finset.mem_filter.mp hd).1,rfl⟩
  exact ⟨retain _ (by simp), retain _ (by simp)⟩

theorem boundary_card {r : ℝ} (h : NormalizedCover c r) :
    (boundary D).card = (originalBoundary D).card + 2 := by
  have hcut := (cut_directions_mem D) h
  have hdisj : Disjoint (originalBoundary D)
      ({(D.outer,D.inner),(D.inner,D.outer)} : Finset (Fin n × Fin n)) := by
    apply Finset.disjoint_left.mpr
    intro e he hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact (Finset.mem_filter.mp he).2 hcut.2
    · exact (Finset.mem_filter.mp he).2 hcut.1
  have hinc : Set.InjOn (collapseEdge D) (boundary D) := by
    intro a ha b hb hab
    exact (collapse_injective D) h (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 hab
  have hcard := Finset.card_image_of_injOn hinc
  rw [(collapse_boundary D) h,Finset.card_union_of_disjoint hdisj] at hcard
  have hne : (D.outer,D.inner) ≠ (D.inner,D.outer) := by
    intro he
    exact D.distinct (congrArg Prod.fst he)
  have htwo : ({(D.outer,D.inner),(D.inner,D.outer)} : Finset (Fin n × Fin n)).card = 2 := by
    simp [hne]
  rw [htwo] at hcard
  exact hcard.symm

end Data

def exteriorFaces {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    Finset (VoronoiFace c) := Finset.univ.filter (fun f => ¬ f.val ⊆ Q)

/-- The genuine annulus boundary before cutting is the outer owner cycle
and the reversed central rim.  This uses the complete two complementary
original face families. -/
theorem exterior_boundary_partition {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (C : BoundaryCycle c) (hr : r < 1/2)
    (Q : Finset (Fin n)) (hQI : Q ⊆ interiorSites c) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data c Q) :
    boundaryEdges (exteriorFaces c Q) (fun f => directedEdges (positiveTriangle f)) =
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges C ∪ (rim c Q).image Prod.swap ∧
    Disjoint (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges C) ((rim c Q).image Prod.swap) := by
  have hfaces : faces c Q ∪ exteriorFaces c Q = (Finset.univ : Finset (VoronoiFace c)) := by
    ext f
    by_cases hq : f.val ⊆ Q <;> simp [faces, exteriorFaces, hq]
  have hdisjoint : Disjoint
      (allEdges (faces c Q) (fun f => directedEdges (positiveTriangle f)))
      (allEdges (exteriorFaces c Q) (fun f => directedEdges (positiveTriangle f))) := by
    apply Finset.disjoint_left.mpr
    intro e heF heG
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp heF
    obtain ⟨g,hg,heg⟩ := Finset.mem_biUnion.mp heG
    have hfg := directed_edge_unique h f g e hef heg
    subst g
    exact (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hf).2
  have hreverse : ∀ e ∈ rim c Q,
      e.swap ∈ allEdges (exteriorFaces c Q) (fun f => directedEdges (positiveTriangle f)) := by
    intro e he
    rw [D.rim_complete] at he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_biUnion.mpr ⟨D.outsideFace i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.outside_not_subset hQI i⟩,
      D.outside_edge i⟩
  have hh := boundary_partition (faces c Q) (exteriorFaces c Q)
    (fun f => directedEdges (positiveTriangle f)) hdisjoint hreverse
  rw [hfaces,DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer C h hr] at hh
  exact hh


end
end DiskCovering.N23.Lower.Geometry.VoronoiAnnulusCut
