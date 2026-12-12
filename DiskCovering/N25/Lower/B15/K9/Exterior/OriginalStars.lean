module

public import DiskCovering.N25.Lower.Classification.BoundarySupport
public import DiskCovering.N25.Lower.Classification.GeneralCentralCoreActual
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.Geometry.Rod.OwnerFaceRod
public import DiskCovering.N25.Lower.Classification.BoundarySteps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le private_point_cell)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical

/-- All positive endpoints of one source star share the same actual point.
Membership in a Voronoi cell also recovers equality of the retained lengths. -/
def Common {ρ : ℝ} (C : Prepared25 ρ) (s : Finset (Fin C.m)) : Prop :=
  ∃ q : Point, ∀ i ∈ s, VoronoiCell C.center i q

namespace Common

variable {ρ : ℝ} {C : Prepared25 ρ}

theorem of_subset {s t : Finset (Fin C.m)} (h : Common C t) (inside : s ⊆ t) :
    Common C s := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q,fun i hi => hq i (inside hi)⟩

theorem empty (C : Prepared25 ρ) : Common C ∅ := by
  exact ⟨(0,0), by simp⟩

theorem singleton (C : Prepared25 ρ) (i : Fin C.m) : Common C {i} := by
  obtain ⟨q,hq,hi,ho⟩ := C.private_points i
  refine ⟨q,?_⟩
  intro j hj
  have he := Finset.mem_singleton.mp hj
  subst j
  exact private_point_cell hq hi ho

theorem pair {a b : Fin C.m} (h : VoronoiAdjacent C.center a b) : Common C {a,b} := by
  obtain ⟨_,q,ha,hb⟩ := h
  refine ⟨q,?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with he | hs
  · simpa only [he] using ha
  · simpa only [Finset.mem_singleton.mp hs] using hb

theorem face (C : Prepared25 ρ) (f : VoronoiFace C.center) : Common C f.val :=
  ⟨f.witness,fun i hi => f.witness_mem C.general_position.no_three i hi⟩

theorem triangle {a b c : Fin C.m} (hab : VoronoiAdjacent C.center a b)
    (hbc : VoronoiAdjacent C.center b c) (hca : VoronoiAdjacent C.center c a) :
    Common C {a,b,c} :=
  face C ⟨{a,b,c},DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    C.normalizedCover C.private_points hab hbc hca⟩

theorem outside (C : Prepared25 ρ) (D : Data C.center C.centralBlock) (i : Fin D.size) :
    Common C {D.vertex i,D.vertex (finRotate D.size i),D.support i} := by
  rw [← D.outside_vertices i]
  exact face C (D.outsideFace i)

/-- The only outer steps used by the sparse network are single steps.
The either-order condition also applies after reflecting the shell labels. -/
theorem single_step (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (i j : Fin D.size) (meet : finRotate D.size i = j)
    (neighbor : C.boundary.next (C.centralSupporter D i) = C.centralSupporter D j ∨
      C.boundary.next (C.centralSupporter D j) = C.centralSupporter D i) :
    Common C {D.support i,D.support j,D.vertex j} := by
  have step (a b : Fin D.size)
      (h : C.boundary.next (C.centralSupporter D a) = C.centralSupporter D b) :
      VoronoiAdjacent C.center (D.support a) (D.support b) := by
    have hh : VoronoiAdjacent C.center (C.boundary.owner (C.centralSupporter D a))
        (C.boundary.owner (C.boundary.next (C.centralSupporter D a))) :=
      C.boundary_step_adjacent _
    simpa only [h,C.centralSupporter_owner] using hh
  have hab : VoronoiAdjacent C.center (D.support i) (D.support j) :=
    neighbor.elim (step i j) (fun h => (step j i h).symm)
  have ha := C.central_support_right_adj D i
  rw [meet] at ha
  exact triangle hab (C.central_support_left_adj D j) ha.symm

theorem central (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Classification.GeneralCentralCoreActual.Parameters C 9 1) {s : Finset Nat}
    (hs : s ∈ Classification.GeneralCentralCoreActual.actualFaces C D P) :
    Common C (Classification.GeneralCentralCoreActual.transport C D P s) :=
  face C ⟨_,(Finset.mem_filter.mp (Classification.GeneralCentralCoreActual.actual_face_transport C D P hs)).1⟩

/-- Different source centers may have the same physical image. Each positive
leg retains its own endpoint, and a single common witness serves the whole star. -/
theorem transport {n : Nat} (site : Fin n → Fin C.m) (legs : Finset (Fin n))
    {target : Finset (Fin C.m)} (h : Common C target)
    (inc : ∀ v ∈ legs, site v ∈ target) : Common C (legs.image site) := by
  apply h.of_subset
  intro i hi
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
  exact inc v hv

end Common

/-- VoronoiRodSource with a general map on site labels. For every free star
the chosen witness supports all its positive legs simultaneously. -/
structure Labeling {ρ : ℝ} (C : Prepared25 ρ) (sites stars : Nat) where
  anchorIndex : Fin 15 → Fin C.boundary.count
  site : Fin sites → Fin C.m
  legs : Fin stars → Finset (Fin sites)
  common : ∀ f, Common C ((legs f).image site)

namespace Labeling

variable {ρ : ℝ} {C : Prepared25 ρ} {sites stars : Nat}
abbrev Vertex (sites stars : Nat) := DiskCovering.Geometry.Rod.OwnerFaceRod.Vertex (Fin 15) (Fin sites) (Fin stars)

noncomputable def point (L : Labeling C sites stars) : Vertex sites stars → Point
  | .anchor i => C.boundary.switch (L.anchorIndex i)
  | .center v => C.center (L.site v)
  | .face f => Classical.choose (L.common f)

theorem star_cell (L : Labeling C sites stars) {f : Fin stars} {v : Fin sites}
    (hv : v ∈ L.legs f) : VoronoiCell C.center (L.site v) (L.point (.face f)) :=
  Classical.choose_spec (L.common f) _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)

theorem star_equal (L : Labeling C sites stars) {f : Fin stars} {u v : Fin sites}
    (hu : u ∈ L.legs f) (hv : v ∈ L.legs f) :
    sqDist (L.point (.face f)) (C.center (L.site u)) =
      sqDist (L.point (.face f)) (C.center (L.site v)) :=
  le_antisymm ((L.star_cell hu).2 _) ((L.star_cell hv).2 _)

def owns (L : Labeling C sites stars) (i : Fin 15) (v : Fin sites) : Prop :=
  L.site v = C.boundary.owner (L.anchorIndex i) ∨
  L.site v = C.boundary.owner (C.boundary.next (L.anchorIndex i))

def incidence (L : Labeling C sites stars) (a b : Vertex sites stars) : Prop :=
  DiskCovering.Geometry.Rod.OwnerFaceRod.Incidence L.owns (fun f v => v ∈ L.legs f) a b

theorem rod_sq_le (L : Labeling C sites stars) {a b : Vertex sites stars}
    (h : L.incidence a b) : sqDist (L.point a) (L.point b) ≤ ρ ^ 2 := by
  apply DiskCovering.Geometry.Rod.OwnerFaceRod.bound L.point sqDist sqDist_swap (r := ρ ^ 2) ?_ ?_ h
  · intro i v hv
    rcases hv with hv | hv
    · simpa only [point,hv] using ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (L.anchorIndex i)).1
    · simpa only [point,hv] using ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (L.anchorIndex i)).2
  · intro f v hv
    exact cell_distance_le C.cover (L.star_cell hv)

end Labeling
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
