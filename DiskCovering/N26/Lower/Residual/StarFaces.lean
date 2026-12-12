module

public import DiskCovering.N26.Lower.Residual.StarArea
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
public import DiskCovering.Geometry.CentralPatch.CentralBarrier

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open Geometry.Basic (length_nonneg vsub)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiPositiveStar Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {r : ℝ} {z : Fin n}

theorem neighbor_of_corner (h : NormalizedCover c r) (f : IncidentFace c z)
    (i : Fin 2) : VoronoiAdjacent c z (other f i) :=
  Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge h f.val (other_ne f i).symm f.property (other_mem f i)

theorem deep_neighbor_interior (hz : z∈deepSites c) {a : Fin n} (ha : VoronoiAdjacent c z a) :
    a∉unitBoundaryCells c := by
  intro ho
  obtain ⟨hi,hns⟩ := Finset.mem_sdiff.mp hz
  exact hns (Finset.mem_filter.mpr ⟨hi,a,ho,ha⟩)

/-- The other face shares the two displayed original vertices. Its third vertex
is neither the deep center nor a neighbor of it. -/
structure Across (f : IncidentFace c z) where
  face : VoronoiFace c
  apex : Fin n
  shape : face.val={apex,other f 0,other f 1}
  outside : z∉face.val
  first : apex≠other f 0
  second : apex≠other f 1
  isolated : ¬VoronoiAdjacent c z apex

theorem exists_across (h : NormalizedCover c r) (hp : PrivateWitnesses c r)
    (hz : z∈deepSites c) (f : IncidentFace c z) : Nonempty (Across f) := by
  let a := other f 0
  let b := other f 1
  have ha : a∈f.val.val := other_mem f 0
  have hb : b∈f.val.val := other_mem f 1
  have hab : a≠b := other_distinct f
  have hza : VoronoiAdjacent c z a := neighbor_of_corner h f 0
  have hzb : VoronoiAdjacent c z b := neighbor_of_corner h f 1
  obtain ⟨g,hg,hga,hgb⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face h
    (deep_neighbor_interior hz hza) f.val ha hb hab
  have hout : z∉g.val := by
    intro hzg
    apply hg
    apply Subtype.ext
    exact (face_vertices_of_three h g hza.1 hzb.1 hab hzg hga hgb).trans (face_eq f).symm
  obtain ⟨p,hgp,hpa,hpb⟩ := face_exists_third_label g a b
  refine ⟨⟨g,p,face_vertices_of_three h g hpa hpb hab hgp hga hgb,hout,hpa,hpb,?_⟩⟩
  intro hzp
  exact Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent h hp hza hzb hzp
    (Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge h g hab hga hgb)
    (Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge h g hpa.symm hga hgp)
    (Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge h g hpb.symm hgb hgp)

def partner (h : NormalizedCover c r) (hp : PrivateWitnesses c r)
    (hz : z∈deepSites c) (f : IncidentFace c z) : Across f :=
  Classical.choice (exists_across h hp hz f)

theorem Across.apex_mem {f : IncidentFace c z} (g : Across f) : g.apex∈g.face.val := by
  rw [g.shape]; simp

def Across.incident {f : IncidentFace c z} (g : Across f) : IncidentFace c g.apex := ⟨g.face,g.apex_mem⟩

theorem Across.shared {f : IncidentFace c z} (g : Across f) :
    oppositeLength g.incident=oppositeLength f := by
  have hi := DiskCovering.N26.Lower.Minimality.opposite_sq_of_labels f (other_ne f 0) (other_ne f 1) (other_distinct f) (face_eq f)
  have ho := DiskCovering.N26.Lower.Minimality.opposite_sq_of_labels g.incident g.first.symm g.second.symm (other_distinct f) g.shape
  have h₁ := length_nonneg (vsub (c (other g.incident 0)) (c (other g.incident 1)))
  have h₂ := length_nonneg (vsub (c (other f 0)) (c (other f 1)))
  change 0≤oppositeLength g.incident at h₁
  change 0≤oppositeLength f at h₂
  nlinarith only [hi,ho,h₁,h₂]

theorem Across.recovers {f : IncidentFace c z} (h : NormalizedCover c r) (g : Across f) :
    insert z (g.face.val.filter (VoronoiAdjacent c z))=f.val.val := by
  rw [face_eq f,g.shape]
  simp only [Finset.filter_insert,Finset.filter_singleton,g.isolated,
    neighbor_of_corner h f 0,neighbor_of_corner h f 1,ite_false,ite_true]

/-- Distinct star faces charge distinct partners. Each partner recovers both
endpoints from its *own* original face, by filtering against the actual root's adjacency. -/
theorem partner_injective (h : NormalizedCover c r) (hp : PrivateWitnesses c r) (hz : z∈deepSites c) :
    Function.Injective (fun f : IncidentFace c z => (partner h hp hz f).face) := by
  intro f g he
  change (partner h hp hz f).face = (partner h hp hz g).face at he
  apply Subtype.ext
  apply Subtype.ext
  rw [←(partner h hp hz f).recovers h,←(partner h hp hz g).recovers h,he]

end
end DiskCovering.N26.Lower.Residual.Star
