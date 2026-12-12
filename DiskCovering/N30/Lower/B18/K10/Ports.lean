module

public import DiskCovering.N30.Lower.B17.DeepGeometry.DeepGraph
public import DiskCovering.N30.Lower.B18.TwoEarsShape
public import DiskCovering.N30.Lower.B18.K10.Core
public import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars
public import DiskCovering.Geometry.Rod.InducedTriangleIncidence

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenPorts
open Root (radius_lt_upperRadius)
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B17.DeepGeometry.DeepGraph
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

/-- Deep connectivity follows from excluding every original short three-edge shell cut.
The whole-block equality transports central face membership in both directions. -/
theorem connected_of_whole (upper : M.diagram.B≤18) (cap : B17.Cuts.CutGeometry.ShortCapacity M.diagram)
    (whole : originalBlock M.root=Q M.diagram) (big : 3≤(originalBlock M.root).card) : DeepConnected M:=by
  intro A sub hA next
  obtain ⟨x,ax⟩:=hA
  obtain ⟨f,xf,cf⟩:=incident_deep D (sub ax)
  have deep : deepSites M.diagram.center⊆originalBlock M.root:=fun z hz=>whole.symm ▸ (Finset.mem_sdiff.mp hz).1
  apply Finset.Subset.antisymm sub
  intro y dy
  obtain ⟨g,yg,cg⟩:=incident_deep D dy
  have h:=DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation.all_faces M.diagram.normalizedCover M.root M.deep deep big (region D A)
    (fun u cu v cv i j ij iu ju iv jv=>propagate D upper cap (M.diagram.rho_lt.trans radius_lt_upperRadius) A sub next (whole ▸ cu) (whole ▸ cv) ij iu ju iv jv)
    f g (whole.symm ▸ cf) (whole.symm ▸ cg) (Or.inl ⟨x,ax,xf⟩)
  rcases h with ⟨a,aa,ag⟩|⟨W,b,mb,tb,gc⟩
  · by_cases e : a=y
    · exact e ▸ aa
    · exact next a aa y dy (Classification.ShortCaps.original_pair D e ag yg)
  · exact (W.excludes gc yg dy).elim

/-- B18 pays the same short-cut account for every ear placement, using the original
owner cycle. The adjacency assertion below is stronger than intersection of the disks. -/
theorem connected (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q D) :
    DeepConnected M :=
  connected_of_whole M hb.le
    (B17.Cuts.CutPrices.full M hm.le (Or.inr hb) (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1)
    whole (by have h := M.block_size; omega)

theorem common_count (x y : Fin M.diagram.m) (xi : x∈interiorSites M.diagram.center)
    (edge : VoronoiAdjacent M.diagram.center x y) :
    (neighbors M.diagram.center x∩neighbors M.diagram.center y).card=2 := by
  let e:=Function.Embedding.refl (Fin M.diagram.m)
  have eq:=DiskCovering.Geometry.Rod.InducedTriangleIncidence.common_neighbors_card M.diagram.normalizedCover M.diagram.prepared.private_points
    Finset.univ e (by ext z; simp [e]) (a:=x) (b:=y) edge
  have same : neighbors M.diagram.center x∩neighbors M.diagram.center y=Finset.univ.filter
      (fun j=>VoronoiAdjacent M.diagram.center (e x) (e j) ∧ VoronoiAdjacent M.diagram.center (e y) (e j)) := by
    ext j
    simp [mem_neighbors,e]
  have all : pairFaces M.diagram.center Finset.univ x y=Finset.univ.filter
      (fun f : M.diagram.Face=>x∈f.val ∧ y∈f.val) := by
    ext f
    simp [mem_pairFaces]
  rw [same,eq]
  change (pairFaces M.diagram.center Finset.univ x y).card=2
  rw [all]
  exact interior_pair_faces_card M.diagram.normalizedCover (mem_interiorSites.mp xi) edge

/-- At both ends of the deep edge the opposite shell vertices are genuine, different
original sites. No other site is adjacent to both ends. Each displayed triangle belongs
to the original physical Voronoi face set. -/
theorem physical_ports (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q D)
    {x y : Fin M.diagram.m} (distinct : x≠y) (pair : deepSites M.diagram.center={x,y}) :
    VoronoiAdjacent M.diagram.center x y ∧
    ∃ p q : Fin M.diagram.m, p≠q ∧ p∈shellSites M.diagram.center ∧ q∈shellSites M.diagram.center ∧
      neighbors M.diagram.center x ∩ neighbors M.diagram.center y = {p,q} ∧
      ({x,y,p}:Finset _)∈voronoiFaces M.diagram.center ∧
      ({x,y,q}:Finset _)∈voronoiFaces M.diagram.center ∧ (DiskCovering.N30.Lower.B18.TwoEars.bothDeep D x y).card=2 := by
  have edge := two_adjacent M (connected M hm hb whole) distinct pair
  have dx : x∈deepSites M.diagram.center := by rw [pair]; simp
  have count := common_count M x y (Finset.mem_sdiff.mp dx).1 edge
  obtain ⟨p,q,ne,ends⟩ := Finset.card_eq_two.mp count
  have face (z : Fin M.diagram.m) (hz : z∈neighbors M.diagram.center x ∩ neighbors M.diagram.center y) :
      z∈shellSites M.diagram.center ∧ ({x,y,z}:Finset _)∈voronoiFaces M.diagram.center := by
    obtain ⟨xz,yz⟩ := Finset.mem_inter.mp hz
    have ax := mem_neighbors.mp xz
    have ay := mem_neighbors.mp yz
    have inside := deep_neighbor_interior (Finset.mem_sdiff.mp dx).1 (Finset.mem_sdiff.mp dx).2 ax
    have sh : z∈shellSites M.diagram.center := by
      by_contra no
      have deep : z∈deepSites M.diagram.center := Finset.mem_sdiff.mpr ⟨inside,no⟩
      rw [pair,Finset.mem_insert,Finset.mem_singleton] at deep
      exact deep.elim ax.1.symm ay.1.symm
    exact ⟨sh,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
      M.diagram.normalizedCover M.diagram.prepared.private_points edge ay ax.symm⟩
  have left := face p (by rw [ends]; simp)
  have right := face q (by rw [ends]; simp)
  exact ⟨edge,p,q,ne,left.1,right.1,ends,left.2,right.2,
    (DiskCovering.N30.Lower.B18.TwoEars.both_card D distinct pair).trans (ite_eq_left edge)⟩

/-- Every original ten-shell disk has one of the sorted integer fan sizes
1 ≤ a ≤ b, a+b+u=8, apart from the excluded adjacent double four. Here u
counts the genuine pure-shell triangles of this same diagram. -/
theorem degree_census (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (P : Data M.diagram.center (originalBlock M.root)) (whole : originalBlock M.root=Q D) (ten : P.size=10)
    {x y : Fin M.diagram.m} (distinct : x≠y) (pair : deepSites M.diagram.center={x,y}) :
    ∃ a b : ℕ, 1≤a ∧ a≤b ∧ 2≤b ∧ a+b+(shellTriangles D).card=8 ∧
      (((neighbors M.diagram.center x).card = a+3 ∧ (neighbors M.diagram.center y).card = b+3) ∨
       ((neighbors M.diagram.center y).card = a+3 ∧ (neighbors M.diagram.center x).card = b+3)) := by
  have edge := two_adjacent M (connected M hm hb whole) distinct pair
  have dx : x∈deepSites M.diagram.center := by rw [pair]; simp
  have dy : y∈deepSites M.diagram.center := by rw [pair]; simp
  have xi := (Finset.mem_sdiff.mp dx).1
  have yi := (Finset.mem_sdiff.mp dy).1
  have x4 := interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points x (mem_interiorSites.mp xi)
  have y4 := interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points y (mem_interiorSites.mp yi)
  have census := DiskCovering.N30.Lower.B18.TwoEars.ten_degree_census M P hm hb whole ten distinct pair
  rw [ite_eq_left edge] at census
  have higher : 5≤(neighbors M.diagram.center x).card ∨ 5≤(neighbors M.diagram.center y).card := by
    by_contra! low
    exact Classification.Quadrilateral.no_adjacent_four M xi yi (by omega) (by omega) edge
  let X := (neighbors M.diagram.center x).card
  let Y := (neighbors M.diagram.center y).card
  by_cases h : X≤Y
  · refine ⟨X-3,Y-3,?_,?_,?_,?_,Or.inl ⟨?_,?_⟩⟩ <;> dsimp [X,Y] at * <;> omega
  · refine ⟨Y-3,X-3,?_,?_,?_,?_,Or.inr ⟨?_,?_⟩⟩ <;> dsimp [X,Y] at * <;> omega

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenPorts
