module

public import DiskCovering.N30.Lower.Classification.Quadrilateral.Joined
public import DiskCovering.N30.Lower.Classification.FourStar.Patch

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.Quadrilateral
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification.FourStar DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "C" => M.diagram.center

/-- Two adjacent four-valent interior sites would put two original sites
strictly inside a single four-edge replacement region. -/
theorem no_adjacent_four {x y : Fin M.diagram.m} (xi : x∈M.diagram.interiorSites) (yi : y∈M.diagram.interiorSites)
    (dx : (neighbors C x).card=4) (dy : (neighbors C y).card=4) :
    ¬VoronoiAdjacent C x y:=by
  intro xy
  obtain ⟨A,zero⟩:=exists_ring_from D (mem_interiorSites.mp xi) dx xy
  let a:=A.p 1;let b:=A.p 2;let c:=A.p 3
  have inject (i j : Fin 4) (h : i≠j) : A.p i≠A.p j:=A.inj.ne h
  have xa:=A.neighbor 1;have xb:=A.neighbor 2;have xc:=A.neighbor 3
  have f0 : ({x,y,a}:Finset (Fin M.diagram.m))∈voronoiFaces C:=by rw [←zero];exact A.face_mem 0
  have f1 : ({x,a,b}:Finset (Fin M.diagram.m))∈voronoiFaces C:=A.face_mem 1
  have f2 : ({x,b,c}:Finset (Fin M.diagram.m))∈voronoiFaces C:=A.face_mem 2
  have f3 : ({x,c,y}:Finset (Fin M.diagram.m))∈voronoiFaces C:=by rw [←zero];exact A.face_mem 3
  have ya : y≠a:=zero ▸ inject 0 1 (by decide)
  have yc : y≠c:=zero ▸ inject 0 3 (by decide)
  have ay : VoronoiAdjacent C y a:=face_edge M.diagram.normalizedCover ⟨_,f0⟩ ya (by simp) (by simp)
  have cy : VoronoiAdjacent C y c:=face_edge M.diagram.normalizedCover ⟨_,f3⟩ yc (by simp) (by simp)
  have ac : a≠c:=inject 1 3 (by decide)
  have cycle (u v w : Fin M.diagram.m) : ({u, v, w} : Finset _) = {v, w, u} := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨d,yd,dx',da,dc,no,fa,fc⟩:=exists_fourth_neighbor_faces M.diagram.normalizedCover
    M.diagram.prepared.private_points (mem_interiorSites.mp yi) dy xy.symm ay cy xa.1 xc.1 ac
    (by rw [Finset.insert_comm y x]; exact f0)
    (by rw [cycle y x c]; exact f3)
  have ab : VoronoiAdjacent C a b:=face_edge M.diagram.normalizedCover ⟨_,f1⟩ (inject 1 2 (by decide)) (by simp) (by simp)
  have bc : VoronoiAdjacent C b c:=face_edge M.diagram.normalizedCover ⟨_,f2⟩ (inject 2 3 (by decide)) (by simp) (by simp)
  have cd : VoronoiAdjacent C c d:=face_edge M.diagram.normalizedCover ⟨_,fc⟩ dc.symm (by simp) (by simp)
  have ad : VoronoiAdjacent C d a:=face_edge M.diagram.normalizedCover ⟨_,fa⟩ da (by simp) (by simp)
  have p0 : 0<orient (C x) (C y) (C a):=by rw [←zero];exact A.positive 0
  have p1 : 0<orient (C x) (C a) (C b):=A.positive 1
  have p2 : 0<orient (C x) (C b) (C c):=A.positive 2
  have p3 : 0<orient (C x) (C c) (C y):=by rw [←zero];exact A.positive 3
  have rot {p q r : Point} (h : 0<orient p q r) : 0<orient q r p:=by rwa [orient_rotate]
  have d0:=orient_other_face M.diagram.normalizedCover ya xy.1.symm xa.1.symm yd.1 da.symm dx'.symm
    (by rw [←cycle x y a]; exact f0) fa (rot p0)
  have d1:=orient_other_face M.diagram.normalizedCover yc.symm xc.1.symm xy.1.symm dc.symm yd.1 dx'.symm
    (by rw [←cycle x c y]; exact f3)
    (by rw [Finset.insert_comm c y]; exact fc) (rot p3)
  exact xy.1 (joined M ab bc cd ad ac (fun h=>no (h ▸ xb)) xa.1 xb.1 xc.1 dx'.symm
    ya (zero ▸ inject 0 2 (by decide)) yc yd.1 (rot p1) (rot p2) (rot p3) (rot p0) d0 d1)

end
end DiskCovering.N30.Lower.Classification.Quadrilateral
