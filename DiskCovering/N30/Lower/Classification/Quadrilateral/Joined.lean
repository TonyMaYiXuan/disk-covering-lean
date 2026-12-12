module

public import DiskCovering.N30.Lower.Classification.Quadrilateral.Replacement
public import DiskCovering.Geometry.UnitDiskVoronoi.QuadrilateralWinding
public import DiskCovering.Geometry.Circle.QuadrilateralRegion

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.Quadrilateral
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (blend)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Circle.EmptyQuadrilateral DiskCovering.Geometry.Circle.QuadrilateralRegion DiskCovering.Geometry.UnitDiskVoronoi.QuadrilateralWinding DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "C" => M.diagram.center

private theorem separated {a b c d : Fin M.diagram.m} (ab : VoronoiAdjacent C a b) (cd : VoronoiAdjacent C c d)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) :
    ∀s∈Set.Ioo (0:ℝ) 1,∀t∈Set.Ioo (0:ℝ) 1,blend s (C a) (C b)≠blend t (C c) (C d) := by
  obtain ⟨ab,p,pa,pb⟩:=ab
  obtain ⟨cd,q,qc,qd⟩:=cd
  intro s hs t ht
  exact no_crossing_pair_voronoi_adjacencies C M.diagram.normalizedCover.no_four_cocircular
    ab ac ad bc bd cd hs.1 hs.2 ht.1 ht.2 pa pb qc qd

def turn (a b c d z : Fin M.diagram.m) :=
  edgeTurn (C z) (C a) (C b)+edgeTurn (C z) (C b) (C c)+
    edgeTurn (C z) (C c) (C d)+edgeTurn (C z) (C d) (C a)

private theorem interior {a b c d z : Fin M.diagram.m}
    (abc : 0<orient (C a) (C b) (C c)) (acd : 0<orient (C a) (C c) (C d))
    (ab : a≠b) (bc : b≠c) (cd : c≠d) (da : d≠a) (ac : a≠c)
    (za : z≠a) (zb : z≠b) (zc : z≠c) (zd : z≠d) (wind : 0<turn M a b c d z) :
    C z∈strictRegion (C a) (C b) (C c) (C d) := by
  have inside : C z∈region (C a) (C b) (C c) (C d):=by
    by_contra out
    exact wind.ne' (turn_zero_outside abc acd out)
  have nc {u v w : Fin M.diagram.m} (uv : u≠v) (vw : v≠w) (uw : u≠w) :
      orient (C u) (C v) (C w)≠0:=M.diagram.normalizedCover.no_three_collinear u v w uv vw uw
  exact strict_of_region abc acd inside (nc ab zb.symm za.symm) (nc bc zc.symm zb.symm)
    (nc cd zd.symm zc.symm) (nc da za.symm zd.symm) (nc ac zc.symm za.symm)

theorem joined {a b c d x y : Fin M.diagram.m} (ab : VoronoiAdjacent C a b) (bc : VoronoiAdjacent C b c)
    (cd : VoronoiAdjacent C c d) (da : VoronoiAdjacent C d a) (ac : a≠c) (bd : b≠d)
    (xa : x≠a) (xb : x≠b) (xc : x≠c) (xd : x≠d)
    (ya : y≠a) (yb : y≠b) (yc : y≠c) (yd : y≠d)
    (abx : 0<orient (C a) (C b) (C x)) (bcx : 0<orient (C b) (C c) (C x))
    (cyx : 0<orient (C c) (C y) (C x)) (yax : 0<orient (C y) (C a) (C x))
    (ayd : 0<orient (C a) (C y) (C d)) (ycd : 0<orient (C y) (C c) (C d)) : x=y:=by
  have area:=oriented_area_of_joined_fans abx bcx cyx yax ayd ycd
  have tx : 0<turn M a b c d x:=turn_pos_of_joined_fans abx bcx cyx yax ayd ycd
  have rot {p q r : Point} (h : 0<orient p q r) : 0<orient q r p:=by
    rwa [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate]
  have ty0:=turn_pos_of_joined_fans (rot ycd) (rot (rot ayd)) (rot yax) (rot (rot cyx))
    (rot bcx) (rot (rot abx))
  have perm (p q r s z : Fin M.diagram.m) : turn M p q r s z=turn M q r s p z:=by unfold turn;ring
  have ty : 0<turn M a b c d y:=by
    rw [perm a b c d y,perm b c d a y]
    exact ty0
  have nc:=M.diagram.normalizedCover.no_three_collinear
  rcases exists_positive_diagonal area (nc a b c ab.1 bc.1 ac)
      (nc a c d ac cd.1 da.1.symm) (nc a b d ab.1 bd da.1.symm) (nc b c d bc.1 cd.1 bd)
      (separated M ab cd ac da.1.symm bc.1 bd) (separated M bc da bd ab.1.symm cd.1 ac.symm) with one|two
  · exact unique_inside M one.1 one.2 ab bc cd da
      (interior M one.1 one.2 ab.1 bc.1 cd.1 da.1 ac xa xb xc xd tx)
      (interior M one.1 one.2 ab.1 bc.1 cd.1 da.1 ac ya yb yc yd ty)
  · exact unique_inside M two.1 two.2 bc cd da ab
      (interior M two.1 two.2 bc.1 cd.1 da.1 ab.1 bd xb xc xd xa (perm a b c d x ▸ tx))
      (interior M two.1 two.2 bc.1 cd.1 da.1 ab.1 bd yb yc yd ya (perm a b c d y ▸ ty))

end
end DiskCovering.N30.Lower.Classification.Quadrilateral
