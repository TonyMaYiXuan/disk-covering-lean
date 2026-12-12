module

public import DiskCovering.N23.Lower.Geometry.SharedEdgeBridge
public import DiskCovering.N23.Lower.Classification.CentralWheel
public import DiskCovering.N23.Lower.Classification.PhysicalBinding

@[expose] public section

/-! A genuine coupled bridge-energy budget on every central rim edge.
Both triangles are the original inside and outside faces of that edge.
The inside third vertex is retained even when it is another shallow site;
only the full-wheel specialization replaces it by the unique deep site. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (shared_edge_energy)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def rimInsideThird (i : Fin D.centralBoundary.size) : Fin D.m :=
  Classical.choose (face_exists_third_label (D.centralBoundary.insideFace i)
    (D.centralBoundary.vertex i)
    (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))

theorem rimInsideThird_spec (i : Fin D.centralBoundary.size) :
    D.rimInsideThird i∈(D.centralBoundary.insideFace i).val ∧
    D.rimInsideThird i≠D.centralBoundary.vertex i ∧
    D.rimInsideThird i≠D.centralBoundary.vertex (finRotate D.centralBoundary.size i) :=
  Classical.choose_spec (face_exists_third_label (D.centralBoundary.insideFace i)
    (D.centralBoundary.vertex i)
    (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))

theorem rimInsideThird_central (i : Fin D.centralBoundary.size) :
    D.rimInsideThird i∈D.centralBlock :=
  D.centralBoundary.inside_subset i (D.rimInsideThird_spec i).1

theorem rim_bridge_energy (i : Fin D.centralBoundary.size) :
    sqDist (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))+
    (max (length (vsub (D.center (D.rimInsideThird i))
      (D.center (D.boundary.owner (D.supportOwner i))))-2*D.rho) 0)^2≤4*D.rho^2 := by
  obtain ⟨_,_,ha,hb,_,_⟩:=directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
  apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.shared_edge_energy D) (D.centralBoundary.insideFace i) (D.centralBoundary.outsideFace i)
  · exact ha
  · exact hb
  · exact (D.rimInsideThird_spec i).1
  · rw [D.support_face_vertices];simp
  · rw [D.support_face_vertices];simp
  · rw [D.support_face_vertices];simp

theorem rim_bridge_energy_sum :
    (∑ i : Fin D.centralBoundary.size,
      (sqDist (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))+
      (max (length (vsub (D.center (D.rimInsideThird i))
        (D.center (D.boundary.owner (D.supportOwner i))))-2*D.rho) 0)^2))≤
      4*(D.centralShell.card : ℝ)*D.rho^2 := by
  have h:=Finset.sum_le_sum (s := Finset.univ) (fun i _=>D.rim_bridge_energy i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    D.centralBoundary_size,mul_assoc,mul_left_comm] using h

theorem wheel_rimInsideThird (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card) (i : Fin D.centralBoundary.size) :
    D.rimInsideThird i=D.centralRoot.val := by
  have h:=(D.rimInsideThird_spec i).1
  rw [D.wheel_insideFace_vertices hz hm] at h
  rcases (show D.rimInsideThird i=D.centralRoot.val ∨
      D.rimInsideThird i=D.centralBoundary.vertex i ∨
      D.rimInsideThird i=D.centralBoundary.vertex (finRotate D.centralBoundary.size i) by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h) with h | h | h
  · exact h
  · exact ((D.rimInsideThird_spec i).2.1 h).elim
  · exact ((D.rimInsideThird_spec i).2.2 h).elim

/-- This is the general full-wheel inequality. It does not assume any
equal angles, equal outer radii, or a centered deep site. -/
theorem wheel_bridge_energy_sum (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card) :
    (∑ i : Fin D.centralBoundary.size,
      (sqDist (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))+
      (max (length (vsub (D.center D.centralRoot.val)
        (D.center (D.boundary.owner (D.supportOwner i))))-2*D.rho) 0)^2))≤
      4*(D.centralShell.card : ℝ)*D.rho^2 := by
  simpa only [D.wheel_rimInsideThird hz hm] using D.rim_bridge_energy_sum

theorem eight_wheel_bridge_energy (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hm : D.rootDegree=8) :
    (∑ i : Fin D.centralBoundary.size,
      (sqDist (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))+
      (max (length (vsub (D.center D.centralRoot.val)
        (D.center (D.boundary.owner (D.supportOwner i))))-2*D.rho) 0)^2))≤32*D.rho^2 := by
  have h:=D.wheel_bridge_energy_sum hz (hm.trans hs.symm)
  simpa only [hs,Nat.cast_ofNat,show (4 : ℝ)*8=32 by norm_num] using h

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
