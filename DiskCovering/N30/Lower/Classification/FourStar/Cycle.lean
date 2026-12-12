module

public import DiskCovering.N30.Lower.Classification.OwnerTriangle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.FourStar
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
open scoped Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure Ring (z : Fin D.m) where
  p : Fin 4 → Fin D.m
  inj : Function.Injective p
  neighbor : ∀ i, VoronoiAdjacent D.center z (p i)
  face_mem : ∀ i, ({z,p i,p (i+1)} : Finset _)∈voronoiFaces D.center
  positive : ∀ i, 0<orient (D.center z) (D.center (p i)) (D.center (p (i+1)))

theorem across {z a b k : Fin D.m}
    (za : z≠a) (zb : z≠b) (zk : z≠k) (ab : a≠b) (ak : a≠k) (bk : b≠k)
    (one : ({z,a,b}:Finset _)∈voronoiFaces D.center) (two : ({z,b,k}:Finset _)∈voronoiFaces D.center)
    (hp : 0<orient (D.center z) (D.center a) (D.center b)) :
    0<orient (D.center z) (D.center b) (D.center k) := by
  have reorder : ({b, z, a} : Finset (Fin D.m)) = {z, a, b} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h:=orient_other_face D.normalizedCover (u:=b) (v:=z) (a:=a) (b:=k)
    zb.symm ab.symm za bk zk ak (by rw [reorder]; exact one)
    (by simpa only [Finset.insert_comm] using two)
    (by convert hp using 1; dsimp [orient, cross, vsub]; ring)
  exact h

theorem exists_ring_from {z y : Fin D.m} (hi : z∉unitBoundaryCells D.center)
    (deg : (neighbors D.center z).card=4) (zy : VoronoiAdjacent D.center z y) :
    ∃ C : Ring D z,C.p 0=y := by
  obtain ⟨f,hf⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.outgoing_face D.normalizedCover hi ⟨y,zy⟩
  obtain ⟨a,af,zf,yf,_,ya,za,opos⟩:=directed_edge_owners D.normalizedCover f hf
  have FA:=f.eq_three_members zy.1 za ya zf yf af
  obtain ⟨g,gf,zg,yg⟩:=interior_edge_second_face D.normalizedCover hi f zf yf zy.1
  obtain ⟨b,bg,bz,byt⟩:=face_exists_third_label g z y
  have FB:=g.eq_three_members zy.1 bz.symm byt.symm zg yg bg
  have ab : a≠b:=by intro h; exact gf (Subtype.ext (FB.trans (h ▸ FA.symm)))
  have adjA:=face_edge D.normalizedCover f za zf af
  have adjB:=face_edge D.normalizedCover g bz.symm zg bg
  have memA : ({z,y,a}:Finset _)∈voronoiFaces D.center:=FA ▸ f.property
  have memB : ({z,y,b}:Finset _)∈voronoiFaces D.center:=FB ▸ g.property
  obtain ⟨k,adjK,ky,ka,kb,_,A,B⟩:=exists_fourth_neighbor_faces D.normalizedCover D.prepared.private_points
    hi deg zy adjA adjB ya byt.symm ab memA memB
  let p : Fin 4→Fin D.m:=![y,a,k,b]
  have mem0:=memA
  have mem1:=A
  have mem2 : ({z,k,b}:Finset _)∈voronoiFaces D.center:=by simpa only [Finset.pair_comm] using B
  have mem3 : ({z,b,y}:Finset _)∈voronoiFaces D.center:=by simpa only [Finset.pair_comm] using memB
  have pos1:=across D zy.1 za adjK.1 ya ky.symm ka.symm mem0 mem1 opos
  have pos2:=across D za adjK.1 bz.symm ka.symm ab kb mem1 mem2 pos1
  have pos3:=across D adjK.1 bz.symm zy.1 kb ky byt mem2 mem3 pos2
  refine ⟨⟨p,?_,?_,?_,?_⟩,rfl⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; change _=_ at h; simp_all [p])
  · intro i; fin_cases i <;> first | exact zy | exact adjA | exact adjK | exact adjB
  · intro i; fin_cases i <;> first | exact mem0 | exact mem1 | exact mem2 | exact mem3
  · intro i; fin_cases i <;> first | exact opos | exact pos1 | exact pos2 | exact pos3

theorem exists_ring {z : Fin D.m} (hi : z∉unitBoundaryCells D.center) (deg : (neighbors D.center z).card=4) :
    Nonempty (Ring D z) := by
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<(neighbors D.center z).card by omega)
  obtain ⟨C,_⟩:=exists_ring_from D hi deg (mem_neighbors.mp hy)
  exact ⟨C⟩

end
end DiskCovering.N30.Lower.Classification.FourStar
