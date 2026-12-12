module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineGuard
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineOriented
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineOriented

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles
open scoped Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {p x : Fin D.m} (L : PhysicalLeaf D p x)

structure Cell (a b z : Fin D.m) where
  face : D.Face
  labels : face.val={a,b,z}
  oriented : (a,b)∈directedEdges (positiveTriangle face)

theorem turn {f : D.Face} {a b c : Fin D.m} (ab : (a,b)∈directedEdges (positiveTriangle f))
    (cf : c∈f.val) (ca : c≠a) (cb : c≠b) :
    (b,c)∈directedEdges (positiveTriangle f) ∧ (c,a)∈directedEdges (positiveTriangle f):=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f) ab
    (positiveTriangle_vertices f ▸ cf) ca cb

theorem opposite {f g : D.Face} {a b : Fin D.m} (ne : f≠g)
    (ab : (a,b)∈directedEdges (positiveTriangle f)) (ag : a∈g.val) (bg : b∈g.val) :
    (b,a)∈directedEdges (positiveTriangle g):=by
  obtain ⟨_,_,_,_,d,_⟩:=directed_edge_owners D.normalizedCover f ab
  exact ((directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover g) _ _).mpr
    ⟨d,positiveTriangle_vertices g ▸ ag,positiveTriangle_vertices g ▸ bg⟩).resolve_left
    (fun e=>ne (directed_edge_unique D.normalizedCover _ _ _ ab e))

theorem unit {z : Fin D.m} (inside : z∈D.interiorSites) (i : Fin D.B)
    (a : VoronoiAdjacent D.center z (O D i)) (b : VoronoiAdjacent D.center z (O D (N D i))) :
    Nonempty (Cell D (O D i) (O D (N D i)) z) := by
  let B : Bridge D i (path D i 1):=⟨z,inside,a.symm,by rwa [path_step D i 0]⟩
  obtain ⟨f,labels⟩:=one_step_face D B
  have eq : f.val={O D i,O D (N D i),z}:=labels.trans (by show {D.boundary.owner i,D.boundary.owner (path D i 1),z}=_;rw [path_step D i 0];rfl)
  exact ⟨⟨f,eq,DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover D.rho_half i
    f (by rw [eq];simp) (by rw [eq];simp)⟩⟩

include L in
/-- At a surviving interior owner of a three-step pendant fan, the two genuine faces around its
spoke are distinct. Its companion cannot use the parent, or repeat the ordinary SOO face. -/
theorem gap {m a b : Fin D.m} (group : neighbors D.center x={p,a,m,b})
    (xm : VoronoiAdjacent D.center x m) (no : ¬VoronoiAdjacent D.center p m)
    (pm : p≠m) (F : D.Face) (fl : F.val={x,m,b}) :
    ∃g : D.Face,g.val={x,m,a} := by
  have pair:=interior_pair_faces_card D.normalizedCover (Finset.mem_sdiff.mp L.leaf_mem).2 xm
  change (edgeFaces D x m).card=2 at pair
  have mem : F∈edgeFaces D x m:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [fl];simp⟩
  have two:=Finset.card_eq_two.mp pair
  obtain ⟨f,g,fg,e⟩:=two
  obtain ⟨H,hmem,diff⟩ : ∃H∈edgeFaces D x m,H≠F:=by
    rw [e] at mem ⊢
    rcases Finset.mem_insert.mp mem with same|same
    · subst F;exact ⟨g,by simp,fg.symm⟩
    · have h:=Finset.mem_singleton.mp same;subst F;exact ⟨f,by simp,fg⟩
  obtain ⟨hx,hm⟩:=(Finset.mem_filter.mp hmem).2
  obtain ⟨w,wH,wx,wm⟩:=face_exists_third_label H x m
  have wAdj:=original_pair D wx.symm hx wH
  have wIn : w∈({p,a,m,b}:Finset _):=group ▸ mem_neighbors.mpr wAdj
  have shape:=face_vertices_of_three D.normalizedCover H xm.1 wx.symm wm.symm hx hm wH
  rcases Finset.mem_insert.mp wIn with wp|other
  · exact (no (original_pair D pm (wp ▸ wH) hm)).elim
  rcases Finset.mem_insert.mp other with wa|other
  · exact ⟨H,wa ▸ shape⟩
  rcases Finset.mem_insert.mp other with same|other
  · exact (wm same).elim
  · have wb:=Finset.mem_singleton.mp other
    subst w
    exact (diff (Subtype.ext (shape.trans fl.symm))).elim

/-- The two-step edge forces its pure ear on the original outer circle and fixes the
orientation of the mixed face on the opposite side, including in the pendant fan. -/
theorem marked {z : Fin D.m} (inside : z∈D.interiorSites) {i : Fin D.B} {g : D.Face}
    (labels : g.val={O D i,O D (N D (N D i)),z}) (hb : D.B=17) :
    Nonempty (Cell D (O D i) (O D (N D i)) (O D (N D (N D i)))) ∧
    Nonempty (Cell D (O D i) (O D (N D (N D i))) z) := by
  let a:=O D i
  let b:=O D (N D i)
  let c:=O D (N D (N D i))
  have ac : a≠c:=by
    intro eq
    have e : path D i 0=path D i 2:=by rw [path_step D i 1,path_step D i 0];exact D.boundary.owner_injective eq
    have same:=path_injOn D i (k:=3) (by omega) (Finset.mem_range.mpr (by decide : 0<3))
      (Finset.mem_range.mpr (by decide : 2<3)) e
    omega
  have edge:=original_pair D ac (show a∈g.val by rw [labels];simp [a]) (show c∈g.val by rw [labels];simp [c])
  obtain ⟨f,fl⟩:=two_step_ear D (i:=i) (by rw [path_step D i 1,path_step D i 0];exact edge)
  have shape : f.val={a,b,c}:=by rw [path_step D i 1,path_step D i 0] at fl;exact fl
  have dir:=DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover D.rho_half i f
    (show a∈f.val by rw [shape];simp) (show b∈f.val by rw [shape];simp)
  have ca:=(turn D dir (show c∈f.val by rw [shape];simp) ac.symm (boundary_labels D (N D i)).2.2.symm).2
  have zv (j : Fin D.B) : z≠O D j:=fun e=>DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp inside (e ▸ D.boundary.owner_boundary _)
  have ne : f≠g:=by
    intro eq
    have h : z∈f.val:=by rw [eq,labels];simp
    simp [shape,a,b,c,zv] at h
  exact ⟨⟨⟨f,shape,dir⟩⟩,⟨⟨g,labels,opposite D ne ca (by rw [labels];simp) (by rw [labels];simp)⟩⟩⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan
