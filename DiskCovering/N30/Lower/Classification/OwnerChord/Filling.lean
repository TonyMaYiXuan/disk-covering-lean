module

public import DiskCovering.N30.Lower.Classification.ShortCapsChordCharge

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerChord
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {i : Fin D.B} {k : ℕ}
variable (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k)))

def chain : Edge D.center→ZMod 2:=arcChain D i k+atom (edgeOfAdjacent edge)

theorem closed : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (chain D edge)=0 := by
  rw [chain,map_add,arc_incidence,incidence_atom]
  funext v
  change (_+_)+(_+_)=(0:ZMod 2)
  exact zmodTwo_add_self _

def weights : D.Face→ZMod 2:=Classical.choose
  (existsUnique_actual_filling D.normalizedCover (chain D edge) (closed D edge)).exists

theorem coefficients (e : Edge D.center) : edgeCoefficient (weights D edge) e=chain D edge e:=
  edgeCoefficient_of_filling _ _ (Classical.choose_spec
    (existsUnique_actual_filling D.normalizedCover (chain D edge) (closed D edge)).exists) e

def Internal := ∀ t : Fin D.B,outerRod D t≠edgeOfAdjacent edge
abbrev cap := selected D (weights D edge)
abbrev rim := selectedRim D (weights D edge)

theorem arc_mem (inside : Internal D edge) (hk : k≤D.B) (t : Fin D.B) (ht : t∈steps D i k) :
    outerPair D t∈rim D edge := by
  apply boundary_mem_selected
  rw [coefficients]
  change arcChain D i k (outerRod D t)+atom (edgeOfAdjacent edge) (outerRod D t)=1
  rw [arc_value D i hk]
  simp [atom,inside t,(outerRod_injective D).eq_iff,ht]

theorem support (hk : k≤D.B) {a b : Fin D.m} (hit : (a,b)∈rim D edge) :
    (∃ t∈steps D i k,(a,b)=outerPair D t) ∨
    (a,b)=(D.boundary.owner i,D.boundary.owner (path D i k)) ∨
    (a,b)=(D.boundary.owner (path D i k),D.boundary.owner i) := by
  obtain ⟨e,non⟩:=selected_rim_nonzero D (weights D edge) hit
  by_cases eq : edgeOfAdjacent e=edgeOfAdjacent edge
  · exact Or.inr (unordered_pair D e.1 (congrArg Subtype.val eq))
  rw [coefficients] at non
  change arcChain D i k _+atom (edgeOfAdjacent edge) _≠0 at non
  simp only [atom,ite_eq_right eq,add_zero] at non
  rw [arc_value D i hk] at non
  obtain ⟨t,ht,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero non
  have same : edgeOfAdjacent e=outerRod D t:=by by_contra no;exact ne (ite_eq_right no)
  rcases unordered_pair D e.1 (congrArg Subtype.val same) with yes|rev
  · exact Or.inl ⟨t,ht,yes⟩
  · obtain ⟨f,_,df⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hit).1
    have reversed : (outerPair D t).swap ∈ directedEdges (positiveTriangle f) := by
      change (D.boundary.owner (D.boundary.next t), D.boundary.owner t) ∈ _
      rw [← rev]
      exact df
    exact ((Finset.mem_filter.mp (all_outer D t)).2
      (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, reversed⟩)).elim

theorem integrated (inside : Internal D edge) (hk : k≤D.B)
    (wt : Fin D.m×Fin D.m→ℝ) (antisym : ∀ a b,wt (a,b)+wt (b,a)=0) :
    (∑ f∈cap D edge,∑ e∈directedEdges (positiveTriangle f),wt e)=
    (∑ t∈steps D i k,wt (outerPair D t))-wt (D.boundary.owner i,D.boundary.owner (path D i k)) := by
  let a:=D.boundary.owner i
  let b:=D.boundary.owner (path D i k)
  let g:=fun u : Fin D.m=>if u=b then wt (a,b) else 0
  have ga : g a=0:=ite_eq_right edge.1
  have gb : g b=wt (a,b):=ite_eq_left rfl
  let v:=fun s : Fin D.m×Fin D.m=>wt s+(g s.1-g s.2)
  have zero : v (a,b)=0:=by dsimp only [v];rw [ga,gb];ring
  have anti (x y : Fin D.m) : v (x,y)+v (y,x)=0:=by dsimp only [v];linarith only [antisym x y]
  let I:=(steps D i k).image (outerPair D)
  have incl : I⊆rim D edge:=by
    intro s hs;obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hs
    exact arc_mem D edge inside hk t ht
  have diff (s : Fin D.m×Fin D.m) (inRim : s∈rim D edge) (missing : s∉I) : v s=0:=by
    obtain ⟨x,y⟩:=s
    rcases support D edge hk inRim with ⟨t,ht,eq⟩|eq|eq
    · exact (missing (Finset.mem_image.mpr ⟨t,ht,eq.symm⟩)).elim
    · rw [eq];exact zero
    · rw [eq];change v (b,a)=0;linarith only [anti a b,zero]
  have st := sum_faces_eq_boundary (cap D edge) (fun f=>directedEdges (positiveTriangle f)) v
    (fun f _ h _ e hf hh=>directed_edge_unique D.normalizedCover f h e hf hh) (fun e _=>anti e.1 e.2)
  change _=∑ e∈rim D edge,v e at st
  rw [←Finset.sum_subset incl diff,Finset.sum_image (outerPair_injective D).injOn] at st
  have faceSum (f : D.Face) : (∑ e∈directedEdges (positiveTriangle f),v e)=
      ∑ e∈directedEdges (positiveTriangle f),wt e:=by
    simp only [v,Finset.sum_add_distrib,face_potential D f g,add_zero]
  simp_rw [faceSum] at st
  simp only [v,Finset.sum_add_distrib,arc_potential D hk g] at st
  change _=(∑ t∈steps D i k,wt (outerPair D t))+(g a-g b) at st
  rw [ga,gb] at st
  linarith only [st]

end
end DiskCovering.N30.Lower.Classification.OwnerChord
