module

public import DiskCovering.N30.Lower.B17.Mothers.OneEarFaces
public import DiskCovering.N30.Lower.Classification.ThreeEdge.ThreeSites

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Separator
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi
open Classification.ShortSeparator (path)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open Classification.BoundaryFacePrices
open Classification.ShortCaps hiding capFaces capChain coefficients cap_edge outsideFaces outside_flux remaining_turn
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {span : MixedSpan D} (A : Mothers.OneEar.Cut D span)

structure Tag where
  x : B18.TwoEars.Subscribers D
  i : Fin D.B
  link : Ear D x.val i

def ofOne : Tag D:=⟨A.x,A.i,A.link⟩

variable (T : Tag D)

theorem tag_indices (j : Fin D.B) (same : face D j=face D T.i) : j=T.i ∨ j=N D T.i:=by
  let i:=T.i;let f:=T.x.val
  let l:=N D i;let k:=N D l
  have mx:=mixed D f T.x.property
  have lab:=boundary_labels D i
  have next:=boundary_labels D l
  have last : O D k∈(face D i).val:=T.link.same ▸ next.2.1
  have tri : (face D i).val={O D i,O D l,O D k}:=(face D i).eq_three_members lab.2.2 T.link.distinct next.2.2 lab.1 lab.2.1 last
  have inF (z : Fin D.B) (mem : O D z∈(face D i).val) (ne : z≠l) : O D z∈f.val:=by
    rw [tri,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with a|b|c
    · exact a.symm ▸ T.link.endpoints.1
    · exact (ne (D.boundary.owner_injective b)).elim
    · exact c.symm ▸ T.link.endpoints.2
  by_cases jl : j=l
  · exact Or.inr jl
  by_cases nj : N D j=l
  · left;change D.boundary.next j=D.boundary.next i at nj
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary] at nj
    exact (finRotate D.boundary.count).injective nj
  obtain ⟨hj,hn,_⟩:=boundary_labels D j
  have h: f=face D j:=common_outer_impossible D j (inF j (same ▸ hj) jl) (inF _ (same ▸ hn) nj) hj hn
  exact (mx ((h.trans same).symm ▸ T.link.pure)).elim
/-- The separating chain uses two genuine interior labels. Its three inner
rods avoid the original OO base of the ear, so the two incident faces have
the same coefficient in the unique filling. -/
theorem tag_side {a : Fin D.B} {k : ℕ} (P : Classification.ThreeEdge.Cut D a (path D a k)) :
    T.x.val∈Classification.ThreeEdge.capFaces D P ↔ face D T.i∈Classification.ThreeEdge.capFaces D P:=by
  let i:=T.i;let f:=T.x.val
  have fg : f≠face D i:=fun h=>mixed D f T.x.property (h.symm ▸ T.link.pure)
  let adj:=original_pair D T.link.distinct T.link.endpoints.1 T.link.endpoints.2
  let E:=edgeOfAdjacent adj
  have last : O D (N D (N D i))∈(face D i).val:=T.link.same ▸ (boundary_labels D (N D i)).2.1
  have te : touch (face D i) E:=Finset.insert_subset_iff.mpr ⟨(boundary_labels D i).1,Finset.singleton_subset_iff.mpr last⟩
  have tf : touch f E:=Finset.insert_subset_iff.mpr ⟨T.link.endpoints.1,Finset.singleton_subset_iff.mpr T.link.endpoints.2⟩
  have off (z : Fin D.B) : E≠outerRod D z:=by
    intro eq;rw [eq] at tf te
    exact fg (common_outer_impossible D z (tf (Finset.mem_insert_self _ _))
      (tf (by simp [outerRod,edgeOfAdjacent])) (te (Finset.mem_insert_self _ _)) (te (by simp [outerRod,edgeOfAdjacent])))
  have inside (z : Fin D.m) (hz : z∈D.interiorSites) : z∉E.val:=by
    simp only [E,edgeOfAdjacent,Finset.mem_insert,Finset.mem_singleton]
    rintro (h|h) <;> exact (Finset.mem_sdiff.mp hz).2 (h ▸ D.boundary.owner_boundary _)
  have noL : E≠edgeOfAdjacent P.left.symm:=fun h=>inside P.p P.p_inside (by rw [h];simp [edgeOfAdjacent])
  have noM : E≠edgeOfAdjacent P.middle.symm:=fun h=>inside P.p P.p_inside (by rw [h];simp [edgeOfAdjacent])
  have noR : E≠edgeOfAdjacent P.right.symm:=fun h=>inside P.s P.s_inside (by rw [h];simp [edgeOfAdjacent])
  have arc : arcChain D a k E=0:=by
    simp only [arcChain,Finset.sum_apply]
    exact Finset.sum_eq_zero (fun j _=>ite_eq_right (off _))
  have zero : edgeCoefficient (Classification.ThreeEdge.coefficients D P) E=0:=by rw [Classification.ThreeEdge.cap_edge];simp [Classification.ThreeEdge.capChain,arc,atom,noL,noM,noR]
  constructor <;> intro inside <;> apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_univ _,?_⟩
  · exact nonzero_across_edge D.normalizedCover _ E zero tf te (Finset.mem_filter.mp inside).2
  · exact nonzero_across_edge D.normalizedCover _ E zero te tf (Finset.mem_filter.mp inside).2

theorem indices (j : Fin D.B) (same : face D j=face D A.i) : j=A.i ∨ j=N D A.i:=tag_indices D (ofOne D A) j same

def selected (j : Fin D.B):D.Face:=if j=A.i then A.x.val else face D j

theorem selected_injective : Function.Injective (selected D A):=by
  intro j k eq
  have fresh (l : Fin D.B) : face D l≠A.x.val:=fun h=>single_no_ear D A.x.property h A.link.pure A.link.linked
  by_cases jc : j=A.i
  · by_cases kc : k=A.i
    · exact jc.trans kc.symm
    · simp only [selected,ite_eq_left jc,ite_eq_right kc] at eq;exact (fresh k eq.symm).elim
  by_cases kc : k=A.i
  · simp only [selected,ite_eq_right jc,ite_eq_left kc] at eq;exact (fresh j eq).elim
  simp only [selected,ite_eq_right jc,ite_eq_right kc] at eq
  by_cases pure : IsOwnerFace D (face D j)
  · have e:=(pure_iff D _).mp pure
    rw [A.original,Finset.mem_singleton] at e
    exact ((indices D A j e).resolve_left jc).trans ((indices D A k (eq.symm.trans e)).resolve_left kc).symm
  exact equal_owner_edge D eq (Finset.not_subset.mp pure)

/-- The separating chain uses two genuine interior labels. Its three inner
rods avoid the original OO base of the ear, so the two incident faces have
the same coefficient in the unique filling. -/
theorem side {a : Fin D.B} {k : ℕ} (P : Classification.ThreeEdge.Cut D a (path D a k)) :
    A.x.val∈Classification.ThreeEdge.capFaces D P ↔ face D A.i∈Classification.ThreeEdge.capFaces D P:=tag_side D (ofOne D A) P

end
end DiskCovering.N30.Lower.B17.Separator
