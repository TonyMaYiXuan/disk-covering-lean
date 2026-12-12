module

public import DiskCovering.N30.Lower.B17.Cuts.CutGeometry
public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Budget
public import DiskCovering.N30.Lower.Classification.OwnerAreaBudget

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Cuts.CutOwners
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi
open Classification.ShortSeparator (path)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open Classification.BoundaryFacePrices
open Classification.ShortCaps hiding capFaces capChain coefficients cap_edge outsideFaces outside_flux remaining_turn
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
structure Tag where
  x : ↑(layer D (Q D) 1)
  i : Fin D.B
  link : Ear D x.val i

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
    simp only [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary] at nj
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

open B16.StarFaceGeometry
open Classification.ShortSeparator (point)
def unit : ℝ:=2*upperRadius^2

theorem tag_price (T : Tag D) (hU : D.rho<upperRadius) :
    unit*9.25*(edgeTurn D T.i+edgeTurn D (N D T.i))+
      faceFlux D T.x.val+faceFlux D (face D T.i) ≤ edgeCross D T.i+edgeCross D (N D T.i)+2*(unit*1.83):=by
  let j:=T.i;let l:=N D j;let k:=N D l
  let t:=edgeTurn D j+edgeTurn D l
  let C:=cross (D.center (O D j)) (D.center (O D k))
  have cover:=Classification.OwnerTriangle.chord D j hU T.x.val T.link.endpoints.1 T.link.endpoints.2
  change 0≤t ∧ t≤(Classification.OwnerTriangle.width:ℝ) ∧ (Classification.OwnerTriangle.chordRate:ℝ)*t≤C at cover
  have amt : 0≤unit*9.25-(Classification.OwnerTriangle.chordRate:ℝ):=by norm_num [unit,Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width,upperRadius,upperRadiusQ]
  have check : (unit*9.25-(Classification.OwnerTriangle.chordRate:ℝ))*(Classification.OwnerTriangle.width:ℝ)+(Classification.AngleSupport.charge:ℝ)≤2*(unit*1.83):=by
    norm_num [unit,Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width,upperRadiusQ,upperRadius,Classification.AngleSupport.charge]
  have fee:=Classification.ShortCaps.face_charge_le D hU T.x.val
  have cap:=ear_identity D T.link
  have original :=Classification.OwnerAreaBudget.face_flux_eq D (face D j)
  have scale : faceFlux D (face D j)=unit*area (face D j) upperRadius:=by
    rw [show faceFlux D (face D j)=_ from original];unfold area unit
    field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne',show upperRadius≠0 by norm_num [upperRadius,upperRadiusQ]]
  rw [scale]
  change unit*9.25*t+faceFlux D T.x.val+unit*area (face D j) upperRadius≤edgeCross D j+edgeCross D l+2*(unit*1.83)
  change faceFlux D T.x.val≤(Classification.AngleSupport.charge:ℝ) at fee
  change unit*area (face D j) upperRadius=edgeCross D j+edgeCross D l-C at cap
  linarith only [fee,cap,check,cover.2.2,mul_le_mul_of_nonneg_left cover.2.1 amt]

theorem allocated_budget (F : Fin D.B→D.Face) (inj : Function.Injective F) {a : Fin D.B} {k l : ℕ} (P : Classification.ThreeEdge.Cut D a (path D a k))
    (ht : k+l=D.B) (hk : 0<k) (less : k<D.B) (short : k≤9) (hU : D.rho<upperRadius)
    (loc : ∀ j,j∉steps D a k → F j∈Classification.ThreeEdge.outsideFaces D P)
    (paid : let E:=(Finset.univ : Finset (Fin D.B))\steps D a k
      (∑j∈E,(unit*9.25*edgeTurn D j+faceFlux D (F j)-edgeCross D j))≤(E.card:ℝ)*(unit*1.83)) :
    unit*9.25*(2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value (point D a 0) (point D a k))+
      cross (point D a 0) (D.center P.p)+cross (D.center P.p) (D.center P.s)+cross (D.center P.s) (point D a k)≤
    (l:ℝ)*(unit*1.83)+(((Classification.ThreeEdge.outsideFaces D P).card-l:ℕ):ℝ)*(Classification.AngleSupport.charge:ℝ):=by
  let E:=(Finset.univ : Finset (Fin D.B))\steps D a k
  let V:=Classification.ThreeEdge.outsideFaces D P
  let I:=E.image F
  let ix:=fun j : Fin l=>path D a (k+j.val)
  have cnt : E.card=l:=by dsimp only [E]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), steps_card D a less.le, Finset.card_univ, Fintype.card_fin];omega
  have unique:=path_injOn D a (k:=D.B) le_rfl
  have ij : Function.Injective ix:=by
    intro i j eq
    have same:=unique (Finset.mem_range.mpr (by have :=i.isLt;omega : k+i.val<D.B)) (Finset.mem_range.mpr (by have :=j.isLt;omega : k+j.val<D.B)) eq
    exact Fin.ext (by omega)
  have allix : Finset.univ.image ix=E:=by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
      apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,?_⟩
      intro hit;obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp hit
      have j0:=Finset.mem_range.mp hj
      have same:=unique (Finset.mem_range.mpr (by omega : j<D.B)) (Finset.mem_range.mpr (by have :=i.isLt;omega : k+i.val<D.B)) eq
      omega
    · rw [cnt,Finset.card_image_of_injective _ ij,Finset.card_univ,Fintype.card_fin]
  have sub : I⊆V:=by
    intro f hf;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hf
    exact loc j (Finset.mem_sdiff.mp hj).2
  have card : (V\I).card=V.card-l:=by rw [Finset.card_sdiff_of_subset sub]; dsimp only [I]; rw [Finset.card_image_of_injective _ inj, cnt]
  have turn : (∑ j∈E,edgeTurn D j)=arcTurn D a k l:=by
    rw [←allix,Finset.sum_image ij.injOn]
    dsimp only [ix];rw [Fin.sum_univ_eq_sum_range (fun j=>edgeTurn D (path D a (k+j))) l]
    simp only [arcTurn,edgeTurn,point,path_step]
  have area : (∑ j∈E,edgeCross D j)=arcCross D a k l:=by
    rw [←allix,Finset.sum_image ij.injOn]
    dsimp only [ix];rw [Fin.sum_univ_eq_sum_range (fun j=>edgeCross D (path D a (k+j))) l]
    simp only [arcCross,edgeCross,point,path_step]
  have pay:=paid
  change (∑j∈E,(unit*9.25*edgeTurn D j+faceFlux D (F j)-edgeCross D j))≤(E.card:ℝ)*(unit*1.83) at pay
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,turn,Classification.ThreeEdge.remaining_turn D ht short P.toChain hU,area,cnt] at pay
  have flow:=Classification.ThreeEdge.outside_flux D ht hk less P
  have partition:=Finset.sum_sdiff sub (f:=faceFlux D)
  change (∑f∈V\I,faceFlux D f)+(∑f∈E.image F,faceFlux D f)=∑f∈V,faceFlux D f at partition
  rw [Finset.sum_image inj.injOn] at partition
  have bound:=Finset.sum_le_sum (s:=V\I) (fun f _=>Classification.ShortCaps.face_charge_le D hU f)
  simp only [Finset.sum_const,nsmul_eq_mul,card] at bound
  change (∑ f∈V\I,faceFlux D f)≤((V.card-l:ℕ):ℝ)*(Classification.AngleSupport.charge:ℝ) at bound
  dsimp only [V] at partition bound
  linarith only [pay,flow,partition,bound]

end
end DiskCovering.N30.Lower.B17.Cuts.CutOwners
