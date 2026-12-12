module

public import DiskCovering.N28.Lower.B17.OneEar.Budget
public import DiskCovering.N28.Lower.B17.K10.OriginalBodies
public import DiskCovering.N28.Lower.B17.AnnularDeficit
public import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.LowDegree.UnmarkedRing Classification.AnnularReading
open Minimality.TwoSideCapacity (area2)
open Minimality.TwoSideCapacity (value)
open Minimality.OwnerEdgeTax (A)
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open B16.LowDegree.DeepPayment (patch outerArea patch_sum)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

include T in
theorem subset_budget (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius)
    {Y : Finset (VoronoiFace d)} (hy : ∀f∈Y,(Classification.OuterEar.ownerSet f).card≤1) :
    (∑ f∈Y,(Minimality.OwnerEdgeTax.A-value f))<36/25 :=by
  have sub : Y⊆unpaid T h17 hn:=fun f hf=>remaining T h17 one hn (hy f hf)
  have h:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun f=>Minimality.OwnerEdgeTax.A-value f) sub
    (fun f _ _=>sub_nonneg.mpr (Minimality.TwoSideCapacity.face_max hn f))
  exact h.trans_lt (residual T h17 one hn)

private theorem ownerless (f : VoronoiFace d) (h : f∈patch A) : Classification.OuterEar.ownerSet f=∅:=by
  have sub: f.val⊆originalBlock A.root:=(Finset.mem_filter.mp h).2
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun i hi=>by
    obtain ⟨fi,oi⟩:=Finset.mem_inter.mp hi
    exact mem_interiorSites.mp (originalBlock_subset A.root (sub fi)) oi)

private theorem sso (i : Fin A.rim.size) : Classification.OuterEar.ownerSet (A.rim.outsideFace i)={A.rim.support i}:=
  rim_has_one_owner A i

def rimFaces (A : Frame d σ C):=Finset.univ.image A.rim.outsideFace

private theorem separate : Disjoint (patch A) (rimFaces A):=by
  apply Finset.disjoint_left.mpr
  intro f hf outer
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp outer
  have empty:=ownerless _ hf
  rw [sso] at empty
  simp at empty

/-- The seventeen paid exterior faces leave exactly the original central
triangles and the exterior triangle on each actual shell edge. -/
theorem unpaid_eq (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) :
    unpaid T h17 hn=patch A∪rimFaces A :=by
  have sub : patch A∪rimFaces A⊆unpaid T h17 hn:=by
    intro f hf
    apply remaining T h17 one hn
    rcases Finset.mem_union.mp hf with inCore|out
    · rw [ownerless _ inCore]; simp
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp out
      rw [sso]; simp
  symm
  apply Finset.eq_of_subset_of_card_le sub
  have card := (DiskCovering.N28.Lower.B17.AnnularDeficit.patch_account A h17 Q).1
  change (patch A).card + A.rim.size = 20 at card
  have outside : (rimFaces A).card=A.rim.size:=by simp [rimFaces,Finset.card_image_of_injective _ A.rimFace_injective]
  have paid : (Finset.univ.image (face T h17 hn)).card=17:=by
    simp [Finset.card_image_of_injective _ (family T h17 one hn)]
  have all : Fintype.card (VoronoiFace d)=37:=by
    rw [Fintype.card_coe]; have :=Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ]); omega
  have rest:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image (face T h17 hn)))
  change (unpaid T h17 hn).card+_=Finset.univ.card at rest
  rw [paid,Finset.card_univ,all] at rest
  rw [Finset.card_union_of_disjoint separate,outside]
  omega

theorem area_balance (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) :
    (∑ f∈unpaid T h17 hn,(Minimality.OwnerEdgeTax.A-value f))*upperRadius^2=
      20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-(outerArea A+∑i,area (A.rim.outsideFace i)) :=by
  let Y:=unpaid T h17 hn
  have exact_faces:=unpaid_eq T h17 one hn
  have rims : (rimFaces A).card=A.rim.size:=by simp [rimFaces,Finset.card_image_of_injective _ A.rimFace_injective]
  have n:Y.card=20:=by
    change (unpaid T h17 hn).card=20
    rw [exact_faces,Finset.card_union_of_disjoint separate,rims]
    exact (DiskCovering.N28.Lower.B17.AnnularDeficit.patch_account A h17 Q).1
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have scales (f : VoronoiFace d) : value f*upperRadius^2=area f:=by
    change upperRadius⁻¹^2*(area2 f/2)*upperRadius^2=area2 f/2
    field_simp [U.ne']
  have fsum : (∑f∈Y,value f)*upperRadius^2=outerArea A+∑i,area (A.rim.outsideFace i):=by
    rw [Finset.sum_mul]
    simp_rw [scales]
    change (∑f∈unpaid T h17 hn,area f)=_
    rw [exact_faces,Finset.sum_union separate,patch_sum]
    have rimSum : (∑ f ∈ rimFaces A, area f) = ∑ i : Fin A.rim.size, area (A.rim.outsideFace i) :=
      Finset.sum_image (fun i _ j _ eq => A.rimFace_injective eq)
    rw [rimSum]
  change (∑f∈Y,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-value f))*_=_
  rw [Finset.sum_sub_distrib,Finset.sum_const,n,nsmul_eq_mul,sub_mul,fsum]
  norm_num
include T in
/-- Direct payment in the original units for the twenty triangles used by
the nine-shell and ten-shell matrices. -/
theorem twenty (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) :
    (20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-36/25)*upperRadius^2 <
      outerArea A+∑ i : Fin A.rim.size,area (A.rim.outsideFace i) :=by
  have cap:=residual T h17 one hn
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have bound:=mul_lt_mul_of_pos_right cap (sq_pos_of_pos U)
  rw [area_balance T h17 one hn] at bound
  nlinarith only [bound]

include T in
theorem star (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius)
    {z : Fin 28} (hz : z∈deepSites d) :
    B16.LowDegree.DeepPayment.deficit d upperRadius z <36/25*upperRadius^2 :=by
  let Y:=Finset.univ.filter (fun f : VoronoiFace d=>z∈f.val)
  have all (f : VoronoiFace d) (hf : f∈Y) : (Classification.OuterEar.ownerSet f).card≤1 :=by
    have subset: f.val⊆originalBlock A.root:=(Finset.mem_filter.mp (B16.LowDegree.DeepPayment.deep_subset A hz f (Finset.mem_filter.mp hf).2)).2
    have empty : Classification.OuterEar.ownerSet f=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun i hi=>by
      obtain ⟨fi,oi⟩:=Finset.mem_inter.mp hi
      exact mem_interiorSites.mp (originalBlock_subset A.root (subset fi)) oi)
    simp [empty]
  have margin:=subset_budget T h17 one hn all
  have hU : 0<upperRadius :=by norm_num [upperRadius,upperRadiusQ]
  have scale (f : VoronoiFace d) : (Minimality.OwnerEdgeTax.A-value f)*upperRadius^2=
      Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-area f :=by
    change (Geometry.UnitDiskVoronoi.VoronoiStarArea.A-upperRadius⁻¹^2*(area2 f/2))*upperRadius^2=
      Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-area2 f/2
    field_simp [hU.ne']
  have more:=mul_lt_mul_of_pos_right margin (sq_pos_of_pos hU)
  rw [Finset.sum_mul] at more
  simp_rw [scale] at more
  have sub : (∑ f∈Y,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-area f))=B16.LowDegree.DeepPayment.deficit d upperRadius z:=
    Finset.sum_subtype Y (fun f=>by simp [Y]) _
  rwa [sub] at more

include T in
theorem degree (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) {z : Fin 28} (hz : z∈deepSites d) :
    4≤(neighbors d z).card ∧ (neighbors d z).card≤8 :=by
  obtain ⟨hi,hidden⟩:=Finset.mem_sdiff.mp hz
  have interior:=mem_interiorSites.mp hi
  refine ⟨interior_degree_at_least_four A.diagram.normalized hp z interior,?_⟩
  have sub:neighbors d z⊆(interiorSites d).erase z:=by
    intro i hh
    have e:=mem_neighbors.mp hh
    exact Finset.mem_erase.mpr ⟨e.1.symm,deep_neighbor_interior hi hidden e⟩
  have count:=Finset.card_le_card sub
  have total:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h17] at total
  rw [Finset.card_erase_of_mem hi] at count
  by_contra! high
  have cases : (neighbors d z).card=9 ∨ (neighbors d z).card=10:=by omega
  have gain:=B16.LowDegree.DeepPayment.high hn interior (cases.elim Or.inl (fun h=>Or.inr (Or.inl h))) rfl
  have fee : (36/25:ℝ)*upperRadius^2≤B16.LowDegree.DeepPayment.deficit d upperRadius z:=by
    change _ ≤ B16.LowDegree.DeepPayment.deficit d upperRadius z at gain
    rcases cases with eq | eq <;> rw [eq] at gain <;> norm_num [B16.LowDegree.DeepPayment.amount] at gain <;>
      nlinarith only [gain, sq_nonneg upperRadius]
  exact (not_lt_of_ge fee) (star T h17 one hn hz)

end
end DiskCovering.N28.Lower.B17.OneEar
