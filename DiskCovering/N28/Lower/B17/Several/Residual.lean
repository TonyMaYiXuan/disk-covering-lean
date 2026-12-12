module

public import DiskCovering.N28.Lower.B17.Several.DoubleBudget
public import DiskCovering.N28.Lower.B17.OneEar.Degrees
public import DiskCovering.N28.Lower.B17.K10.OriginalBodies

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several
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
theorem residual (h17 : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius)
    (many : 2≤Fintype.card (OwnerFace d)) : deficit h17 a hn<47/100 :=(Double.any_two h17 a hn many).choose_spec.2

theorem subset_budget (h17 : C.count=17) (hn : NormalizedCover d upperRadius)
    (many : 2≤Fintype.card (OwnerFace d)) {Y : Finset (VoronoiFace d)} (hy : ∀f∈Y,(Classification.OuterEar.ownerSet f).card≤1) :
    (∑ f∈Y,(Minimality.OwnerEdgeTax.A-value f))<47/100 :=by
  let a : Fin C.count:=⟨0,C.count_pos⟩
  have sub:Y⊆unpaid h17 a hn:=fun f hf=>remaining h17 a hn (hy f hf)
  have bound:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun f=>Minimality.OwnerEdgeTax.A-value f) sub
    (fun f _ _=>sub_nonneg.mpr (Minimality.TwoSideCapacity.face_max hn f))
  exact bound.trans_lt (residual h17 a hn many)

theorem unpaid_card (h17 : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius) : (unpaid h17 a hn).card=20:=by
  let X:=Finset.univ.image (charge h17 a hn)
  have paid : X.card=17:=by simp [X,Finset.card_image_of_injective _ (charged_injective h17 a hn)]
  have all : Fintype.card (VoronoiFace d)=37:=by
    rw [Fintype.card_coe];have :=Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ]);omega
  have rest:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  change (unpaid h17 a hn).card+X.card=Finset.univ.card at rest
  rw [paid,Finset.card_univ,all] at rest;omega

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

theorem unpaid_eq (h17 : C.count=17) (a : Fin C.count) (Q : originalBlock A.root=interiorSites d) (hn : NormalizedCover d upperRadius) :
    unpaid h17 a hn=patch A∪rimFaces A :=by
  have sub : patch A∪rimFaces A⊆unpaid h17 a hn:=by
    intro f hf
    apply remaining h17 a hn
    rcases Finset.mem_union.mp hf with inCore|out
    · rw [ownerless _ inCore];simp
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp out
      rw [sso];simp
  symm
  apply Finset.eq_of_subset_of_card_le sub
  have card : (patch A).card + A.rim.size = 20 :=
    (DiskCovering.N28.Lower.B17.AnnularDeficit.patch_account A h17 Q).1
  have outside : (rimFaces A).card=A.rim.size:=by simp [rimFaces,Finset.card_image_of_injective _ A.rimFace_injective]
  rw [unpaid_card,Finset.card_union_of_disjoint separate,outside]
  omega

theorem actual_area (h17 : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius)
    (many : 2≤Fintype.card (OwnerFace d)) :
    (20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-47/100)*upperRadius^2 < ∑ f∈unpaid h17 a hn,area f :=by
  have U:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have cash:=residual h17 a hn many
  rw [deficit,Finset.sum_sub_distrib,Finset.sum_const,unpaid_card,nsmul_eq_mul] at cash
  have scales (f : VoronoiFace d) : value f*upperRadius^2=area f:=by
    change upperRadius⁻¹^2*(area2 f/2)*upperRadius^2=area2 f/2
    field_simp [U.ne']
  have gain:=mul_lt_mul_of_pos_right cash (sq_pos_of_pos U)
  change (20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-(∑ f∈unpaid h17 a hn,value f))*upperRadius^2<_ at gain
  rw [sub_mul,Finset.sum_mul] at gain
  simp_rw [scales] at gain
  nlinarith only [gain]

theorem twenty_strong (h17 : C.count=17) (Q : originalBlock A.root=interiorSites d)
    (hn : NormalizedCover d upperRadius) (many : 2≤Fintype.card (OwnerFace d)) :
    (20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-47/100)*upperRadius^2<outerArea A+∑ i : Fin A.rim.size,area (A.rim.outsideFace i) :=by
  let a : Fin C.count:=⟨0,C.count_pos⟩
  have cash:=actual_area h17 a hn many
  rw [unpaid_eq h17 a Q hn,Finset.sum_union separate,patch_sum] at cash
  exact cash.trans_eq (congrArg (outerArea A+·) (Finset.sum_image (fun i _ j _ eq=>A.rimFace_injective eq)))

theorem twenty (h17 : C.count=17) (Q : originalBlock A.root=interiorSites d)
    (hn : NormalizedCover d upperRadius) (many : 2≤Fintype.card (OwnerFace d)) :
    (20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-493/1000)*upperRadius^2<outerArea A+∑ i : Fin A.rim.size,area (A.rim.outsideFace i) :=by
  linarith only [twenty_strong h17 Q hn many,sq_nonneg upperRadius]

include A in
theorem degree (h17 : C.count=17) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (many : 2≤Fintype.card (OwnerFace d)) (hp : PrivateWitnesses d σ) {z : Fin 28} (hz : z∈deepSites d) :
    5≤(neighbors d z).card ∧ (neighbors d z).card≤7 :=by
  let a : Fin C.count:=⟨0,C.count_pos⟩
  let X:=unpaid h17 a hn
  let m:=(neighbors d z).card
  have hi: z∈interiorSites d:=(Finset.mem_sdiff.mp hz).1
  have interior:=mem_interiorSites.mp hi
  have min:=interior_degree_at_least_four A.diagram.normalized hp z interior
  have sub:neighbors d z⊆(interiorSites d).erase z:=fun i hh=>Finset.mem_erase.mpr
    ⟨(mem_neighbors.mp hh).1.symm,deep_neighbor_interior hi (Finset.mem_sdiff.mp hz).2 (mem_neighbors.mp hh)⟩
  have count:=Finset.card_le_card sub
  have total:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h17] at total
  rw [Finset.card_erase_of_mem hi] at count
  by_contra! err
  have cases : m=4 ∨ m=8 ∨ m=9 ∨ m=10:=by dsimp [m]; omega
  have gain:=(B16.LowDegree.DeepPayment.original_loss_of_count A (by omega) hp hz)
  have fee : (1/2:ℝ)*σ^2≤B16.LowDegree.DeepPayment.deficit d σ z:=by
    have amt : (1/2:ℝ)≤(B16.LowDegree.DeepPayment.amount m:ℝ)/1000:=by
      rcases cases with e|e|e|e <;> rw [e] <;> norm_num [B16.LowDegree.DeepPayment.amount]
    exact (mul_le_mul_of_nonneg_right amt (sq_nonneg σ)).trans gain
  have member (f : VoronoiFace d) (hf : z∈f.val) : f∈X:=by
    apply remaining h17 a hn
    rw [ownerless f (B16.LowDegree.DeepPayment.deep_subset A hz f hf)]
    simp
  have all:=B16.LowDegree.DeepPayment.charge_faces A.diagram.normalized X member
  have N:X.card=20:=unpaid_card h17 a hn
  rw [N] at all
  simp only [Nat.cast_ofNat] at all
  have radial:=pow_le_pow_left₀ A.diagram.normalized.covering.1 hu.le 2
  have lo:=B16.LowDegree.DeepPayment.lower_area
  have pos:0≤20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-1/2:=by norm_num [B16.LowDegree.DeepPayment.lowerA] at lo;linarith only [lo]
  have scale:=mul_le_mul_of_nonneg_left radial pos
  have paid:=actual_area h17 a hn many
  dsimp only [X] at *
  nlinarith only [all,fee,scale,paid,sq_nonneg upperRadius]

end
end DiskCovering.N28.Lower.B17.Several
