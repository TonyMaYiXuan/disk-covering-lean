module

public import DiskCovering.N28.Lower.B17.OneEar.Geometry
public import DiskCovering.N28.Lower.B17.FourCutPayment

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Minimality.FiveStar Minimality.TwoSideCapacity Minimality.OwnerEdgeTax
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.N28.Lower.B17.FourCut (row row_members row_edge)
open DiskCovering.N28.Lower.B17.FanSpan (rotate rotate_next)
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

theorem rotate_zero (h17 : C.count=17) (a : Fin C.count) : rotate h17 a 0=a :=by
  simpa [DiskCovering.N28.Lower.B17.FanSpan.visit] using (DiskCovering.N28.Lower.B17.FanSpan.visit_rotate h17 a (0:Fin 17)).symm

def site (h17 : C.count=17) (i : Fin 17) := C.owner (rotate h17 T.start i)
def seam := A.middleFace T.cut.1 T.cut.2
def index (i : Fin 15) : Fin 17:=⟨i.val+2,by omega⟩
def ordinary (h17 : C.count=17) (i : Fin 15) :=rotate h17 T.start (index i)
def face (h17 : C.count=17) (hn : NormalizedCover d upperRadius) (i : Fin 17) :=
  if i=0 then E.val else if i=1 then seam T else row hn (rotate h17 T.start i)
def faceKey (i : Fin 17) : Finset (Fin 17) :=if i=0 then {0,1,2} else if i=1 then {0,2} else {i,i+1}
private theorem distinct : Function.Injective faceKey ∧ (∀ i : Fin 17,i≠i+1) ∧
    (∀ i : Fin 17,i≠0 → i≠1 → ¬(i∈({0,1,2}:Finset _) ∧ i+1∈({0,1,2}:Finset _))) :=by decide +kernel

theorem start (h17 : C.count=17) : site T h17 0=C.owner T.start ∧ site T h17 1=C.owner (C.next T.start) ∧
    site T h17 2=C.owner (C.next (C.next T.start)) :=by
  have s:=rotate_zero h17 T.start
  have u:=rotate_next h17 T.start 0
  have v:=rotate_next h17 T.start 1
  simpa [site,s] using And.intro (congrArg C.owner s)
    (And.intro (congrArg C.owner (u.symm.trans (congrArg C.next s)))
      (congrArg C.owner (v.symm.trans (congrArg C.next (u.symm.trans (congrArg C.next s))))))

theorem ids (h17 : C.count=17) : Function.Injective (site T h17):=C.owner_injective.comp (rotate h17 T.start).injective

theorem seam_vertices (h17 : C.count=17) : (seam T).val={A.rim.vertex T.cut.1,site T h17 0,site T h17 2} :=by
  have h : (seam T).val={A.rim.vertex T.cut.1,C.owner (A.ownerAt Q T.cut.1 T.cut.2.castSucc),
      C.owner (A.ownerAt Q T.cut.1 T.cut.2.succ)} :=by
    simp only [A.ownerAt_eq]; exact (A.star T.cut.1).face_vertices _
  rw [h,T.first,T.last,(start T h17).1,(start T h17).2.2]

theorem ear_set (h17 : C.count=17) : E.val.val=({0,1,2}:Finset (Fin 17)).image (site T h17) :=by
  simp [T.ear,(start T h17).1,(start T h17).2.1,(start T h17).2.2]

private theorem keys (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) (i : Fin 17) :
    Classification.OuterEar.ownerSet (face T h17 hn i)=(faceKey i).image (site T h17) :=by
  by_cases a:i=0
  · subst i
    change Classification.OuterEar.ownerSet E.val = ({0,1,2} : Finset (Fin 17)).image (site T h17)
    unfold Classification.OuterEar.ownerSet
    rw [Finset.inter_eq_left.mpr E.property, ear_set T h17]
  by_cases b:i=1
  · subst i
    have left : site T h17 0 ∈ (seam T).val := by
      rw [seam_vertices T h17]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have right : site T h17 2 ∈ (seam T).val := by
      rw [seam_vertices T h17]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have e : Classification.OuterEar.ownerSet (seam T) = {site T h17 0, site T h17 2} :=
      Classification.OuterEar.two (Classification.OuterEar.not_all A Q T.cut) left right
        ((rotate h17 T.start).injective.ne (by decide : (0 : Fin 17) ≠ 2))
    simpa [face,faceKey] using e
  let a₀:=rotate h17 T.start i
  let a₁:=rotate h17 T.start (i+1)
  have adj : C.next a₀=a₁ :=rotate_next h17 T.start i
  have sep:a₀≠a₁:=(rotate h17 T.start).injective.ne (distinct.2.1 i)
  obtain ⟨l,r⟩:=row_members hn a₀
  rw [adj] at r
  have not_all : ¬(row hn a₀).val⊆unitBoundaryCells d :=by
    intro whole
    have eq:=congrArg Subtype.val (Fintype.card_le_one_iff.mp one.le (⟨row hn a₀,whole⟩:OwnerFace d) E)
    change row hn a₀=E.val at eq
    rw [eq,ear_set T h17] at l r
    have lift (j : Fin 17) (mem : site T h17 j∈({0,1,2}:Finset (Fin 17)).image (site T h17)) :
        j∈({0,1,2}:Finset (Fin 17)) :=by
      obtain ⟨k,hk,e⟩:=Finset.mem_image.mp mem
      exact (ids T h17 e) ▸ hk
    exact distinct.2.2 i a b ⟨lift i l,lift (i+1) r⟩
  have h:=Classification.OuterEar.two not_all l r sep
  simpa [face,faceKey,a,b,site,a₀,a₁] using h

theorem family (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) :
    Function.Injective (face T h17 hn) :=by
  intro i j eq
  have p:=congrArg Classification.OuterEar.ownerSet eq
  rw [keys T h17 one hn,keys T h17 one hn] at p
  exact distinct.1 (Finset.image_injective (ids T h17) p)

def unpaid (h17 : C.count=17) (hn : NormalizedCover d upperRadius) : Finset (VoronoiFace d) :=
  Finset.univ \ Finset.univ.image (face T h17 hn)

/-- Every real SSO or III face survives the seventeen paid exterior faces. -/
theorem remaining (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1)
    (hn : NormalizedCover d upperRadius) {f : VoronoiFace d} (h : (Classification.OuterEar.ownerSet f).card≤1) :
    f∈unpaid T h17 hn :=by
  apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  rintro mem
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
  rw [keys T h17 one hn,Finset.card_image_of_injective _ (ids T h17)] at h
  have size : ∀ i : Fin 17,2≤(faceKey i).card:=by decide +kernel
  have :=size i
  omega

theorem ledger (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) :
    (∑ i : Fin 17,ownerCost C (rotate h17 T.start i))+
    (∑ i : Fin 17,(Minimality.OwnerEdgeTax.A-value (face T h17 hn i)))+
    (∑ f∈unpaid T h17 hn,(Minimality.OwnerEdgeTax.A-value f))=37*Minimality.OwnerEdgeTax.A :=by
  let Y:=Finset.univ.image (face T h17 hn)
  let cost:=fun f : VoronoiFace d=>Minimality.OwnerEdgeTax.A-value f
  have split:=Finset.sum_sdiff (f:=cost) (Finset.subset_univ Y)
  have paid : (∑f∈Y,cost f)=∑ i,cost (face T h17 hn i):=Finset.sum_image (fun _ _ _ _ eq=>family T h17 one hn eq)
  rw [paid] at split
  change (∑ f∈unpaid T h17 hn,cost f)+(∑ i,cost (face T h17 hn i))=∑ f,cost f at split
  change _+(∑ i,cost (face T h17 hn i))+(∑ f∈unpaid T h17 hn,cost f)=_
  rw [(rotate h17 T.start).sum_comp (ownerCost C),total C hn]
  have n : Fintype.card (VoronoiFace d)=37 :=by
    rw [Fintype.card_coe]; have H:=face_count C hn (by norm_num [upperRadius,upperRadiusQ]); omega
  have all : (∑ f,cost f)=37*Minimality.OwnerEdgeTax.A-∑f : VoronoiFace d,value f :=by
    simp only [cost, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, n,
      nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [split,all]

theorem ear_area (h17 : C.count=17) (_hn : NormalizedCover d upperRadius) :
    let w:=fun i=>point (d (site T h17 i))
    ownerCost C T.start+ownerCost C (C.next T.start)-value E.val=cross (w 0) (w 2)/2 :=by
  have H:=DiskCovering.N28.Lower.B17.FanSpan.ear_area_original A T
  change value E.val=faceArea (point (d (C.owner T.start))) (point (d (C.owner (C.next T.start))))
    (point (d (C.owner (C.next (C.next T.start))))) at H
  dsimp only
  rw [(start T h17).1,(start T h17).2.2,H]
  dsimp only [ownerCost,faceArea,cross]
  ring
end
end DiskCovering.N28.Lower.B17.OneEar
