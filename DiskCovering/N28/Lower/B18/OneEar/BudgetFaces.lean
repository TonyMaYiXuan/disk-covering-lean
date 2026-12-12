module

public import DiskCovering.N28.Lower.Classification.EarFanLedger
public import DiskCovering.N28.Lower.B18.OneEar.BudgetGrid
public import DiskCovering.N28.Lower.B17.FourCutPayment
public import DiskCovering.N28.Lower.B18.OneEar.Actual

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Budget
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Minimality.FiveStar Minimality.TwoSideCapacity Minimality.OwnerEdgeTax
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open B17.FourCut (row row_members row_edge)
open DiskCovering.N28.Lower.B18.FourFan (rotate rotated_next rotate_zero)
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

def site (h18 : C.count=18) (i : Fin 18) := C.owner (rotate h18 T.start i)
def seam := A.middleFace T.cut.1 T.cut.2
def index (i : Fin 16) : Fin 18:=⟨i.val+2,by omega⟩
def ordinary (h18 : C.count=18) (i : Fin 16) :=rotate h18 T.start (index i)
def face (h18 : C.count=18) (hn : NormalizedCover d upperRadius) (i : Fin 18) :=
  if i=0 then E.val else if i=1 then seam T else row hn (rotate h18 T.start i)
def key (i : Fin 18) : Finset (Fin 18) :=if i=0 then {0,1,2} else if i=1 then {0,2} else {i,i+1}
private theorem distinct : Function.Injective key ∧ (∀ i : Fin 18,i≠i+1) ∧
    (∀ i : Fin 18,i≠0 → i≠1 → ¬(i∈({0,1,2}:Finset _) ∧ i+1∈({0,1,2}:Finset _))) :=by decide +kernel

theorem start (h18 : C.count=18) : site T h18 0=C.owner T.start ∧ site T h18 1=C.owner (C.next T.start) ∧
    site T h18 2=C.owner (C.next (C.next T.start)) :=by
  have s:=rotate_zero h18 T.start
  have u:=rotated_next h18 T.start 0
  have v:=rotated_next h18 T.start 1
  simpa [site,s] using And.intro (congrArg C.owner s)
    (And.intro (congrArg C.owner (u.symm.trans (congrArg C.next s)))
      (congrArg C.owner (v.symm.trans (congrArg C.next (u.symm.trans (congrArg C.next s))))))

theorem ids (h18 : C.count=18) : Function.Injective (site T h18):=C.owner_injective.comp (rotate h18 T.start).injective

theorem seam_vertices (h18 : C.count=18) : (seam T).val={A.rim.vertex T.cut.1,site T h18 0,site T h18 2} :=by
  have h : (seam T).val={A.rim.vertex T.cut.1,C.owner (A.ownerAt Q T.cut.1 T.cut.2.castSucc),
      C.owner (A.ownerAt Q T.cut.1 T.cut.2.succ)} :=by
    simp only [A.ownerAt_eq]; exact (A.star T.cut.1).face_vertices _
  rw [h,T.first,T.last,(start T h18).1,(start T h18).2.2]

theorem ear_set (h18 : C.count=18) : E.val.val=({0,1,2}:Finset (Fin 18)).image (site T h18) :=by
  simp [T.ear,(start T h18).1,(start T h18).2.1,(start T h18).2.2]

private theorem keys (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) (i : Fin 18) :
    Classification.OuterEar.ownerSet (face T h18 hn i)=(key i).image (site T h18) :=by
  by_cases a:i=0
  · subst i
    change Classification.OuterEar.ownerSet E.val = ({0,1,2} : Finset (Fin 18)).image (site T h18)
    unfold Classification.OuterEar.ownerSet
    rw [Finset.inter_eq_left.mpr E.property, ear_set T h18]
  by_cases b:i=1
  · subst i
    have left : site T h18 0 ∈ (seam T).val := by
      rw [seam_vertices T h18]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have right : site T h18 2 ∈ (seam T).val := by
      rw [seam_vertices T h18]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have e : Classification.OuterEar.ownerSet (seam T) = {site T h18 0, site T h18 2} :=
      Classification.OuterEar.two (Classification.OuterEar.not_all A Q T.cut) left right
        ((rotate h18 T.start).injective.ne (by decide : (0 : Fin 18) ≠ 2))
    simpa [face,key] using e
  let a₀:=rotate h18 T.start i
  let a₁:=rotate h18 T.start (i+1)
  have adj : C.next a₀=a₁ :=rotated_next h18 T.start i
  have sep:a₀≠a₁:=(rotate h18 T.start).injective.ne (distinct.2.1 i)
  obtain ⟨l,r⟩:=row_members hn a₀
  rw [adj] at r
  have not_all : ¬(row hn a₀).val⊆unitBoundaryCells d :=by
    intro whole
    have eq:=congrArg Subtype.val (Fintype.card_le_one_iff.mp one.le (⟨row hn a₀,whole⟩:OwnerFace d) E)
    change row hn a₀=E.val at eq
    rw [eq,ear_set T h18] at l r
    have lift (j : Fin 18) (mem : site T h18 j∈({0,1,2}:Finset (Fin 18)).image (site T h18)) :
        j∈({0,1,2}:Finset (Fin 18)) :=by
      obtain ⟨k,hk,e⟩:=Finset.mem_image.mp mem
      exact (ids T h18 e) ▸ hk
    exact distinct.2.2 i a b ⟨lift i l,lift (i+1) r⟩
  have h:=Classification.OuterEar.two not_all l r sep
  simpa [face,key,a,b,site,a₀,a₁] using h

theorem family (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) :
    Function.Injective (face T h18 hn) :=by
  intro i j eq
  have p:=congrArg Classification.OuterEar.ownerSet eq
  rw [keys T h18 one hn,keys T h18 one hn] at p
  exact distinct.1 (Finset.image_injective (ids T h18) p)

private theorem owner_in (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1)
    (hn : NormalizedCover d upperRadius) (i : Fin 18) : ∃ a∈unitBoundaryCells d,a∈(face T h18 hn i).val :=by
  have hit : ∀ j : Fin 18,(key j).Nonempty :=by decide +kernel
  obtain ⟨j,hj⟩:=hit i
  have image:=Finset.mem_image_of_mem (site T h18) hj
  rw [←keys T h18 one hn i] at image
  exact ⟨_,(Finset.mem_inter.mp image).2,(Finset.mem_inter.mp image).1⟩

theorem excess_with (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius)
    {z : Fin 28} (hz : z∈deepSites d) :
    (∑ i : Fin 18,ownerCost C (rotate h18 T.start i))+
      (∑ i : Fin 18,(Minimality.OwnerEdgeTax.A-value (face T h18 hn i)))+
      (∑ f : IncidentFace d z,(Minimality.OwnerEdgeTax.A-value f.val))≤36*Minimality.OwnerEdgeTax.A :=by
  let F:=face T h18 hn
  have dis (i : Fin 18) (f : IncidentFace d z) : F i≠f.val :=by
    intro eq
    obtain ⟨a,ao,af⟩:=owner_in T h18 one hn i
    change a ∈ (F i).val at af
    rw [eq] at af
    apply (Finset.mem_sdiff.mp hz).2
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,a,ao,?_⟩
    exact ⟨fun h=>mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1 (h ▸ ao),f.val.witness,
      f.val.witness_mem hn.no_three_collinear _ f.property,f.val.witness_mem hn.no_three_collinear _ af⟩
  let e : Fin 18 ⊕ IncidentFace d z → VoronoiFace d :=Sum.elim F Subtype.val
  have inj : Function.Injective e :=by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (family T h18 one hn h)
    · exact (dis i j h).elim
    · exact (dis j i h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have cap:=excess hn (⟨e,inj⟩ : _ ↪ VoronoiFace d)
  have n : Fintype.card (VoronoiFace d)=36 :=by
    rw [Fintype.card_coe]; have H:=face_count C hn (by norm_num [upperRadius,upperRadiusQ]); omega
  rw [(rotate h18 T.start).sum_comp (ownerCost C),total C hn]
  simp only [Function.Embedding.coeFn_mk,Fintype.sum_sum_type,e,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,n,Fintype.card_fin,nsmul_eq_mul,F] at cap ⊢
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at cap ⊢
  linarith only [cap]

theorem ear_area (h18 : C.count=18) (_hn : NormalizedCover d upperRadius) :
    let w:=fun i=>point (d (site T h18 i))
    ownerCost C T.start+ownerCost C (C.next T.start)-value E.val=cross (w 0) (w 2)/2 :=by
  have H:=Classification.EarFanLedger.ear_area_original A T
  change value E.val=faceArea (point (d (C.owner T.start))) (point (d (C.owner (C.next T.start))))
    (point (d (C.owner (C.next (C.next T.start))))) at H
  dsimp only
  rw [(start T h18).1,(start T h18).2.2,H]
  dsimp only [ownerCost,faceArea,cross]
  ring
end
end DiskCovering.N28.Lower.B18.OneEar.Budget
