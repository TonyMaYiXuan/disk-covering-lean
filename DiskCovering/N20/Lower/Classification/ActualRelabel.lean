module

public import DiskCovering.N20.Lower.Classification.ActualOrdered
public import DiskCovering.N20.Lower.Classification.ModelTransport

@[expose] public section

/-! A full site bijection and its actual cyclic boundary-owner bijection
produce the literal network binding. The face map and all three slot maps
are identities because every original actual face is still present.
-/

namespace DiskCovering.N20.Lower.Classification.LiteralTransport.Actual
open Geometry.Basic (Rotation length length_le_of_sq_le sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.AngularGeometry DiskCovering.N20.Lower.Classification.NormalForms Geometry.Rod.TwoLayerBoundaryCount
open NormalForms.WindowGeometry
noncomputable section

variable {R : ℝ} (D : Data R)

def originalIndex (h20 : D.prepared.m=20) : Fin 20 ≃ Fin D.prepared.m where
  toFun := Fin.cast h20.symm
  invFun := Fin.cast h20
  left_inv := by intro i; apply Fin.ext; rfl
  right_inv := by intro i; apply Fin.ext; rfl

def relabeledNetwork {n : ℕ} (hB : D.cycle.count=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) :
    Network 20 (n+1) D.prepared.toPreparedCover.faces.card where
  owner i := ⟨i.val,by have hi := i.isLt; have hupper := D.owners_upper; omega⟩
  face f j := labels ((faceIndex D f).labels j)

def relabelBinding {n : ℕ} (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) (β : Fin (n+1) ≃ Fin (n+1)) (reflected : Bool)
    (howner : ∀ i,(labels (D.cycle.owner (ownerIndex D hB i))).val=(β i).val)
    (hcycle : ∀ i,if reflected then
      β (finRotate (n+1) i)=(finRotate (n+1)).symm (β i)
      else β (finRotate (n+1) i)=finRotate (n+1) (β i)) :
    Binding (networkAt D h20 hB) (relabeledNetwork D hB labels) where
  center := (originalIndex D h20).trans labels
  owner := β
  face := Equiv.refl _
  slot := fun _ => Equiv.refl _
  reflected := reflected
  owner_binding := by
    intro i
    change labels (Fin.cast h20.symm (Fin.cast h20 (D.cycle.owner (ownerIndex D hB i))))=
      (relabeledNetwork D hB labels).owner (β i)
    have hback : Fin.cast h20.symm (Fin.cast h20 (D.cycle.owner (ownerIndex D hB i)))=
        D.cycle.owner (ownerIndex D hB i) := by apply Fin.ext; rfl
    rw [hback]
    exact Fin.ext (howner i)
  face_binding := by
    intro f j
    change labels (Fin.cast h20.symm (Fin.cast h20 ((faceIndex D f).labels j)))=
      labels ((faceIndex D f).labels j)
    exact congrArg labels (Fin.ext rfl)
  cycle_binding := hcycle

theorem relabeledNetwork_owner {n : ℕ} (hB : D.cycle.count=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) (i : Fin (n+1)) :
    ((relabeledNetwork D hB labels).owner i).val=i.val := rfl

theorem relabeledNetwork_face {n : ℕ} (hB : D.cycle.count=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20)
    (f : Fin D.prepared.toPreparedCover.faces.card) :
    DiskCovering.N20.Lower.Classification.NormalForms.networkFace (relabeledNetwork D hB labels) f=
      (faceIndex D f).val.image (NormalForms.ActualModel.label D labels) := by
  let g := faceIndex D f
  change (Finset.univ.image (fun j : Fin 3 => NormalForms.ActualModel.label D labels (g.labels j)))=
    g.val.image (NormalForms.ActualModel.label D labels)
  calc
    Finset.univ.image (fun j : Fin 3 => NormalForms.ActualModel.label D labels (g.labels j))=
        (Finset.univ.image g.labels).image (NormalForms.ActualModel.label D labels) := by
          rw [Finset.image_image]
          rfl
    _=g.val.image (NormalForms.ActualModel.label D labels) := by
      congr 1
      unfold Geometry.UnitDiskVoronoi.VoronoiFace.labels
      rw [Finset.image_orderEmbOfFin_univ]

theorem relabeledNetwork_faces {n : ℕ} (hB : D.cycle.count=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) :
    networkFaces (relabeledNetwork D hB labels)=NormalForms.ActualModel.faces D labels := by
  ext f
  constructor
  · intro hf
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hf
    have he : (faceIndex D g).val.image (NormalForms.ActualModel.label D labels)=f := by
      rw [← relabeledNetwork_face D hB labels g]
      exact hg
    exact Finset.mem_image.mpr ⟨faceIndex D g,Finset.mem_univ _,he⟩
  · intro hf
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hf
    obtain ⟨i,hi⟩ := (faceIndex_bijective D).2 g
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_univ _,?_⟩
    change DiskCovering.N20.Lower.Classification.NormalForms.networkFace (relabeledNetwork D hB labels) i=f
    rw [relabeledNetwork_face,hi,hg]

def relabeledOrderedRealization {n : ℕ} (hRU : R ≤ radiusUpper)
    (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) (β : Fin (n+1) ≃ Fin (n+1)) (reflected : Bool)
    (howner : ∀ i,(labels (D.cycle.owner (ownerIndex D hB i))).val=(β i).val)
    (hcycle : ∀ i,if reflected then
      β (finRotate (n+1) i)=(finRotate (n+1)).symm (β i)
      else β (finRotate (n+1) i)=finRotate (n+1) (β i)) :
    OrderedRealization (relabeledNetwork D hB labels) D.workingRadius :=
  (relabelBinding D h20 hB labels β reflected howner hcycle).transportOrdered
    (by have hl := D.owners_lower; have hu := D.owners_upper; omega)
    (orderedRealizationAt D hRU h20 hB)

theorem relabeledOrderedRealization_origin_distance {n : ℕ} (hRU : R ≤ radiusUpper)
    (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) (β : Fin (n+1) ≃ Fin (n+1)) (reflected : Bool)
    (howner : ∀ i,(labels (D.cycle.owner (ownerIndex D hB i))).val=(β i).val)
    (hcycle : ∀ i,if reflected then
      β (finRotate (n+1) i)=(finRotate (n+1)).symm (β i)
      else β (finRotate (n+1) i)=finRotate (n+1) (β i))
    (v : Fin D.prepared.m) :
    length ((relabeledOrderedRealization D hRU h20 hB labels β reflected howner hcycle).realization.center
      (labels v))=length (D.prepared.center v) := by
  let e := relabelBinding D h20 hB labels β reflected howner hcycle
  have hc : e.center (Fin.cast h20 v)=labels v := by
    change labels (Fin.cast h20.symm (Fin.cast h20 v))=labels v
    exact congrArg labels (Fin.ext rfl)
  have hi : e.center.symm (labels v)=Fin.cast h20 v := by
    rw [← hc,Equiv.symm_apply_apply]
  have hn : 11 ≤ n ∧ n ≤ 13 := by have hl := D.owners_lower; have hu := D.owners_upper; omega
  change length ((e.transportOrdered hn (orderedRealizationAt D hRU h20 hB)).realization.center
    (labels v))=length (D.prepared.center v)
  rw [e.transportOrdered_center_length,hi,orderedRealizationAt_center]
  have hback : Fin.cast h20.symm (Fin.cast h20 v)=v := by apply Fin.ext; rfl
  rw [hback]
  simp [length,Geometry.Basic.Rotation.sqNorm_apply]

theorem relabeled_boundary_iff {n : ℕ} (hB : D.cycle.count=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) (β : Fin (n+1) ≃ Fin (n+1))
    (howner : ∀ i,(labels (D.cycle.owner (ownerIndex D hB i))).val=(β i).val)
    (v : Fin D.prepared.m) :
    v ∈ unitBoundaryCells D.prepared.center ↔ (labels v).val<n+1 := by
  constructor
  · intro hv
    obtain ⟨i,hi⟩ := (D.cycle.owner_range v).1 hv
    let j : Fin (n+1) := Fin.cast hB i
    have hindex : ownerIndex D hB j=i := by apply Fin.ext; rfl
    have he := howner j
    rw [hindex,hi] at he
    rw [he]
    exact (β j).isLt
  · intro hv
    let j : Fin (n+1) := ⟨(labels v).val,hv⟩
    let q := D.cycle.owner (ownerIndex D hB (β.symm j))
    have hq : labels q=labels v := by
      apply Fin.ext
      have h := howner (β.symm j)
      simpa only [q,Equiv.apply_symm_apply,j,Fin.val_mk] using h
    have hqv : q=v := labels.injective hq
    exact (D.cycle.owner_range v).2 ⟨ownerIndex D hB (β.symm j),hqv⟩

/-- Target consecutive owner labels retain their unique actual boundary
face under either orientation of the owner cycle. -/
theorem relabeled_boundary_pair_count {n : ℕ} (hRU : R ≤ radiusUpper)
    (hB : D.cycle.count=n+1) (labels : Fin D.prepared.m ≃ Fin 20)
    (β : Fin (n+1) ≃ Fin (n+1)) (reflected : Bool)
    (howner : ∀ i,(labels (D.cycle.owner (ownerIndex D hB i))).val=(β i).val)
    (hcycle : ∀ i,if reflected then
      β (finRotate (n+1) i)=(finRotate (n+1)).symm (β i)
      else β (finRotate (n+1) i)=finRotate (n+1) (β i))
    (p : Fin (n+1)) :
    ((NormalForms.ActualModel.faces D labels).filter
      (fun f => p.val ∈ f ∧ (p.val+1)%(n+1) ∈ f)).card=1 := by
  classical
  cases hr : reflected with
  | false =>
      let j := β.symm p
      let q := ownerIndex D hB j
      have hs : β (finRotate (n+1) j)=finRotate (n+1) (β j) := by
        simpa only [hr,Bool.false_eq_true,ite_false] using hcycle j
      have hl : NormalForms.ActualModel.label D labels (D.cycle.owner q)=p.val := by
        change (labels (D.cycle.owner (ownerIndex D hB j))).val=p.val
        rw [howner]
        simp [j]
      have hh : NormalForms.ActualModel.label D labels (D.cycle.owner (D.cycle.next q))=
          (p.val+1)%(n+1) := by
        change (labels (D.cycle.owner (D.cycle.next (ownerIndex D hB j)))).val=_
        rw [← ownerIndex_next D hB j,howner,hs]
        simp only [j,Equiv.apply_symm_apply,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      simpa only [hl,hh] using NormalForms.ActualModel.boundary_pair_count_eq_one D labels hRU q
  | true =>
      let j := β.symm (finRotate (n+1) p)
      let q := ownerIndex D hB j
      have hs : β (finRotate (n+1) j)=(finRotate (n+1)).symm (β j) := by
        simpa only [hr,ite_true] using hcycle j
      have hl : NormalForms.ActualModel.label D labels (D.cycle.owner q)=(p.val+1)%(n+1) := by
        change (labels (D.cycle.owner (ownerIndex D hB j))).val=_
        rw [howner]
        simp only [j,Equiv.apply_symm_apply,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      have hh : NormalForms.ActualModel.label D labels (D.cycle.owner (D.cycle.next q))=p.val := by
        change (labels (D.cycle.owner (D.cycle.next (ownerIndex D hB j)))).val=_
        rw [← ownerIndex_next D hB j,howner,hs]
        simp only [j,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
      simpa only [hl,hh,and_comm] using NormalForms.ActualModel.boundary_pair_count_eq_one D labels hRU q

theorem relabeled_boundary_pair_le_one {n : ℕ} (hRU : R ≤ radiusUpper)
    (hB : D.cycle.count=n+1) (labels : Fin D.prepared.m ≃ Fin 20)
    (β : Fin (n+1) ≃ Fin (n+1)) (reflected : Bool)
    (howner : ∀ i,(labels (D.cycle.owner (ownerIndex D hB i))).val=(β i).val)
    (hcycle : ∀ i,if reflected then
      β (finRotate (n+1) i)=(finRotate (n+1)).symm (β i)
      else β (finRotate (n+1) i)=finRotate (n+1) (β i))
    (p : ℕ) (hp : p<n+1) :
    ((NormalForms.ActualModel.faces D labels).filter (fun f => p ∈ f ∧ (p+1)%(n+1) ∈ f)).card ≤ 1 :=
  le_of_eq (relabeled_boundary_pair_count D hRU hB labels β reflected howner hcycle ⟨p,hp⟩)

theorem original_origin_inner (hRU : R ≤ radiusUpper) :
    ∃ v ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.prepared.center,
      length (D.prepared.center v) ≤ D.workingRadius := by
  obtain ⟨v,hv⟩ := D.prepared.cover.2 (0,0) (by norm_num [inUnitDisk,sqDist])
  have hs : sqNorm (D.prepared.center v) ≤ D.workingRadius^2 := by simpa [sqNorm,sqDist] using hv
  have hlen := length_le_of_sq_le D.workingRadius_pos.le hs
  refine ⟨v,Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr ?_,hlen⟩
  intro houter
  have hfar := boundary_center_far D.prepared.cover houter
  have hsmall := (D.below_ceiling.trans_le hRU).trans radiusUpper_lt_half
  linarith

/-- If all inner labels are circle labels, one of those SAME physical
centers covers zero after the complete normalization and relabelling. -/
theorem relabeled_origin_vertex {n k : ℕ} (hRU : R ≤ radiusUpper)
    (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1) (htotal : (n+1)+k=20)
    (labels : Fin D.prepared.m ≃ Fin 20) (β : Fin (n+1) ≃ Fin (n+1)) (reflected : Bool)
    (howner : ∀ i,(labels (D.cycle.owner (ownerIndex D hB i))).val=(β i).val)
    (hcycle : ∀ i,if reflected then
      β (finRotate (n+1) i)=(finRotate (n+1)).symm (β i)
      else β (finRotate (n+1) i)=finRotate (n+1) (β i)) :
    ∃ j,j<k ∧ length (extendCenters
      (relabeledOrderedRealization D hRU h20 hB labels β reflected howner hcycle).realization.center
        ((n+1)+j)) ≤ D.workingRadius := by
  obtain ⟨v,hv,hlen⟩ := original_origin_inner D hRU
  have hnouter := Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hv
  have hlarge : n+1 ≤ (labels v).val := by
    by_contra h
    exact hnouter ((relabeled_boundary_iff D hB labels β howner v).2 (by omega))
  let j := (labels v).val-(n+1)
  have hj : j<k := by have hlt := (labels v).isLt; dsimp [j]; omega
  have hindex : (n+1)+j=(labels v).val := by dsimp [j]; omega
  refine ⟨j,hj,?_⟩
  rw [hindex,extendCenters_fin,
    relabeledOrderedRealization_origin_distance D hRU h20 hB labels β reflected howner hcycle]
  exact hlen

theorem nondeep_total (branch : Fin 5) (h : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep=false) :
    (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary+(DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle=20 := by
  fin_cases branch <;> first
    | rfl
    | norm_num [DiskCovering.N20.Lower.Classification.CoreData.actual,DiskCovering.N20.Lower.Classification.CoreData.branch0,DiskCovering.N20.Lower.Classification.CoreData.branch1,DiskCovering.N20.Lower.Classification.CoreData.branch2,
        DiskCovering.N20.Lower.Classification.CoreData.branch3,DiskCovering.N20.Lower.Classification.CoreData.branch4] at h

theorem relabeled_origin_filter_alternative {n : ℕ} (hRU : R ≤ radiusUpper)
    (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1)
    (branch : Fin 5) (p : DiskCovering.N20.Lower.Classification.NormalForms.Parameter) (hp : DiskCovering.N20.Lower.Classification.NormalForms.Presentation branch p)
    (hbranch : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) (β : Fin (n+1) ≃ Fin (n+1)) (reflected : Bool)
    (howner : ∀ i,(labels (D.cycle.owner (ownerIndex D hB i))).val=(β i).val)
    (hcycle : ∀ i,if reflected then
      β (finRotate (n+1) i)=(finRotate (n+1)).symm (β i)
      else β (finRotate (n+1) i)=finRotate (n+1) (β i)) :
    (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep=true ∨
      ∃ j,j<p.fans.length ∧ length (extendCenters
        (relabeledOrderedRealization D hRU h20 hB labels β reflected howner hcycle).realization.center
          ((n+1)+j)) ≤ D.workingRadius := by
  cases hdeep : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep with
  | true => exact Or.inl rfl
  | false =>
      right
      have ht : (n+1)+p.fans.length=20 := by
        rw [hp.count,← hbranch]
        exact nondeep_total branch hdeep
      exact relabeled_origin_vertex D hRU h20 hB ht labels β reflected howner hcycle

end
end DiskCovering.N20.Lower.Classification.LiteralTransport.Actual
