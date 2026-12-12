module

public import DiskCovering.N14.Lower.Classification.B10Fans
public import DiskCovering.N14.Lower.Classification.FanSchema
public import DiskCovering.N14.Lower.Classification.OrientedIdentification
public import DiskCovering.N14.Lower.Classification.TenModels

@[expose] public section

/-! Complete physical identification of the B10 semantic fan table.
Every site and every actual face occurs exactly once; the one selected
orientation acts on the original cover, its anchors and all witnesses. -/
namespace DiskCovering.N14.Lower.Classification.B10Identification
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.SmallCore DiskCovering.N14.Lower.Classification.B10Faces DiskCovering.N14.Lower.Classification.B10Fans DiskCovering.N14.Lower.Classification.ModelTransport DiskCovering.N14.Lower.Classification.ModelInput
noncomputable section

variable {ρ : ℝ} {D : ActualBoundaryData ρ}
variable (K : QuadrilateralCore D) (hρ : ρ < radiusMajorant) (hB : D.boundaryCount=10)

def siteMap (k : ℕ) : Fin D.prepared.m :=
  if hk : k < 10 then D.cycle.owner (DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex K (DiskCovering.N14.Lower.Classification.B10Fans.reversed K hρ) k)
  else if hk' : k < 14 then K.label ⟨k-10,by omega⟩ else K.label 0

theorem siteMap_outer (i : Fin 10) : siteMap K hρ i.val=
    D.cycle.owner (DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex K (DiskCovering.N14.Lower.Classification.B10Fans.reversed K hρ) i.val) := by
  simp only [siteMap,dite_eq_left i.isLt]

theorem siteMap_inner (j : Fin 4) : siteMap K hρ (10+j.val)=K.label j := by
  have hn : ¬10+j.val < 10 := by omega
  have hp : 10+j.val < 14 := by have := j.isLt; omega
  simp only [siteMap,dite_eq_right hn,dite_eq_left hp,Nat.add_sub_cancel_left]

include hB in
theorem ownerIndex_injective (rev : Bool) (i j : ℕ) (hi : i < 10) (hj : j < 10)
    (he : DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex K rev i=DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex K rev j) : i=j := by
  have hs := (DiskCovering.N14.Lower.Classification.B10Fans.start K).isLt
  have hv := congrArg Fin.val he
  simp only [hB] at hs
  cases rev <;> simp only [DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex,hB,
    Bool.false_eq_true,ite_false,ite_true] at hv <;> omega

include hB in
theorem siteMap_injective : Function.Injective (fun i : Fin 14 => siteMap K hρ i.val) := by
  intro i j hij
  have hi14 := i.isLt
  have hj14 := j.isLt
  by_cases hi : i.val < 10 <;> by_cases hj : j.val < 10
  · simp only [siteMap,dite_eq_left hi,dite_eq_left hj] at hij
    exact Fin.ext (ownerIndex_injective K hB _ i.val j.val hi hj (D.cycle.owner_injective hij))
  · simp only [siteMap,dite_eq_left hi,dite_eq_right hj,dite_eq_left hj14] at hij
    exact (K.inner ⟨j.val-10,by omega⟩ (hij ▸ D.cycle.owner_boundary _)).elim
  · simp only [siteMap,dite_eq_right hi,dite_eq_left hi14,dite_eq_left hj] at hij
    exact (K.inner ⟨i.val-10,by omega⟩ (hij.symm ▸ D.cycle.owner_boundary _)).elim
  · simp only [siteMap,dite_eq_right hi,dite_eq_left hi14,dite_eq_right hj,dite_eq_left hj14] at hij
    have he := congrArg Fin.val (K.injective hij)
    apply Fin.ext
    dsimp only [Fin.val_mk] at he
    omega

include hB in
theorem siteMap_nat_injective {i j : ℕ} (hi : i < 14) (hj : j < 14)
    (hij : siteMap K hρ i=siteMap K hρ j) : i=j := by
  have he : (⟨i,hi⟩ : Fin 14)=⟨j,hj⟩ := siteMap_injective K hρ hB hij
  exact congrArg Fin.val he

include hB in
theorem siteMap_surjective : Function.Surjective (fun i : Fin 14 => siteMap K hρ i.val) := by
  have hm := SmallCore.QuadrilateralCore.fourteen D K hB
  let g : Fin 14→Fin 14 := fun i => ⟨(siteMap K hρ i.val).val,by
    simpa only [hm] using (siteMap K hρ i.val).isLt⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply siteMap_injective K hρ hB
    apply Fin.ext
    change (siteMap K hρ i.val).val=(siteMap K hρ j.val).val
    exact congrArg (fun x : Fin 14 => x.val) hij
  intro x
  let x' : Fin 14 := ⟨x.val,by simpa only [hm] using x.isLt⟩
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hg x'
  refine ⟨i,Fin.ext ?_⟩
  change (siteMap K hρ i.val).val=x.val
  exact congrArg (fun x : Fin 14 => x.val) hi

def siteEquiv : Fin 14≃Fin D.prepared.m := Equiv.ofBijective
  (fun i : Fin 14 => siteMap K hρ i.val)
  ⟨siteMap_injective K hρ hB,siteMap_surjective K hρ hB⟩

theorem site_outer_exact (i : Fin 14) :
    i.val < 10 ↔ siteEquiv K hρ hB i∈D.prepared.toPreparedCover.boundaryOwners := by
  change i.val < 10 ↔ siteMap K hρ i.val∈_
  by_cases hi : i.val < 10
  · simp only [hi,true_iff,siteMap]
    exact D.cycle.owner_boundary _
  · simp only [hi,false_iff,siteMap,dite_eq_left i.isLt]
    exact K.inner _

include hB in
theorem siteMap_outer_mod (i : ℕ) (hi : i ≤ 10) :
    siteMap K hρ (i%10)=D.cycle.owner (DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex K (DiskCovering.N14.Lower.Classification.B10Fans.reversed K hρ) i) := by
  have hm : i%10 < 10 := Nat.mod_lt _ (by decide)
  rw [siteMap,dite_eq_left hm]
  by_cases hlt : i < 10
  · rw [Nat.mod_eq_of_lt hlt]
  · have he : i=10 := by omega
    subst i
    rw [Nat.mod_self,DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex_zero,DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex_period K hB]

theorem guard_at_stop (j : Fin 4) :
    DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex K (DiskCovering.N14.Lower.Classification.B10Fans.reversed K hρ) ((DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).stop j)=
      (K.edge j).guard := by
  fin_cases j
  · exact DiskCovering.N14.Lower.Classification.B10Fans.index_position K hB _ 0
  · exact DiskCovering.N14.Lower.Classification.B10Fans.index_position K hB _ 1
  · exact DiskCovering.N14.Lower.Classification.B10Fans.index_position K hB _ 2
  · exact DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex_period K hB _

theorem bbi_face (j : Fin 4) (s : ℕ) (hs : s < (DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).count j) :
    ∃ f : D.prepared.toPreparedCover.Face,
      f.val=({((DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).start j+s)%10,
        ((DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).start j+s+1)%10,10+j.val} : Finset ℕ).image (siteMap K hρ) := by
  let T := DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB
  let rev := DiskCovering.N14.Lower.Classification.B10Fans.reversed K hρ
  let k := T.start j+s
  change s < T.count j at hs
  have hb := T.bounds j
  have hk : T.start j ≤ k ∧ k < T.stop j := by
    dsimp only [k,FourCycleWord.Data.count] at *
    omega
  have hk10 : k < 10 := hk.2.trans_le hb.2
  have hw := T.block_constant j k hk
  change D.outerInner hρ (DiskCovering.N14.Lower.Classification.B10Fans.edgeIndex K rev k)=K.label j at hw
  refine ⟨D.outerFace hρ (DiskCovering.N14.Lower.Classification.B10Fans.edgeIndex K rev k),?_⟩
  change (D.outerFace hρ (DiskCovering.N14.Lower.Classification.B10Fans.edgeIndex K rev k)).val=
    ({k%10,(k+1)%10,10+j.val} : Finset ℕ).image (siteMap K hρ)
  rw [D.outerFace_val,hw]
  simp only [Finset.image_insert,Finset.image_singleton,
    siteMap_outer_mod K hρ hB k hk10.le,
    siteMap_outer_mod K hρ hB (k+1) (by omega),siteMap_inner]
  change {D.cycle.owner (DiskCovering.N14.Lower.Classification.B10Fans.edgeIndex K rev k),
    D.cycle.owner (D.cycle.next (DiskCovering.N14.Lower.Classification.B10Fans.edgeIndex K rev k)),K.label j}=
    {D.cycle.owner (DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex K rev k),
    D.cycle.owner (DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex K rev (k+1)),K.label j}
  cases hr : rev
  · simp only [DiskCovering.N14.Lower.Classification.B10Fans.edgeIndex,Bool.false_eq_true,ite_false]
    rw [DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex_succ K hB false k hk10]
    rfl
  · simp only [DiskCovering.N14.Lower.Classification.B10Fans.edgeIndex,ite_true]
    have he : D.cycle.next (DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex K true (k+1))=DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex K true k := by
      simp only [DiskCovering.N14.Lower.Classification.B10Fans.ownerIndex_succ K hB true k hk10,ite_true,D.next_previous]
    rw [he]
    exact Finset.insert_comm _ _ _

theorem bii_face (j : Fin 4) :
    ∃ f : D.prepared.toPreparedCover.Face,
      f.val=({(DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).stop j%10,10+j.val,10+(j.val+1)%4} : Finset ℕ).image
        (siteMap K hρ) := by
  refine ⟨guardFace K j,?_⟩
  rw [guardFace_val]
  simp only [Finset.image_insert,Finset.image_singleton,
    siteMap_outer_mod K hρ hB _ ((DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).bounds j).2,
    guard_at_stop K hρ hB,siteMap_inner K hρ j]
  have hn : siteMap K hρ (10+(j.val+1)%4)=K.label (DiskCovering.N14.Lower.Classification.B10Faces.next j) :=
    siteMap_inner K hρ (DiskCovering.N14.Lower.Classification.B10Faces.next j)
  rw [hn]
  ext v
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

variable (M : Model 10 16)
variable (hcheck : DiskCovering.N14.Lower.Classification.FanSchema.check M (DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).lengths=true)

def faceImage (i : Fin 16) : Finset (Fin D.prepared.m) :=
  (M.face i).toFinset.image (siteMap K hρ)

include hB hcheck in
theorem face_exists (i : Fin 16) :
    ∃ f : D.prepared.toPreparedCover.Face,f.val=faceImage K hρ M i := by
  have hs := (DiskCovering.N14.Lower.Classification.FanSchema.sound hcheck).2.2.1 i
  rcases hs with hs|hs|hs|hs
  · refine ⟨innerFace K 0,?_⟩
    rw [innerFace_zero,faceImage,hs]
    simp only [Finset.image_insert,Finset.image_singleton,
      show siteMap K hρ 10=K.label 0 from siteMap_inner K hρ 0,
      show siteMap K hρ 11=K.label 1 from siteMap_inner K hρ 1,
      show siteMap K hρ 12=K.label 2 from siteMap_inner K hρ 2]
  · refine ⟨innerFace K 1,?_⟩
    rw [innerFace_one,faceImage,hs]
    simp only [Finset.image_insert,Finset.image_singleton,
      show siteMap K hρ 10=K.label 0 from siteMap_inner K hρ 0,
      show siteMap K hρ 12=K.label 2 from siteMap_inner K hρ 2,
      show siteMap K hρ 13=K.label 3 from siteMap_inner K hρ 3]
  · obtain ⟨j,s,hs,hrow⟩ := hs
    have hlen : labelAt (DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).lengths j.val=(DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).count j :=
      (DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).lengths_at j
    have hprefix : DiskCovering.N14.Lower.Classification.FanSchema.blockPrefix (DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).lengths j.val=
        (DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).start j := (DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).prefix_start j
    rw [hlen] at hs
    obtain ⟨f,hf⟩ := bbi_face K hρ hB j s.val hs
    refine ⟨f,?_⟩
    rw [faceImage,hrow,hprefix]
    exact hf
  · obtain ⟨j,hrow⟩ := hs
    have hprefix : DiskCovering.N14.Lower.Classification.FanSchema.blockPrefix (DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).lengths (j.val+1)=
        (DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).stop j := (DiskCovering.N14.Lower.Classification.B10Fans.data K hρ hB).prefix_stop j
    obtain ⟨f,hf⟩ := bii_face K hρ hB j
    refine ⟨f,?_⟩
    rw [faceImage,hrow,hprefix]
    exact hf

def actualFace (i : Fin 16) : D.prepared.toPreparedCover.Face :=
  Classical.choose (face_exists K hρ hB M hcheck i)

theorem actualFace_val (i : Fin 16) :
    (actualFace K hρ hB M hcheck i).val=faceImage K hρ M i :=
  Classical.choose_spec (face_exists K hρ hB M hcheck i)

include hcheck in
theorem label_lt (i : Fin 16) {v : ℕ} (hv : v∈M.face i) : v < 14 :=
  of_decide_eq_true (List.all_eq_true.mp
    ((DiskCovering.N14.Lower.Classification.FanSchema.sound hcheck).1.2.2.2 i).2.2 v hv)

include hB hcheck in
theorem mem_faceImage (i : Fin 16) {v : ℕ} (hv : v < 14) :
    siteMap K hρ v∈faceImage K hρ M i ↔ v∈M.face i := by
  constructor
  · intro hi
    obtain ⟨w,hw,hwe⟩ := Finset.mem_image.mp hi
    have hw' : w∈M.face i := List.mem_toFinset.mp hw
    have he : w=v := siteMap_nat_injective K hρ hB
      (label_lt K hρ hB M hcheck i hw') hv hwe
    simpa only [he] using hw'
  · intro hi
    exact Finset.mem_image.mpr ⟨v,List.mem_toFinset.mpr hi,rfl⟩

theorem actualFace_injective : Function.Injective (actualFace K hρ hB M hcheck) := by
  intro i j hij
  apply (DiskCovering.N14.Lower.Classification.FanSchema.sound hcheck).2.2.2 i j
  have he := congrArg Subtype.val hij
  rw [actualFace_val,actualFace_val] at he
  ext v
  simp only [List.mem_toFinset]
  constructor
  · intro hv
    have hlt := label_lt K hρ hB M hcheck i hv
    have hm := (mem_faceImage K hρ hB M hcheck i hlt).2 hv
    rw [he] at hm
    exact (mem_faceImage K hρ hB M hcheck j hlt).1 hm
  · intro hv
    have hlt := label_lt K hρ hB M hcheck j hv
    have hm := (mem_faceImage K hρ hB M hcheck j hlt).2 hv
    rw [← he] at hm
    exact (mem_faceImage K hρ hB M hcheck i hlt).1 hm

theorem actualFace_surjective : Function.Surjective (actualFace K hρ hB M hcheck) := by
  classical
  have hcard : Fintype.card D.prepared.toPreparedCover.Face=16 := by
    change Fintype.card {s // s∈voronoiFaces D.prepared.center}=16
    rw [Fintype.card_coe]
    exact D.face_card_ten hρ hB (SmallCore.QuadrilateralCore.fourteen D K hB)
  let S := Finset.univ.image (actualFace K hρ hB M hcheck)
  have hS : S.card=16 := by
    rw [Finset.card_image_of_injective _ (actualFace_injective K hρ hB M hcheck)]
    simp
  have hSU : S=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by
    simp only [Finset.card_univ,hcard,hS,le_refl])
  intro f
  have hf : f∈S := by rw [hSU]; exact Finset.mem_univ _
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hf
  exact ⟨i,hi⟩

def faceEquiv : Fin 16≃D.prepared.toPreparedCover.Face := Equiv.ofBijective
  (actualFace K hρ hB M hcheck)
  ⟨actualFace_injective K hρ hB M hcheck,actualFace_surjective K hρ hB M hcheck⟩

def identification : OrientedModelIdentification D M where
  valid := (DiskCovering.N14.Lower.Classification.FanSchema.sound hcheck).1
  size := Or.inl rfl
  boundary_eq := hB
  site := siteEquiv K hρ hB
  face := faceEquiv K hρ hB M hcheck
  start := DiskCovering.N14.Lower.Classification.B10Fans.start K
  reversed := DiskCovering.N14.Lower.Classification.B10Fans.reversed K hρ
  owner i := siteMap_outer K hρ i
  incidence i v := by
    change v.val∈M.face i ↔ siteMap K hρ v.val∈(actualFace K hρ hB M hcheck i).val
    rw [actualFace_val]
    exact (mem_faceImage K hρ hB M hcheck i v.isLt).symm
  outer_exact := site_outer_exact K hρ hB

def realization : FullModelRealization D M :=
  (identification K hρ hB M hcheck).realization hρ

end
end DiskCovering.N14.Lower.Classification.B10Identification

namespace DiskCovering.N14.Lower.Classification
open DiskCovering.N14.Lower.Classification.ModelInput
noncomputable section

/-- Every actual ten-owner competitor supplies one of the original five
B10 full models, with every site, face, rod and complete angle transported. -/
theorem classified_ten {ρ : ℝ} (D : ActualBoundaryData ρ)
    (hρ : ρ < radiusMajorant) (hB : D.boundaryCount=10) : TenModels D := by
  obtain ⟨⟨K⟩,_⟩ := SmallCore.B10_quad D hρ hB
  let T := B10Fans.data K hρ hB
  have hd := B10Fans.lengths_domain K hρ hB
  obtain ⟨row,hrow,hkey,hfaces,htransport⟩ := fan_row_exists
    (T.count 0) (T.count 1) (T.count 2) (T.count 3)
    (hd.1 0) (hd.1 1) (hd.1 2) (hd.1 3) hd.2
  have hcheck : FanSchema.check row.source T.lengths=true := by
    have h := FanSchema.row_check hrow
    simpa only [hkey,FourCycleWord.Data.lengths] using h
  let R := B10Identification.realization K hρ hB row.source hcheck
  exact TenModels.of_fan_row row hrow (R.transport row.transport htransport)

end
end DiskCovering.N14.Lower.Classification
