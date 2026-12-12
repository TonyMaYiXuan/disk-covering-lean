module

public import DiskCovering.N14.Lower.Classification.EarCapacity
public import DiskCovering.N14.Lower.Classification.EarPatterns
public import DiskCovering.N14.Lower.Classification.EarSchema

@[expose] public section

/-! Actual ears and actual guard capacities are transported through one
signed indexing of the original eleven-owner circle. This converts the
geometric ear exclusions into the proved nine-key combinatorial criterion. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.SmallCore DiskCovering.N14.Lower.Classification.EarCapacity
noncomputable section

structure ElevenOwnerFrame {ρ : ℝ} (D : ActualBoundaryData ρ) where
  boundary_eq : D.boundaryCount=11
  start : Fin D.boundaryCount
  reversed : Bool

namespace ElevenOwnerFrame
variable {ρ : ℝ} {D : ActualBoundaryData ρ} (F : ElevenOwnerFrame D)

def index (i : Fin 11) : Fin D.boundaryCount :=
  ⟨if F.reversed then (F.start.val+D.boundaryCount-i.val)%D.boundaryCount
    else (F.start.val+i.val)%D.boundaryCount,
    by split_ifs <;> exact Nat.mod_lt _ D.cycle.count_pos⟩

def edgeIndex (i : Fin 11) : Fin D.boundaryCount :=
  if F.reversed then F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i) else F.index i

theorem index_injective : Function.Injective F.index := by
  intro i j hij
  have hv := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  have hs := F.start.isLt
  simp only [F.boundary_eq] at hs
  cases hr : F.reversed <;> simp only [index,hr,F.boundary_eq,
    Bool.false_eq_true,ite_false,ite_true] at hv
  all_goals apply Fin.ext; omega

def equiv : Fin 11≃Fin D.boundaryCount := by
  let g : Fin 11→Fin 11 := fun i => ⟨(F.index i).val,by
    simpa only [F.boundary_eq] using (F.index i).isLt⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply F.index_injective
    apply Fin.ext
    exact congrArg (fun x : Fin 11 => x.val) hij
  apply Equiv.ofBijective F.index
  refine ⟨F.index_injective,?_⟩
  intro x
  let x' : Fin 11 := ⟨x.val,by simpa only [F.boundary_eq] using x.isLt⟩
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hg x'
  refine ⟨i,Fin.ext ?_⟩
  exact congrArg (fun x : Fin 11 => x.val) hi

theorem equiv_apply (i : Fin 11) : F.equiv i=F.index i := rfl

theorem index_next (i : Fin 11) :
    F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i)=if F.reversed then D.previous (F.index i)
      else D.cycle.next (F.index i) := by
  have hi := i.isLt
  have hs := F.start.isLt
  simp only [F.boundary_eq] at hs
  cases hr : F.reversed
  · apply Fin.ext
    simp only [index,DiskCovering.N14.Lower.Classification.EarPatterns.next,hr,F.boundary_eq,
      DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,Bool.false_eq_true,ite_false]
    omega
  · simp only [ite_true]
    apply D.cycle.next_injective
    rw [D.next_previous]
    apply Fin.ext
    simp only [index,DiskCovering.N14.Lower.Classification.EarPatterns.next,hr,F.boundary_eq,
      DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,ite_true]
    omega

theorem index_previous (i : Fin 11) :
    F.index (DiskCovering.N14.Lower.Classification.EarPatterns.previous i)=if F.reversed then D.cycle.next (F.index i)
      else D.previous (F.index i) := by
  have hn : DiskCovering.N14.Lower.Classification.EarPatterns.next (DiskCovering.N14.Lower.Classification.EarPatterns.previous i)=i := by
    apply Fin.ext
    have hi := i.isLt
    dsimp [DiskCovering.N14.Lower.Classification.EarPatterns.next,DiskCovering.N14.Lower.Classification.EarPatterns.previous]
    omega
  have h := F.index_next (DiskCovering.N14.Lower.Classification.EarPatterns.previous i)
  rw [hn] at h
  cases hr : F.reversed
  · simp only [hr,Bool.false_eq_true,ite_false] at h ⊢
    rw [h,D.previous_next]
  · simp only [hr,ite_true] at h ⊢
    rw [h,D.next_previous]

theorem owners_image (i : Fin 11) :
    (DiskCovering.N14.Lower.Classification.EarPatterns.owners i).image F.index={D.previous (F.index i),F.index i,D.cycle.next (F.index i)} := by
  simp only [DiskCovering.N14.Lower.Classification.EarPatterns.owners,Finset.image_insert,Finset.image_singleton,
    F.index_previous,F.index_next]
  cases hr : F.reversed <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  ext v
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem mem_image_iff (S : Finset (Fin 11)) (i : Fin 11) :
    F.index i∈S.image F.index ↔ i∈S := by
  constructor
  · rintro h
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
    exact F.index_injective hji ▸ hj
  · intro h
    exact Finset.mem_image.mpr ⟨i,h,rfl⟩

theorem block_three (start : Fin D.boundaryCount) :
    DiskCovering.N14.Lower.Classification.EarCapacity.block D start 3={start,D.cycle.next start,D.cycle.next (D.cycle.next start)} := by
  have hu : (Finset.univ : Finset (Fin 3))={0,1,2} := by decide
  have h1 : D.cyclicIndex start 1=D.cycle.next start := by
    simpa only [D.cyclicIndex_zero] using D.cyclicIndex_next start 0
  have h2 : D.cyclicIndex start 2=D.cycle.next (D.cycle.next start) := by
    simpa only [h1] using D.cyclicIndex_next start 1
  rw [DiskCovering.N14.Lower.Classification.EarCapacity.block,hu]
  norm_num [Finset.image_insert,Finset.image_singleton,D.cyclicIndex_zero,h1,h2]

def ears : Finset (Fin 11) := by
  classical
  exact Finset.univ.filter fun i => D.IsEar (F.index i)

theorem mem_ears (i : Fin 11) : i∈F.ears ↔ D.IsEar (F.index i) := by
  classical
  simp only [ears,Finset.mem_filter,Finset.mem_univ,true_and]

def earData (hρ : ρ < radiusMajorant) (i : Fin 11) (hi : i∈F.ears) : DiskCovering.N14.Lower.Classification.EarCapacity.EarData D where
  start := D.previous (F.index i)
  face := D.earFace hρ F.boundary_eq (F.index i) ((F.mem_ears i).1 hi)
  face_val := by
    rw [D.earFace_val]
    have h0 : D.earLabel (D.previous (F.index i)) 0=D.cycle.owner (D.previous (F.index i)) := by
      simp [DiskCovering.N14.Lower.Classification.ActualBoundaryData.earLabel,D.cyclicIndex_zero]
    have h1 : D.earLabel (D.previous (F.index i)) 1=D.cycle.owner (F.index i) := by
      have h := D.cyclicIndex_next (D.previous (F.index i)) 0
      simp only [D.cyclicIndex_zero,D.next_previous] at h
      exact congrArg D.cycle.owner h
    have h2 : D.earLabel (D.previous (F.index i)) 2=D.cycle.owner (D.cycle.next (F.index i)) := by
      have h := D.cyclicIndex_next (D.previous (F.index i)) 1
      have h' := D.cyclicIndex_next (D.previous (F.index i)) 0
      simp only [D.cyclicIndex_zero,D.next_previous] at h'
      rw [h'] at h
      exact congrArg D.cycle.owner h
    rw [h0,h1,h2]

theorem earData_owners (hρ : ρ < radiusMajorant) (i : Fin 11) (hi : i∈F.ears) :
    (F.earData hρ i hi).owners=(DiskCovering.N14.Lower.Classification.EarPatterns.owners i).image F.index := by
  rw [EarCapacity.EarData.owners,earData,block_three (D := D),F.owners_image,D.next_previous]

def guardIndex (j : Fin 3) : Fin 11 := ⟨DiskCovering.N14.Lower.Classification.EarSchema.guard j,by
  fin_cases j <;> norm_num [DiskCovering.N14.Lower.Classification.EarSchema.guard]⟩

theorem guardIndex_injective : Function.Injective guardIndex := by
  decide +kernel

theorem guardIndex_mem (j : Fin 3) : guardIndex j∈DiskCovering.N14.Lower.Classification.EarPatterns.guards := by
  have h : ∀ j : Fin 3, guardIndex j∈DiskCovering.N14.Lower.Classification.EarPatterns.guards := by decide +kernel
  exact h j

theorem mem_guards_iff (g : Fin 11) : g∈DiskCovering.N14.Lower.Classification.EarPatterns.guards ↔ ∃j : Fin 3,guardIndex j=g := by
  constructor
  · intro h
    simp only [DiskCovering.N14.Lower.Classification.EarPatterns.guards,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨j,rfl⟩
    exact guardIndex_mem j

structure GuardBinding (K : TriangleCore D) where
  permutation : Fin 3≃Fin 3
  at_guard : ∀j : Fin 3,(K.edge (permutation j)).guard=F.index (guardIndex j)

namespace GuardBinding
variable {F} {K : TriangleCore D} (G : F.GuardBinding K)

include G in
theorem separated : DiskCovering.N14.Lower.Classification.EarCapacity.SeparatedGuards K := by
  intro s i j hi hj
  let v := F.equiv.symm (D.cycle.next s)
  have hv : F.index v=D.cycle.next s := F.equiv.apply_symm_apply _
  have he : DiskCovering.N14.Lower.Classification.EarCapacity.block D s 3=(DiskCovering.N14.Lower.Classification.EarPatterns.owners v).image F.index := by
    rw [block_three (D := D),F.owners_image,hv,D.previous_next]
  have hgi := G.at_guard (G.permutation.symm i)
  have hgj := G.at_guard (G.permutation.symm j)
  simp only [Equiv.apply_symm_apply] at hgi hgj
  rw [he,hgi] at hi
  rw [he,hgj] at hj
  have hc := DiskCovering.N14.Lower.Classification.EarPatterns.unique_guard_in_owners v
    (guardIndex (G.permutation.symm i)) (guardIndex (G.permutation.symm j))
    (guardIndex_mem _) (guardIndex_mem _)
    ((F.mem_image_iff _ _).1 hi) ((F.mem_image_iff _ _).1 hj)
  have hij := guardIndex_injective hc
  exact G.permutation.symm.injective hij

include G in
theorem admissible (hρ : ρ < radiusMajorant) : DiskCovering.N14.Lower.Classification.EarPatterns.Admissible F.ears := by
  classical
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v hv hguard
    obtain ⟨j,hj⟩ := (mem_guards_iff v).1 hguard
    have he := D.ear_not_guard K hρ F.boundary_eq (F.index v) ((F.mem_ears v).1 hv)
      (G.permutation j)
    exact he ((G.at_guard j).trans (congrArg F.index hj))
  · intro v hv
    obtain ⟨i,hi⟩ := DiskCovering.N14.Lower.Classification.EarCapacity.ear_has_guard K (F.earData hρ v hv) hρ F.boundary_eq
    let j := G.permutation.symm i
    have he : (K.edge i).guard=F.index (guardIndex j) := by
      simpa only [j,Equiv.apply_symm_apply] using G.at_guard j
    rw [F.earData_owners,he] at hi
    exact ⟨guardIndex j,guardIndex_mem j,(F.mem_image_iff _ _).1 hi⟩
  · intro v hv w hw hvw hnext
    have hve := (F.mem_ears v).1 hv
    have hwe := (F.mem_ears w).1 hw
    have hi := F.index_next v
    rw [hnext] at hi
    cases hr : F.reversed
    · simp only [hr,Bool.false_eq_true,ite_false] at hi
      exact D.adjacent_ears_impossible hρ F.boundary_eq (F.index v) hve (hi ▸ hwe)
    · simp only [hr,ite_true] at hi
      have he : D.cycle.next (F.index w)=F.index v := by rw [hi,D.next_previous]
      exact D.adjacent_ears_impossible hρ F.boundary_eq (F.index w) hwe (he.symm ▸ hve)
  · intro v hv w hw hvw
    obtain ⟨x,hx⟩ := DiskCovering.N14.Lower.Classification.EarCapacity.ears_overlap K (F.earData hρ v hv) (F.earData hρ w hw)
      hρ F.boundary_eq G.separated
    have hxi := (Finset.mem_inter.mp hx).1
    have hxj := (Finset.mem_inter.mp hx).2
    rw [F.earData_owners] at hxi hxj
    let y := F.equiv.symm x
    have hy : F.index y=x := F.equiv.apply_symm_apply x
    refine ⟨y,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · apply (F.mem_image_iff _ _).1
      simpa only [hy] using hxi
    · apply (F.mem_image_iff _ _).1
      simpa only [hy] using hxj
  · intro v hv w hw hvw g hg hboth
    obtain ⟨j,hj⟩ := (mem_guards_iff g).1 hg
    have hstart : (F.earData hρ v hv).start ≠ (F.earData hρ w hw).start := by
      intro he
      apply hvw
      apply F.index_injective
      have hh := congrArg D.cycle.next he
      simpa only [earData,D.next_previous] using hh
    apply DiskCovering.N14.Lower.Classification.EarCapacity.ears_no_shared_guard K (F.earData hρ v hv) (F.earData hρ w hw)
      hρ F.boundary_eq G.separated hstart (G.permutation j)
    rw [G.at_guard,hj,F.earData_owners,F.earData_owners]
    exact ⟨(F.mem_image_iff _ _).2 hboth.1,(F.mem_image_iff _ _).2 hboth.2⟩

include G in
theorem semantic_key (hρ : ρ < radiusMajorant) :
    ∃key∈DiskCovering.N14.Lower.Classification.ModelInput.earKeys,∀v : Fin 11,v∈F.ears ↔ v.val∈key :=
  DiskCovering.N14.Lower.Classification.EarPatterns.semantic_key (G.admissible hρ)

end GuardBinding
end ElevenOwnerFrame
end
end DiskCovering.N14.Lower.Classification
