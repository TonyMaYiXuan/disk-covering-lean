module

public import DiskCovering.N14.Lower.Classification.B11Fans
public import DiskCovering.N14.Lower.Classification.Normalization344
public import DiskCovering.N14.Lower.Classification.ElevenOwnerFrame
public import DiskCovering.N14.Lower.Classification.TableIdentification

@[expose] public section

/-! The actual three-guard word is recut at its unique length-three fan.
The original eleven owners are all retained, and the same inner/guard
cyclic relabelling is used for every face and every subsequent rod. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.SmallCore DiskCovering.N14.Lower.Classification.Normalization344
noncomputable section

private theorem index_cases : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide +kernel

private theorem start_eq_guard (j : Fin 3) : Normalization344.start j=EarSchema.guard j := by
  have h : ∀ j : Fin 3, Normalization344.start j=EarSchema.guard j := by decide +kernel
  exact h j

structure NormalizedB11 {ρ : ℝ} (D : ActualBoundaryData ρ) where
  small : ρ < radiusMajorant
  boundary_eq : D.boundaryCount=11
  core : TriangleCore D
  cut : Fin 3
  pattern : Normalization344.Pattern (B11Fans.data core small boundary_eq) cut

def normalize_eleven {ρ : ℝ} (D : ActualBoundaryData ρ)
    (hρ : ρ < radiusMajorant) (hB : D.boundaryCount=11) : NormalizedB11 D := by
  let K := Classical.choice (SmallCore.B11_triangle D hρ hB)
  let H := Normalization344.short_exists (B11Fans.data K hρ hB)
    (B11Fans.count_le_four K hρ hB)
  exact ⟨hρ,hB,K,Classical.choose H,Classical.choose_spec H⟩

namespace NormalizedB11
variable {ρ : ℝ} {D : ActualBoundaryData ρ} (N : NormalizedB11 D)

def data := DiskCovering.N14.Lower.Classification.B11Fans.data N.core N.small N.boundary_eq
def reversed := DiskCovering.N14.Lower.Classification.B11Fans.reversed N.core N.small N.boundary_eq
def frame : ElevenOwnerFrame D :=
  ⟨N.boundary_eq,DiskCovering.N14.Lower.Classification.B11Fans.ownerIndex N.core N.reversed (N.data.start N.cut),N.reversed⟩

def inner (j : Fin 3) : Fin D.prepared.m := N.core.label (DiskCovering.N14.Lower.Classification.Normalization344.rotate N.cut j)

theorem inner_injective : Function.Injective N.inner :=
  N.core.injective.comp (DiskCovering.N14.Lower.Classification.Normalization344.rotateEquiv N.cut).injective

theorem inner_inside (j : Fin 3) : N.inner j∉D.prepared.toPreparedCover.boundaryOwners :=
  N.core.inner _

theorem frame_reindex (i : Fin 11) :
    N.frame.index i=DiskCovering.N14.Lower.Classification.B11Fans.ownerIndex N.core N.reversed ((N.data.start N.cut+i.val)%11) := by
  apply Fin.ext
  have hi := i.isLt
  have hc := DiskCovering.N14.Lower.Classification.Normalization344.cut_lt N.data N.cut
  have hs := (DiskCovering.N14.Lower.Classification.B11Fans.start N.core).isLt
  simp only [N.boundary_eq] at hs
  cases hr : N.reversed <;>
    simp only [frame,DiskCovering.N14.Lower.Classification.ElevenOwnerFrame.index,DiskCovering.N14.Lower.Classification.B11Fans.ownerIndex,hr,N.boundary_eq,
      Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem edge_reindex (i : Fin 11) :
    N.frame.edgeIndex i=DiskCovering.N14.Lower.Classification.B11Fans.edgeIndex N.core N.reversed ((N.data.start N.cut+i.val)%11) := by
  apply Fin.ext
  have hi := i.isLt
  have hc := DiskCovering.N14.Lower.Classification.Normalization344.cut_lt N.data N.cut
  have hs := (DiskCovering.N14.Lower.Classification.B11Fans.start N.core).isLt
  simp only [N.boundary_eq] at hs
  cases hr : N.reversed <;>
    simp only [frame,DiskCovering.N14.Lower.Classification.ElevenOwnerFrame.edgeIndex,DiskCovering.N14.Lower.Classification.ElevenOwnerFrame.index,DiskCovering.N14.Lower.Classification.EarPatterns.next,
      DiskCovering.N14.Lower.Classification.B11Fans.edgeIndex,DiskCovering.N14.Lower.Classification.B11Fans.ownerIndex,hr,N.boundary_eq,
      Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem word (i : Fin 11) :
    D.ringInner N.small N.boundary_eq (N.frame.edgeIndex i)=N.inner (DiskCovering.N14.Lower.Classification.Normalization344.block i.val) := by
  have h := DiskCovering.N14.Lower.Classification.Normalization344.reindexed_word N.data N.cut N.pattern i.val i.isLt
  change DiskCovering.N14.Lower.Classification.B11MixedWord.word N.small N.boundary_eq
      (DiskCovering.N14.Lower.Classification.B11Fans.edgeIndex N.core N.reversed ((N.data.start N.cut+i.val)%11))=
        N.inner (DiskCovering.N14.Lower.Classification.Normalization344.block i.val) at h
  rw [← N.edge_reindex i] at h
  exact h

theorem word_on_block (j : Fin 3) (i : Fin 11)
    (hi : DiskCovering.N14.Lower.Classification.EarSchema.guard j ≤ i.val ∧ i.val < DiskCovering.N14.Lower.Classification.EarSchema.guard j+DiskCovering.N14.Lower.Classification.EarSchema.count j) :
    D.ringInner N.small N.boundary_eq (N.frame.edgeIndex i)=N.inner j := by
  have he : DiskCovering.N14.Lower.Classification.Normalization344.block i.val=j := by
    rcases index_cases j with rfl | rfl | rfl <;>
      norm_num [DiskCovering.N14.Lower.Classification.EarSchema.guard,DiskCovering.N14.Lower.Classification.EarSchema.count,Fin.ext_iff] at hi
    all_goals simp only [DiskCovering.N14.Lower.Classification.Normalization344.block]; split_ifs <;> omega
  rw [N.word,he]

def guardPermutation : Fin 3≃Fin 3 :=
  (DiskCovering.N14.Lower.Classification.Normalization344.rotateEquiv 2).trans (DiskCovering.N14.Lower.Classification.Normalization344.rotateEquiv N.cut)

theorem guardPermutation_apply (j : Fin 3) :
    N.guardPermutation j=DiskCovering.N14.Lower.Classification.Normalization344.rotate N.cut ⟨(j.val+2)%3,by omega⟩ := by
  apply Fin.ext
  simp [guardPermutation,DiskCovering.N14.Lower.Classification.Normalization344.rotateEquiv,DiskCovering.N14.Lower.Classification.Normalization344.rotate,Nat.add_comm]

def guardBinding : N.frame.GuardBinding N.core where
  permutation := N.guardPermutation
  at_guard k := by
    have hp := DiskCovering.N14.Lower.Classification.Normalization344.guard_before N.data N.cut N.pattern k
    rw [start_eq_guard] at hp
    rw [← N.guardPermutation_apply k] at hp
    have hc := DiskCovering.N14.Lower.Classification.Normalization344.cut_lt N.data N.cut
    have hi := N.data.lt (N.guardPermutation k)
    have hg := (DiskCovering.N14.Lower.Classification.ElevenOwnerFrame.guardIndex k).isLt
    have he : N.data.position (N.guardPermutation k)=
        (N.data.start N.cut+(DiskCovering.N14.Lower.Classification.ElevenOwnerFrame.guardIndex k).val)%11 := by
      change (N.data.position (N.guardPermutation k)+11-N.data.start N.cut)%11=
        DiskCovering.N14.Lower.Classification.EarSchema.guard k at hp
      change DiskCovering.N14.Lower.Classification.EarSchema.guard k < 11 at hg
      change _=(N.data.start N.cut+DiskCovering.N14.Lower.Classification.EarSchema.guard k)%11
      omega
    rw [N.frame_reindex,← he]
    exact (DiskCovering.N14.Lower.Classification.B11Fans.index_position N.core N.boundary_eq N.reversed (N.guardPermutation k)).symm

theorem ear_key : ∃key∈DiskCovering.N14.Lower.Classification.ModelInput.earKeys,∀v : Fin 11,v∈N.frame.ears ↔ v.val∈key :=
  N.guardBinding.semantic_key N.small

def siteMap (k : ℕ) : Fin D.prepared.m :=
  if hk : k < 11 then D.cycle.owner (N.frame.index ⟨k,hk⟩)
  else if hk' : k < 14 then N.inner ⟨k-11,by omega⟩ else N.inner 0

theorem siteMap_outer (i : Fin 11) : N.siteMap i.val=D.cycle.owner (N.frame.index i) := by
  simp only [siteMap,dite_eq_left i.isLt]

theorem siteMap_inner (j : Fin 3) : N.siteMap (11+j.val)=N.inner j := by
  have hn : ¬11+j.val < 11 := by omega
  have hp : 11+j.val < 14 := by have := j.isLt; omega
  simp only [siteMap,dite_eq_right hn,dite_eq_left hp,Nat.add_sub_cancel_left]

theorem siteMap_injective : Function.Injective (fun i : Fin 14 => N.siteMap i.val) := by
  intro i j hij
  have hi14 := i.isLt
  have hj14 := j.isLt
  by_cases hi : i.val < 11 <;> by_cases hj : j.val < 11
  · simp only [siteMap,dite_eq_left hi,dite_eq_left hj] at hij
    exact Fin.ext (congrArg (fun x : Fin 11 => x.val)
      (N.frame.index_injective (D.cycle.owner_injective hij)))
  · simp only [siteMap,dite_eq_left hi,dite_eq_right hj,dite_eq_left hj14] at hij
    exact (N.inner_inside ⟨j.val-11,by omega⟩ (hij ▸ D.cycle.owner_boundary _)).elim
  · simp only [siteMap,dite_eq_right hi,dite_eq_left hi14,dite_eq_left hj] at hij
    exact (N.inner_inside ⟨i.val-11,by omega⟩ (hij.symm ▸ D.cycle.owner_boundary _)).elim
  · simp only [siteMap,dite_eq_right hi,dite_eq_left hi14,dite_eq_right hj,dite_eq_left hj14] at hij
    have he := congrArg Fin.val (N.inner_injective hij)
    apply Fin.ext
    dsimp only [Fin.val_mk] at he
    omega

theorem siteMap_surjective : Function.Surjective (fun i : Fin 14 => N.siteMap i.val) := by
  have hm := D.fourteen_of_eleven_owners N.small N.boundary_eq
  let g : Fin 14→Fin 14 := fun i => ⟨(N.siteMap i.val).val,by
    simpa only [hm] using (N.siteMap i.val).isLt⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply N.siteMap_injective
    apply Fin.ext
    exact congrArg (fun x : Fin 14 => x.val) hij
  intro x
  let x' : Fin 14 := ⟨x.val,by simpa only [hm] using x.isLt⟩
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hg x'
  refine ⟨i,Fin.ext ?_⟩
  exact congrArg (fun x : Fin 14 => x.val) hi

def site : Fin 14≃Fin D.prepared.m :=
  Equiv.ofBijective (fun i : Fin 14 => N.siteMap i.val) ⟨N.siteMap_injective,N.siteMap_surjective⟩

theorem site_outer (i : Fin 11) :
    N.site ⟨i.val,by have := i.isLt; omega⟩=D.cycle.owner (N.frame.index i) := N.siteMap_outer i

theorem site_outer_exact (i : Fin 14) :
    i.val < 11 ↔ N.site i∈D.prepared.toPreparedCover.boundaryOwners := by
  change i.val < 11 ↔ N.siteMap i.val∈_
  by_cases hi : i.val < 11
  · simp only [hi,true_iff,siteMap]
    exact D.cycle.owner_boundary _
  · simp only [hi,false_iff,siteMap,dite_eq_left i.isLt]
    exact N.inner_inside _

theorem siteAt_outer (i : Fin 11) :
    DiskCovering.N14.Lower.Classification.TableIdentification.siteAt N.site i.val=D.cycle.owner (N.frame.index i) := by
  have hi : i.val < 14 := by have := i.isLt; omega
  simp only [DiskCovering.N14.Lower.Classification.TableIdentification.siteAt,dite_eq_left hi]
  exact N.site_outer i

theorem siteAt_inner (j : Fin 3) : DiskCovering.N14.Lower.Classification.TableIdentification.siteAt N.site (11+j.val)=N.inner j := by
  have hi : 11+j.val < 14 := by have := j.isLt; omega
  simp only [DiskCovering.N14.Lower.Classification.TableIdentification.siteAt,dite_eq_left hi]
  exact N.siteMap_inner j

end NormalizedB11
end
end DiskCovering.N14.Lower.Classification
