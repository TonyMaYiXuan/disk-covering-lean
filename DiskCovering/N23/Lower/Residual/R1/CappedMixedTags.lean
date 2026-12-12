module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixedBudget
public import DiskCovering.N23.Lower.Classification.SharedEarPatchPairGeometry

@[expose] public section

/-! Exact counts of the original retained N/P and P/P owner classes.
The deleted charge is the second occurrence of the one common owner. -/

namespace DiskCovering.N23.Lower.Residual.R1.CappedMixedTags

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Energy.SupportCapacity
open DiskCovering.N23.Lower.Residual.R1.CappedMixedBudget DiskCovering.N23.Lower.Residual.R1.CappedRepeatedResource
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def npTag (n : NormalFace D S) (f : PatchFace D S) : Charge D S → Kind
  | .inl g => if g=n then .shared else .normal
  | .inr (g,_) => if g=f then .far else .port

theorem np_normal_filter (n : NormalFace D S) (f : PatchFace D S) (j : Fin 2) :
    (retained D S (.inr (f,j))).filter (fun c => npTag D S n f c=.normal)=
      ((Finset.univ : Finset (NormalFace D S)).erase n).image
        (fun g => (Sum.inl g : Charge D S)) := by
  ext c
  rw [Finset.mem_filter]
  cases c with
  | inl g => by_cases h : g=n <;> simp [retained,npTag,h]
  | inr p =>
    rcases p with ⟨g,k⟩
    by_cases h : g=f <;> simp [retained,npTag,h]

theorem np_port_filter (n : NormalFace D S) (f : PatchFace D S) (j : Fin 2) :
    (retained D S (.inr (f,j))).filter (fun c => npTag D S n f c=.port)=
      (((Finset.univ : Finset (PatchFace D S)).erase f) ×ˢ
        (Finset.univ : Finset (Fin 2))).image
          (fun p => (Sum.inr p : Charge D S)) := by
  ext c
  rw [Finset.mem_filter]
  cases c with
  | inl g => by_cases h : g=n <;> simp [retained,npTag,h]
  | inr p =>
    rcases p with ⟨g,k⟩
    by_cases h : g=f <;> simp [retained,npTag,h]

theorem np_far_filter (n : NormalFace D S) (f : PatchFace D S) (j : Fin 2) :
    (retained D S (.inr (f,j))).filter (fun c => npTag D S n f c=.far)=
      {(.inr (f,Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.otherPort j) : Charge D S)} := by
  ext c
  rw [Finset.mem_filter]
  cases c with
  | inl g => by_cases h : g=n <;> simp [retained,npTag,h]
  | inr p =>
    rcases p with ⟨g,k⟩
    by_cases h : g=f
    · subst g
      fin_cases j <;> fin_cases k <;> simp [retained,npTag,Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.otherPort]
    · simp [retained,npTag,h]

theorem np_shared_filter (n : NormalFace D S) (f : PatchFace D S) (j : Fin 2) :
    (retained D S (.inr (f,j))).filter (fun c => npTag D S n f c=.shared)=
      {(.inl n : Charge D S)} := by
  ext c
  rw [Finset.mem_filter]
  cases c with
  | inl g => by_cases h : g=n <;> simp [retained,npTag,h]
  | inr p =>
    rcases p with ⟨g,k⟩
    by_cases h : g=f <;> simp [retained,npTag,h]

theorem np_counts (n : NormalFace D S) (f : PatchFace D S) (j : Fin 2) :
    count (retained D S (.inr (f,j))) (npTag D S n f) .normal=Fintype.card (NormalFace D S)-1 ∧
    count (retained D S (.inr (f,j))) (npTag D S n f) .port=2*(Fintype.card (PatchFace D S)-1) ∧
    count (retained D S (.inr (f,j))) (npTag D S n f) .far=1 ∧
    count (retained D S (.inr (f,j))) (npTag D S n f) .shared=1 := by
  unfold count
  rw [np_normal_filter,np_port_filter,np_far_filter,np_shared_filter]
  rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h),
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj h),
    Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ n),
    Finset.card_erase_of_mem (Finset.mem_univ f)]
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton,Nat.mul_comm,true_and]

def ppTag {hz : ShellNeighbors D S} (P : SharedPatchPair D S hz) : Charge D S → Kind
  | .inl _ => .normal
  | .inr (g,k) =>
    if g=P.left ∧ k=P.leftPort then .shared
    else if g=P.left ∨ g=P.right then .far else .port

theorem pp_normal_filter {hz : ShellNeighbors D S} (P : SharedPatchPair D S hz) :
    (retained D S (.inr (P.right,P.rightPort))).filter (fun c => ppTag D S P c=.normal)=
      (Finset.univ : Finset (NormalFace D S)).image
        (fun g => (Sum.inl g : Charge D S)) := by
  ext c
  rw [Finset.mem_filter]
  cases c with
  | inl n => simp [retained,ppTag]
  | inr p =>
    rcases p with ⟨g,k⟩
    by_cases h0 : g=P.left ∧ k=P.leftPort <;>
      by_cases h1 : g=P.left ∨ g=P.right <;> simp [retained,ppTag,h0,h1]

theorem pp_port_filter {hz : ShellNeighbors D S} (P : SharedPatchPair D S hz) :
    (retained D S (.inr (P.right,P.rightPort))).filter (fun c => ppTag D S P c=.port)=
      ((((Finset.univ : Finset (PatchFace D S)).erase P.left).erase P.right) ×ˢ
        (Finset.univ : Finset (Fin 2))).image
          (fun p => (Sum.inr p : Charge D S)) := by
  ext c
  rw [Finset.mem_filter]
  cases c with
  | inl n => simp [retained,ppTag]
  | inr p =>
    rcases p with ⟨g,k⟩
    by_cases hl : g=P.left <;> by_cases hr : g=P.right <;>
      by_cases hk : k=P.leftPort <;> simp [retained,ppTag,hl,hr,hk,P.distinct.symm]

theorem pp_shared_filter {hz : ShellNeighbors D S} (P : SharedPatchPair D S hz) :
    (retained D S (.inr (P.right,P.rightPort))).filter (fun c => ppTag D S P c=.shared)=
      {(.inr (P.left,P.leftPort) : Charge D S)} := by
  ext c
  rw [Finset.mem_filter]
  cases c with
  | inl n => simp [retained,ppTag]
  | inr p =>
    rcases p with ⟨g,k⟩
    by_cases hl : g=P.left
    · subst g
      by_cases hk : k=P.leftPort <;> simp [retained,ppTag,P.distinct,hk]
    · by_cases hr : g=P.right <;> simp [retained,ppTag,hl,hr,P.distinct.symm]

theorem pp_far_filter {hz : ShellNeighbors D S} (P : SharedPatchPair D S hz) :
    (retained D S (.inr (P.right,P.rightPort))).filter (fun c => ppTag D S P c=.far)=
      {(.inr (P.left,P.leftFar) : Charge D S),.inr (P.right,P.rightFar)} := by
  ext c
  rw [Finset.mem_filter]
  cases c with
  | inl n => simp [retained,ppTag]
  | inr p =>
    rcases p with ⟨g,k⟩
    by_cases hl : g=P.left
    · subst g
      have hneq := P.distinct
      have hfin : k≠P.leftPort ↔ k=P.leftFar := by
        dsimp only [Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.leftFar]
        generalize P.leftPort=j
        fin_cases j <;> fin_cases k <;> norm_num [Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.otherPort]
      simp only [retained,Finset.mem_erase,Finset.mem_univ,
        and_true,Sum.inr.injEq,Prod.mk.injEq,ppTag,ite_true,true_and,
        true_or,Finset.mem_insert,Finset.mem_singleton]
      have hfar_ne : P.leftPort ≠ P.leftFar := by
        unfold Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.leftFar
        generalize P.leftPort = j
        fin_cases j <;> decide +kernel
      by_cases hk : k=P.leftPort
      · simp [hk,hneq,hfar_ne]
      · simp [hneq,hfin.mp hk,hfar_ne.symm]
    · by_cases hr : g=P.right
      · subst g
        have hfin : k≠P.rightPort ↔ k=P.rightFar := by
          dsimp only [Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.rightFar]
          generalize P.rightPort=j
          fin_cases j <;> fin_cases k <;> norm_num [Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.otherPort]
        simp [retained,ppTag,hl,hfin]
      · simp [retained,ppTag,hl,hr]

theorem pp_counts {hz : ShellNeighbors D S} (P : SharedPatchPair D S hz) :
    count (retained D S (.inr (P.right,P.rightPort))) (ppTag D S P) .normal=Fintype.card (NormalFace D S) ∧
    count (retained D S (.inr (P.right,P.rightPort))) (ppTag D S P) .port=2*(Fintype.card (PatchFace D S)-2) ∧
    count (retained D S (.inr (P.right,P.rightPort))) (ppTag D S P) .far=2 ∧
    count (retained D S (.inr (P.right,P.rightPort))) (ppTag D S P) .shared=1 := by
  have hr : P.right ∈ (Finset.univ : Finset (PatchFace D S)).erase P.left :=
    Finset.mem_erase.mpr ⟨P.distinct.symm,Finset.mem_univ _⟩
  have hfar : (Sum.inr (P.left,P.leftFar) : Charge D S) ≠ .inr (P.right,P.rightFar) := by
    intro he
    exact P.distinct (congrArg Prod.fst (Sum.inr.inj he))
  unfold count
  rw [pp_normal_filter,pp_port_filter,pp_far_filter,pp_shared_filter]
  rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h),
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj h),
    Finset.card_product,Finset.card_erase_of_mem hr,
    Finset.card_erase_of_mem (Finset.mem_univ P.left),Finset.card_pair hfar]
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton,
    Nat.sub_sub,Nat.mul_comm,true_and]

theorem cap_singleton {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (tag : ι → Kind) (cap : ι → Prop) [DecidablePred cap]
    (c : ι) (hshared : s.filter (fun a => tag a=.shared)={c}) :
    capCount s tag cap .shared=if cap c then 1 else 0 := by
  have he : (s.filter cap).filter (fun a => tag a=.shared)=
      (s.filter (fun a => tag a=.shared)).filter cap := by
    ext a
    simp only [Finset.mem_filter]
    tauto
  unfold DiskCovering.N23.Lower.Residual.R1.CappedMixedBudget.capCount count
  rw [he,hshared,Finset.filter_singleton]
  by_cases hc : cap c <;> simp [hc]

end
end DiskCovering.N23.Lower.Residual.R1.CappedMixedTags
