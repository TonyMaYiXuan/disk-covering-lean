module

public import DiskCovering.N23.Lower.Classification.R1OwnerBudget
public import DiskCovering.N23.Lower.Classification.R1RepeatedNormal
public import DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput

@[expose] public section

/-! Group the actual normal faces by their physical supporting owners.
The normal-face count and repeated-owner count are derived finite
quantities. A geometric constructor supplies the actual collision lemma;
no matching, independently movable owner or duplicate arc is introduced.
B14 and B15 constructors discharge that lemma from their original collars.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem chargeEdge_bijective (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size) :
    Function.Bijective (chargeEdge D S hz) := by
  have hinj:=chargeEdge_injective D S hz
  refine ⟨hinj,?_⟩
  have himage : (Finset.univ.image (chargeEdge D S hz) :
      Finset (Fin D.centralBoundary.size))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,
      Finset.card_univ,Fintype.card_fin,hfull]
  intro i
  have hi : i∈Finset.univ.image (chargeEdge D S hz) := by
    rw [himage]
    exact Finset.mem_univ i
  obtain ⟨c,_,hc⟩:=Finset.mem_image.mp hi
  exact ⟨c,hc⟩

theorem complete_fiber_image (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (j : Fin D.centralAngularCycle.K) :
    (selectedFiber D S hz (D.centralAngularCycle.usedOwner j)).image
        (chargeEdge D S hz)=D.centralAngularCycle.supportFiber j := by
  ext i
  constructor
  · intro hi
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hi
    apply (D.centralAngularCycle.mem_supportFiber _ j).2
    rw [D.centralAngularCycle_support]
    exact (mem_selectedFiber D S hz _ c).1 hc
  · intro hi
    obtain ⟨c,hc⟩:=(chargeEdge_bijective D S hz hfull).2 i
    refine Finset.mem_image.mpr ⟨c,?_,hc⟩
    apply (mem_selectedFiber D S hz _ c).2
    have h:=(D.centralAngularCycle.mem_supportFiber i j).1 hi
    rw [D.centralAngularCycle_support] at h
    change D.supportOwner (chargeEdge D S hz c)=_
    rwa [hc]

theorem complete_multiplicity (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (j : Fin D.centralAngularCycle.K) :
    selectedMultiplicity D S hz (D.centralAngularCycle.usedOwner j)=
      D.centralAngularCycle.multiplicity j := by
  have h:=congrArg Finset.card (complete_fiber_image D S hz hfull j)
  rw [Finset.card_image_of_injective _ (chargeEdge_injective D S hz)] at h
  exact h

theorem complete_repeated_image (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size) :
    D.centralAngularCycle.repeatedOwners.image D.centralAngularCycle.usedOwner=
      selectedRepeatedOwners D S hz := by
  ext o
  constructor
  · intro ho
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ho
    apply (mem_selectedRepeatedOwners D S hz _).2
    rw [complete_multiplicity D S hz hfull]
    exact (Finset.mem_filter.mp hj).2
  · intro ho
    let u : {o : Fin D.B // o∈selectedUsedOwners D S hz}:=
      ⟨o,(Finset.mem_filter.mp ho).1⟩
    let j:=selectedOwnerSlot D S hz u
    have hj : j∈D.centralAngularCycle.repeatedOwners := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      exact ((mem_selectedRepeatedOwners D S hz o).1 ho).trans
        (selectedMultiplicity_le_original D S hz u)
    exact Finset.mem_image.mpr ⟨j,hj,selectedOwnerSlot_spec D S hz u⟩

theorem complete_repeated_card (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size) :
    (selectedRepeatedOwners D S hz).card=D.centralAngularCycle.repeatedOwners.card := by
  rw [←complete_repeated_image D S hz hfull,
    Finset.card_image_of_injective _ D.centralAngularCycle.usedOwner_injective]

structure Data : Prop where
  shell_neighbors : ShellNeighbors D S
  no_patch : Fintype.card (PatchFace D S)=0
  collision : ∀ f g : NormalFace D S,f≠g →
    chargeOwner D S shell_neighbors (.inl f)=chargeOwner D S shell_neighbors (.inl g) →
    ∃ P : NormalPair D S,(P.left=f ∧ P.right=g) ∨ (P.left=g ∧ P.right=f)

namespace Data
variable {D S} (G : Data D S)

include G in
theorem patch_false (f : PatchFace D S) : False := by
  have hp : 0<Fintype.card (PatchFace D S) := by
    simpa only [Finset.card_univ] using
      (Finset.card_pos.mpr ⟨f,Finset.mem_univ f⟩ :
        0<(Finset.univ : Finset (PatchFace D S)).card)
  rw [G.no_patch] at hp
  omega

include G in
theorem every_face_normal (f : Face D S) : normal D S f := by
  by_contra hf
  exact G.patch_false ⟨f,hf⟩

include G in
def normalEquiv : NormalFace D S ≃ Face D S where
  toFun:=Subtype.val
  invFun f:=⟨f,G.every_face_normal f⟩
  left_inv _:=rfl
  right_inv _:=rfl

def normalOwner (f : NormalFace D S) : Fin D.B:=
  chargeOwner D S G.shell_neighbors (.inl f)

def normalFiber (o : Fin D.B) : Finset (NormalFace D S):=
  Finset.univ.filter (fun f=>G.normalOwner f=o)

theorem mem_normalFiber (o : Fin D.B) (f : NormalFace D S) :
    f∈G.normalFiber o ↔ G.normalOwner f=o := by
  simp only [normalFiber,Finset.mem_filter,Finset.mem_univ,true_and]

theorem normalFiber_image (o : Fin D.B) :
    (G.normalFiber o).image (fun f=>(Sum.inl f : Charge D S))=
      selectedFiber D S G.shell_neighbors o := by
  ext c
  cases c with
  | inl f =>
    simp only [Finset.mem_image,Sum.inl.injEq,mem_normalFiber,
      mem_selectedFiber,normalOwner]
    constructor
    · rintro ⟨g,hg,hgf⟩
      subst g
      exact hg
    · intro hf
      exact ⟨f,hf,rfl⟩
  | inr p => exact (G.patch_false p.1).elim

theorem normalFiber_card (o : Fin D.B) :
    (G.normalFiber o).card=selectedMultiplicity D S G.shell_neighbors o := by
  have h:=congrArg Finset.card (G.normalFiber_image o)
  rw [Finset.card_image_of_injective _ (by
    intro f g he
    exact Sum.inl.inj he)] at h
  exact h

def usedOwners : Finset (Fin D.B):=selectedUsedOwners D S G.shell_neighbors
def repeatedOwners : Finset (Fin D.B):=selectedRepeatedOwners D S G.shell_neighbors
def singleOwners : Finset (Fin D.B):=G.usedOwners\G.repeatedOwners

abbrev SingleOwner:=↥G.singleOwners
abbrev PairOwner:=↥G.repeatedOwners

theorem repeated_subset_used : G.repeatedOwners⊆G.usedOwners := by
  intro o ho
  exact (Finset.mem_filter.mp ho).1

def normalCount (_G : Data D S) : ℕ:=Fintype.card (NormalFace D S)
def repeatCount : ℕ:=G.repeatedOwners.card

theorem used_count : G.usedOwners.card+G.repeatCount=G.normalCount := by
  have h:=selected_counts D S G.shell_neighbors
  rw [charge_card D S,G.no_patch,mul_zero,add_zero] at h
  exact h

theorem pair_type_count : Fintype.card G.PairOwner=G.repeatCount := by
  rw [Fintype.card_coe]
  rfl

theorem single_pair_count :
    Fintype.card G.SingleOwner+2*Fintype.card G.PairOwner=G.normalCount := by
  have hcard : G.singleOwners.card=G.usedOwners.card-G.repeatedOwners.card := by
    change (G.usedOwners\G.repeatedOwners).card=_
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr G.repeated_subset_used]
  have hle:=Finset.card_le_card G.repeated_subset_used
  have hused:=G.used_count
  simp only [Fintype.card_coe]
  change G.singleOwners.card+2*G.repeatedOwners.card=G.normalCount
  change G.usedOwners.card+G.repeatedOwners.card=G.normalCount at hused
  omega

theorem normalOwner_used (f : NormalFace D S) : G.normalOwner f∈G.usedOwners :=
  Finset.mem_image.mpr ⟨Sum.inl f,Finset.mem_univ _,rfl⟩

theorem single_pair_ne (o : G.SingleOwner) (p : G.PairOwner) : o.val≠p.val := by
  intro he
  exact (Finset.mem_sdiff.mp o.property).2 (he.symm ▸ p.property)

theorem single_fiber_card (o : G.SingleOwner) : (G.normalFiber o.val).card=1 := by
  rw [G.normalFiber_card]
  have hu:=(mem_selectedUsedOwners D S G.shell_neighbors o.val).1
    (Finset.mem_sdiff.mp o.property).1
  have hr : ¬2≤selectedMultiplicity D S G.shell_neighbors o.val := by
    intro h
    exact (Finset.mem_sdiff.mp o.property).2
      ((mem_selectedRepeatedOwners D S G.shell_neighbors o.val).2 h)
  omega

theorem pair_fiber_card (o : G.PairOwner) : (G.normalFiber o.val).card=2 := by
  rw [G.normalFiber_card]
  have hl:=(mem_selectedRepeatedOwners D S G.shell_neighbors o.val).1 o.property
  have hu:=selectedMultiplicity_le_two D S G.shell_neighbors o.val
  omega

def single (o : G.SingleOwner) : NormalFace D S:=
  Classical.choose (Finset.card_eq_one.mp (G.single_fiber_card o))

theorem single_fiber (o : G.SingleOwner) : G.normalFiber o.val={G.single o}:=
  Classical.choose_spec (Finset.card_eq_one.mp (G.single_fiber_card o))

theorem single_owner (o : G.SingleOwner) : G.normalOwner (G.single o)=o.val := by
  apply (G.mem_normalFiber _ _).1
  rw [G.single_fiber]
  exact Finset.mem_singleton_self _

theorem pair_exists (o : G.PairOwner) :
    ∃ P : NormalPair D S,G.normalFiber o.val={P.left,P.right} := by
  obtain ⟨f,g,hfg,hfiber⟩:=Finset.card_eq_two.mp (G.pair_fiber_card o)
  have hf : G.normalOwner f=o.val := by
    apply (G.mem_normalFiber _ _).1
    rw [hfiber]
    simp
  have hg : G.normalOwner g=o.val := by
    apply (G.mem_normalFiber _ _).1
    rw [hfiber]
    simp
  obtain ⟨P,hP | hP⟩:=G.collision f g hfg (hf.trans hg.symm)
  · exact ⟨P,by rw [hP.1,hP.2];exact hfiber⟩
  · exact ⟨P,by rw [hP.1,hP.2];simpa only [Finset.pair_comm] using hfiber⟩

def pair (o : G.PairOwner) : NormalPair D S:=Classical.choose (G.pair_exists o)

theorem pair_fiber (o : G.PairOwner) : G.normalFiber o.val={(G.pair o).left,(G.pair o).right}:=
  Classical.choose_spec (G.pair_exists o)

theorem pair_left_owner (o : G.PairOwner) : G.normalOwner (G.pair o).left=o.val := by
  apply (G.mem_normalFiber _ _).1
  rw [G.pair_fiber]
  simp

theorem pair_right_owner (o : G.PairOwner) : G.normalOwner (G.pair o).right=o.val := by
  apply (G.mem_normalFiber _ _).1
  rw [G.pair_fiber]
  simp

theorem pair_owner (o : G.PairOwner) : (G.pair o).owner=o.val := G.pair_left_owner o
theorem pair_arc (o : G.PairOwner) : (G.pair o).arc=(Energy.Analytic.RadialStrictVoronoiCover.arc D) o.val :=
  congrArg (Energy.Analytic.RadialStrictVoronoiCover.arc D) (G.pair_owner o)

def pairFace (o : G.PairOwner) (k : Fin 2) : NormalFace D S:=
  ![(G.pair o).left,(G.pair o).right] k

theorem pairFace_owner (o : G.PairOwner) (k : Fin 2) :
    G.normalOwner (G.pairFace o k)=o.val := by
  fin_cases k
  · exact G.pair_left_owner o
  · exact G.pair_right_owner o

theorem pairFace_injective (o : G.PairOwner) : Function.Injective (G.pairFace o) := by
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact ((G.pair o).left_ne_right he).elim
  · exact ((G.pair o).left_ne_right he.symm).elim
  · rfl

abbrev Packet:=G.SingleOwner⊕(G.PairOwner×Fin 2)

def packetFace : G.Packet→NormalFace D S
  | .inl o=>G.single o
  | .inr p=>G.pairFace p.1 p.2

theorem packetFace_injective : Function.Injective G.packetFace := by
  intro a b he
  have ho:=congrArg G.normalOwner he
  cases a with
  | inl o =>
    cases b with
    | inl p =>
      simp only [packetFace,G.single_owner] at ho
      exact congrArg Sum.inl (Subtype.ext ho)
    | inr p =>
      simp only [packetFace,G.single_owner,G.pairFace_owner] at ho
      exact (G.single_pair_ne o p.1 ho).elim
  | inr o =>
    cases b with
    | inl p =>
      simp only [packetFace,G.single_owner,G.pairFace_owner] at ho
      exact (G.single_pair_ne p o.1 ho.symm).elim
    | inr p =>
      obtain ⟨o,i⟩:=o
      obtain ⟨p,j⟩:=p
      simp only [packetFace,G.pairFace_owner] at ho
      have hop : o=p:=Subtype.ext ho
      subst p
      have hij:=G.pairFace_injective o he
      exact congrArg Sum.inr (Prod.ext rfl hij)

theorem packetFace_surjective : Function.Surjective G.packetFace := by
  intro f
  let o:=G.normalOwner f
  have hu : o∈G.usedOwners:=G.normalOwner_used f
  have hf : f∈G.normalFiber o:=(G.mem_normalFiber _ _).2 rfl
  by_cases hr : o∈G.repeatedOwners
  · let p : G.PairOwner:=⟨o,hr⟩
    rw [G.pair_fiber p] at hf
    rcases (show f=(G.pair p).left ∨ f=(G.pair p).right by simpa using hf) with hl | hr
    · exact ⟨.inr (p,0),hl.symm⟩
    · exact ⟨.inr (p,1),hr.symm⟩
  · let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨hu,hr⟩⟩
    rw [G.single_fiber p] at hf
    exact ⟨.inl p,(Finset.mem_singleton.mp hf).symm⟩

def packetEquiv : G.Packet≃NormalFace D S:=
  Equiv.ofBijective G.packetFace ⟨G.packetFace_injective,G.packetFace_surjective⟩

/-- In particular different NN groups share no original normal face. -/
theorem pairs_disjoint {o p : G.PairOwner} {i j : Fin 2}
    (he : G.pairFace o i=G.pairFace p j) : o=p ∧ i=j := by
  have h : (Sum.inr (o,i) : G.Packet)=Sum.inr (p,j):=G.packetFace_injective he
  exact Prod.mk.inj (Sum.inr.inj h)

theorem normal_sum (w : NormalFace D S→ℝ) :
    (∑ f : NormalFace D S,w f)=
      (∑ o : G.SingleOwner,w (G.single o))+
      ∑ o : G.PairOwner,(w (G.pair o).left+w (G.pair o).right) := by
  have h:=Equiv.sum_comp G.packetEquiv w
  change (∑ p : G.Packet,w (G.packetFace p))=∑ f : NormalFace D S,w f at h
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at h
  have hpair (o : G.PairOwner) :
      (∑ i : Fin 2,w (G.pairFace o i))=w (G.pair o).left+w (G.pair o).right := by
    rw [Fin.sum_univ_two]
    rfl
  simp only [packetFace] at h
  simp_rw [hpair] at h
  exact h.symm

/-- The same actual-face bijection is used for turns, phases and any
other real face quantity. -/
theorem face_sum (w : Face D S→ℝ) :
    (∑ f : Face D S,w f)=
      (∑ o : G.SingleOwner,w (G.single o).val)+
      ∑ o : G.PairOwner,(w (G.pair o).left.val+w (G.pair o).right.val) := by
  have h:=Equiv.sum_comp G.normalEquiv w
  change (∑ f : NormalFace D S,w f.val)=∑ f : Face D S,w f at h
  rw [←h]
  exact G.normal_sum (fun f=>w f.val)

theorem owner_sum (w : Fin D.B→ℝ) :
    (∑ o : G.SingleOwner,w o.val)+(∑ o : G.PairOwner,w o.val)=
      ∑ o∈G.usedOwners,w o := by
  rw [Finset.sum_coe_sort,Finset.sum_coe_sort]
  change (∑ o∈G.usedOwners\G.repeatedOwners,w o)+
      (∑ o∈G.repeatedOwners,w o)=_
  rw [Finset.sum_sdiff_eq_sub G.repeated_subset_used]
  ring

/-- Every distinct physical owner arc is paid once. -/
theorem owner_arc_lower :
    1-((D.B : ℝ)-(G.usedOwners.card : ℝ))*(gapCap : ℝ)≤
      (∑ o : G.SingleOwner,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o.val)+(∑ o : G.PairOwner,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o.val) := by
  rw [G.owner_sum]
  have h:=used_deficit_bound D S G.shell_neighbors
  change (∑ o∈G.usedOwners,ownerDeficit D o)≤(D.B : ℝ)*(gapCap : ℝ)-1 at h
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  linarith only [h]

theorem grouped_turn_one :
    (∑ o : G.SingleOwner,edgeTurn D S (G.single o).val)+
      (∑ o : G.PairOwner,
        (edgeTurn D S (G.pair o).left.val+edgeTurn D S (G.pair o).right.val))=1 := by
  rw [←G.face_sum]
  exact edgeTurn_sum D S G.shell_neighbors

theorem grouped_phase_budget :
    (∑ o : G.SingleOwner,edgePhase D S (G.single o).val)+
      (∑ o : G.PairOwner,
        (edgePhase D S (G.pair o).left.val+edgePhase D S (G.pair o).right.val))≤2 := by
  rw [←G.face_sum]
  exact edgePhase_budget D S

def singleNet (η : ℝ) (o : G.SingleOwner) : ℝ:=
  edgeTurn D S (G.single o).val-η*edgePhase D S (G.single o).val

def pairNet (η : ℝ) (o : G.PairOwner) : ℝ:=
  edgeTurn D S (G.pair o).left.val+edgeTurn D S (G.pair o).right.val-
    η*(edgePhase D S (G.pair o).left.val+edgePhase D S (G.pair o).right.val)

theorem net_sum (η : ℝ) :
    (∑ o : G.SingleOwner,G.singleNet η o)+(∑ o : G.PairOwner,G.pairNet η o)=
      1-η*(∑ f : Face D S,edgePhase D S f) := by
  have h:=G.face_sum (fun f=>edgeTurn D S f-η*edgePhase D S f)
  have hpair (o : G.PairOwner) :
      (edgeTurn D S (G.pair o).left.val-η*edgePhase D S (G.pair o).left.val)+
        (edgeTurn D S (G.pair o).right.val-η*edgePhase D S (G.pair o).right.val)=
      G.pairNet η o := by
    unfold pairNet
    ring
  simp_rw [hpair] at h
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,edgeTurn_sum D S G.shell_neighbors] at h
  exact h.symm

theorem net_lower {η : ℝ} (hη : 0≤η) :
    1-2*η≤(∑ o : G.SingleOwner,G.singleNet η o)+(∑ o : G.PairOwner,G.pairNet η o) := by
  rw [G.net_sum]
  have h:=mul_le_mul_of_nonneg_left (edgePhase_budget D S) hη
  linarith only [h]

open DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput

theorem single_net_price (o : G.SingleOwner) :
    G.singleNet (eta : ℝ) o≤(CE : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o.val := by
  have ht:=edgeTurn_le_edgeView D S (G.single o).val
  have hc:=normal_capacity D S (G.single o)
  have ho : D.supportOwner (normalIndex D S (G.single o).val (G.single o).property)=o.val :=
    G.single_owner o
  rw [ho] at hc
  have hp:=DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.normal_bound DiskCovering.N23.Lower.Classification.CapacityBounds.maxArc_le_gapCap
    (D.physical_arc o.val) (edgePhase_mem D S (G.single o).val)
  change edgeView D S (G.single o).val≤E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o.val)
    (edgePhase D S (G.single o).val) at hc
  unfold singleNet
  linarith only [ht,hc,hp]

theorem pair_net_price (o : G.PairOwner) :
    G.pairNet (eta : ℝ) o≤(CH : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o.val := by
  have hg:=(G.pair o).geometric_net_bound
    (show (0 : ℝ)≤(eta : ℝ) by norm_num [eta])
  have hp:=DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.repeated_bound DiskCovering.N23.Lower.Classification.CapacityBounds.maxArc_le_gapCap
    (G.pair o).physical_arc (G.pair o).delta_mem
  rw [G.pair_arc] at hp
  rw [G.pair_arc] at hg
  unfold pairNet
  linarith only [hg,hp]

end Data

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping
