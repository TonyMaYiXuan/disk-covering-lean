module

public import DiskCovering.N23.Lower.Classification.R1OwnerCollision

@[expose] public section

/-! Owner fibers for the collision branch. Repeated occurrences are
merged at the same original owner, with its one actual responsibility arc.
The exact remaining deficit is displayed explicitly instead of charging
one physical owner's arc twice and then silently using a distinct-owner
budget. No search or extra geometric premise is used for these identities. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)

open Energy.SupportCapacity
open scoped Classical BigOperators
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def selectedFiber (hz : ShellNeighbors D S) (o : Fin D.B) : Finset (Charge D S) :=
  Finset.univ.filter (fun c => chargeOwner D S hz c=o)
def selectedMultiplicity (hz : ShellNeighbors D S) (o : Fin D.B) : ℕ :=
  (selectedFiber D S hz o).card
def selectedUsedOwners (hz : ShellNeighbors D S) : Finset (Fin D.B) :=
  Finset.univ.image (chargeOwner D S hz)
def selectedRepeatedOwners (hz : ShellNeighbors D S) : Finset (Fin D.B) :=
  (selectedUsedOwners D S hz).filter (fun o => 2≤selectedMultiplicity D S hz o)

theorem mem_selectedFiber (hz : ShellNeighbors D S) (o : Fin D.B) (c : Charge D S) :
    c∈selectedFiber D S hz o ↔ chargeOwner D S hz c=o := by
  simp only [selectedFiber,Finset.mem_filter,Finset.mem_univ,true_and]

theorem selectedFiber_cannot_cross_patch (hz : ShellNeighbors D S) (o : Fin D.B)
    (f : PatchFace D S) (c d : Charge D S)
    (hc : c∈selectedFiber D S hz o) (hd : d∈selectedFiber D S hz o)
    (ha : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other f.val 0∈chargeVertices D S c)
    (hb : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other f.val 1∈chargeVertices D S d) : False :=
  same_owner_cannot_cross_patch D S hz c d
    (((mem_selectedFiber D S hz o c).mp hc).trans ((mem_selectedFiber D S hz o d).mp hd).symm)
    f ha hb

theorem mem_selectedUsedOwners (hz : ShellNeighbors D S) (o : Fin D.B) :
    o∈selectedUsedOwners D S hz ↔ 0<selectedMultiplicity D S hz o := by
  constructor
  · intro h
    obtain ⟨c,_,he⟩ := Finset.mem_image.mp h
    exact Finset.card_pos.mpr ⟨c,(mem_selectedFiber D S hz o c).mpr he⟩
  · intro h
    obtain ⟨c,hc⟩ := Finset.card_pos.mp h
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,(mem_selectedFiber D S hz o c).mp hc⟩

theorem mem_selectedRepeatedOwners (hz : ShellNeighbors D S) (o : Fin D.B) :
    o∈selectedRepeatedOwners D S hz ↔ 2≤selectedMultiplicity D S hz o := by
  simp only [selectedRepeatedOwners,Finset.mem_filter,mem_selectedUsedOwners]
  omega

def selectedRepresentative (hz : ShellNeighbors D S)
    (o : {o : Fin D.B // o∈selectedUsedOwners D S hz}) : Charge D S :=
  Classical.choose (Finset.mem_image.mp o.property)

theorem selectedRepresentative_owner (hz : ShellNeighbors D S)
    (o : {o : Fin D.B // o∈selectedUsedOwners D S hz}) :
    chargeOwner D S hz (selectedRepresentative D S hz o)=o.val :=
  (Classical.choose_spec (Finset.mem_image.mp o.property)).2

def selectedOwnerSlot (hz : ShellNeighbors D S)
    (o : {o : Fin D.B // o∈selectedUsedOwners D S hz}) : Fin D.centralAngularCycle.K :=
  D.centralSupportSlot (chargeEdge D S hz (selectedRepresentative D S hz o))

theorem selectedOwnerSlot_spec (hz : ShellNeighbors D S)
    (o : {o : Fin D.B // o∈selectedUsedOwners D S hz}) :
    D.centralAngularCycle.usedOwner (selectedOwnerSlot D S hz o)=o.val :=
  (D.centralSupportSlot_spec _).trans (selectedRepresentative_owner D S hz o)

theorem selectedMultiplicity_le_original (hz : ShellNeighbors D S)
    (o : {o : Fin D.B // o∈selectedUsedOwners D S hz}) :
    selectedMultiplicity D S hz o.val≤D.centralAngularCycle.multiplicity (selectedOwnerSlot D S hz o) := by
  have hsub : (selectedFiber D S hz o.val).image (chargeEdge D S hz)⊆
      D.centralAngularCycle.supportFiber (selectedOwnerSlot D S hz o) := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hi
    apply (D.centralAngularCycle.mem_supportFiber _ _).mpr
    rw [D.centralAngularCycle_support,selectedOwnerSlot_spec D S hz o]
    exact (mem_selectedFiber D S hz o.val c).mp hc
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (chargeEdge_injective D S hz)] at hc
  exact hc

theorem selectedMultiplicity_le_two (hz : ShellNeighbors D S) (o : Fin D.B) :
    selectedMultiplicity D S hz o≤2 := by
  by_cases ho : o∈selectedUsedOwners D S hz
  · exact (selectedMultiplicity_le_original D S hz ⟨o,ho⟩).trans
      (D.centralAngularCycle.actual_multiplicity_le_two _)
  · have hh := (mem_selectedUsedOwners D S hz o).not.mp ho
    omega

theorem selectedRepeated_count_le_two (hz : ShellNeighbors D S) :
    (selectedRepeatedOwners D S hz).card≤2 := by
  let f : {o : Fin D.B // o∈selectedRepeatedOwners D S hz}→
      {j : Fin D.centralAngularCycle.K // j∈D.centralAngularCycle.repeatedOwners} := fun o =>
    ⟨selectedOwnerSlot D S hz ⟨o.val,(Finset.mem_filter.mp o.property).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((mem_selectedRepeatedOwners D S hz o.val).mp o.property).trans
          (selectedMultiplicity_le_original D S hz ⟨o.val,(Finset.mem_filter.mp o.property).1⟩)⟩⟩
  have hinj : Function.Injective f := by
    intro o p he
    apply Subtype.ext
    have h := congrArg (fun j => D.centralAngularCycle.usedOwner j.val) he
    change D.centralAngularCycle.usedOwner (selectedOwnerSlot D S hz _) =
      D.centralAngularCycle.usedOwner (selectedOwnerSlot D S hz _) at h
    simpa only [selectedOwnerSlot_spec] using h
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at hc
  exact hc.trans D.centralAngularCycle.actual_repeated_count_le_two

/-- Every actual charge occurs in exactly one physical owner fiber. -/
theorem owner_fiber_sum (hz : ShellNeighbors D S) (w : Charge D S→ℝ) :
    (∑ o : Fin D.B,∑ c∈selectedFiber D S hz o,w c)=∑ c : Charge D S,w c := by
  simp only [selectedFiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp only [eq_comm]
  simp

def ownerDeficit (o : Fin D.B) : ℝ := (gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o

theorem ownerDeficit_nonneg (o : Fin D.B) : 0≤ownerDeficit D o :=
  sub_nonneg.mpr (D.arc_lt_gapCap o).le

theorem used_deficit_bound (hz : ShellNeighbors D S) :
    (∑ o∈selectedUsedOwners D S hz,ownerDeficit D o)≤(D.B : ℝ)*(gapCap : ℝ)-1 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (selectedUsedOwners D S hz))
    (fun o _ _ => ownerDeficit_nonneg D o)
  have he : (∑ o : Fin D.B,ownerDeficit D o)=(D.B : ℝ)*(gapCap : ℝ)-1 := by
    simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)]
  exact h.trans_eq he

def selectedRepeatDeficit (hz : ShellNeighbors D S) : ℝ :=
  ∑ o∈selectedRepeatedOwners D S hz,ownerDeficit D o

private theorem sum_indicator {α : Type*} [Fintype α] (T : Finset α) (w : α→ℝ)
    {d : ∀ a : α, Decidable (a∈T)} :
    (∑ a : α, @ite ℝ (a∈T) (d a) (w a) 0)=∑ a∈T,w a := by
  have heq : (∑ a : α, @ite ℝ (a∈T) (d a) (w a) 0)=
      ∑ a : α, if a∈T then w a else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a∈T <;> simp [ha]
  have hT : Finset.univ.filter (fun a : α => a∈T)=T := by ext a;simp
  calc
    _ = ∑ a : α, if a∈T then w a else 0 := heq
    _ = ∑ a∈Finset.univ.filter (fun a : α => a∈T),w a := by rw [Finset.sum_filter]
    _ = _ := by rw [hT]

theorem selected_counts (hz : ShellNeighbors D S) :
    (selectedUsedOwners D S hz).card+(selectedRepeatedOwners D S hz).card=
      Fintype.card (Charge D S) := by
  have hc := owner_fiber_sum D S hz (fun _ => (1 : ℝ))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hc
  change (∑ o : Fin D.B,(selectedMultiplicity D S hz o : ℝ))=
    (Fintype.card (Charge D S) : ℝ) at hc
  have hm (o : Fin D.B) : (selectedMultiplicity D S hz o : ℝ)=
      (if o∈selectedUsedOwners D S hz then (1 : ℝ) else 0)+
      (if o∈selectedRepeatedOwners D S hz then (1 : ℝ) else 0) := by
    have hu := selectedMultiplicity_le_two D S hz o
    have hcases : selectedMultiplicity D S hz o=0 ∨ selectedMultiplicity D S hz o=1 ∨
        selectedMultiplicity D S hz o=2 := by omega
    rcases hcases with h0 | h1 | h2
    all_goals simp only [mem_selectedUsedOwners,mem_selectedRepeatedOwners]
    · norm_num [h0]
    · norm_num [h1]
    · norm_num [h2]
  simp_rw [hm] at hc
  rw [Finset.sum_add_distrib,
    sum_indicator (selectedUsedOwners D S hz) (fun _ => (1 : ℝ)),
    sum_indicator (selectedRepeatedOwners D S hz) (fun _ => (1 : ℝ))] at hc
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  exact_mod_cast hc

theorem selected_deficit_exact (hz : ShellNeighbors D S) :
    (∑ c : Charge D S,ownerDeficit D (chargeOwner D S hz c))=
      (∑ o∈selectedUsedOwners D S hz,ownerDeficit D o)+selectedRepeatDeficit D S hz := by
  rw [←owner_fiber_sum D S hz (fun c => ownerDeficit D (chargeOwner D S hz c))]
  have hf (o : Fin D.B) :
      (∑ c∈selectedFiber D S hz o,ownerDeficit D (chargeOwner D S hz c))=
        (selectedMultiplicity D S hz o : ℝ)*ownerDeficit D o := by
    calc
      _ = ∑ _c∈selectedFiber D S hz o,ownerDeficit D o := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [(mem_selectedFiber D S hz o c).mp hc]
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,selectedMultiplicity]
  have hm (o : Fin D.B) : (selectedMultiplicity D S hz o : ℝ)*ownerDeficit D o=
      (if o∈selectedUsedOwners D S hz then ownerDeficit D o else 0)+
      (if o∈selectedRepeatedOwners D S hz then ownerDeficit D o else 0) := by
    have hc := selectedMultiplicity_le_two D S hz o
    have hcases : selectedMultiplicity D S hz o=0 ∨ selectedMultiplicity D S hz o=1 ∨
        selectedMultiplicity D S hz o=2 := by omega
    rcases hcases with h0 | h1 | h2
    all_goals simp only [mem_selectedUsedOwners,mem_selectedRepeatedOwners]
    · simp [h0]
    · simp [h1]
    · simp [h2,two_mul]
  simp_rw [hf,hm]
  rw [Finset.sum_add_distrib,
    sum_indicator (selectedUsedOwners D S hz) (ownerDeficit D),
    sum_indicator (selectedRepeatedOwners D S hz) (ownerDeficit D)]
  rfl

/-- The correction is exactly one deficit per repeated selected owner,
because original geometry has already bounded every selected fiber by two. -/
theorem selected_deficit_bound (hz : ShellNeighbors D S) :
    (∑ c : Charge D S,ownerDeficit D (chargeOwner D S hz c))≤
      (D.B : ℝ)*(gapCap : ℝ)-1+selectedRepeatDeficit D S hz := by
  linarith only [selected_deficit_exact D S hz, used_deficit_bound D S hz]

theorem selectedRepeatDeficit_bounds (hz : ShellNeighbors D S) :
    0≤selectedRepeatDeficit D S hz ∧ selectedRepeatDeficit D S hz≤2*(gapCap : ℝ) := by
  constructor
  · exact Finset.sum_nonneg (fun o _ => ownerDeficit_nonneg D o)
  · have h := Finset.sum_le_sum (s:=selectedRepeatedOwners D S hz)
      (fun o _ => sub_le_self (gapCap : ℝ) (D.physical_arc o).1)
    have hc : ((selectedRepeatedOwners D S hz).card : ℝ)≤2 := by
      exact_mod_cast selectedRepeated_count_le_two D S hz
    have hcap : (0 : ℝ)≤(gapCap : ℝ) := by norm_num [gapCap]
    have hh := mul_le_mul_of_nonneg_right hc hcap
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    exact h.trans hh

def chargeEnvelope (hz : ShellNeighbors D S) (η : ℝ) : Charge D S→ℝ
  | .inl f => pricedEnvelope .E U η ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inl f)))
  | .inr p => pricedEnvelope .J U η (pairedArc D S hz (p.1.val,p.2))/2

def ownerEnvelope (hz : ShellNeighbors D S) (η : ℝ) (o : Fin D.B) : ℝ :=
  ∑ c∈selectedFiber D S hz o,chargeEnvelope D S hz η c

theorem chargeEnvelope_sum (hz : ShellNeighbors D S) (η : ℝ) :
    (∑ c : Charge D S,chargeEnvelope D S hz η c)=∑ f : Face D S,envelopeValue D S hz η f := by
  rw [sum_faces,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro f _
    simp only [chargeEnvelope,envelopeValue,ite_eq_left f.property,
      normal_portArc D S hz f.val f.property 0,chargeOwner,chargeEdge]
  · apply Finset.sum_congr rfl
    intro f _
    simp only [chargeEnvelope,envelopeValue,ite_eq_right f.property]

theorem ownerEnvelope_zero (hz : ShellNeighbors D S) (η : ℝ) {o : Fin D.B}
    (ho : o∉selectedUsedOwners D S hz) : ownerEnvelope D S hz η o=0 := by
  have hf : selectedFiber D S hz o=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    exact ho (Finset.mem_image.mpr
      ⟨c,Finset.mem_univ _,(mem_selectedFiber D S hz o c).mp hc⟩)
  simp only [ownerEnvelope,hf,Finset.sum_empty]

/-- A complete-domain demand after grouping by actual owners. The two
patch ports still retain the same physical mate arcs at their endpoints. -/
theorem grouped_envelope_demand (hz : ShellNeighbors D S) {η : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) :
    1≤(∑ o∈selectedUsedOwners D S hz,ownerEnvelope D S hz η o)+2*η := by
  have hs : (∑ o∈selectedUsedOwners D S hz,ownerEnvelope D S hz η o)=
      ∑ o : Fin D.B,ownerEnvelope D S hz η o :=
    Finset.sum_subset (Finset.subset_univ _) (fun o _ ho => ownerEnvelope_zero D S hz η ho)
  rw [hs]
  simp only [ownerEnvelope]
  rw [owner_fiber_sum,chargeEnvelope_sum]
  exact envelope_demand D S hz hη

/-- This states the precise further inequality a global owner certificate
would have to prove. Each physical owner's deficit is paid once. The
premise is an explicit analytic bound, never installed as an R1 axiom. -/
theorem grouped_affine_budget (hz : ShellNeighbors D S) {η q : ℝ} {b : Fin D.B→ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) (hq : 0≤q)
    (hb : ∀ o∈selectedUsedOwners D S hz,
      ownerEnvelope D S hz η o≤b o+q*ownerDeficit D o) :
    1≤(∑ o∈selectedUsedOwners D S hz,b o)+q*((D.B : ℝ)*(gapCap : ℝ)-1)+2*η := by
  have hd := grouped_envelope_demand D S hz hη
  have hs := Finset.sum_le_sum hb
  have hp := mul_le_mul_of_nonneg_left (used_deficit_bound D S hz) hq
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  linarith only [hd,hs,hp]

theorem selected_no_pair_budget_with_repeat (hz : ShellNeighbors D S) {η c q δ : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) (hq : 0≤q) (hnop : noPatchPairs D S)
    (hpoint : ∀ f : Face D S,normal D S f →
      pricedEnvelope .E U η (portArc D S hz (f,0))+
        (∑ j∈patchEnds D S f,pricedEnvelope .J U η
          (max (portArc D S hz (f,0)) (portArc D S hz (mate D S (f,j))))/2)≤
      c+q*((gapCap : ℝ)-portArc D S hz (f,0))+
        (∑ j∈patchEnds D S f,(c+q*((gapCap : ℝ)-portArc D S hz (mate D S (f,j)))))-
        ((patchEnds D S f).card : ℝ)*δ) :
    1≤(Fintype.card (Charge D S) : ℝ)*c+
      q*((D.B : ℝ)*(gapCap : ℝ)-1+selectedRepeatDeficit D S hz)+2*η-
      2*(Fintype.card (PatchFace D S) : ℝ)*δ := by
  let value : Port D S→ℝ:=fun p=>pricedEnvelope .J U η (pairedArc D S hz p)/2
  let nv : Face D S→ℝ:=fun f=>pricedEnvelope .E U η (portArc D S hz (f,0))
  let line : ℝ→ℝ:=fun a=>c+q*((gapCap : ℝ)-a)
  have hsym (p : Port D S) : value (mate D S p)=value p := by
    dsimp only [value,pairedArc]
    rw [mate_involutive D S p,max_comm]
  have hgroup (f : Face D S) (hf : normal D S f) :
      nv f+(∑ j : Fin 2,if ¬normal D S (mate D S (f,j)).1 then value (f,j) else 0)≤
        line (portArc D S hz (f,0))+(∑ j : Fin 2,
          if ¬normal D S (mate D S (f,j)).1 then line (portArc D S hz (mate D S (f,j))) else 0)-
          ((patchEnds D S f).card : ℝ)*δ := by
    simpa only [patchEnds,Finset.sum_filter,Finset.sum_div,nv,line,value,pairedArc,
      normal_portArc_shared D S hz f hf] using hpoint f hf
  have hb:=DiskCovering.N23.Lower.Geometry.EarNoPatchPairPrice.budget (mate D S) (mate_involutive D S)
    (normal D S) value nv (fun f=>line (portArc D S hz (f,0)))
    (fun p=>line (portArc D S hz p)) δ hsym hnop hgroup
  change (∑ f : Face D S,envelopeValue D S hz η f)≤_ at hb
  rw [port_cost_sum D S hz line] at hb
  have hp:=mul_le_mul_of_nonneg_left (selected_deficit_bound D S hz) hq
  have hc : (∑ a : Charge D S,line ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz a)))≤
      (Fintype.card (Charge D S) : ℝ)*c+
        q*((D.B : ℝ)*(gapCap : ℝ)-1+selectedRepeatDeficit D S hz) := by
    dsimp only [line]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ←Finset.mul_sum]
    change q*(∑ a : Charge D S,((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz a)))≤_ at hp
    linarith only [hp]
  have hd:=envelope_demand D S hz hη
  linarith only [hb,hc,hd]

/-- The existing fixed coarse price remains valid for collisions with
the exact repeated-owner correction shown explicitly. -/
theorem grouped_coarse_budget (hz : ShellNeighbors D S) :
    1≤(Fintype.card (NormalFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
        ((D.B : ℝ)*(gapCap : ℝ)-1+selectedRepeatDeficit D S hz) := by
  have h := coarse_priced_demand D S hz
  have hp := mul_le_mul_of_nonneg_left (selected_deficit_bound D S hz)
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3] : (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ))
  simp only [coarseCost,Finset.sum_add_distrib,←Finset.mul_sum] at h
  have hconst : (∑ c : Charge D S,match c with
      | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
      | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ))=
      (Fintype.card (NormalFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  change 1≤(∑ c : Charge D S,match c with
      | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
      | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ))+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
        ∑ i,((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz i)) at h
  rw [hconst] at h
  dsimp only [ownerDeficit] at hp
  linarith only [h,hp]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
