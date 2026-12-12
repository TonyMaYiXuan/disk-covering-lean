module

public import DiskCovering.N23.Lower.Classification.R1PatchRimSharedEndpoint
public import DiskCovering.N23.Lower.Classification.R1SevenChargeLongRepeat

@[expose] public section

/-! The complete actual C7 parent after the repeated owner is known to
touch its unique long patch. All other patches split into their true
rim turns. The long patch and its colliding mate rim merge at their
same physical shallow endpoint. Exactly four ordinary rim charges and
six original owner arcs remain. The far paired max is tied to one of
those four actual charges.

This is a geometric and resource reduction, with all input data produced
from the original parent below. It does not assert a numerical capacity
price or exclude C7 by itself.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- Canonical original charge represented by an original port. Normal
faces retain their single charge; patch faces retain this very port.
-/
def originalPortCharge (p : Port D S) : Charge D S :=
  if h : normal D S p.1 then .inl ⟨p.1,h⟩ else .inr (⟨p.1,h⟩,p.2)

def originalChargeFace : Charge D S→Face D S
  | .inl n => n.val
  | .inr p => p.1.val

theorem originalPortCharge_face (p : Port D S) :
    originalChargeFace D S (originalPortCharge D S p)=p.1 := by
  unfold originalPortCharge
  split_ifs <;> rfl

theorem originalPortCharge_edge (hz : ShellNeighbors D S) (p : Port D S) :
    chargeEdge D S hz (originalPortCharge D S p)=portEdge D S hz p.1 p.2 := by
  unfold originalPortCharge
  split_ifs with h
  · exact (normal_portEdge D S hz p.1 h p.2).symm
  · rfl

theorem originalPortCharge_arc (hz : ShellNeighbors D S) (p : Port D S) :
    (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (originalPortCharge D S p))=portArc D S hz p := by
  change (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (chargeEdge D S hz (originalPortCharge D S p)))=_
  rw [originalPortCharge_edge]
  rfl

private theorem original_mate_charge_ne_patch (f : PatchFace D S) (j k : Fin 2) :
    originalPortCharge D S (mate D S (f.val,j))≠(.inr (f,k) : Charge D S) := by
  intro he
  have hf:=congrArg (originalChargeFace D S) he
  rw [originalPortCharge_face] at hf
  exact mate_face_ne D S (f.val,j) hf

private theorem fin_two_eq_either (j k l : Fin 2) (hjk : j≠k) : l=j ∨ l=k := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

/-- Only actual original objects occur in this record. Its constructor
below consumes the unconditional C7 reduction; it is not a Goal class.
-/
structure SevenChargeSharedEndpoint (hz : ShellNeighbors D S) where
  patch : PatchFace D S
  not_short : ¬ShortPatch D S hz patch
  other_short : ∀ f : PatchFace D S,f≠patch→ShortPatch D S hz f
  first : Fin 2
  last : Fin 2
  ports_ne : first≠last
  repeated : chargeOwner D S hz (.inr (patch,first))=
    chargeOwner D S hz (originalPortCharge D S (mate D S (patch.val,first)))

namespace SevenChargeSharedEndpoint
variable {D S} {hz : ShellNeighbors D S} (P : SevenChargeSharedEndpoint D S hz)

def nearCharge : Charge D S:=.inr (P.patch,P.first)
def farCharge : Charge D S:=.inr (P.patch,P.last)
def nearMate : Charge D S:=originalPortCharge D S (mate D S (P.patch.val,P.first))
def farMate : Charge D S:=originalPortCharge D S (mate D S (P.patch.val,P.last))
def remaining : Finset (Charge D S):=
  (((Finset.univ : Finset (Charge D S)).erase P.nearCharge).erase P.farCharge).erase P.nearMate
def arc (_P : SevenChargeSharedEndpoint D S hz) (c : Charge D S) : ℝ:=(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)
def nearArc : ℝ:=P.arc P.nearCharge
def farArc : ℝ:=P.arc P.farCharge
def mateArc : ℝ:=P.arc P.farMate

theorem near_ne_far : P.nearCharge≠P.farCharge := by
  intro he
  exact P.ports_ne (congrArg Prod.snd (Sum.inr.inj he))

theorem nearMate_ne_near : P.nearMate≠P.nearCharge :=
  original_mate_charge_ne_patch D S P.patch P.first P.first

theorem nearMate_ne_far : P.nearMate≠P.farCharge :=
  original_mate_charge_ne_patch D S P.patch P.first P.last

theorem farMate_ne_near : P.farMate≠P.nearCharge :=
  original_mate_charge_ne_patch D S P.patch P.last P.first

theorem farMate_ne_far : P.farMate≠P.farCharge :=
  original_mate_charge_ne_patch D S P.patch P.last P.last

theorem farMate_ne_nearMate : P.farMate≠P.nearMate := by
  intro he
  have hf:=congrArg (originalChargeFace D S) he
  simp only [farMate,nearMate,originalPortCharge_face] at hf
  exact P.ports_ne.symm (mate_face_injective D S P.patch.val hf)

theorem mem_remaining (c : Charge D S) : c∈P.remaining ↔
    c≠P.nearMate ∧ c≠P.farCharge ∧ c≠P.nearCharge := by
  simp only [remaining,Finset.mem_erase,Finset.mem_univ,and_true]

theorem farMate_mem_remaining : P.farMate∈P.remaining :=
  (P.mem_remaining _).mpr ⟨P.farMate_ne_nearMate,P.farMate_ne_far,P.farMate_ne_near⟩

theorem nearMate_arc : P.arc P.nearMate=P.nearArc :=
  (congrArg (fun o => (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o) P.repeated).symm

theorem paired_far : pairedArc D S hz (P.patch.val,P.last)=max P.farArc P.mateArc := by
  unfold pairedArc
  rw [←originalPortCharge_arc D S hz (mate D S (P.patch.val,P.last))]
  rfl

theorem arc_mem (c : Charge D S) : P.arc c∈physicalDomain U:=D.physical_arc _

private theorem far_mem_erase : P.farCharge∈(Finset.univ : Finset (Charge D S)).erase P.nearCharge :=
  Finset.mem_erase.mpr ⟨P.near_ne_far.symm,Finset.mem_univ _⟩

private theorem nearMate_mem_erase : P.nearMate∈
    ((Finset.univ : Finset (Charge D S)).erase P.nearCharge).erase P.farCharge :=
  Finset.mem_erase.mpr ⟨P.nearMate_ne_far,
    Finset.mem_erase.mpr ⟨P.nearMate_ne_near,Finset.mem_univ _⟩⟩

theorem remaining_card (hc : Fintype.card (Charge D S)=7) : P.remaining.card=4 := by
  rw [remaining,Finset.card_erase_of_mem P.nearMate_mem_erase,
    Finset.card_erase_of_mem P.far_mem_erase,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,hc]

/-- A sum identity on the original charge type. It removes the actual
two patch ports and the actual colliding mate, without identifying any
other original charges or introducing an abstract owner list.
-/
theorem charge_sum (w : Charge D S→ℝ) :
    (∑ c : Charge D S,w c)=w P.nearCharge+w P.farCharge+w P.nearMate+
      ∑ c∈P.remaining,w c := by
  have h0:=Finset.sum_erase_add (Finset.univ : Finset (Charge D S)) w
    (Finset.mem_univ P.nearCharge)
  have h1:=Finset.sum_erase_add ((Finset.univ : Finset (Charge D S)).erase P.nearCharge) w
    P.far_mem_erase
  have h2:=Finset.sum_erase_add
    (((Finset.univ : Finset (Charge D S)).erase P.nearCharge).erase P.farCharge) w
    P.nearMate_mem_erase
  change (∑ c∈P.remaining,w c)+w P.nearMate=_ at h2
  linarith only [h0,h1,h2]

private theorem on_patch_iff (c : Charge D S) :
    chargeOnPatch D S P.patch c ↔ c=P.nearCharge ∨ c=P.farCharge := by
  cases c with
  | inl n => simp only [chargeOnPatch,nearCharge,farCharge,Sum.inl_ne_inr,false_or]
  | inr p =>
    constructor
    · intro hf
      change p.1=P.patch at hf
      rcases fin_two_eq_either P.first P.last p.2 P.ports_ne with h | h
      · exact Or.inl (congrArg Sum.inr (Prod.ext hf h))
      · exact Or.inr (congrArg Sum.inr (Prod.ext hf h))
    · rintro (h | h)
      · exact congrArg Prod.fst (Sum.inr.inj h)
      · exact congrArg Prod.fst (Sum.inr.inj h)

private def outsideTurn (c : Charge D S) : ℝ:=
  if chargeOnPatch D S P.patch c then 0 else rimTurn D (chargeEdge D S hz c)

private theorem outsideTurn_eq (c : Charge D S)
    (hc : c≠P.nearCharge) (hd : c≠P.farCharge) :
    P.outsideTurn c=rimTurn D (chargeEdge D S hz c) := by
  have hoff : ¬chargeOnPatch D S P.patch c := by
    intro h
    exact ((P.on_patch_iff c).mp h).elim hc hd
  exact ite_eq_right hoff

private theorem outside_turn_sum :
    (∑ c : Charge D S,P.outsideTurn c)+edgeTurn D S P.patch.val=1 := by
  have hn : (∑ n : NormalFace D S,P.outsideTurn (.inl n))=
      ∑ n : NormalFace D S,edgeTurn D S n.val := by
    apply Finset.sum_congr rfl
    intro n _
    rw [P.outsideTurn_eq (.inl n) Sum.inl_ne_inr Sum.inl_ne_inr]
    exact (normal_edgeTurn_eq_rimTurn D S n).symm
  have hp (f : PatchFace D S) :
      (∑ j : Fin 2,P.outsideTurn (.inr (f,j)))=
        if f=P.patch then 0 else edgeTurn D S f.val := by
    by_cases hf : f=P.patch
    · subst f
      simp only [outsideTurn,chargeOnPatch,ite_true,Finset.sum_const_zero]
    · rw [ite_eq_right hf, short_patch_edgeTurn_sum D S hz f (P.other_short f hf)]
      apply Finset.sum_congr rfl
      intro j _
      rw [outsideTurn, ite_eq_right (show ¬chargeOnPatch D S P.patch (.inr (f,j)) from hf)]
      rfl
  have hpatch : (∑ f : PatchFace D S,if f=P.patch then 0 else edgeTurn D S f.val)+
      edgeTurn D S P.patch.val=(∑ f : PatchFace D S,edgeTurn D S f.val) := by
    calc
      _=∑ f : PatchFace D S,((if f=P.patch then 0 else edgeTurn D S f.val)+
          (if f=P.patch then edgeTurn D S P.patch.val else 0)) := by
        rw [Finset.sum_add_distrib]
        simp
      _=_ := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : f=P.patch <;> simp [hf]
  have hall:=edgeTurn_sum D S hz
  rw [sum_faces D S] at hall
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,hn]
  simp_rw [hp]
  linarith only [hall,hpatch]

theorem exact_signed_demand :
    edgeTurn D S P.patch.val+rimTurn D (chargeEdge D S hz P.nearMate)+
      (∑ c∈P.remaining,rimTurn D (chargeEdge D S hz c))=1 := by
  have h:=P.outside_turn_sum
  rw [P.charge_sum P.outsideTurn] at h
  have hnear : P.outsideTurn P.nearCharge=0 := by
    simp only [outsideTurn,nearCharge,chargeOnPatch,ite_true]
  have hfar : P.outsideTurn P.farCharge=0 := by
    simp only [outsideTurn,farCharge,chargeOnPatch,ite_true]
  have hrest : (∑ c∈P.remaining,P.outsideTurn c)=
      ∑ c∈P.remaining,rimTurn D (chargeEdge D S hz c) := by
    apply Finset.sum_congr rfl
    intro c hc
    have hh:=(P.mem_remaining c).mp hc
    exact P.outsideTurn_eq c hh.2.2 hh.2.1
  rw [hnear,hfar,P.outsideTurn_eq P.nearMate P.nearMate_ne_near P.nearMate_ne_far,hrest] at h
  linarith only [h]

/-- All N/P orders use the same actual four-rim reduction. Every
short patch has already been split with its true signed orientation.
-/
theorem capacity_demand :
    1≤DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity P.nearArc (max P.farArc P.mateArc)+
      ∑ c∈P.remaining,pricedEnvelope .E U 0 (P.arc c) := by
  have hp:=patch_mate_rim_turn_bound D S hz P.patch P.first P.last P.ports_ne
  rw [←originalPortCharge_edge D S hz,←originalPortCharge_arc D S hz,P.paired_far] at hp
  change edgeTurn D S P.patch.val+rimTurn D (chargeEdge D S hz P.nearMate)≤
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (P.arc P.nearMate) (max P.farArc P.mateArc) at hp
  rw [P.nearMate_arc] at hp
  have he:=Finset.sum_le_sum (s:=P.remaining)
    (fun c _=>rimTurn_le_normal_envelope D S (chargeEdge D S hz c))
  change (∑ c∈P.remaining,rimTurn D (chargeEdge D S hz c))≤
    ∑ c∈P.remaining,pricedEnvelope .E U 0 (P.arc c) at he
  have hd:=P.exact_signed_demand
  linarith only [hp,he,hd]

/-- The unique actual repeated owner is subtracted exactly once.
The six arcs are the two long-patch owners and the four remaining
original rim charges; the far mate is one of those same four charges.
-/
theorem six_arc_resource (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hc : Fintype.card (Charge D S)=7) :
    1-8*(gapCap : ℝ)≤P.nearArc+P.farArc+∑ c∈P.remaining,P.arc c := by
  have hr:=selectedRepeatDeficit_eq_of_collision D S hz
    (b14_selected_repeat_count_le_one D S hB hs hq hz)
    P.nearCharge P.nearMate P.nearMate_ne_near.symm P.repeated
  have h:=selected_deficit_bound D S hz
  rw [hB,hr] at h
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat] at h
  have hsum:=P.charge_sum P.arc
  rw [P.nearMate_arc] at hsum
  change (∑ c : Charge D S,P.arc c)=P.nearArc+P.farArc+P.nearArc+
    ∑ c∈P.remaining,P.arc c at hsum
  change 7*(gapCap : ℝ)-(∑ c : Charge D S,P.arc c)≤
    14*(gapCap : ℝ)-1+((gapCap : ℝ)-P.arc P.nearMate) at h
  rw [P.nearMate_arc] at h
  linarith only [h,hsum]

end SevenChargeSharedEndpoint

/-- The entire remaining C7 parent produces the actual common-point
record. The original collision is transported through the injective
charge-to-rim map; no incidence or numerical premise is added.
-/
theorem r1_seven_charge_shared_endpoint_exists
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)=7) :
    Nonempty (SevenChargeSharedEndpoint D S (single_deep_shell_neighbors D S hd)) := by
  let hz:=single_deep_shell_neighbors D S hd
  obtain ⟨L,hL,hshort,j,d,hne,he⟩:=
    r1_seven_charge_unique_long_repeated D S hB hs hd hq hc
  have hedge:=patch_collision_chargeEdge_eq_mate D S hz hB hd hq L j d hne he
  have hdcharge : d=originalPortCharge D S (mate D S (L.val,j)) := by
    apply chargeEdge_injective D S hz
    rw [originalPortCharge_edge]
    exact hedge
  have hrepeat : chargeOwner D S hz (.inr (L,j))=
      chargeOwner D S hz (originalPortCharge D S (mate D S (L.val,j))) := by
    rw [←hdcharge]
    exact he
  have hlast : ∃ k : Fin 2,j≠k := by
    fin_cases j
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
  obtain ⟨k,hjk⟩:=hlast
  exact ⟨⟨L,hL,hshort,j,k,hjk,hrepeat⟩⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
