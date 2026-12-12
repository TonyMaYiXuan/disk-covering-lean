module

public import DiskCovering.N23.Lower.Classification.EarNonadjacentCycle
public import DiskCovering.N23.Lower.Classification.B15UnselectedCapPatchEnds
public import DiskCovering.N23.Lower.Classification.B15UnselectedCapFiveArcs
public import DiskCovering.N23.Lower.Classification.B15UnselectedCapBudget
public import DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput

@[expose] public section

/-! Exclude the actual degree-five, nonadjacent-patch, single-cap
subdomain whose cap-base shallow vertex is an ear of one patch.
All five original faces and four physical patch ports are retained.
The cap patch's two arcs occur in the five-arc window, leaving a lower
resource bound for the other five original charges. Its two capacities
still use the actual max-paired arcs. No old coarse budget is subtracted
and no independent phase or replacement geometry is introduced. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace OriginEarStar
variable (S : OriginStar D)

/-- Zero repeated selected owners makes the actual charge map injective;
this is independent of the number and positions of patch faces. -/
theorem zero_repeat_chargeOwner_injective (hz : ShellNeighbors D S)
    (hr : (selectedRepeatedOwners D S hz).card=0) :
    Function.Injective (chargeOwner D S hz) := by
  intro c d he
  by_contra hcd
  let o:=chargeOwner D S hz c
  have hc : c∈selectedFiber D S hz o := (mem_selectedFiber D S hz o c).mpr rfl
  have hd : d∈selectedFiber D S hz o := (mem_selectedFiber D S hz o d).mpr he.symm
  have hsub : ({c,d} : Finset (Charge D S))⊆selectedFiber D S hz o := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h|h
    · exact h.symm ▸ hc
    · exact (Finset.mem_singleton.mp h).symm ▸ hd
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_pair hcd] at hcard
  have hm : o∈selectedRepeatedOwners D S hz :=
    (mem_selectedRepeatedOwners D S hz o).mpr hcard
  rw [Finset.card_eq_zero.mp hr] at hm
  exact Finset.notMem_empty _ hm

private theorem two_port_sum (v : Fin 2→ℝ) (j k : Fin 2) (hjk : j≠k) :
    v 0+v 1=v j+v k := by
  have hset : ({j,k} : Finset (Fin 2))=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hjk])
  calc
    _=∑t : Fin 2,v t := by rw [Fin.sum_univ_two]
    _=_ := by rw [←hset];simp [hjk]

namespace NonadjacentCycle
variable {D S} {fC : PatchFace D S} (C : NonadjacentCycle D S fC)

/-- Five original charge arcs, in the scalar provider's order:
c1,c3,c4,a21,a23. The designated patch at position 0 is omitted only
from this resource vector, never from the actual face demand. -/
def arcs (hz : ShellNeighbors D S) : Fin 5→ℝ :=
  ![portArc D S hz (C.face 1,0),portArc D S hz (C.face 3,0),
    portArc D S hz (C.face 4,0),portArc D S hz (C.face 2,C.incoming 2),
    portArc D S hz (C.face 2,C.outgoing 2)]

def capLeftArc (hz : ShellNeighbors D S) : ℝ :=
  portArc D S hz (C.face 0,C.outgoing 0)
def capRightArc (hz : ShellNeighbors D S) : ℝ :=
  portArc D S hz (C.face 0,C.incoming 0)

@[simp] theorem arcs_zero (hz : ShellNeighbors D S) :
    C.arcs hz 0=portArc D S hz (C.face 1,0) := rfl
@[simp] theorem arcs_one (hz : ShellNeighbors D S) :
    C.arcs hz 1=portArc D S hz (C.face 3,0) := rfl
@[simp] theorem arcs_two (hz : ShellNeighbors D S) :
    C.arcs hz 2=portArc D S hz (C.face 4,0) := rfl
@[simp] theorem arcs_three (hz : ShellNeighbors D S) :
    C.arcs hz 3=portArc D S hz (C.face 2,C.incoming 2) := rfl
@[simp] theorem arcs_four (hz : ShellNeighbors D S) :
    C.arcs hz 4=portArc D S hz (C.face 2,C.outgoing 2) := rfl

theorem arcs_mem (hz : ShellNeighbors D S) (i : Fin 5) :
    C.arcs hz i∈physicalDomain U := by
  fin_cases i <;> exact portArc_mem D S hz _

theorem capLeftArc_mem (hz : ShellNeighbors D S) :
    C.capLeftArc hz∈physicalDomain U := portArc_mem D S hz _
theorem capRightArc_mem (hz : ShellNeighbors D S) :
    C.capRightArc hz∈physicalDomain U := portArc_mem D S hz _

theorem paired_cap_out (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 0,C.outgoing 0)=max (C.arcs hz 0) (C.capLeftArc hz) := by
  rw [pairedArc,C.mate_outgoing,show finRotate 5 0=(1 : Fin 5) from by decide,
    normal_portArc_shared D S hz (C.face 1) C.normal_one (C.incoming 1)]
  change max (C.capLeftArc hz) (C.arcs hz 0)=max (C.arcs hz 0) (C.capLeftArc hz)
  exact max_comm _ _

theorem paired_cap_in (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 0,C.incoming 0)=max (C.arcs hz 2) (C.capRightArc hz) := by
  rw [pairedArc,C.mate_incoming,show (finRotate 5).symm 0=(4 : Fin 5) from by decide,
    normal_portArc_shared D S hz (C.face 4) C.normal_four (C.outgoing 4)]
  change max (C.capRightArc hz) (C.arcs hz 2)=max (C.arcs hz 2) (C.capRightArc hz)
  exact max_comm _ _

theorem paired_other_in (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 2,C.incoming 2)=max (C.arcs hz 0) (C.arcs hz 3) := by
  rw [pairedArc,C.mate_incoming,show (finRotate 5).symm 2=(1 : Fin 5) from by decide,
    normal_portArc_shared D S hz (C.face 1) C.normal_one (C.outgoing 1)]
  change max (C.arcs hz 3) (C.arcs hz 0)=max (C.arcs hz 0) (C.arcs hz 3)
  exact max_comm _ _

theorem paired_other_out (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 2,C.outgoing 2)=max (C.arcs hz 1) (C.arcs hz 4) := by
  rw [pairedArc,C.mate_outgoing,show finRotate 5 2=(3 : Fin 5) from by decide,
    normal_portArc_shared D S hz (C.face 3) C.normal_three (C.incoming 3)]
  change max (C.arcs hz 4) (C.arcs hz 1)=max (C.arcs hz 1) (C.arcs hz 4)
  exact max_comm _ _

/-- Equality of the complete original charge sum. Both cap-patch ports
occur once; the other five charges are precisely the resource vector. -/
theorem charge_arc_sum (hz : ShellNeighbors D S) :
    (∑ c : Charge D S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))=
      (∑ i : Fin 5,C.arcs hz i)+C.capLeftArc hz+C.capRightArc hz := by
  have hc:=port_cost_sum D S hz (fun a=>a)
  have hs:=Equiv.sum_comp C.face (fun f : Face D S=>
    if normal D S f then portArc D S hz (f,0) else
      ∑j : Fin 2,portArc D S hz (f,j))
  rw [←hc,←hs,Fin.sum_univ_five]
  simp only [ite_eq_right C.patch_zero,ite_eq_left C.normal_one,ite_eq_right C.patch_two,
    ite_eq_left C.normal_three,ite_eq_left C.normal_four,Fin.sum_univ_two]
  rw [C.port_sum 0 (fun j=>portArc D S hz (C.face 0,j)),
    C.port_sum 2 (fun j=>portArc D S hz (C.face 2,j)),Fin.sum_univ_five]
  simp only [C.arcs_zero,C.arcs_one,C.arcs_two,C.arcs_three,C.arcs_four,
    capLeftArc,capRightArc]
  ring

theorem cap_arc_sum (hz : ShellNeighbors D S) (j k : Fin 2) (hjk : j≠k) :
    C.capLeftArc hz+C.capRightArc hz=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inr (fC,j)))+
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inr (fC,k))) := by
  have h:=C.port_sum 0 (fun t=>portArc D S hz (C.face 0,t))
  calc
    _=portArc D S hz (C.face 0,0)+portArc D S hz (C.face 0,1) := by
      dsimp only [capLeftArc,capRightArc]
      linarith only [h]
    _=portArc D S hz (C.face 0,j)+portArc D S hz (C.face 0,k) :=
      two_port_sum (fun t=>portArc D S hz (C.face 0,t)) j k hjk
    _=_ := by rw [C.cap_face];rfl

/-- All five original face envelopes at eta=0. Both endpoints of each
patch were supplied with that face's same original phase by
envelope_capacity; their actual paired max is preserved here. -/
theorem capacity_demand (hz : ShellNeighbors D S) :
    1≤DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.pairedCapacity
      (C.arcs hz) (C.capLeftArc hz) (C.capRightArc hz) := by
  have hd:=envelope_demand D S hz
    (by norm_num : (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
  have hs:=Equiv.sum_comp C.face (envelopeValue D S hz 0)
  rw [←hs,Fin.sum_univ_five] at hd
  simp only [envelopeValue,ite_eq_right C.patch_zero,ite_eq_left C.normal_one,ite_eq_right C.patch_two,
    ite_eq_left C.normal_three,ite_eq_left C.normal_four,Fin.sum_univ_two] at hd
  rw [C.port_sum 0 (fun j=>pricedEnvelope .J U 0
      (pairedArc D S hz (C.face 0,j))/2),
    C.port_sum 2 (fun j=>pricedEnvelope .J U 0
      (pairedArc D S hz (C.face 2,j))/2),
    C.paired_cap_in,C.paired_cap_out,C.paired_other_in,C.paired_other_out] at hd
  simp only [DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.pairedCapacity,
    DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairedCapacity,
    C.arcs_zero,C.arcs_one,C.arcs_two,C.arcs_three,C.arcs_four] at hd ⊢
  linarith only [hd]

end NonadjacentCycle
end OriginEarStar

namespace B15Ear
variable {D} (P : D.B15Ear)

/-- The resource inequality retains the original seven injective
charges and the original three cap owners. The cap-patch ports are
removed from the five-charge vector exactly once. -/
theorem nonadjacent_cap_five_charge_resource (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (fC : PatchFace D S) (C : NonadjacentCycle D S fC)
    (j k : Fin 2) (hjk : j≠k)
    (hl : chargeOwner D S hz (.inr (fC,j))=P.index 14)
    (hright : chargeOwner D S hz (.inr (fC,k))=P.index 3) :
    1-5*(gapCap : ℝ)-27/100≤∑ i : Fin 5,C.arcs hz i := by
  have hinj:=zero_repeat_chargeOwner_injective D S hz hr
  have hcard : Fintype.card (Charge D S)=7 := by rw [charge_card,hn,hp]
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := hcard.trans hsize.symm
  have hdef:=used_deficit_disjoint_bound D S hz P.capOwners hdis
  have himage : (∑ c : Charge D S,ownerDeficit D (chargeOwner D S hz c))=
      ∑ o∈selectedUsedOwners D S hz,ownerDeficit D o := by
    rw [selectedUsedOwners,Finset.sum_image]
    exact fun _ _ _ _ he=>hinj he
  have hB : (D.B : ℝ)=15 := by exact_mod_cast P.boundary
  rw [←himage,hB,P.capOwners_card] at hdef
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hcard,Nat.cast_ofNat] at hdef
  rw [C.charge_arc_sum] at hdef
  have hcap:=C.cap_arc_sum hz j k hjk
  rw [hl,hright] at hcap
  have hfive:=P.unselected_full_charge_five_arc_bound S hz hfull hdis
  linarith only [hdef,hcap,hfive]

/-- A specified actual cap patch in the nonadjacent five-face ring is
impossible once both original extreme owners are its physical ports. -/
theorem unselected_cap_nonadjacent_patch_ear_impossible (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hnop : noPatchPairs D S)
    (fC : PatchFace D S) (j k : Fin 2) (hjk : j≠k)
    (hl : chargeOwner D S hz (.inr (fC,j))=P.index 14)
    (hright : chargeOwner D S hz (.inr (fC,k))=P.index 3) : False := by
  obtain ⟨C⟩:=nonadjacentCycle_exists D S hn hp hnop fC
  have hsum:=P.nonadjacent_cap_five_charge_resource S hz hn hp hr hdis fC C j k hjk hl hright
  have hd:=C.capacity_demand hz
  have hb:=DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.paired_envelope_bound
    (C.arcs_mem hz) (C.capLeftArc_mem hz) (C.capRightArc_mem hz) hsum
  linarith only [hd,hb]

/-- Fully actual geometric consumer: the common cap-base shallow site
is not a root neighbor, hence the two cap-window extreme owners belong
to one original patch. No new face ordering or capacity is assumed. -/
theorem unselected_cap_nonneighbor_no_patch_pairs_impossible (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hnop : noPatchPairs D S)
    (hnot : ¬VoronoiAdjacent D.center S.site (P.third 0)) : False := by
  have hcard : Fintype.card (Charge D S)=7 := by rw [charge_card,hn,hp]
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := hcard.trans hsize.symm
  obtain ⟨fC,j,k,_,hjk,hl,hright,_⟩:=
    P.unselected_full_charge_nonneighbor_same_patch S hz hfull hdis hnot
  exact P.unselected_cap_nonadjacent_patch_ear_impossible S hz hn hp hr hdis
    hnop fC j k hjk hl hright

/-- In this precise single-cap/nonneighbor residue the two actual patch
faces must be adjacent. The adjacent-patch subdomain is not closed here. -/
theorem unselected_cap_nonneighbor_patches_adjacent (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hnot : ¬VoronoiAdjacent D.center S.site (P.third 0)) : patchAdjacent D S := by
  by_contra h
  exact P.unselected_cap_nonneighbor_no_patch_pairs_impossible S hz hn hp hr hdis
    (noPatchPairs_of_not_adjacent D S h) hnot

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

