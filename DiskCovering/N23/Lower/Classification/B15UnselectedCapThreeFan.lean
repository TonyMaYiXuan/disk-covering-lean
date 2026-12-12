module

public import DiskCovering.N23.Lower.Classification.B15CapSupport
public import DiskCovering.N23.Lower.Classification.B15PeeledBase
public import DiskCovering.N23.Lower.Classification.NormalOwnerGrouping

@[expose] public section

/-! A single actual B15 cap omitted by a complete set of selected charges
has its base strictly inside its original fan. The old physical upper
bound of three then fixes the fan length and the base slot. In original
owner labels the four fan owners are 14,0,2,3; the original tip 1 is
retained by the cap face. The three OOI faces have the same shallow
vertex. No root-degree-seven or no-patch hypothesis is used.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace OriginEarStar
variable (S : OriginStar D)

theorem supportOwner_mem_selected_full (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (i : Fin D.centralBoundary.size) :
    D.supportOwner i∈selectedUsedOwners D S hz := by
  obtain ⟨c,hc⟩:=(NormalOwnerGrouping.chargeEdge_bijective D S hz hfull).2 i
  apply Finset.mem_image.mpr
  refine ⟨c,Finset.mem_univ _,?_⟩
  change D.supportOwner (chargeEdge D S hz c)=D.supportOwner i
  rw [hc]

/-- Full charge and zero selected repetition recover positivity of every
original fan even when the origin star contains patch faces. -/
theorem full_charge_no_repeat_fans_positive (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hq : D.outsideCentral.card=0) (i : Fin D.centralBoundary.size) :
    0<D.fanLength i := by
  have hc := NormalOwnerGrouping.complete_repeated_card D S hz hfull
  have he : D.centralAngularCycle.repeatedOwners=∅ :=
    Finset.card_eq_zero.mp (by omega)
  by_contra hn
  have hm := D.zero_support_repeated hq i (by omega)
  rw [he] at hm
  exact Finset.notMem_empty _ hm

end OriginEarStar

namespace B15Ear
variable {D} (P : D.B15Ear)

/-- Both base endpoints are absent from the selected owners, whereas
both fan endpoints are selected physical rim supporters. -/
theorem unselected_full_charge_base_internal (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hbase : P.fanOwner hq i k.castSucc=0) :
    0<k.val ∧ k.val+1<D.fanLength i := by
  have hb := P.base_original_endpoints hq i k hbase
  have hn0 : P.index 0∉selectedUsedOwners D S hz := by
    intro h
    exact (Finset.disjoint_left.mp hdis) h (by simp [capOwners])
  have hn2 : P.index 2∉selectedUsedOwners D S hz := by
    intro h
    exact (Finset.disjoint_left.mp hdis) h (by simp [capOwners])
  constructor
  · by_contra hn
    have hk : k.castSucc=0 := Fin.ext (by change k.val=0;omega)
    have h := supportOwner_mem_selected_full D S hz hfull
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i)
    rw [hk,D.fanOwner_first] at hb
    exact hn0 (hb.1 ▸ h)
  · by_contra hn
    have hk : k.succ=Fin.last (D.fanLength i) := by
      apply Fin.ext
      simp only [Fin.val_succ,Fin.val_last]
      have hl := k.isLt
      omega
    have h := supportOwner_mem_selected_full D S hz hfull i
    rw [hk,D.fanOwner_last] at hb
    exact hn2 (hb.2 ▸ h)

/-- The distinguished base is exactly the middle edge of a three-edge
fan. Full selected charge is the only condition on the root-star size. -/
theorem unselected_full_charge_centered_three_fan (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    ∃ i : Fin D.centralBoundary.size,∃ k : Fin (D.fanLength i),
      D.fanLength i=3 ∧ k.val=1 ∧
      P.fanOwner (D.fifteen_owner_central_counts P.boundary).2.2 i k.castSucc=0 := by
  let hq := (D.fifteen_owner_central_counts P.boundary).2.2
  obtain ⟨i,k,hbase,_,hle⟩ := P.distinguished_fan_exists hq
  have hint := P.unselected_full_charge_base_internal S hz hfull hdis hq i k hbase
  exact ⟨i,k,by omega,by omega,hbase⟩

/-- This is an equality of original face vertices, not an independently
chosen point standing for the third vertex. -/
theorem fanFace_third_eq_shallow (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) :
    P.third (P.fanOwner hq i k.castSucc)=D.centralBoundary.vertex i := by
  have hm : D.centralBoundary.vertex i∈(D.fanFace i k).val := by
    rw [P.fanFace_vertices hq]
    simp
  rw [P.fanFace_eq hq,P.face_vertices] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with he | he | he
  · exact (D.centralVertex_inner i (he.symm ▸ P.owner_boundary _)).elim
  · exact (D.centralVertex_inner i (he.symm ▸ P.owner_boundary _)).elim
  · exact he.symm

/-- The three original OOI faces are face 13, face 0 and face 1.
Their common third point is the original shallow site of the base fan. -/
theorem centered_three_fan_owners_and_thirds (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hlen : D.fanLength i=3) (hk : k.val=1)
    (hbase : P.fanOwner hq i k.castSucc=0) :
    D.fanOwner hq i 0=P.index 14 ∧
    D.fanOwner hq i (Fin.last (D.fanLength i))=P.index 3 ∧
    P.third 13=D.centralBoundary.vertex i ∧
    P.third 0=D.centralBoundary.vertex i ∧
    P.third 1=D.centralBoundary.vertex i := by
  let k0 : Fin (D.fanLength i) := ⟨0,by omega⟩
  let k2 : Fin (D.fanLength i) := ⟨2,by omega⟩
  have hk0 : k0.castSucc=0 := Fin.ext rfl
  have hk01 : k0.succ=k.castSucc := Fin.ext (by simp only [Fin.val_succ,Fin.val_castSucc];exact hk.symm)
  have hk12 : k.succ=k2.castSucc := Fin.ext (by simp only [Fin.val_succ,Fin.val_castSucc];dsimp only [k2];omega)
  have hk23 : k2.succ=Fin.last (D.fanLength i) :=
    Fin.ext (by simp only [Fin.val_succ,Fin.val_last];dsimp only [k2];omega)
  have hfirst : P.fanOwner hq i 0=13 := by
    apply (finRotate 14).injective
    have h := P.fanOwner_next hq i k0
    rw [hk01,hk0,hbase] at h
    exact h.symm.trans (by decide : (0 : Fin 14)=finRotate 14 13)
  have hsecond : P.fanOwner hq i k2.castSucc=1 := by
    have h := P.fanOwner_next hq i k
    rw [hk12,hbase] at h
    exact h
  have hlast : P.fanOwner hq i (Fin.last (D.fanLength i))=2 := by
    have h := P.fanOwner_next hq i k2
    rw [hk23,hsecond] at h
    exact h
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [P.original_fanOwner,hfirst]; rfl
  · rw [P.original_fanOwner,hlast]; rfl
  · have h := P.fanFace_third_eq_shallow hq i k0
    rw [hk0,hfirst] at h
    exact h
  · have h := P.fanFace_third_eq_shallow hq i k
    rw [hbase] at h
    exact h
  · have h := P.fanFace_third_eq_shallow hq i k2
    rw [hsecond] at h
    exact h

/-- Both ends of the five-original-owner window are selected. They must
therefore remain in a joint price if the wider arc bound is consumed. -/
theorem unselected_full_charge_outer_ends_selected (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    P.index 14∈selectedUsedOwners D S hz ∧
    P.index 3∈selectedUsedOwners D S hz := by
  let hq := (D.fifteen_owner_central_counts P.boundary).2.2
  obtain ⟨i,k,hlen,hk,hbase⟩ := P.unselected_full_charge_centered_three_fan S hz hfull hdis
  have h := P.centered_three_fan_owners_and_thirds hq i k hlen hk hbase
  rw [D.fanOwner_first,D.fanOwner_last] at h
  exact ⟨h.1 ▸ supportOwner_mem_selected_full D S hz hfull _,
    h.2.1 ▸ supportOwner_mem_selected_full D S hz hfull i⟩

/-- The actual common shallow site also occurs in the already proved
two-face bridge with the original cap tip. The bridge is weaker than
an additional tip-to-shallow edge, which is not asserted. -/
theorem unselected_full_charge_same_shallow_cluster (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    ∃ i : Fin D.centralBoundary.size,D.fanLength i=3 ∧
      D.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i)=P.index 14 ∧
      D.supportOwner i=P.index 3 ∧
      P.third 13=D.centralBoundary.vertex i ∧
      P.third 0=D.centralBoundary.vertex i ∧
      P.third 1=D.centralBoundary.vertex i ∧
      sqDist (D.center (P.original 0)) (D.center (P.original 2))+
        (max (length (vsub (D.center (P.original 1))
          (D.center (D.centralBoundary.vertex i)))-2*D.rho) 0)^2≤4*D.rho^2 := by
  let hq := (D.fifteen_owner_central_counts P.boundary).2.2
  obtain ⟨i,k,hlen,hk,hbase⟩ := P.unselected_full_charge_centered_three_fan S hz hfull hdis
  have h := P.centered_three_fan_owners_and_thirds hq i k hlen hk hbase
  rw [D.fanOwner_first,D.fanOwner_last] at h
  refine ⟨i,hlen,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_⟩
  have he := P.base_shared_edge_energy
  rw [h.2.2.2.1] at he
  exact he

section
include P

/-- Under complete zero-repeat charge, the old fan total becomes a
count identity. This remains valid for degree four or five stars. -/
theorem unselected_full_charge_fan_excess (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hr : (selectedRepeatedOwners D S hz).card=0) :
    (∑ i : Fin D.centralBoundary.size,(D.fanLength i-2))=
      ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun i=>D.fanLength i=1)).card := by
  let hq := (D.fifteen_owner_central_counts P.boundary).2.2
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hsum := P.fanLength_sum hq
  have hpoint (i : Fin D.centralBoundary.size) :
      D.fanLength i+(if D.fanLength i=1 then 1 else 0)=2+(D.fanLength i-2) := by
    have hp := full_charge_no_repeat_fans_positive D S hz hfull hr hq i
    split_ifs <;> omega
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>hpoint i)
  simp only [Finset.sum_add_distrib] at he
  have hones : (∑ i : Fin D.centralBoundary.size,if D.fanLength i=1 then 1 else 0)=
      ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun i=>D.fanLength i=1)).card := by simp
  have htwo : (∑ _i : Fin D.centralBoundary.size,(2 : ℕ))=14 := by simp [hsize]
  rw [hones,htwo,hsum] at he
  omega

/-- Once the base has length three, either another original fan has
length at least three, or there is exactly one unit fan and the other
five fans all have length two. No cyclic fan-word enumeration is used. -/
theorem full_charge_centered_three_fan_alternatives (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (i : Fin D.centralBoundary.size) (hlen : D.fanLength i=3) :
    (∃ j : Fin D.centralBoundary.size,j≠i ∧ 3≤D.fanLength j) ∨
    ∃ j : Fin D.centralBoundary.size,j≠i ∧ D.fanLength j=1 ∧
      ∀ t : Fin D.centralBoundary.size,t≠i → t≠j → D.fanLength t=2 := by
  by_cases hlarge : ∃ j : Fin D.centralBoundary.size,j≠i ∧ 3≤D.fanLength j
  · exact Or.inl hlarge
  right
  let hq := (D.fifteen_owner_central_counts P.boundary).2.2
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hp (t : Fin D.centralBoundary.size) : 0<D.fanLength t :=
    full_charge_no_repeat_fans_positive D S hz hfull hr hq t
  have hle (t : Fin D.centralBoundary.size) (ht : t≠i) : D.fanLength t≤2 := by
    by_contra hn
    exact hlarge ⟨t,ht,by omega⟩
  have hpoint (t : Fin D.centralBoundary.size) :
      D.fanLength t+(if D.fanLength t=1 then 1 else 0)=2+(if t=i then 1 else 0) := by
    by_cases ht : t=i
    · subst t
      norm_num [hlen]
    · have ht0 := hp t
      have ht2 := hle t ht
      simp only [ite_eq_right ht]
      split_ifs <;> omega
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl (fun t _=>hpoint t)
  simp only [Finset.sum_add_distrib] at he
  have hones : (∑ t : Fin D.centralBoundary.size,if D.fanLength t=1 then 1 else 0)=
      ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun t=>D.fanLength t=1)).card := by simp
  have honei : (∑ t : Fin D.centralBoundary.size,if t=i then 1 else 0)=1 := by simp
  have htwo : (∑ _t : Fin D.centralBoundary.size,(2 : ℕ))=14 := by simp [hsize]
  rw [hones,honei,htwo,P.fanLength_sum hq] at he
  have hc : ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun t=>D.fanLength t=1)).card=1 := by omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  have hj1 : D.fanLength j=1 := by
    have hm : j∈((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun t=>D.fanLength t=1)) := by rw [hj];simp
    exact (Finset.mem_filter.mp hm).2
  have hji : j≠i := by intro h;subst j;omega
  refine ⟨j,hji,hj1,?_⟩
  intro t hti htj
  have ht1 : D.fanLength t≠1 := by
    intro h
    have hm : t∈((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun t=>D.fanLength t=1)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [hj,Finset.mem_singleton] at hm
    exact htj hm
  have ht0 := hp t
  have ht2 := hle t hti
  omega

end

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
