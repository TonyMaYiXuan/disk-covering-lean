module

public import DiskCovering.N21.Lower.Classification.B13OuterScalar
public import DiskCovering.N21.Lower.Classification.B13WheelScalar
public import DiskCovering.N21.Lower.Classification.MarkedResources

@[expose] public section

/-! Once-counted physical responsibility resources outside an actual
three-owner cap.  The capacity type of every actual support group is
derived from its real multiplicity.  In particular K=6 has exactly one
repeated owner, and K=7 has seven distinct actual edge owners. -/

namespace DiskCovering.N21.Lower.Classification.OuterArcResources

open scoped BigOperators
noncomputable section

def inside {B K : ℕ} (f : Fin K → Fin B) (E : Finset (Fin B)) : Finset (Fin K) :=
  Finset.univ.filter (fun i => f i∈E)

theorem inside_image {B K : ℕ} (f : Fin K → Fin B) (E : Finset (Fin B)) :
    (inside f E).image f=E∩Finset.univ.image f := by
  classical
  ext o
  simp only [Finset.mem_image,inside,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_inter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,⟨i,rfl⟩⟩
  · rintro ⟨ho,i,rfl⟩
    exact ⟨i,ho,rfl⟩

theorem inside_card {B K : ℕ} (f : Fin K → Fin B) (hf : Function.Injective f)
    (E : Finset (Fin B)) :
    (inside f E).card=(E∩Finset.univ.image f).card := by
  rw [← inside_image f E,Finset.card_image_of_injective _ hf]

/-- The original B owner arcs are partitioned into the entire actual cap,
the selected owners outside it, and the unused original owners outside it.
The last set has exactly B-|E|-K+|inside| elements. -/
theorem outside_resource {B K : ℕ} (f : Fin K → Fin B) (hf : Function.Injective f)
    (a : Fin B → ℝ) (A c : ℝ) (E : Finset (Fin B))
    (ha : ∀ o, a o≤A) (htotal : (∑ o, a o)=1)
    (hcap : (∑ o∈E, a o)≤c) :
    1-c-((B : ℝ)-(E.card : ℝ)-(K : ℝ)+(inside f E).card)*A ≤
      ∑ i∈Finset.univ\inside f E, a (f i) := by
  classical
  let S := inside f E
  let V : Finset (Fin K) := Finset.univ\S
  let Q := E∪V.image f
  let T : Finset (Fin B) := Finset.univ\Q
  have hS : S.card≤K := by simpa using Finset.card_le_univ S
  have hV : V.card=K-S.card := by
    dsimp only [V]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp
  have hdisjoint : Disjoint E (V.image f) := by
    apply Finset.disjoint_left.mpr
    intro o ho hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    have hnot := (Finset.mem_sdiff.mp hi).2
    exact hnot (by simp [S,inside,ho])
  have hQ : Q.card=E.card+(K-S.card) := by
    dsimp only [Q]
    rw [Finset.card_union_of_disjoint hdisjoint,
      Finset.card_image_of_injective _ hf,hV]
  have hT : T.card+E.card+(K-S.card)=B := by
    have hqb : Q.card≤B := by simpa using Finset.card_le_univ Q
    have ht : T.card=B-Q.card := by
      dsimp only [T]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q)]
      simp
    omega
  have hTreal : (T.card : ℝ)=(B : ℝ)-(E.card : ℝ)-(K : ℝ)+(S.card : ℝ) := by
    have hh : (T.card : ℝ)+(E.card : ℝ)+((K-S.card : ℕ) : ℝ)=(B : ℝ) := by
      exact_mod_cast hT
    rw [Nat.cast_sub hS] at hh
    linarith
  have houtside : (∑ o∈V.image f, a o)=∑ i∈V, a (f i) := by
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact hf hij
  have hQsum : (∑ o∈Q, a o)=(∑ o∈E, a o)+(∑ i∈V, a (f i)) := by
    dsimp only [Q]
    rw [Finset.sum_union hdisjoint,houtside]
  have hTsum : (∑ o∈T, a o)=1-(∑ o∈E, a o)-(∑ i∈V, a (f i)) := by
    dsimp only [T]
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ Q),htotal,hQsum]
    ring
  have hbound : (∑ o∈T, a o)≤(T.card : ℝ)*A := by
    calc
      _ ≤ ∑ _o∈T, A := Finset.sum_le_sum (fun o _ => ha o)
      _ = _ := by simp
  rw [hTsum,hTreal] at hbound
  change 1-c-((B : ℝ)-(E.card : ℝ)-(K : ℝ)+(S.card : ℝ))*A ≤
    ∑ i∈V, a (f i)
  linarith

private theorem sum_cast {m n : ℕ} (h : m=n) (f : Fin m → ℝ) :
    (∑ i : Fin n, f (Fin.cast h.symm i))=∑ i, f i := by
  subst n
  rfl

end
end DiskCovering.N21.Lower.Classification.OuterArcResources

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
open Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.N21.Lower.Classification.Capacity DiskCovering.N21.Lower.Classification.OuterArcResources
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

theorem all_unique_of_K_eq_length (hK : C.K=C.cycle.length) :
    ∀ j, C.uniqueSupport j := by
  classical
  have hG : C.G=0 := by
    have h := C.distinct_plus_repeated_le_edges
    omega
  have hempty : C.repeatedOwners=∅ := Finset.card_eq_zero.mp hG
  intro j
  by_contra hj
  have hm := (C.repeated_iff j).mpr hj
  exact Finset.notMem_empty j (hempty ▸ hm)

theorem support_owner_injective_of_K_eq_length (hK : C.K=C.cycle.length) :
    Function.Injective (fun i => (C.support i).owner) := by
  intro i j hij
  obtain ⟨k,hk⟩ := C.support_owner_used i
  have hu := C.all_unique_of_K_eq_length hK k
  exact (hu i hk.symm).trans (hu j (hij.symm.trans hk.symm)).symm

theorem one_repeated_of_seven_six (hk : C.cycle.length=7) (hK : C.K=6) :
    ∃ r : Fin C.K, ∀ j, C.uniqueSupport j ↔ j≠r := by
  classical
  have hGle : C.G≤1 := by
    have h := C.distinct_plus_repeated_le_edges
    omega
  have hGpos : 0<C.G := by
    by_contra hn
    have hG : C.G=0 := by omega
    have hempty : C.repeatedOwners=∅ := Finset.card_eq_zero.mp hG
    have hall (j : Fin C.K) : C.uniqueSupport j := by
      by_contra hj
      have hm := (C.repeated_iff j).mpr hj
      exact Finset.notMem_empty j (hempty ▸ hm)
    have hinj : Function.Injective C.ownerCode := by
      intro i j hij
      have hi := (C.ownerCode_eq_iff i (C.ownerCode i)).mp rfl
      have hj := (C.ownerCode_eq_iff j (C.ownerCode i)).mp hij.symm
      exact (hall _ i hi).trans (hall _ j hj).symm
    have hcard := Fintype.card_le_of_injective C.ownerCode hinj
    simp only [Fintype.card_fin] at hcard
    omega
  have hGone : C.repeatedOwners.card=1 := by change C.G=1; omega
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hGone
  refine ⟨r,?_⟩
  intro j
  have hrep := C.repeated_iff j
  rw [hr,Finset.mem_singleton] at hrep
  tauto

def usedOwnerCast {n : ℕ} (hK : C.K=n) (i : Fin n) : Fin D.B :=
  C.usedOwner (Fin.cast hK.symm i)

theorem usedOwnerCast_injective {n : ℕ} (hK : C.K=n) :
    Function.Injective (C.usedOwnerCast hK) := by
  intro i j hij
  have hh := C.usedOwner_injective hij
  apply Fin.ext
  exact congrArg (fun x : Fin C.K => x.val) hh

theorem usedOwnerCast_image {n : ℕ} (hK : C.K=n) :
    Finset.univ.image (C.usedOwnerCast hK)=C.supportOwners := by
  classical
  ext o
  constructor
  · intro ho
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    exact C.usedOwner_mem _
  · intro ho
    obtain ⟨i,hi⟩ := (C.mem_supportOwners o).mp ho
    obtain ⟨j,hj⟩ := C.support_owner_used i
    refine Finset.mem_image.mpr ⟨Fin.cast hK j,Finset.mem_univ _,?_⟩
    have hc : Fin.cast hK.symm (Fin.cast hK j)=j := by apply Fin.ext; rfl
    simpa only [usedOwnerCast,hc] using hj.trans hi

theorem cap_K6_impossible (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (hk : C.cycle.length=7) (hK : C.K=6)
    (E : Finset (Fin D.B)) (hE : E.card=3)
    (hcap : (∑ o∈E, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(B13Outer.Data.C4 : ℝ))
    (hinside : (E∩C.supportOwners).card≤2) : False := by
  classical
  let f := C.usedOwnerCast hK
  let a : Fin 6 → ℝ := fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (f i)
  let S := DiskCovering.N21.Lower.Classification.OuterArcResources.inside f E
  obtain ⟨r,hr⟩ := C.one_repeated_of_seven_six hk hK
  let r₆ : Fin 6 := Fin.cast hK r
  have hkind (i : Fin 6) : C.groupKind (Fin.cast hK.symm i)=DiskCovering.N21.Lower.Classification.B13Outer.kind r₆ i := by
    have he : Fin.cast hK.symm i=r ↔ i=r₆ := by
      constructor
      · intro hh
        apply Fin.ext
        exact congrArg (fun x : Fin C.K => x.val) hh
      · intro hh
        apply Fin.ext
        exact congrArg (fun x : Fin 6 => x.val) hh
    simp only [groupKind,DiskCovering.N21.Lower.Classification.B13Outer.kind,hr,he,ite_not]
  have hS : S.card≤2 := by
    have h := DiskCovering.N21.Lower.Classification.OuterArcResources.inside_card f (C.usedOwnerCast_injective hK) E
    rw [C.usedOwnerCast_image hK] at h
    change S.card=(E∩C.supportOwners).card at h
    omega
  have ha (i : Fin 6) : capacityDomain (DiskCovering.N21.Lower.Classification.B13Outer.kind r₆ i) (a i) := by
    have hh := C.group_capacity_domain hR (Fin.cast hK.symm i)
    rw [hkind i] at hh
    exact hh
  have hA : (boundaryArcCap : ℝ)≤(B13Outer.Data.A : ℝ) := by
    norm_num [boundaryArcCap,B13Outer.Data.A]
  have hwhole : 1-7*(B13Outer.Data.A : ℝ)≤∑ i, a i := by
    have hh := C.actual_used_arc_lower hR
    have hcount : D.B-C.K=7 := by omega
    rw [hcount] at hh
    have he := DiskCovering.N21.Lower.Classification.OuterArcResources.sum_cast hK (fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner i))
    change (∑ i, a i)=_ at he
    rw [he]
    norm_num only [Nat.reduceSub,Nat.cast_ofNat] at hh
    linarith
  have hout := DiskCovering.N21.Lower.Classification.OuterArcResources.outside_resource f (C.usedOwnerCast_injective hK)
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) (B13Outer.Data.A : ℝ) (B13Outer.Data.C4 : ℝ) E
    (fun o => (D.arc_lt_cap hR o).le.trans hA) (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D) hcap
  have hout' : 1-(B13Outer.Data.C4 : ℝ)-((4+S.card : ℕ) : ℝ)*
      (B13Outer.Data.A : ℝ)≤∑ i∈Finset.univ\S, a i := by
    have hBR : (D.B : ℝ)=13 := by exact_mod_cast hB
    have hER : (E.card : ℝ)=3 := by exact_mod_cast hE
    rw [hBR,hER] at hout
    convert hout using 1; dsimp [S,a]; push_cast; ring
  have hcover : 1≤∑ i, capacity (DiskCovering.N21.Lower.Classification.B13Outer.kind r₆ i) (a i) := by
    have hh := C.actual_ordinary_capacity hR
    have he := DiskCovering.N21.Lower.Classification.OuterArcResources.sum_cast hK
      (fun i => capacity (C.groupKind i) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner i)))
    simp_rw [hkind] at he
    exact he.symm.le.trans' hh
  exact DiskCovering.N21.Lower.Classification.B13Outer.exclude_K6_cap a r₆ S hS ha hwhole hout' hcover

theorem cap_K7_no_support_impossible (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (hk : C.cycle.length=7) (hK : C.K=7)
    (E : Finset (Fin D.B)) (hE : E.card=3)
    (hcap : (∑ o∈E, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(B13Outer.Data.C4 : ℝ))
    (hinside : (E∩C.supportOwners).card=0) : False := by
  classical
  let f := C.usedOwnerCast hK
  let a : Fin 7 → ℝ := fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (f i)
  have hall := C.all_unique_of_K_eq_length (hK.trans hk.symm)
  have hkind (i : Fin C.K) : C.groupKind i=.single := by simp only [groupKind,hall i,ite_eq_left]
  have hS : DiskCovering.N21.Lower.Classification.OuterArcResources.inside f E=∅ := by
    apply Finset.card_eq_zero.mp
    rw [DiskCovering.N21.Lower.Classification.OuterArcResources.inside_card f (C.usedOwnerCast_injective hK),
      C.usedOwnerCast_image hK,hinside]
  have hA : (boundaryArcCap : ℝ)≤(B13Outer.Data.A : ℝ) := by
    norm_num [boundaryArcCap,B13Outer.Data.A]
  have hout := DiskCovering.N21.Lower.Classification.OuterArcResources.outside_resource f (C.usedOwnerCast_injective hK)
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) (B13Outer.Data.A : ℝ) (B13Outer.Data.C4 : ℝ) E
    (fun o => (D.arc_lt_cap hR o).le.trans hA) (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D) hcap
  have hBR : (D.B : ℝ)=13 := by exact_mod_cast hB
  have hER : (E.card : ℝ)=3 := by exact_mod_cast hE
  rw [hBR,hER,hS] at hout
  have hout' : 1-(B13Outer.Data.C4 : ℝ)-3*(B13Outer.Data.A : ℝ)≤∑ i, a i := by
    norm_num only [Finset.card_empty,Nat.cast_zero,Nat.cast_ofNat,sub_zero,
      Finset.sdiff_empty] at hout
    exact hout
  have ha (i : Fin 7) : capacityDomain .single (a i) := by
    have hh := C.group_capacity_domain hR (Fin.cast hK.symm i)
    simpa only [hkind, a, f, usedOwnerCast] using hh
  have hcover : 1≤∑ i, capacity .single (a i) := by
    have hh := C.actual_ordinary_capacity hR
    simp_rw [hkind] at hh
    have he := DiskCovering.N21.Lower.Classification.OuterArcResources.sum_cast hK
      (fun i => capacity .single ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner i)))
    exact he.symm.le.trans' hh
  exact DiskCovering.N21.Lower.Classification.B13Outer.exclude_K7_no_endpoint a ha hout' hcover

namespace CompleteWheel

theorem cap_K7_one_support_impossible (W : C.CompleteWheel)
    (hR : R≤(upperRadius : ℝ)) (hB : D.B=13)
    (hk : C.cycle.length=7) (hK : C.K=7)
    (E : Finset (Fin D.B)) (hE : E.card=3)
    (hcap : (∑ o∈E, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(B13EnvelopePoint.Data.C4 : ℝ))
    (hinside : (E∩C.supportOwners).card=1) : False := by
  classical
  let f : Fin C.cycle.length → Fin D.B := fun i => (C.support i).owner
  have hf := C.support_owner_injective_of_K_eq_length (hK.trans hk.symm)
  have himage : Finset.univ.image f=C.supportOwners := rfl
  have hS : (DiskCovering.N21.Lower.Classification.OuterArcResources.inside f E).card=1 := by
    rw [DiskCovering.N21.Lower.Classification.OuterArcResources.inside_card f hf,himage,hinside]
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hS
  have hA : (boundaryArcCap : ℝ)≤(B13EnvelopePoint.Data.A : ℝ) := by
    norm_num [boundaryArcCap,B13EnvelopePoint.Data.A]
  have hout := DiskCovering.N21.Lower.Classification.OuterArcResources.outside_resource f hf (Energy.Analytic.RadialStrictVoronoiCover.arc D)
    (B13EnvelopePoint.Data.A : ℝ) (B13EnvelopePoint.Data.C4 : ℝ) E
    (fun o => (D.arc_lt_cap hR o).le.trans hA) (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D) hcap
  have hkR : (C.cycle.length : ℝ)=7 := by exact_mod_cast hk
  have hBR : (D.B : ℝ)=13 := by exact_mod_cast hB
  have hER : (E.card : ℝ)=3 := by exact_mod_cast hE
  rw [hBR,hER,hkR,hq] at hout
  have harc : 1-(B13EnvelopePoint.Data.C4 : ℝ)-4*(B13EnvelopePoint.Data.A : ℝ)≤
      ∑ i∈Finset.univ.erase q, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner := by
    norm_num only [Finset.card_singleton,Nat.cast_ofNat,Finset.sdiff_singleton_eq_erase]
      at hout
    exact hout
  exact W.endpoint_cap_impossible hR hk q harc

end CompleteWheel
end
end DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
