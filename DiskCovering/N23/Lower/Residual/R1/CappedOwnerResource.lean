module

public import DiskCovering.N23.Lower.Classification.R1OneCapEndpointGeometry
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound

@[expose] public section

/-! Resources on a set of distinct actual owners. A repeated root-face
packet still occupies only one member of this set. The cap keeps all
three original arcs, while its selected endpoints use their own full
disk footprints. No injectivity of the full support map is required. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity
open Classification.StrictVoronoiCover.OriginEarStar
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} (E : D.B14Ear)

def Supported (V : Finset (Fin D.B)) : Prop :=
  ∀ o ∈ V, ∃ i : Fin D.centralBoundary.size, D.supportOwner i = o

def arcs (o : Fin D.B) : ℝ := if o ∈ E.capIndices then D.ownerFootprint o else (Energy.Analytic.RadialStrictVoronoiCover.arc D) o

theorem arcs_physical (o : Fin D.B) : arcs E o ∈ physicalDomain U := by
  unfold arcs
  split_ifs
  · exact D.ownerFootprint_physical o
  · exact D.physical_arc o

theorem arcs_radial (o : Fin D.B) :
    U*radialT U (arcs E o) ≤ length (D.center (D.boundary.owner o)) := by
  unfold arcs
  split_ifs
  · exact D.ownerFootprint_radial o
  · exact D.owner_radius_lower o

theorem cap_inter_subset (hq : D.outsideCentral.card = 0)
    (V : Finset (Fin D.B)) (hV : Supported (D:=D) V) :
    V ∩ E.capIndices ⊆ {E.index 0,E.index 2} := by
  intro o ho
  obtain ⟨hv,hk⟩ := Finset.mem_inter.mp ho
  obtain ⟨i,hi⟩ := hV o hv
  rcases (show o=E.index 0 ∨ o=E.index 1 ∨ o=E.index 2 by
      simpa only [Classification.StrictVoronoiCover.B14Ear.capIndices,Finset.mem_insert,Finset.mem_singleton] using hk) with h | h | h
  · exact Finset.mem_insert.mpr (Or.inl h)
  · exact (E.tip_ne_support hq i (h.symm.trans hi.symm)).elim
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))

theorem cap_inter_card_le_two (hq : D.outsideCentral.card = 0)
    (V : Finset (Fin D.B)) (hV : Supported (D:=D) V) : (V ∩ E.capIndices).card ≤ 2 := by
  have h := Finset.card_le_card (cap_inter_subset E hq V hV)
  rw [Finset.card_pair (E.index_injective.ne (by decide : (0 : Fin 14)≠2))] at h
  exact h

theorem two_inter_eq_endpoints (hq : D.outsideCentral.card = 0)
    (V : Finset (Fin D.B)) (hV : Supported (D:=D) V) (hc : (V ∩ E.capIndices).card = 2) :
    V ∩ E.capIndices = {E.index 0,E.index 2} := by
  apply Finset.eq_of_subset_of_card_le (cap_inter_subset E hq V hV)
  rw [hc,Finset.card_pair (E.index_injective.ne (by decide : (0 : Fin 14)≠2))]

theorem outside_card (V : Finset (Fin D.B)) :
    ((V \ E.capIndices).card : ℝ) = (V.card : ℝ)-((V ∩ E.capIndices).card : ℝ) := by
  have h : ((V \ E.capIndices).card : ℝ)+((V ∩ E.capIndices).card : ℝ) = (V.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter V E.capIndices
  linarith only [h]

theorem raw_resource (V : Finset (Fin D.B)) :
    1-((D.B : ℝ)-3-((V \ E.capIndices).card : ℝ))*(gapCap : ℝ) ≤
      (∑ o ∈ V \ E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+(∑ o ∈ E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  have hd : Disjoint (V \ E.capIndices) E.capIndices := by
    apply Finset.disjoint_left.mpr
    intro o ho hk
    exact (Finset.mem_sdiff.mp ho).2 hk
  have h := Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D (V \ E.capIndices) E.capIndices hd
  rw [E.capIndices_card] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

def endpoint (V : Finset (Fin D.B)) (o : Fin D.B) : ℝ :=
  if o ∈ E.capIndices then
    if (V ∩ E.capIndices).card = 1 then DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance (D.ownerFootprint o)
    else DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (D.ownerFootprint o)
  else (Energy.Analytic.RadialStrictVoronoiCover.arc D) o

def unused (V : Finset (Fin D.B)) : ℝ := if (V ∩ E.capIndices).card = 0 then 1/6 else 0

theorem endpoint_outside (V : Finset (Fin D.B)) (o : Fin D.B)
    (ho : o ∈ V \ E.capIndices) : endpoint E V o = (Energy.Analytic.RadialStrictVoronoiCover.arc D) o :=
  ite_eq_right (Finset.mem_sdiff.mp ho).2

theorem cap_covered (hq : D.outsideCentral.card = 0)
    (V : Finset (Fin D.B)) (hV : Supported (D:=D) V) :
    (∑ o ∈ E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤
      (∑ o ∈ V ∩ E.capIndices,endpoint E V o)+unused E V := by
  by_cases hzero : (V ∩ E.capIndices).card = 0
  · have he := Finset.card_eq_zero.mp hzero
    rw [he,Finset.sum_empty,unused,ite_eq_left hzero,zero_add]
    exact E.capIndices_arc_short.le
  by_cases hone : (V ∩ E.capIndices).card = 1
  · obtain ⟨o,ho⟩ := Finset.card_eq_one.mp hone
    have hm : o ∈ V ∩ E.capIndices := by rw [ho]; exact Finset.mem_singleton_self o
    have hk := (Finset.mem_inter.mp hm).2
    have hend := cap_inter_subset E hq V hV hm
    have he : o=E.index 0 ∨ o=E.index 2 := by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hend
    rw [ho,Finset.sum_singleton,endpoint,ite_eq_left hk,ite_eq_left hone,unused,ite_eq_right hzero,add_zero]
    exact E.cap_one_endpoint_allowance he
  · have htwo : (V ∩ E.capIndices).card = 2 := by
      have h := cap_inter_card_le_two E hq V hV
      omega
    have hinter := two_inter_eq_endpoints E hq V hV htwo
    have h0 : E.index 0 ∈ E.capIndices := by simp only [Classification.StrictVoronoiCover.B14Ear.capIndices,Finset.mem_insert,eq_self,true_or]
    have h2 : E.index 2 ∈ E.capIndices := by simp only [Classification.StrictVoronoiCover.B14Ear.capIndices,Finset.mem_insert,Finset.mem_singleton,eq_self,or_true]
    rw [hinter,Finset.sum_pair (E.index_injective.ne (by decide : (0 : Fin 14)≠2)),
      endpoint,ite_eq_left h0,ite_eq_right hone,endpoint,ite_eq_left h2,ite_eq_right hone,
      unused,ite_eq_right hzero,add_zero]
    have h := E.cap_endpoint_allowance
    simpa only [DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap_eq,ownerEndpointAllowance,
      ownerFootprint,DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.endpointAllowance] using h

theorem resource (hq : D.outsideCentral.card = 0)
    (V : Finset (Fin D.B)) (hV : Supported (D:=D) V) :
    1-((D.B : ℝ)-3-(V.card : ℝ)+((V ∩ E.capIndices).card : ℝ))*(gapCap : ℝ) ≤
      (∑ o ∈ V,endpoint E V o)+unused E V := by
  have hr := raw_resource E V
  have hc := cap_covered E hq V hV
  have ho : (∑ o ∈ V \ E.capIndices,endpoint E V o) = ∑ o ∈ V \ E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o :=
    Finset.sum_congr rfl (fun o ho => endpoint_outside E V o ho)
  have hsplit : (∑ o ∈ V \ E.capIndices,endpoint E V o)+
      (∑ o ∈ V ∩ E.capIndices,endpoint E V o) = ∑ o ∈ V,endpoint E V o := by
    have hdis : Disjoint (V \ E.capIndices) (V ∩ E.capIndices) := by
      apply Finset.disjoint_left.mpr
      intro o ho hi
      exact (Finset.mem_sdiff.mp ho).2 (Finset.mem_inter.mp hi).2
    have he : (V \ E.capIndices) ∪ (V ∩ E.capIndices) = V := by
      ext o
      simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    rw [←Finset.sum_union hdis,he]
  rw [outside_card E V] at hr
  nlinarith only [hr,hc,ho,hsplit]

theorem budget (hq : D.outsideCentral.card = 0)
    (V : Finset (Fin D.B)) (hV : Supported (D:=D) V)
    (v cost : Fin D.B → ℝ) {price correction : ℝ}
    (hp : 0 ≤ price) (hd : 1 ≤ (∑ o ∈ V,v o)+correction)
    (hc : ∀ o ∈ V,v o+price*endpoint E V o ≤ cost o) :
    1 ≤ (∑ o ∈ V,cost o)+correction+price*unused E V-price+
      price*((D.B : ℝ)-3-(V.card : ℝ)+((V ∩ E.capIndices).card : ℝ))*(gapCap : ℝ) := by
  have hs := Finset.sum_le_sum hc
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  have hr := mul_le_mul_of_nonneg_left (resource E hq V hV) hp
  nlinarith only [hd,hs,hr]

end
end DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource
