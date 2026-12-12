module

public import DiskCovering.N22.Lower.Classification.D1FanSupport
public import DiskCovering.N22.Lower.Residual.RepeatedFanBudgetAlgebra

@[expose] public section

/-! D1 K=7: exclusion of a true four-owner outer fan.  The unique
repeated owner is first identified in the actual annulus.  Its two
consecutive edges are collapsed using the same physical owner disk.
The same deleted middle vertex is retained in both half-resource terms.
All boundary arc sums remain sums of original owner arcs. -/

namespace DiskCovering.N22.Lower.Classification
open Residual.Classification (normalizeU normalizeU_angle normalizeU_length normalizeU_sqDist)
open DiskCovering.Geometry.Basic (cross length)

open DiskCovering.N22.Lower.Residual Residual.RadialFootprint DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open Certificates.RepeatedFanEndpointRectangles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle
open Residual.Classification.StrictVoronoiCover.ActualAngularCycle (endpointAngle endpointVertex)

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def collapsedPoint (z e : Fin C.cycle.length) (b : Fin 2) : Point :=
  C.edgeStart (Residual.RepeatedFanBudgetAlgebra.endpoint z e b)

def collapsedEndpointAngle (z e : Fin C.cycle.length) (b : Fin 2) : ℝ :=
  if e=C.previous z then
    angle (D.center (D.boundary.owner (C.nextOwner z))) (C.collapsedPoint z e b)/Real.pi
  else (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointAngle C) (e,b)

theorem collapsed_endpoint_ordinary (z e : Fin C.cycle.length) (he : e≠C.previous z)
    (b : Fin 2) : Residual.RepeatedFanBudgetAlgebra.endpoint z e b=(Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex C) (e,b) := by
  change e≠Residual.RepeatedFanBudgetAlgebra.prev z at he
  simp only [Residual.RepeatedFanBudgetAlgebra.endpoint,Residual.RepeatedFanBudgetAlgebra.next,endpointVertex,
    ite_eq_right he]

theorem collapsed_owner_rods (z : Fin C.cycle.length)
    (hsame : C.previousOwner z=C.nextOwner z) :
    sqDist (C.edgeStart (C.previous z))
        (D.center (D.boundary.owner (C.nextOwner z)))≤(2*U)^2 ∧
    sqDist (C.edgeStart z)
        (D.center (D.boundary.owner (C.nextOwner z)))≤(2*U)^2 ∧
    sqDist (C.edgeEnd z)
        (D.center (D.boundary.owner (C.nextOwner z)))≤(2*U)^2 := by
  have hp := C.edge_in_owner_disk (C.previous z)
  have hz := C.edge_in_owner_disk z
  change sqDist (C.edgeStart (C.previous z))
    (D.center (D.boundary.owner (C.previousOwner z)))≤(2*U)^2 ∧ _ at hp
  rw [hsame] at hp
  exact ⟨hp.1,hz.1,hz.2⟩

theorem collapsedPoint_owner_contact (z : Fin C.cycle.length)
    (hsame : C.previousOwner z=C.nextOwner z) (b : Fin 2) :
    sqDist (D.center (D.boundary.owner (C.nextOwner z)))
      (C.collapsedPoint z (C.previous z) b)≤(2*U)^2 := by
  have h := C.collapsed_owner_rods z hsame
  have hswap (p q : Point) : sqDist p q=sqDist q p := by dsimp [sqDist]; ring
  fin_cases b
  · simpa [collapsedPoint,Residual.RepeatedFanBudgetAlgebra.endpoint,
      Residual.RepeatedFanBudgetAlgebra.prev,previous,hswap] using h.1
  · simpa [collapsedPoint,Residual.RepeatedFanBudgetAlgebra.endpoint,
      Residual.RepeatedFanBudgetAlgebra.prev,Residual.RepeatedFanBudgetAlgebra.next,previous,edgeEnd,edgeStart,
      hswap] using h.2.2

def repeatedFanEndpointGeometry (hB : D.B=13) (hk : C.cycle.length=8)
    (z : Fin C.cycle.length) (hsame : C.previousOwner z=C.nextOwner z) (b : Fin 2) :
    Residual.RepeatedEndpointRectangleCertificate.Geometry ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner z))
      (C.normalizedRadius (Residual.RepeatedFanBudgetAlgebra.endpoint z (C.previous z) b))
      (C.normalizedRadius z) := by
  let O := D.center (D.boundary.owner (C.nextOwner z))
  let q := C.collapsedPoint z (C.previous z) b
  have hO : ownerDistance ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner z))≤length (normalizeU O) := by
    rw [normalizeU_length]
    exact D.ownerDistance_le_length _
  have hcontact : sqDist (normalizeU O) (normalizeU q)≤4 := by
    rw [normalizeU_sqDist]
    apply (div_le_iff₀ (by norm_num [U] : (0:ℝ)<U^2)).mpr
    have h := C.collapsedPoint_owner_contact z hsame b
    dsimp [O,q]
    nlinarith
  have hmcontact : sqDist (normalizeU O) (normalizeU (C.edgeStart z))≤4 := by
    rw [normalizeU_sqDist]
    apply (div_le_iff₀ (by norm_num [U] : (0:ℝ)<U^2)).mpr
    have h := (C.collapsed_owner_rods z hsame).2.1
    have heq : sqDist O (C.edgeStart z)=sqDist (C.edgeStart z) O := by dsimp [sqDist]; ring
    rw [heq]
    nlinarith
  refine ⟨normalizeU O,normalizeU q,hO,?_,?_,hcontact,
    (C.d1_normalizedRadius_gt_one hB hk z).le,?_⟩
  · rw [normalizeU_length]
    exact div_pos (C.vertex_length_pos _) (by norm_num [U])
  · rw [normalizeU_length]
    rfl
  · have h := Residual.BallEndpoint.endpoint_radius_lower (by norm_num : (0:ℝ)≤2) hO
      (show sqDist (normalizeU O) (normalizeU (C.edgeStart z))≤(2:ℝ)^2 by norm_num; exact hmcontact)
    rw [normalizeU_length] at h
    change ownerDistance ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner z))-2≤length (C.edgeStart z)/U
    exact h

theorem repeatedFanEndpointGeometry_angle (hB : D.B=13) (hk : C.cycle.length=8)
    (z : Fin C.cycle.length) (hsame : C.previousOwner z=C.nextOwner z) (b : Fin 2) :
    (C.repeatedFanEndpointGeometry hB hk z hsame b).angle=
      C.collapsedEndpointAngle z (C.previous z) b := by
  dsimp [Residual.RepeatedEndpointRectangleCertificate.Geometry.angle,repeatedFanEndpointGeometry,
    collapsedEndpointAngle]
  have hq : 0<length (C.collapsedPoint z (C.previous z) b) := C.vertex_length_pos _
  rw [normalizeU_angle
    (lt_trans (by norm_num [U] : (0:ℝ)<2*U) (D.owner_length_gt_two_U _)) hq,
    ite_eq_left rfl]

private theorem ordinary_parameters_checked (z i e : Fin C.cycle.length) (b : Fin 2)
    (he : e≠C.previous z) :
    ∃ main tail,Residual.EndpointRectangleCertificate.check
      (Residual.RepeatedFanBudgetAlgebra.parameters z i e b) main tail=true := by
  unfold Residual.RepeatedFanBudgetAlgebra.parameters
  change e≠Residual.RepeatedFanBudgetAlgebra.prev z at he
  simp only [ite_eq_right he]
  split_ifs <;> first
  | exact ⟨nearESharedTree,nearESharedTail,nearEShared_check⟩
  | exact ⟨nearEOtherTree,nearEOtherTail,nearEOther_check⟩
  | exact ⟨nearOrdinaryTree,nearOrdinaryTail,nearOrdinary_check⟩
  | exact ⟨farSharedTree,farSharedTail,farShared_check⟩
  | exact ⟨farOtherTree,farOtherTail,farOther_check⟩
  | exact ⟨farOrdinaryTree,farOrdinaryTail,farOrdinary_check⟩

private theorem repeated_parameters_checked (z i : Fin C.cycle.length) (b : Fin 2) :
    ∃ main tail,Residual.RepeatedEndpointRectangleCertificate.check
      (Residual.RepeatedFanBudgetAlgebra.parameters z i (C.previous z) b) main tail=true := by
  unfold Residual.RepeatedFanBudgetAlgebra.parameters
  simp only [show Residual.RepeatedFanBudgetAlgebra.prev z=C.previous z from rfl,eq_self,ite_true]
  split_ifs <;> first
  | exact ⟨nearGammaSharedTree,nearGammaSharedTail,nearGammaShared_check⟩
  | exact ⟨nearGammaOtherTree,nearGammaOtherTail,nearGammaOther_check⟩
  | exact ⟨farRepeatedTree,farRepeatedTail,farRepeated_check⟩

theorem repeated_fan_endpoint_support (hB : D.B=13) (hk : C.cycle.length=8)
    (z : Fin C.cycle.length) (hsame : C.previousOwner z=C.nextOwner z)
    (i : Fin C.cycle.length) (hfar : 2*U<length (C.edgeStart i))
    (e : Fin C.cycle.length) (b : Fin 2) :
    C.collapsedEndpointAngle z e b+
      ((Residual.RepeatedFanBudgetAlgebra.parameters z i e b).price:ℝ)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner e)+
      Residual.RepeatedFanBudgetAlgebra.lambda z i*
        (paired (C.normalizedRadius (Residual.RepeatedFanBudgetAlgebra.endpoint z e b))+
          if e=C.previous z then paired (C.normalizedRadius z) else 0)≤
      ((Residual.RepeatedFanBudgetAlgebra.parameters z i e b).intercept:ℝ) := by
  have hd : ((Residual.RepeatedFanBudgetAlgebra.parameters z i e b).minimum:ℝ)≤
      C.normalizedRadius (Residual.RepeatedFanBudgetAlgebra.endpoint z e b) := by
    by_cases hshared : Residual.RepeatedFanBudgetAlgebra.endpoint z e b=i
    · have hmin : ((Residual.RepeatedFanBudgetAlgebra.parameters z i e b).minimum:ℝ)≤2 := by
        exact_mod_cast Residual.RepeatedFanBudgetAlgebra.minimum_le_two z i e b
      rw [hshared]
      apply hmin.trans
      change 2≤length (C.edgeStart i)/U
      exact (le_div_iff₀ (by norm_num [U] : 0<U)).mpr hfar.le
    · rw [Residual.RepeatedFanBudgetAlgebra.minimum_eq_one_of_not_shared z i e b hshared]
      norm_num
      exact (C.d1_normalizedRadius_gt_one hB hk _).le
  by_cases he : e=C.previous z
  · subst e
    obtain ⟨main,tail,hcheck⟩ := C.repeated_parameters_checked z i b
    have h := Residual.RepeatedEndpointRectangleCertificate.check_sound _ main tail hcheck
      (D.physical_capacity_domain (C.nextOwner z)) hd
      (C.repeatedFanEndpointGeometry hB hk z hsame b)
    rw [C.repeatedFanEndpointGeometry_angle,Residual.RepeatedFanBudgetAlgebra.radialPrice_eq] at h
    simpa only [show C.nextOwner (C.previous z)=C.nextOwner z from hsame,
      eq_self,ite_true] using h
  · obtain ⟨main,tail,hcheck⟩ := C.ordinary_parameters_checked z i e b he
    have hv := C.collapsed_endpoint_ordinary z e he b
    have h := C.actual_fan_endpoint_support _ main tail hcheck (e,b) (hv ▸ hd)
    rw [Residual.RepeatedFanBudgetAlgebra.radialPrice_eq] at h
    simpa [collapsedEndpointAngle,he,hv,nextOwner] using h

theorem collapsed_angular_bound (hB : D.B=13) (hk : C.cycle.length=8)
    (z : Fin C.cycle.length) (hsame : C.previousOwner z=C.nextOwner z)
    (e : Fin C.cycle.length) :
    (if e=C.previous z then C.edgeAngularCapacity e+C.edgeAngularCapacity z
      else C.edgeAngularCapacity e)≤
      (∑ b : Fin 2,C.collapsedEndpointAngle z e b)/2 := by
  by_cases he : e=C.previous z
  · subst e
    have hrods := C.collapsed_owner_rods z hsame
    have h := Residual.NetAngleTransport.two_step_disk_div_pi
      (by norm_num [U] : (0:ℝ)≤2*U) (D.owner_length_gt_two_U (C.nextOwner z))
      hrods.1 hrods.2.1 hrods.2.2
    have hp := C.all_positive_of_thirteen_eight hB hk (C.previous z)
    have hz := C.all_positive_of_thirteen_eight hB hk z
    have heq : C.edgeEnd (C.previous z)=C.edgeStart z := by
      simp [edgeEnd,edgeStart,C.next_previous]
    have hp' : 0<cross (C.edgeStart (C.previous z)) (C.edgeStart z) := by
      simpa only [heq] using hp
    rw [signedAngle_of_pos hp',signedAngle_of_pos hz] at h
    simp only [collapsedEndpointAngle,eq_self,ite_true,Fin.sum_univ_succ]
    dsimp [edgeAngularCapacity]
    rw [heq]
    simpa [collapsedPoint,Residual.RepeatedFanBudgetAlgebra.endpoint,Residual.RepeatedFanBudgetAlgebra.prev,
      Residual.RepeatedFanBudgetAlgebra.next,previous,edgeStart,edgeEnd,add_div] using h
  · simpa [collapsedEndpointAngle,he,Fin.sum_univ_succ] using
      C.edgeAngularCapacity_le_endpoint_average e

theorem one_le_collapsed_endpoint_sum (hB : D.B=13) (hk : C.cycle.length=8)
    (z : Fin C.cycle.length) (hsame : C.previousOwner z=C.nextOwner z) :
    1≤(∑ e∈Residual.RepeatedFanBudgetAlgebra.kept z,
      ∑ b : Fin 2,C.collapsedEndpointAngle z e b)/2 := by
  have hsum := Finset.sum_le_sum (fun e (_ : e∈Residual.RepeatedFanBudgetAlgebra.kept z) =>
    C.collapsed_angular_bound hB hk z hsame e)
  rw [← Finset.sum_div] at hsum
  have hcollapse := Residual.RepeatedFanBudgetAlgebra.collapsed_sum hk z C.edgeAngularCapacity
  change (∑ e∈Residual.RepeatedFanBudgetAlgebra.kept z,
    if e=C.previous z then C.edgeAngularCapacity e+C.edgeAngularCapacity z
    else C.edgeAngularCapacity e)=_ at hcollapse
  rw [hcollapse] at hsum
  exact C.one_le_sum_edgeAngularCapacity.trans hsum

theorem collapsed_owner_arc_sum (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7)
    (z : Fin C.cycle.length) (hsame : C.previousOwner z=C.nextOwner z) :
    (∑ e∈Residual.RepeatedFanBudgetAlgebra.kept z,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner e))=
      ∑ o∈C.supportOwners,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  classical
  obtain ⟨z',hz',hunique⟩ := C.thirteen_repeated_owner_consecutive hB hk hK
  have hpositive (e : Fin C.cycle.length) (he : e≠z) : 0<C.fanSteps e := by
    by_contra hn
    have heq := (D.ownerSteps_zero_iff (Or.inl hB) (C.previousOwner e) (C.nextOwner e)).mp
      (show C.fanSteps e=0 by omega)
    exact he ((hunique e heq).trans (hunique z hsame).symm)
  have hinj : Set.InjOn C.nextOwner (Residual.RepeatedFanBudgetAlgebra.kept z) := by
    intro e he f hf heq
    exact C.positive_arrivals_injective hB hk e f
      (hpositive e (Finset.mem_erase.mp he).1)
      (hpositive f (Finset.mem_erase.mp hf).1) heq
  have himage : (Residual.RepeatedFanBudgetAlgebra.kept z).image C.nextOwner=C.supportOwners := by
    ext o
    constructor
    · intro ho
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ho
      exact (C.mem_supportOwners _).mpr ⟨e,rfl⟩
    · intro ho
      obtain ⟨e,he⟩ := (C.mem_supportOwners o).mp ho
      by_cases hez : e=z
      · subst e
        exact Finset.mem_image.mpr ⟨C.previous z,
          Finset.mem_erase.mpr ⟨C.previous_ne_self z,Finset.mem_univ _⟩,hsame.trans he⟩
      · exact Finset.mem_image.mpr ⟨e,Finset.mem_erase.mpr ⟨hez,Finset.mem_univ _⟩,he⟩
  rw [← himage,Finset.sum_image hinj]

theorem repeated_large_fan_weighted_budget (hB : D.B=13) (hk : C.cycle.length=8)
    (hK : C.K=7) (z : Fin C.cycle.length) (hsame : C.previousOwner z=C.nextOwner z)
    (i : Fin C.cycle.length) (hiz : i≠z) (hfar : 2*U<length (C.edgeStart i)) :
    1+Residual.RepeatedFanBudgetAlgebra.pOne z i*(∑ o∈C.supportOwners,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-
      (Residual.RepeatedFanBudgetAlgebra.pOne z i-Residual.RepeatedFanBudgetAlgebra.pZero z i)*
        ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.previousOwner i)+(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i))+
      Residual.RepeatedFanBudgetAlgebra.lambda z i*(109/100)≤
      Residual.RepeatedFanBudgetAlgebra.totalIntercept z i := by
  have hsum := Finset.sum_le_sum (fun e (_ : e∈Residual.RepeatedFanBudgetAlgebra.kept z) =>
    Finset.sum_le_sum (fun b (_ : b∈(Finset.univ : Finset (Fin 2))) =>
      C.repeated_fan_endpoint_support hB hk z hsame i hfar e b))
  have hsum' := div_le_div_of_nonneg_right hsum (by norm_num : (0:ℝ)≤2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,add_div] at hsum'
  have hprice := Residual.RepeatedFanBudgetAlgebra.price_identity hk z i hiz
    (fun e => (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner e))
  have hincoming : C.nextOwner (Residual.RepeatedFanBudgetAlgebra.incoming z i)=C.previousOwner i := by
    unfold Residual.RepeatedFanBudgetAlgebra.incoming Residual.RepeatedFanBudgetAlgebra.prev
    split_ifs with he
    · change C.previousOwner z=C.previousOwner i
      change C.nextOwner (C.previous z)=C.nextOwner (C.previous i)
      rw [show C.previous i=z from he]
      exact hsame
    · rfl
  rw [hincoming,C.collapsed_owner_arc_sum hB hk hK z hsame] at hprice
  have hresource := Residual.RepeatedFanBudgetAlgebra.resource_identity hk z
    (fun e => paired (C.normalizedRadius e))
  have hintercept := Residual.RepeatedFanBudgetAlgebra.intercept_identity hk z i hiz
  have hang := C.one_le_collapsed_endpoint_sum hB hk z hsame
  have hcount := C.thirteen_eight_complete_count hB hk
  have hrad := C.actual_one_deep_paired_resource (by omega)
    (C.thirteen_eight_origin_off hB hk)
  have «hλ» : 0≤Residual.RepeatedFanBudgetAlgebra.lambda z i := by
    unfold Residual.RepeatedFanBudgetAlgebra.lambda
    split_ifs <;> norm_num
  have hr := mul_le_mul_of_nonneg_left hrad «hλ»
  change (∑ e∈Residual.RepeatedFanBudgetAlgebra.kept z,∑ b : Fin 2,
    (paired (C.normalizedRadius (Residual.RepeatedFanBudgetAlgebra.endpoint z e b))+
      if e=C.previous z then paired (C.normalizedRadius z) else 0))/2=_ at hresource
  simp only [Finset.sum_add_distrib] at hresource
  rw [mul_div_assoc,hresource,hintercept,hprice] at hsum'
  linarith

/-- The extra inequality of the two incident owners is the literal
positive-fan condition.  In the actual annulus it follows from fanSteps=3.
Everything else here is a true face, original arc, or actual site identity. -/
theorem d1_repeated_four_owner_fan_impossible
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7)
    (i : Fin C.cycle.length) (S : Finset (Fin D.B)) (hcard : S.card=4)
    (hfan : D.OwnerFanAt (C.cycle.vertex i) S)
    (hprev : C.previousOwner i∈S) (hnext : C.nextOwner i∈S)
    (hne : C.previousOwner i≠C.nextOwner i)
    (hsupport : ∀ o∈S,o∈C.supportOwners → o=C.previousOwner i ∨ o=C.nextOwner i) : False := by
  classical
  obtain ⟨z,hsame,_⟩ := C.thirteen_repeated_owner_consecutive hB hk hK
  have hiz : i≠z := by rintro rfl; exact hne hsame
  let P : Finset (Fin D.B) := {C.previousOwner i,C.nextOwner i}
  let V : Finset (Fin D.B) := S\P
  have hP : P⊆S := by
    intro o ho
    rcases Finset.mem_insert.mp ho with ho | ho
    · simpa [ho] using hprev
    · simpa [Finset.mem_singleton.mp ho] using hnext
  have hPcard : P.card=2 := by simp [P,hne]
  have hVcard : V.card=2 := by
    change (S\P).card=2
    rw [Finset.card_sdiff_of_subset hP,hcard,hPcard]
  have hdisjoint : Disjoint C.supportOwners V := by
    apply Finset.disjoint_left.mpr
    intro o hoU hoV
    obtain ⟨hoS,hoP⟩ := Finset.mem_sdiff.mp hoV
    rcases hsupport o hoS hoU with hp | hn
    · exact hoP (by simp [P,hp])
    · exact hoP (by simp [P,hn])
  let bv : ℝ := ∑ o∈V,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o
  let sv : ℝ := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.previousOwner i)+(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i)
  let av : ℝ := ∑ o∈C.supportOwners,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o
  have hb : bv≤2*arcCap := by
    calc
      _ ≤ ∑ _o∈V,arcCap := Finset.sum_le_sum (fun o _ => by
        simpa [arcCap,boundaryArcCap] using (D.arc_lt_cap o).le)
      _ = _ := by simp [hVcard]
  have hs : sv+bv≤(fanArcCap:ℝ) := by
    have hupper := D.owner_fan_arc_sum_le (C.vertex_length_pos i) hfan
    have hsumP : (∑ o∈P,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=sv := by simp [P,sv,hne]
    have hsplit : bv=(∑ o∈S,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-sv := by
      dsimp [bv,V]
      rw [Finset.sum_sdiff_eq_sub hP,hsumP]
    linarith
  have ha : 1-4*arcCap≤av+bv := by
    have hsize : (C.supportOwners∪V).card=9 := by
      rw [Finset.card_union_of_disjoint hdisjoint,hVcard]
      change C.K+2=9
      omega
    have hlow := D.fan_selected_arc_lower (C.supportOwners∪V)
    have hmissing : D.B-(C.supportOwners∪V).card=4 := by omega
    rw [hmissing,Finset.sum_union hdisjoint] at hlow
    simpa [av,bv] using hlow
  have hfar := C.d1_four_owner_fan_vertex_far hB i S hcard hfan
  have hbudget := C.repeated_large_fan_weighted_budget hB hk hK z hsame i hiz hfar
  have hs' : sv+bv≤(27468083/100000000:ℝ) := by
    norm_num [fanArcCap] at hs ⊢
    exact hs
  exact Residual.RepeatedFanBudgetAlgebra.numerical_contradiction z i ha hs' hb hbudget

end StrictVoronoiCover.ActualAngularCycle


end
end DiskCovering.N22.Lower.Classification
