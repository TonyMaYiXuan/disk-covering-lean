module

public import DiskCovering.N23.Lower.Classification.R1FarShallowFaces
public import DiskCovering.N23.Lower.Classification.R1ThreeFanProfile
public import DiskCovering.N23.Lower.Classification.R1FanFrequencies
public import DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity
public import DiskCovering.N23.Lower.Geometry.FarNormalPhase
public import DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput

@[expose] public section

/-! The actual positive B14 eight-wheel, labelled by its original
support owners. Net views retain the phase of each original normal
face. The two three-fan endpoint pairs and the four outside owners are
disjoint parts of this same demand; no new phases or shallow sites are
introduced by the partition.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

namespace OriginEarStar

/-- The original inside faces are all the original root-star faces
when every shallow vertex is a root neighbor. -/
def fullWheelFaceEquiv (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card) :
    Fin D.centralBoundary.size≃Face D S := by
  let f : Fin D.centralBoundary.size→Face D S :=
    fun i=>(wheelNormalFace D S hz hm i).val
  have hinj : Function.Injective f := by
    intro i j h
    exact wheelNormalFace_injective D S hz hm (Subtype.ext h)
  have hcard : Fintype.card (Fin D.centralBoundary.size)=Fintype.card (Face D S) := by
    rw [Fintype.card_fin,D.centralBoundary_size,←r1_rootDegree_eq_star D S hz,hm]
  have himage : (Finset.univ.image f : Finset (Face D S))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,Finset.card_image_of_injective _ hinj,Finset.card_univ,hcard]
  have hsurj : Function.Surjective f := by
    intro g
    have hg : g∈Finset.univ.image f := himage.symm ▸ Finset.mem_univ g
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hg
    exact ⟨i,hi⟩
  exact Equiv.ofBijective f ⟨hinj,hsurj⟩

theorem fullWheelFaceEquiv_apply (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card) (i : Fin D.centralBoundary.size) :
    fullWheelFaceEquiv D S hz hm i=(wheelNormalFace D S hz hm i).val := rfl

/-- This owner-labelled quantity is the net view of an original face.
Only actual support owners are used below; the value elsewhere is zero.
-/
def fullWheelNet (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card) (η : ℝ) (o : Fin D.B) : ℝ :=
  if h : ∃ i : Fin D.centralBoundary.size,D.supportOwner i=o then
    edgeView D S (wheelNormalFace D S hz hm (Classical.choose h)).val-
      η*edgePhase D S (wheelNormalFace D S hz hm (Classical.choose h)).val
  else 0

theorem fullWheelNet_support (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (hinj : Function.Injective D.supportOwner) (η : ℝ)
    (i : Fin D.centralBoundary.size) :
    fullWheelNet D S hz hm η (D.supportOwner i)=
      edgeView D S (wheelNormalFace D S hz hm i).val-
        η*edgePhase D S (wheelNormalFace D S hz hm i).val := by
  have hex : ∃ j : Fin D.centralBoundary.size,D.supportOwner j=D.supportOwner i := ⟨i,rfl⟩
  have he : Classical.choose hex=i := hinj (Classical.choose_spec hex)
  simp only [fullWheelNet,dite_eq_left hex,he]

theorem fullWheelNet_demand (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (hinj : Function.Injective D.supportOwner) {η : ℝ} (hη : 0≤η) :
    1≤(∑ o∈D.fullSupportOwners,fullWheelNet D S hz hm η o)+2*η := by
  have hsum : (∑ o∈D.fullSupportOwners,fullWheelNet D S hz hm η o)=
      ∑ f : Face D S, (edgeView D S f - η * edgePhase D S f) := by
    rw [fullSupportOwners,Finset.sum_image (fun _ _ _ _ he=>hinj he)]
    simp_rw [fullWheelNet_support D S hz hm hinj η]
    have he:=Equiv.sum_comp (fullWheelFaceEquiv D S hz hm)
      (fun f : Face D S=>edgeView D S f-η*edgePhase D S f)
    simpa only [fullWheelFaceEquiv_apply] using he
  have hd:=edgeView_demand D S (single_deep_shell_neighbors D S hz)
  have hp:=mul_le_mul_of_nonneg_left (edgePhase_budget D S) hη
  rw [hsum,Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith only [hd,hp]

theorem fullWheelNet_regular (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (hinj : Function.Injective D.supportOwner) {η : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) {o : Fin D.B}
    (ho : o∈D.fullSupportOwners) :
    fullWheelNet D S hz hm η o≤pricedEnvelope .E U η ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ho
  rw [fullWheelNet_support D S hz hm hinj η]
  have hc:=normal_capacity D S (wheelNormalFace D S hz hm i)
  rw [wheelNormalFace_index] at hc
  have he:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (D.physical_arc (D.supportOwner i)) hη
    (edgePhase_mem D S (wheelNormalFace D S hz hm i).val)
  linarith only [hc,he]

end OriginEarStar

private theorem wheel_rim_chord_le (i : Fin D.centralBoundary.size) :
    edgeLength (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))≤2*U := by
  obtain ⟨_,_,hp,hq,_,_⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
  have h:=D.face_edge_length (D.centralBoundary.insideFace i) hp hq
  change edgeLength (D.center (D.centralBoundary.vertex i))
    (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))≤2*D.rho at h
  linarith only [h,D.rho_lt]

private theorem wheel_rim_phase_sine (i : Fin D.centralBoundary.size) :
    Real.sin (Real.pi*phaseOf (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))))=
      edgeLength (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))/(2*U) := by
  let d:=edgeLength (D.center (D.centralBoundary.vertex i))
    (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))
  have hd0 : 0≤d:=length_nonneg _
  have hd1 : d≤2*U:=D.wheel_rim_chord_le i
  have hU : 0 < 2 * U := mul_pos (by norm_num) U_pos
  have hratio0 : 0≤d/(2*U):=div_nonneg hd0 hU.le
  have hratio1 : d/(2*U)≤1:=(div_le_one hU).mpr hd1
  change Real.sin (Real.pi*(Real.arcsin (d/(2*U))/Real.pi))=d/(2*U)
  rw [show Real.pi*(Real.arcsin (d/(2*U))/Real.pi)=Real.arcsin (d/(2*U)) by
    field_simp [Real.pi_ne_zero]]
  exact Real.sin_arcsin (by linarith only [hratio0]) hratio1

/-- The small-total branch was already excluded. The two remaining
cluster spans both lie in the complete analytic interval, because each
has its original three-radius upper span and the other is below .27. -/
theorem two_three_fan_cluster_domains (S : OriginStar D)
    (hB : D.B=14) (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0) (hd : D.rootDegree=8)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    D.threeFanArc hq i∈domain ∧ D.threeFanArc hq j∈domain := by
  have ht:=(D.r1_two_three_fans_large_total S hB hs hz hq hc hd hpos i j hne hi hj).1
  have hiupper : D.threeFanArc hq i≤upper:=
    (D.b14_three_fan_profile hB hq hc i hi).2.2.2
  have hjupper : D.threeFanArc hq j≤upper:=
    (D.b14_three_fan_profile hB hq hc j hj).2.2.2
  have hi27:=hiupper.trans_lt upper_lt
  have hj27:=hjupper.trans_lt upper_lt
  exact ⟨⟨by linarith only [ht,hj27],hiupper⟩,
    ⟨by linarith only [ht,hi27],hjupper⟩⟩

/-- Each endpoint uses the same zero-price tangent. The two original
endpoint arcs are constrained only through their actual sum, and the
negative slope is used in the correct direction. -/
theorem cluster_two_endpoint_F0 {δ a b : ℝ} (hδ : δ∈domain)
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hresource : δ-2*(gapCap : ℝ)≤a+b) :
    factor δ*F0 a+factor δ*F0 b≤2*g δ := by
  have hη : (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10) := by norm_num
  have h₁:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .E hη (arc_mem hδ) ha
  have h₂:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .E hη (arc_mem hδ) hb
  have hsum : 2*arc δ≤a+b := by dsimp only [arc];linarith only [hresource]
  have hm:=mul_nonpos_of_nonpos_of_nonneg (F0_first_nonpos (arc_mem hδ))
    (sub_nonneg.mpr hsum)
  have hf : F0 a+F0 b≤2*F0 (arc δ) := by
    dsimp only [F0]
    nlinarith only [h₁,h₂,hm]
  have h:=mul_le_mul_of_nonneg_left hf (t_nonneg hδ)
  dsimp only [g]
  nlinarith only [h]

/-- The point receiving the radial profile is exactly the endpoint of
the original normal chord. The beta gate and the continuous profile
are simultaneously true at that point, so their maximum is legitimate.
Only after applying the original-phase bound is the maximum relaxed.
-/
private theorem cluster_normal_net {p q : Point} {δ a u : ℝ}
    (hδ : δ∈domain) (ha : a∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2))
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤(3*U)^2)
    (hE : viewShare p q≤E U a u)
    (hphase : Real.sin (Real.pi*u)=edgeLength p q/(2*U)) :
    viewShare p q-eta*u≤factor δ*F0 a := by
  let β:=DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput.beta
  let M:=max β (B δ)
  have hβ : β≤2:=DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput.beta_le_two
  have hβeps : (3/2 : ℝ)≤β-epsilon := by
    simpa only [β,epsilon,DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput.epsilon_eq] using
      DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput.beta_sub_epsilon_ge
  have hbase : (β-epsilon)*Real.pi/6≤Real.arcsin (Real.sqrt 3*β/4) := by
    simpa only [β,epsilon,DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput.epsilon_eq] using
      DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput.loss_base
  have hhalf : δ≤1/2 := by have h:=hδ.2.trans_lt upper_lt;linarith only [h]
  have hβrad : U*β≤length p :=
    (DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput.radius_gt_beta hquad hδ.1 hhalf).le
  have hprofile : U*B δ≤length p := by
    have h:=(DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile.radial_bounds hquad).1
    have he : U*B δ=DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile.radialLower (3*U) δ := by
      unfold B
      field_simp [U_pos.ne']
    rw [he]
    exact h
  have hMrad : U*M≤length p := by
    rcases le_total β (B δ) with h|h
    · simpa only [M,max_eq_right h] using hprofile
    · simpa only [M,max_eq_left h] using hβrad
  have hM : M≤4:=max_le (by linarith only [hβ]) (B_bounds hδ).2
  have ht : 0≤1-eta*(M-epsilon) := by
    dsimp only [eta,epsilon]
    linarith only [hM]
  have hη : 0≤eta := by norm_num [eta]
  have h:=DiskCovering.N23.Lower.Geometry.FarNormalPhase.normal_net_of_radial
    (by norm_num [epsilon] : 0≤epsilon) hβeps hβ hbase
    (show β≤M from le_max_left _ _) hη ht ha hu hMrad hE hphase
  have hfactor : 1-eta*(M-epsilon)≤factor δ := by
    have hm : B δ≤M:=le_max_right _ _
    have hc:=mul_le_mul_of_nonneg_left (sub_le_sub_right hm epsilon) hη
    dsimp only [factor]
    linarith only [hc]
  have hF : 0≤F0 a:=(by norm_num : (0 : ℝ)≤1/10).trans (F0_lower ha)
  exact h.trans (mul_le_mul_of_nonneg_right hfactor hF)

namespace OriginEarStar

/-- Both endpoints of one actual three-fan cluster control the two
original neighboring normal faces. The left chord is reordered only
to put the common shallow point first; its phase and owner stay fixed.
-/
theorem fullWheelNet_three_fan_endpoints
    (hB : D.B=14) (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (hinj : Function.Injective D.supportOwner)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=3)
    (hδ : D.threeFanArc hq i∈domain) :
    fullWheelNet D S hz hm eta (D.supportOwner (previous D.centralBoundary i))≤
        factor (D.threeFanArc hq i)*F0 ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (previous D.centralBoundary i))) ∧
      fullWheelNet D S hz hm eta (D.supportOwner i)≤
        factor (D.threeFanArc hq i)*F0 ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)) := by
  have hquad:=D.b14_three_fan_shallow_quadratic hB hq hc i hi
  constructor
  · let k:=previous D.centralBoundary i
    let f:=(wheelNormalFace D S hz hm k).val
    have hk : finRotate D.centralBoundary.size k=i := by
      dsimp only [k,previous]
      exact Equiv.apply_symm_apply _ _
    have hv : edgeView D S f=
        viewShare (D.center (D.centralBoundary.vertex i)) (D.center (D.centralBoundary.vertex k)) := by
      rw [show f=(wheelNormalFace D S hz hm k).val by rfl,wheelNormalFace_view,hk]
      unfold viewShare
      rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
    have hcap:=normal_capacity D S (wheelNormalFace D S hz hm k)
    rw [wheelNormalFace_index] at hcap
    have hE : viewShare (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex k))≤
          E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner k)) (edgePhase D S f) := by
      rw [←hv]
      exact hcap
    have hphase : Real.sin (Real.pi*edgePhase D S f)=
        edgeLength (D.center (D.centralBoundary.vertex i))
          (D.center (D.centralBoundary.vertex k))/(2*U) := by
      rw [show f=(wheelNormalFace D S hz hm k).val by rfl,wheelNormalFace_phase,
        D.wheel_rim_phase_sine,hk]
      rw [show edgeLength (D.center (D.centralBoundary.vertex k))
        (D.center (D.centralBoundary.vertex i))=
        edgeLength (D.center (D.centralBoundary.vertex i))
          (D.center (D.centralBoundary.vertex k)) from length_vsub_swap _ _]
    have h:=cluster_normal_net hδ (D.physical_arc (D.supportOwner k))
      (edgePhase_mem D S f) hquad hE hphase
    rw [fullWheelNet_support D S hz hm hinj eta]
    change edgeView D S f-eta*edgePhase D S f≤_
    rw [hv]
    exact h
  · let f:=(wheelNormalFace D S hz hm i).val
    have hv:=wheelNormalFace_view D S hz hm i
    have hcap:=normal_capacity D S (wheelNormalFace D S hz hm i)
    rw [wheelNormalFace_index] at hcap
    have hE : viewShare (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))≤
          E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)) (edgePhase D S f) := by
      rw [←hv]
      exact hcap
    have hphase : Real.sin (Real.pi*edgePhase D S f)=
        edgeLength (D.center (D.centralBoundary.vertex i))
          (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))/(2*U) := by
      rw [show f=(wheelNormalFace D S hz hm i).val by rfl,wheelNormalFace_phase,
        D.wheel_rim_phase_sine]
    have h:=cluster_normal_net hδ (D.physical_arc (D.supportOwner i))
      (edgePhase_mem D S f) hquad hE hphase
    rw [fullWheelNet_support D S hz hm hinj eta,wheelNormalFace_view]
    exact h

theorem fullWheelNet_three_fan_pair
    (hB : D.B=14) (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=3)
    (hδ : D.threeFanArc hq i∈domain) :
    (∑ o∈D.fullSupportOwners∩D.fanOwners hq i,fullWheelNet D S hz hm eta o)≤
      2*g (D.threeFanArc hq i) := by
  rw [D.positive_fan_support_intersection hq hc hpos i,
    Finset.sum_pair (D.positive_fan_neighbor_owners_ne hq hc hpos i)]
  have he:=fullWheelNet_three_fan_endpoints D S hB hz hm
    (D.support_injective_of_positive_fans hq hc hpos) hq hc i hi hδ
  have hp:=cluster_two_endpoint_F0 hδ
    (D.physical_arc (D.supportOwner (previous D.centralBoundary i)))
    (D.physical_arc (D.supportOwner i))
    (D.positive_three_fan_endpoint_arc_resource hq hc hpos i hi)
  linarith only [he.1,he.2,hp]

end OriginEarStar

/-- The two endpoint pairs are disjoint because their complete
original positive three-fan owner sets are disjoint. -/
theorem two_three_fan_net_partition (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) (v : Fin D.B→ℝ) :
    (∑ o∈D.fullSupportOwners,v o)=
      (∑ o∈D.fullSupportOwners∩D.fanOwners hq i,v o)+
      (∑ o∈D.fullSupportOwners∩D.fanOwners hq j,v o)+
      ∑ o∈D.fullSupportOwners\D.threeFanPairOwners hq i j,v o := by
  let I:=D.fullSupportOwners∩D.fanOwners hq i
  let J:=D.fullSupportOwners∩D.fanOwners hq j
  let O:=D.fullSupportOwners\D.threeFanPairOwners hq i j
  have hfan:=D.b14_positive_three_fans_disjoint hB hq hc hpos i j hne hi hj
  have hIJ : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro o hi' hj'
    exact Finset.disjoint_left.mp hfan (Finset.mem_inter.mp hi').2
      (Finset.mem_inter.mp hj').2
  have hO : Disjoint (I∪J) O := by
    apply Finset.disjoint_left.mpr
    intro o hij ho
    have hn:=(Finset.mem_sdiff.mp ho).2
    rcases Finset.mem_union.mp hij with hi'|hj'
    · exact hn (Finset.mem_union_left _ (Finset.mem_inter.mp hi').2)
    · exact hn (Finset.mem_union_right _ (Finset.mem_inter.mp hj').2)
  have hall : (I∪J)∪O=D.fullSupportOwners := by
    ext o
    simp only [I,J,O,threeFanPairOwners,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  change (∑ o∈D.fullSupportOwners,v o)=(∑ o∈I,v o)+(∑ o∈J,v o)+∑ o∈O,v o
  rw [←hall,Finset.sum_union hO,Finset.sum_union hIJ]

/-- Complete exclusion of two actual length-three fans in the
positive, cap-free, full B14 eight-wheel. All continuous properties and
the fixed rational price are proved by imported providers; this theorem
has only the original cover, fan, and root-degree hypotheses.
-/
theorem r1_two_three_fans_impossible (S : OriginStar D)
    (hB : D.B=14) (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0) (hd : D.rootDegree=8)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) : False := by
  have hm : D.rootDegree=D.centralShell.card:=hd.trans hs.symm
  have hinj:=D.support_injective_of_positive_fans hq hc hpos
  obtain ⟨hδi,hδj⟩:=D.two_three_fan_cluster_domains S hB hs hz hq hc hd hpos i j hne hi hj
  let O:=D.fullSupportOwners\D.threeFanPairOwners hq i j
  have hO : O.card=4:=D.threeFanPair_outside_card hB hs hq hc hpos i j hne hi hj
  have hresource : 1-D.threeFanArc hq i-D.threeFanArc hq j-2*(gapCap : ℝ)≤
      ∑ o∈O,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o:=D.two_three_fan_outside_arc_resource hB hs hq hc hpos i j hne hi hj
  have hprice:=DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput.finset_bound hδi hδj O hO
    (a:=(Energy.Analytic.RadialStrictVoronoiCover.arc D)) (fun o _=>D.physical_arc o) hresource
  have hleft:=fullWheelNet_three_fan_pair D S hB hz hm hq hc hpos i hi hδi
  have hright:=fullWheelNet_three_fan_pair D S hB hz hm hq hc hpos j hj hδj
  have hout : (∑ o∈O,fullWheelNet D S hz hm eta o)≤
      ∑ o∈O,pricedEnvelope .E U eta ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    apply Finset.sum_le_sum
    intro o ho
    exact fullWheelNet_regular D S hz hm hinj
      (by norm_num [eta] : eta∈Set.Icc (0 : ℝ) (3/10)) (Finset.mem_sdiff.mp ho).1
  have hdemand:=fullWheelNet_demand D S hz hm hinj (by norm_num [eta] : 0≤eta)
  have hsum:=D.two_three_fan_net_partition hB hq hc hpos i j hne hi hj
    (fullWheelNet D S hz hm eta)
  rw [hsum] at hdemand
  change 1≤
    (∑ o∈D.fullSupportOwners∩D.fanOwners hq i,fullWheelNet D S hz hm eta o)+
    (∑ o∈D.fullSupportOwners∩D.fanOwners hq j,fullWheelNet D S hz hm eta o)+
    (∑ o∈O,fullWheelNet D S hz hm eta o)+2*eta at hdemand
  dsimp only [eta] at hdemand hleft hright hout
  linarith only [hdemand,hleft,hright,hout,hprice]

/-- The original frequency count itself supplies two distinct actual
fan witnesses. No cyclic word is enumerated or assumed realizable. -/
theorem r1_two_three_fan_frequency_impossible (S : OriginStar D)
    (hB : D.B=14) (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0) (hd : D.rootDegree=8)
    (hpos : ∀ i,0<D.fanLength i)
    (hthree : 2≤((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=3)).card) : False := by
  let K:=(Finset.univ : Finset (Fin D.centralBoundary.size)).filter
    (fun i=>D.fanLength i=3)
  have hK : K.Nonempty:=Finset.card_pos.mp (by change 2≤K.card at hthree;omega)
  obtain ⟨i,hi⟩:=hK
  have hKi : (K.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hi]
    change 2≤K.card at hthree
    omega
  obtain ⟨j,hj⟩:=hKi
  have hji : j≠i:=(Finset.mem_erase.mp hj).1
  have hjK : j∈K:=(Finset.mem_erase.mp hj).2
  exact D.r1_two_three_fans_impossible S hB hs hz hq hc hd hpos i j hji.symm
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hjK).2

theorem r1_positive_eight_wheel_at_most_one_three_fan (S : OriginStar D)
    (hB : D.B=14) (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0) (hd : D.rootDegree=8)
    (hpos : ∀ i,0<D.fanLength i) :
    ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=3)).card≤1 := by
  by_contra hn
  exact D.r1_two_three_fan_frequency_impossible S hB hs hz hq hc hd hpos (by omega)

/-- The formerly surviving (4,2,2) frequency is now excluded for the
full positive eight-wheel. The other two frequencies remain necessary
possibilities; this statement asserts no realizability or R1 closure.
-/
theorem r1_positive_eight_wheel_frequencies (S : OriginStar D)
    (hB : D.B=14) (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0) (hd : D.rootDegree=8)
    (hpos : ∀ i,0<D.fanLength i) :
    let n₁ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=1)).card
    let n₂ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=2)).card
    let n₃ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=3)).card
    (n₁=2 ∧ n₂=6 ∧ n₃=0) ∨ (n₁=3 ∧ n₂=4 ∧ n₃=1) := by
  have h:=D.b14_eight_positive_fan_frequencies hB hs hq hc hpos
  have hthree:=D.r1_positive_eight_wheel_at_most_one_three_fan S hB hs hz hq hc hd hpos
  dsimp only at h ⊢
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
