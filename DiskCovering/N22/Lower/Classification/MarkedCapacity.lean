module

public import DiskCovering.N22.Lower.Classification.ActualCapacity
public import DiskCovering.N22.Lower.Classification.MarkedSupportRoles
public import DiskCovering.N22.Lower.Classification.MarkedDoubleCapacity
public import DiskCovering.N22.Lower.Residual.BallEndpoint
public import DiskCovering.N22.Lower.Residual.RoleConsumers
public import DiskCovering.Geometry.Rod.AngularSegment
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle

@[expose] public section

/-!
Actual marked-single directional capacity and its physical role consumers.

The two endpoint estimates are about one actual outside face witness. The
endpoint at the site covering the origin uses the cosine-law estimate; the
other endpoint uses the disk sine estimate. AngularSegment transports both
estimates to every positive ray through the actual segment. A marked owner
is charged once, with its original physical boundary arc.

-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (blend length vsmul)

open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.Wheel.RelativeBoundaryAngle Geometry.CentralPatch.DiskRayCone
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

/-- One genuine cap covers all actual edges in this physical owner's fiber.
The definition is independent of multiplicity and is also used by the M
construction for two incident edges sharing one owner. -/
def HasOwnerCap (j : Fin C.K) (kind : DiskCovering.N22.Lower.Residual.CapacityKind) : Prop :=
  ∃ a : ℝ, a∈Set.Icc (0:ℝ) 1 ∧
    DiskCovering.N22.Lower.Residual.capacity kind (C.arcPartition.usedArc j)∈Set.Icc (0:ℝ) 1 ∧
    ∀ i : Fin C.cycle.length, (C.support i).owner=C.usedOwner j →
      ∀ t scale u : ℝ, 0≤t → t≤1 → 0<scale →
        blend t (C.edgeStart i) (C.edgeEnd i)=vsmul scale (boundaryPoint u) →
        Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap a
          (DiskCovering.N22.Lower.Residual.capacity kind (C.arcPartition.usedArc j)) u

theorem capacity_of_owner_caps (kind : Fin C.K → DiskCovering.N22.Lower.Residual.CapacityKind)
    (hcap : ∀ j, C.HasOwnerCap j (kind j)) :
    1≤∑ j : Fin C.K, DiskCovering.N22.Lower.Residual.capacity (kind j) (C.arcPartition.usedArc j) := by
  classical
  let a : Fin C.K → ℝ := fun j => Classical.choose (hcap j)
  have ha (j : Fin C.K) := Classical.choose_spec (hcap j)
  apply Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths a
    (fun j => DiskCovering.N22.Lower.Residual.capacity (kind j) (C.arcPartition.usedArc j))
    (fun j => (ha j).1) (fun j => (ha j).2.1)
  intro u _hu
  obtain ⟨i,t,scale,ht0,ht1,hscale,hpoint⟩ :=
    C.covers_every_direction (boundaryPoint u) (boundaryPoint_sqNorm u)
  obtain ⟨j,hj⟩ := C.support_owner_used i
  exact ⟨j,(ha j).2.2 i hj.symm t scale u ht0 ht1 hscale hpoint⟩

theorem ordinary_capacity_mem (_C : D.ActualAngularCycle) (o : Fin D.B) (single : Bool) :
    DiskCovering.N22.Lower.Residual.capacity (if single then .single else .repeated) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ∈
      Set.Icc (0:ℝ) 1 := by
  have hT := D.ownerDistance_ge_five_halves o
  have hT0 : 0<DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by linarith
  have hTm : 0<DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-1 := by linarith
  have hasin (z : ℝ) (hz : 0≤z) : Real.arcsin z/Real.pi∈Set.Icc (0:ℝ) 1 := by
    have ha : 0≤Real.arcsin z := by
      simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hz
    refine ⟨div_nonneg ha Real.pi_pos.le,?_⟩
    apply (div_le_one Real.pi_pos).mpr
    linarith [(Real.arcsin_mem_Icc z).2, Real.pi_pos]
  cases single
  · exact hasin _ (div_nonneg (by norm_num) hT0.le)
  · exact hasin _ (div_nonneg (by norm_num) hTm.le)

theorem marked_single_capacity_mem (_C : D.ActualAngularCycle) (o : Fin D.B) :
    DiskCovering.N22.Lower.Residual.capacity .markedSingle ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)∈Set.Icc (0:ℝ) 1 := by
  have hT := D.ownerDistance_ge_five_halves o
  have hratio : 0≤1/(DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-1) :=
    div_nonneg (by norm_num) (by linarith)
  have ha : 0≤Real.arcsin (1/(DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-1)) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hratio
  have hc := Real.arccos_nonneg ((DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-1)/2)
  constructor
  · exact div_nonneg (add_nonneg ha hc) (by positivity)
  · apply (div_le_one (by positivity : 0<2*Real.pi)).mpr
    have ha' := (Real.arcsin_mem_Icc (1/(DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-1))).2
    have hc' := Real.arccos_le_pi ((DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-1)/2)
    linarith [Real.pi_pos]

theorem single_owner_cap (j : Fin C.K) (hj : C.multiplicity j=1) :
    C.HasOwnerCap j .single := by
  refine ⟨Geometry.CentralPatch.DiskRayCone.center (C.outsideWitness (C.representativeEdge j)),
    Geometry.CentralPatch.DiskRayCone.center_mem _, C.ordinary_capacity_mem (C.usedOwner j) true, ?_⟩
  intro i hi t scale u ht0 ht1 hscale hpoint
  have he := C.edge_eq_representative_of_single hj hi
  rw [he] at hpoint
  have hrods := C.outside_witness_rods (C.representativeEdge j)
  have hwidth := C.single_width_le_capacity (C.representativeEdge j)
  rw [C.representativeEdge_owner] at hwidth
  apply Geometry.CentralPatch.DiskRayCone.periodicCap_mono hwidth
  exact Geometry.CentralPatch.DiskRayCone.blend_ray_mem (by norm_num [DiskCovering.N22.Lower.Residual.U])
    (C.outside_witness_avoids_origin _) ht0 ht1 hscale hpoint hrods.1 hrods.2.1

theorem repeated_owner_cap (j : Fin C.K) : C.HasOwnerCap j .repeated := by
  refine ⟨Geometry.CentralPatch.DiskRayCone.center (D.center (D.boundary.owner (C.usedOwner j))),
    Geometry.CentralPatch.DiskRayCone.center_mem _, C.ordinary_capacity_mem (C.usedOwner j) false, ?_⟩
  intro i hi t scale u ht0 ht1 hscale hpoint
  have hrods := C.edge_in_owner_disk i
  have hp : C.supportOwnerPoint i=D.center (D.boundary.owner (C.usedOwner j)) := by
    unfold supportOwnerPoint
    rw [hi]
  rw [hp] at hrods
  apply Geometry.CentralPatch.DiskRayCone.periodicCap_mono (C.repeated_width_le_capacity (C.usedOwner j))
  exact Geometry.CentralPatch.DiskRayCone.blend_ray_mem (by norm_num [DiskCovering.N22.Lower.Residual.U])
    (D.owner_length_gt_two_U _) ht0 ht1 hscale hpoint hrods.1 hrods.2

private theorem sqDist_swap (p q : Point) : sqDist p q=sqDist q p := by
  dsimp [sqDist]
  ring

theorem outside_witness_normalized_lower (i : Fin C.cycle.length) :
    7/4≤length (C.outsideWitness i)/DiskCovering.N22.Lower.Residual.U := by
  have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have ht := D.ownerDistance_ge_eleven_quarters (C.support i).owner
  have hw := C.outside_witness_length_lower i
  have hm := mul_le_mul_of_nonneg_left ht hu.le
  apply (le_div_iff₀ hu).mpr
  nlinarith

/-- The free endpoint estimate uses its own actual disk contact. -/
theorem outside_endpoint_free_angle (i : Fin C.cycle.length) {p : Point}
    (hp : sqDist p (C.outsideWitness i)≤DiskCovering.N22.Lower.Residual.U^2) :
    |angleLift p (Geometry.CentralPatch.DiskRayCone.phase (C.outsideWitness i))-
      Geometry.CentralPatch.DiskRayCone.phase (C.outsideWitness i)| ≤
      Real.arcsin (1/(DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1)) := by
  have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hw := C.outside_witness_avoids_origin i
  have hproj := Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hu.le hw hp
  have hp0 := length_pos_of_projection hproj
  have hW : 0<length (C.outsideWitness i) := hu.trans hw
  have hratio0 : 0≤DiskCovering.N22.Lower.Residual.U/length (C.outsideWitness i) := div_nonneg hu.le hW.le
  have hratio1 : DiskCovering.N22.Lower.Residual.U/length (C.outsideWitness i)≤1 :=
    ((div_lt_one hW).mpr hw).le
  have htheta : 0≤Real.arcsin (DiskCovering.N22.Lower.Residual.U/length (C.outsideWitness i)) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hratio0
  have hsin : DiskCovering.N22.Lower.Residual.U ≤ length (C.outsideWitness i)*
      Real.sin (Real.arcsin (DiskCovering.N22.Lower.Residual.U/length (C.outsideWitness i))) := by
    rw [Real.sin_arcsin (by linarith) hratio1]
    field_simp [hW.ne']
    norm_num
  have hangle := Residual.BallEndpoint.endpoint_angle_le_sine hu.le hw le_rfl hp0
    (by simpa only [sqDist_swap] using hp)
    ⟨htheta,(Real.arcsin_mem_Icc _).2⟩ hsin
  rw [Geometry.Wheel.RelativeLiftAngle.angle_eq_abs_lift hW hproj] at hangle
  have hwidth := C.single_width_le_capacity i
  change Real.arcsin (DiskCovering.N22.Lower.Residual.U/length (C.outsideWitness i))/Real.pi ≤
    Real.arcsin (1/(DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1))/Real.pi at hwidth
  have hangle' := (div_le_div_iff_of_pos_right Real.pi_pos).mp hwidth
  exact hangle.trans hangle'

/-- The origin endpoint is normalized by the same fixed radius U; its
length is at most one and its true contact with the same witness remains.
-/
theorem outside_endpoint_origin_angle (i : Fin C.cycle.length) {p : Point}
    (hp : sqDist p (C.outsideWitness i)≤DiskCovering.N22.Lower.Residual.U^2)
    (hpU : length p≤DiskCovering.N22.Lower.Residual.U) :
    |angleLift p (Geometry.CentralPatch.DiskRayCone.phase (C.outsideWitness i))-
      Geometry.CentralPatch.DiskRayCone.phase (C.outsideWitness i)| ≤
      Real.arccos ((DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1)/2) := by
  have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hw := C.outside_witness_avoids_origin i
  have hW : 0<length (C.outsideWitness i) := hu.trans hw
  have hproj := Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hu.le hw hp
  have hp0 := length_pos_of_projection hproj
  let w := vsmul (1/DiskCovering.N22.Lower.Residual.U) (C.outsideWitness i)
  let x := vsmul (1/DiskCovering.N22.Lower.Residual.U) p
  have hscale : 0<1/DiskCovering.N22.Lower.Residual.U := one_div_pos.mpr hu
  have hwlen : length w=length (C.outsideWitness i)/DiskCovering.N22.Lower.Residual.U := by
    dsimp only [w]
    rw [Geometry.Wheel.RelativeLiftAngle.length_smul hscale.le]
    ring
  have hxlen : length x=length p/DiskCovering.N22.Lower.Residual.U := by
    dsimp only [x]
    rw [Geometry.Wheel.RelativeLiftAngle.length_smul hscale.le]
    ring
  have hw2 : 2≤length w^2 := by
    rw [hwlen]
    nlinarith [C.outside_witness_normalized_lower i,
      sq_nonneg (length (C.outsideWitness i)/DiskCovering.N22.Lower.Residual.U-7/4)]
  have hx0 : 0<length x := by rw [hxlen]; exact div_pos hp0 hu
  have hx1 : length x≤1 := by rw [hxlen]; exact (div_le_one hu).mpr hpU
  have hcontact : sqDist w x≤1 := by
    change sqDist (vsmul (1/DiskCovering.N22.Lower.Residual.U) (C.outsideWitness i))
      (vsmul (1/DiskCovering.N22.Lower.Residual.U) p)≤1
    rw [Geometry.CentralPatch.DiskRayCone.sqDist_smul]
    have hmul := mul_le_mul_of_nonneg_left
      (show sqDist (C.outsideWitness i) p≤DiskCovering.N22.Lower.Residual.U^2 by
        simpa only [sqDist_swap] using hp) (sq_nonneg (1/DiskCovering.N22.Lower.Residual.U))
    have hid : (1/DiskCovering.N22.Lower.Residual.U)^2*DiskCovering.N22.Lower.Residual.U^2=1 := by field_simp [hu.ne']
    exact hmul.trans_eq hid
  have hangle := Residual.BallEndpoint.origin_endpoint_angle_le hw2 hx0 hx1 hcontact
  have hsame : Geometry.Basic.VectorAngle.angle w x=Geometry.Basic.VectorAngle.angle (C.outsideWitness i) p :=
    Geometry.Wheel.RelativeLiftAngle.angle_smul hscale hscale hW hp0
  rw [hsame, Geometry.Wheel.RelativeLiftAngle.angle_eq_abs_lift hW hproj, hwlen] at hangle
  have hlower : DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1 ≤
      length (C.outsideWitness i)/DiskCovering.N22.Lower.Residual.U := by
    apply (le_div_iff₀ hu).mpr
    simpa only [mul_comm] using C.outside_witness_length_lower i
  exact hangle.trans (Real.arccos_le_arccos (by linarith))

theorem marked_edge_cap (i : Fin C.cycle.length)
    (horigin : C.edgeStart i=D.center D.originSite ∨ C.edgeEnd i=D.center D.originSite)
    {t scale u : ℝ} (ht0 : 0≤t) (ht1 : t≤1) (hscale : 0<scale)
    (hpoint : blend t (C.edgeStart i) (C.edgeEnd i)=vsmul scale (boundaryPoint u)) :
    Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap
      (Geometry.Rod.AngularSegment.segmentCapCenter (C.edgeStart i) (C.edgeEnd i)
        (Geometry.CentralPatch.DiskRayCone.phase (C.outsideWitness i)))
      (DiskCovering.N22.Lower.Residual.capacity .markedSingle ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)) u := by
  have hu : 0≤DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hrods := C.outside_witness_rods i
  have hp := Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hu (C.outside_witness_avoids_origin i)
    hrods.1
  have hq := Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hu (C.outside_witness_avoids_origin i)
    hrods.2.1
  have horiginU : length (D.center D.originSite)≤DiskCovering.N22.Lower.Residual.U :=
    D.originSite_length.trans D.rho_lt_U.le
  have hwidth :
      Real.arcsin (1/(DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1)) +
        Real.arccos ((DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1)/2) =
      2*Real.pi*DiskCovering.N22.Lower.Residual.capacity .markedSingle ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) := by
    dsimp [DiskCovering.N22.Lower.Residual.capacity]
    field_simp [Real.pi_ne_zero]
  rcases horigin with hleft | hright
  · have hmark := C.outside_endpoint_origin_angle i hrods.1
      (by rw [hleft]; exact horiginU)
    have hfree := C.outside_endpoint_free_angle i hrods.2.1
    exact Geometry.Rod.AngularSegment.segment_cap hp hq ht0 ht1 hscale hpoint hmark hfree (by linarith)
  · have hfree := C.outside_endpoint_free_angle i hrods.1
    have hmark := C.outside_endpoint_origin_angle i hrods.2.1
      (by rw [hright]; exact horiginU)
    exact Geometry.Rod.AngularSegment.segment_cap hp hq ht0 ht1 hscale hpoint hfree hmark hwidth.le

theorem representative_incident (j : Fin C.K) (hj : C.multiplicity j=1)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite)
    (howner : C.usedOwner j=C.previousOwner i ∨ C.usedOwner j=C.nextOwner i) :
    C.edgeStart (C.representativeEdge j)=D.center D.originSite ∨
      C.edgeEnd (C.representativeEdge j)=D.center D.originSite := by
  rcases howner with hprev | hnext
  · have he := C.edge_eq_representative_of_single hj hprev.symm
    right
    rw [← he]
    simp only [edgeEnd, C.next_previous, hi]
  · have he := C.edge_eq_representative_of_single hj hnext.symm
    left
    rw [← he]
    simp only [edgeStart,hi]

theorem marked_single_owner_cap (j : Fin C.K) (hj : C.multiplicity j=1)
    (hmarked : C.edgeStart (C.representativeEdge j)=D.center D.originSite ∨
      C.edgeEnd (C.representativeEdge j)=D.center D.originSite) :
    C.HasOwnerCap j .markedSingle := by
  refine ⟨Geometry.Rod.AngularSegment.segmentCapCenter (C.edgeStart (C.representativeEdge j))
      (C.edgeEnd (C.representativeEdge j))
      (Geometry.CentralPatch.DiskRayCone.phase (C.outsideWitness (C.representativeEdge j))),
    Geometry.Rod.AngularSegment.segmentCapCenter_mem _ _ _,
    C.marked_single_capacity_mem (C.usedOwner j), ?_⟩
  intro i hi t scale u ht0 ht1 hscale hpoint
  have he := C.edge_eq_representative_of_single hj hi
  rw [he] at hpoint
  simpa only [C.representativeEdge_owner, C.arcPartition_used] using
    C.marked_edge_cap (C.representativeEdge j) hmarked ht0 ht1 hscale hpoint

theorem marked_single_owner_cap_of_incident (j : Fin C.K) (hj : C.multiplicity j=1)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite)
    (howner : C.usedOwner j=C.previousOwner i ∨ C.usedOwner j=C.nextOwner i) :
    C.HasOwnerCap j .markedSingle :=
  C.marked_single_owner_cap j hj (C.representative_incident j hj i hi howner)

theorem marked_double_owner_cap (j : Fin C.K)
    (hmarked : ∀ i : Fin C.cycle.length, (C.support i).owner=C.usedOwner j →
      D.originSite∈(C.support i).outside.val) : C.HasOwnerCap j .markedDouble := by
  let e := C.representativeEdge j
  have hmark := hmarked e (C.representativeEdge_owner j)
  have ho : D.boundary.owner (C.usedOwner j)∈(C.support e).outside.val := by
    rw [(C.support e).outside_eq, C.representativeEdge_owner]
    simp
  have hT := D.ownerDistance_le_three_of_origin_face (C.usedOwner j)
    (C.support e).outside D.originSite ho hmark D.originSite_sq
  have hwidth := Geometry.CentralPatch.MarkedLensCone.aperture_mem
    (D.ownerDistance_ge_eleven_quarters (C.usedOwner j)) hT
  rw [DiskCovering.N22.Lower.Classification.StrictVoronoiCover.markedDouble_aperture] at hwidth
  refine ⟨Geometry.CentralPatch.DiskRayCone.center (D.center (D.boundary.owner (C.usedOwner j))),
    Geometry.CentralPatch.DiskRayCone.center_mem _, hwidth, ?_⟩
  intro i hi t scale u ht0 ht1 hscale hpoint
  simpa only [hi, C.arcPartition_used] using
    C.marked_edge_ray_cap i (hmarked i hi) ht0 ht1 hscale hpoint

theorem same_double_fiber_marked (j : Fin C.K) (hj : C.multiplicity j=2)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite)
    (howner : C.usedOwner j=C.nextOwner i)
    (hsame : C.previousOwner i=C.nextOwner i) :
    ∀ e : Fin C.cycle.length, (C.support e).owner=C.usedOwner j →
      D.originSite∈(C.support e).outside.val := by
  classical
  have hsub : ({C.previous i,i} : Finset (Fin C.cycle.length))⊆C.supportFiber j := by
    intro e he
    rcases Finset.mem_insert.mp he with he | he
    · subst e
      exact (C.mem_supportFiber _ _).mpr (hsame.trans howner.symm)
    · have he' := Finset.mem_singleton.mp he
      subst e
      exact (C.mem_supportFiber _ _).mpr howner.symm
  have hpair : ({C.previous i,i} : Finset (Fin C.cycle.length)).card=2 := by
    simp [C.previous_ne_self i]
  have heq : ({C.previous i,i} : Finset (Fin C.cycle.length))=C.supportFiber j := by
    apply Finset.eq_of_subset_of_card_le hsub
    change C.multiplicity j≤({C.previous i,i} : Finset (Fin C.cycle.length)).card
    rw [hj,hpair]
  intro e he
  have hmem := (C.mem_supportFiber e j).mpr he
  rw [← heq] at hmem
  rcases Finset.mem_insert.mp hmem with he' | he'
  · subst e
    rw [(C.support (C.previous i)).outside_eq]
    simp only [C.next_previous,hi]
    simp
  · have hei := Finset.mem_singleton.mp he'
    subst e
    rw [(C.support i).outside_eq]
    simp [hi]

theorem marked_double_owner_cap_of_incident (j : Fin C.K) (hj : C.multiplicity j=2)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite)
    (howner : C.usedOwner j=C.nextOwner i)
    (hsame : C.previousOwner i=C.nextOwner i) : C.HasOwnerCap j .markedDouble :=
  C.marked_double_owner_cap j (C.same_double_fiber_marked j hj i hi howner hsame)

private theorem single_domain (o : Fin D.B) : DiskCovering.N22.Lower.Residual.capacityDomain .single ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) :=
  ⟨(D.physical_capacity_domain o).1,(D.physical_capacity_domain o).2,by simp⟩

private theorem repeated_domain (o : Fin D.B) : DiskCovering.N22.Lower.Residual.capacityDomain .repeated ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) :=
  ⟨(D.physical_capacity_domain o).1,(D.physical_capacity_domain o).2,by simp⟩

private theorem marked_single_domain (o : Fin D.B)
    (hT : DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤3) :
    DiskCovering.N22.Lower.Residual.capacityDomain .markedSingle ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) :=
  ⟨(D.physical_capacity_domain o).1,(D.physical_capacity_domain o).2,fun _ => hT⟩

private theorem marked_double_domain (o : Fin D.B)
    (hT : DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤3) :
    DiskCovering.N22.Lower.Residual.capacityDomain .markedDouble ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) :=
  ⟨(D.physical_capacity_domain o).1,(D.physical_capacity_domain o).2,fun _ => hT⟩

/-- Two actual distinct incident owners carry J in the all-single case. -/
theorem all_single_marked_capacity (hcount : C.cycle.length=C.K)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite) :
    ∃ j l : Fin C.K, j≠l ∧
      (∀ q : Fin C.K, DiskCovering.N22.Lower.Residual.capacityDomain
        (Residual.RoleConsumers.twoMarked j l .markedSingle .markedSingle q)
        (C.arcPartition.usedArc q)) ∧
      1≤∑ q : Fin C.K, DiskCovering.N22.Lower.Residual.capacity
        (Residual.RoleConsumers.twoMarked j l .markedSingle .markedSingle q)
        (C.arcPartition.usedArc q) := by
  classical
  obtain ⟨j,l,hne,hj,hl,hTj,hTl,hones⟩ := C.all_single_marked_roles hcount i hi
  have hcj := C.marked_single_owner_cap_of_incident j (hones j) i hi (Or.inl hj)
  have hcl := C.marked_single_owner_cap_of_incident l (hones l) i hi (Or.inr hl)
  refine ⟨j,l,hne,?_,?_⟩
  · intro q
    by_cases hqj : q=j
    · subst q
      simpa only [Residual.RoleConsumers.twoMarked, ite_eq_left rfl, ite_true, C.arcPartition_used] using
        marked_single_domain (C.usedOwner j) hTj
    · by_cases hql : q=l
      · subst q
        simpa only [Residual.RoleConsumers.twoMarked, ite_eq_right hqj, ite_eq_left rfl, ite_true,
          C.arcPartition_used] using
          marked_single_domain (C.usedOwner l) hTl
      · simpa only [Residual.RoleConsumers.twoMarked, ite_eq_right hqj, ite_eq_right hql,
          C.arcPartition_used] using
          (single_domain (C.usedOwner q))
  · apply C.capacity_of_owner_caps
    intro q
    by_cases hqj : q=j
    · subst q
      simpa only [Residual.RoleConsumers.twoMarked, ite_eq_left rfl, ite_true] using hcj
    · by_cases hql : q=l
      · subst q
        simpa only [Residual.RoleConsumers.twoMarked, ite_eq_right hqj, ite_eq_left rfl, ite_true] using hcl
      · simpa only [Residual.RoleConsumers.twoMarked, ite_eq_right hqj, ite_eq_right hql] using
          C.single_owner_cap q (hones q)

/-- The same incident owner is charged by one physical M cap, while each
remaining support owner contributes its own F cap and its own original arc.
-/
theorem same_double_marked_capacity (hcount : C.cycle.length=C.K+1)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite)
    (hsame : C.previousOwner i=C.nextOwner i) :
    ∃ j : Fin C.K,
      (∀ q : Fin C.K, DiskCovering.N22.Lower.Residual.capacityDomain
        (Residual.RoleConsumers.oneMarked j .markedDouble q) (C.arcPartition.usedArc q)) ∧
      1≤∑ q : Fin C.K, DiskCovering.N22.Lower.Residual.capacity
        (Residual.RoleConsumers.oneMarked j .markedDouble q) (C.arcPartition.usedArc q) := by
  classical
  obtain ⟨j,hj,howner,hT,hones⟩ := C.same_double_marked_roles hcount i hi hsame
  have hc := C.marked_double_owner_cap_of_incident j hj i hi howner hsame
  refine ⟨j,?_,?_⟩
  · intro q
    by_cases hqj : q=j
    · subst q
      simpa only [Residual.RoleConsumers.oneMarked, ite_eq_left rfl, ite_true, C.arcPartition_used] using
        marked_double_domain (C.usedOwner j) hT
    · simpa only [Residual.RoleConsumers.oneMarked, ite_eq_right hqj, C.arcPartition_used] using
        (single_domain (C.usedOwner q))
  · apply C.capacity_of_owner_caps
    intro q
    by_cases hqj : q=j
    · subst q
      simpa only [Residual.RoleConsumers.oneMarked, ite_eq_left rfl, ite_true] using hc
    · simpa only [Residual.RoleConsumers.oneMarked, ite_eq_right hqj] using
        C.single_owner_cap q (hones q hqj)

/-- Different incident owners force at least one actual marked single
fiber. The unique double fiber is charged by G, wherever its two edges lie.
-/
theorem different_double_marked_capacity (hcount : C.cycle.length=C.K+1)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite)
    (hdiff : C.previousOwner i≠C.nextOwner i) :
    ∃ repeated marked : Fin C.K, repeated≠marked ∧
      (∀ q : Fin C.K, DiskCovering.N22.Lower.Residual.capacityDomain
        (Residual.RoleConsumers.twoMarked repeated marked .repeated .markedSingle q)
        (C.arcPartition.usedArc q)) ∧
      1≤∑ q : Fin C.K, DiskCovering.N22.Lower.Residual.capacity
        (Residual.RoleConsumers.twoMarked repeated marked .repeated .markedSingle q)
        (C.arcPartition.usedArc q) := by
  classical
  obtain ⟨r,m,hne,hr,hm,hT,hincident,hones⟩ :=
    C.different_double_marked_roles hcount i hi hdiff
  have hcr := C.repeated_owner_cap r
  have hcm := C.marked_single_owner_cap_of_incident m hm i hi hincident
  refine ⟨r,m,hne,?_,?_⟩
  · intro q
    by_cases hqr : q=r
    · subst q
      simpa only [Residual.RoleConsumers.twoMarked, ite_eq_left rfl, ite_true, C.arcPartition_used] using
        (repeated_domain (C.usedOwner r))
    · by_cases hqm : q=m
      · subst q
        simpa only [Residual.RoleConsumers.twoMarked, ite_eq_right hqr, ite_eq_left rfl, ite_true,
          C.arcPartition_used] using
          marked_single_domain (C.usedOwner m) hT
      · simpa only [Residual.RoleConsumers.twoMarked, ite_eq_right hqr, ite_eq_right hqm,
          C.arcPartition_used] using
          (single_domain (C.usedOwner q))
  · apply C.capacity_of_owner_caps
    intro q
    by_cases hqr : q=r
    · subst q
      simpa only [Residual.RoleConsumers.twoMarked, ite_eq_left rfl, ite_true] using hcr
    · by_cases hqm : q=m
      · subst q
        simpa only [Residual.RoleConsumers.twoMarked, ite_eq_right hqr, ite_eq_left rfl, ite_true] using hcm
      · simpa only [Residual.RoleConsumers.twoMarked, ite_eq_right hqr, ite_eq_right hqm] using
          C.single_owner_cap q (hones q hqr)

private theorem seven_role_excluded {B K : ℕ} (a : DiskCovering.N22.Lower.Residual.ArcPartition B K)
    (hB : B=14 ∨ B=15) (hK : K=7) (j l : Fin K) (hne : j≠l)
    (hdomain : ∀ q, DiskCovering.N22.Lower.Residual.capacityDomain
      (Residual.RoleConsumers.twoMarked j l .markedSingle .markedSingle q) (a.usedArc q))
    (hcycle : 1≤∑ q, DiskCovering.N22.Lower.Residual.capacity
      (Residual.RoleConsumers.twoMarked j l .markedSingle .markedSingle q) (a.usedArc q)) :
    False := by
  subst K
  rcases hB with rfl | rfl
  · exact Residual.RoleConsumers.b14_seven_excluded_at a j l hne hdomain hcycle
  · exact Residual.RoleConsumers.b15_seven_excluded_at a j l hne hdomain hcycle

private theorem eight_role_excluded {B K : ℕ} (a : DiskCovering.N22.Lower.Residual.ArcPartition B K)
    (hB : B=14) (hK : K=8) (j l : Fin K) (hne : j≠l)
    (hdomain : ∀ q, DiskCovering.N22.Lower.Residual.capacityDomain
      (Residual.RoleConsumers.twoMarked j l .markedSingle .markedSingle q) (a.usedArc q))
    (hcycle : 1≤∑ q, DiskCovering.N22.Lower.Residual.capacity
      (Residual.RoleConsumers.twoMarked j l .markedSingle .markedSingle q) (a.usedArc q)) :
    False := by
  subst B
  subst K
  exact Residual.RoleConsumers.b14_eight_excluded_at a j l hne hdomain hcycle

private theorem same_fifteen_role_excluded {B K : ℕ} (a : DiskCovering.N22.Lower.Residual.ArcPartition B K)
    (hB : B=15) (hK : K=6) (j : Fin K)
    (hdomain : ∀ q, DiskCovering.N22.Lower.Residual.capacityDomain
      (Residual.RoleConsumers.oneMarked j .markedDouble q) (a.usedArc q))
    (hcycle : 1≤∑ q, DiskCovering.N22.Lower.Residual.capacity
      (Residual.RoleConsumers.oneMarked j .markedDouble q) (a.usedArc q)) : False := by
  subst B
  subst K
  exact Residual.RoleConsumers.b15_same_excluded_at a j hdomain hcycle

private theorem different_fifteen_role_excluded {B K : ℕ} (a : DiskCovering.N22.Lower.Residual.ArcPartition B K)
    (hB : B=15) (hK : K=6) (j l : Fin K) (hne : j≠l)
    (hdomain : ∀ q, DiskCovering.N22.Lower.Residual.capacityDomain
      (Residual.RoleConsumers.twoMarked j l .repeated .markedSingle q) (a.usedArc q))
    (hcycle : 1≤∑ q, DiskCovering.N22.Lower.Residual.capacity
      (Residual.RoleConsumers.twoMarked j l .repeated .markedSingle q) (a.usedArc q)) :
    False := by
  subst B
  subst K
  exact Residual.RoleConsumers.b15_different_excluded_at a j l hne hdomain hcycle

private theorem same_thirteen_role_excluded {B K : ℕ} (a : DiskCovering.N22.Lower.Residual.ArcPartition B K)
    (hB : B=13) (hK : K=7) (j : Fin K)
    (hdomain : ∀ q, DiskCovering.N22.Lower.Residual.capacityDomain
      (Residual.RoleConsumers.oneMarked j .markedDouble q) (a.usedArc q))
    (hcycle : 1≤∑ q, DiskCovering.N22.Lower.Residual.capacity
      (Residual.RoleConsumers.oneMarked j .markedDouble q) (a.usedArc q)) : False := by
  subst B
  subst K
  exact Residual.RoleConsumers.b13_eight_seven_excluded_at a j hdomain hcycle

theorem b15_seven_impossible (hB : D.B=15) (hk : C.cycle.length=7) (hK : C.K=7) :
    False := by
  obtain ⟨i,hi⟩ := C.origin_on_of_full_budget (by omega)
  obtain ⟨j,l,hne,hdomain,hcycle⟩ := C.all_single_marked_capacity (by omega) i hi
  exact seven_role_excluded C.arcPartition (Or.inr hB) hK j l hne hdomain hcycle

theorem b15_six_same_impossible (hB : D.B=15) (hk : C.cycle.length=7) (hK : C.K=6)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite)
    (hsame : C.previousOwner i=C.nextOwner i) : False := by
  obtain ⟨j,hdomain,hcycle⟩ := C.same_double_marked_capacity (by omega) i hi hsame
  exact same_fifteen_role_excluded C.arcPartition hB hK j hdomain hcycle

theorem b15_six_different_impossible (hB : D.B=15) (hk : C.cycle.length=7) (hK : C.K=6)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite)
    (hdiff : C.previousOwner i≠C.nextOwner i) : False := by
  obtain ⟨j,l,hne,hdomain,hcycle⟩ := C.different_double_marked_capacity (by omega) i hi hdiff
  exact different_fifteen_role_excluded C.arcPartition hB hK j l hne hdomain hcycle

/- All B15 possibilities are excluded for the actual cover and actual
supported cycle. No marked-capacity, owner-role, or scalar-line premise is
left for the caller. -/
include C in
theorem b15_impossible (hB : D.B=15) : False := by
  have hsurvive := C.actual_scalar_census
  have hk : C.cycle.length=7 := by
    dsimp [Residual.CountClassification.Survives] at hsurvive
    omega
  have hK : C.K=6 ∨ C.K=7 := by
    dsimp [Residual.CountClassification.Survives] at hsurvive
    omega
  rcases hK with hK | hK
  · obtain ⟨i,hi⟩ := C.origin_on_of_full_budget (by omega)
    rcases eq_or_ne (C.previousOwner i) (C.nextOwner i) with hsame | hdiff
    · exact C.b15_six_same_impossible hB hk hK i hi hsame
    · exact C.b15_six_different_impossible hB hk hK i hi hdiff
  · exact C.b15_seven_impossible hB hk hK

theorem thirteen_eight_origin_off (hB : D.B=13) (hk : C.cycle.length=8) :
    D.originSite∉C.cycleVertices := by
  intro hmem
  obtain ⟨i,hi⟩ := (C.mem_cycleVertices _).mp hmem
  have hsame := C.thirteen_incident_same hB i hi
  have hsurvive := C.actual_scalar_census
  have hK : C.K=7 ∨ C.K=8 := by
    dsimp [Residual.CountClassification.Survives] at hsurvive
    omega
  rcases hK with hK | hK
  · obtain ⟨j,hdomain,hcycle⟩ := C.same_double_marked_capacity (by omega) i hi hsame
    exact same_thirteen_role_excluded C.arcPartition hB hK j hdomain hcycle
  · exact C.equal_count_incident_different (by omega) i hsame

theorem thirteen_eight_complete_count (hB : D.B=13) (hk : C.cycle.length=8) :
    D.I=9 ∧ D.m=22 ∧ D.interiorSites=insert D.originSite C.cycleVertices := by
  have hoff := C.thirteen_eight_origin_off hB hk
  have hlt := C.length_lt_interior_of_origin_off hoff
  have hBI := D.boundary_add_interior
  have hm := D.within_budget
  have hI : D.I=9 := by omega
  exact ⟨hI,by omega,C.one_remaining_interior (by omega) hoff⟩

theorem fourteen_seven_origin_off (hB : D.B=14) (hk : C.cycle.length=7) :
    D.originSite∉C.cycleVertices := by
  intro hmem
  obtain ⟨i,hi⟩ := (C.mem_cycleVertices _).mp hmem
  have hsurvive := C.actual_scalar_census
  have hK : C.K=7 := by
    dsimp [Residual.CountClassification.Survives] at hsurvive
    omega
  obtain ⟨j,l,hne,hdomain,hcycle⟩ := C.all_single_marked_capacity (by omega) i hi
  exact seven_role_excluded C.arcPartition (Or.inl hB) hK j l hne hdomain hcycle

theorem fourteen_seven_complete_count (hB : D.B=14) (hk : C.cycle.length=7) :
    D.I=8 ∧ D.m=22 ∧ D.interiorSites=insert D.originSite C.cycleVertices := by
  have hoff := C.fourteen_seven_origin_off hB hk
  have hlt := C.length_lt_interior_of_origin_off hoff
  have hBI := D.boundary_add_interior
  have hm := D.within_budget
  have hI : D.I=8 := by omega
  exact ⟨hI,by omega,C.one_remaining_interior (by omega) hoff⟩

theorem fourteen_eight_owner_count (hB : D.B=14) (hk : C.cycle.length=8) : C.K≤7 := by
  by_contra hnot
  have hKk := C.used_count_le_edges
  have hK : C.K=8 := by omega
  obtain ⟨i,hi⟩ := C.fourteen_eight_origin_on hB hk
  obtain ⟨j,l,hne,hdomain,hcycle⟩ := C.all_single_marked_capacity (by omega) i hi
  exact eight_role_excluded C.arcPartition hB hK j l hne hdomain hcycle

/-- Complete actual count-level exhaustion into the four parent domains.
The occurrence or absence of the origin site is about the same physical
cycle, and all interior labels are counted in the same original cover. -/
theorem four_parent_counts :
    (D.B=13 ∧ D.I=9 ∧ C.cycle.length=8 ∧ 7≤C.K ∧ C.K≤8 ∧
      D.originSite∉C.cycleVertices) ∨
    (D.B=13 ∧ D.I=9 ∧ C.cycle.length=9 ∧ 6≤C.K ∧ C.K≤8 ∧
      ∃ i : Fin C.cycle.length, C.cycle.vertex i=D.originSite ∧
        C.previousOwner i=C.nextOwner i) ∨
    (D.B=14 ∧ D.I=8 ∧ C.cycle.length=7 ∧ C.K=7 ∧
      D.originSite∉C.cycleVertices) ∨
    (D.B=14 ∧ D.I=8 ∧ C.cycle.length=8 ∧ 6≤C.K ∧ C.K≤7 ∧ C.OriginOnCycle) := by
  have hsurvive := C.actual_scalar_census
  have hkI := C.length_le_interior_sites
  change C.cycle.length≤D.I at hkI
  have hBI := D.boundary_add_interior
  have hm := D.within_budget
  rcases hsurvive with ⟨hB,hcases⟩ | ⟨hB,hcases⟩ | ⟨hB,_⟩
  · rcases hcases with ⟨hk,hK,hK'⟩ | ⟨hk,hK,hK'⟩
    · have hc := C.thirteen_eight_complete_count hB hk
      exact Or.inl ⟨hB,hc.1,hk,hK,hK',C.thirteen_eight_origin_off hB hk⟩
    · obtain ⟨i,hi⟩ := C.thirteen_nine_origin_on hB hk
      exact Or.inr (Or.inl ⟨hB,by omega,hk,hK,C.thirteen_nine_owner_count hB hk,
        i,hi,C.thirteen_incident_same hB i hi⟩)
  · rcases hcases with ⟨hk,hK⟩ | ⟨hk,hK,hK'⟩
    · have hc := C.fourteen_seven_complete_count hB hk
      exact Or.inr (Or.inr (Or.inl
        ⟨hB,hc.1,hk,hK,C.fourteen_seven_origin_off hB hk⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨hB,by omega,hk,hK,C.fourteen_eight_owner_count hB hk,
          C.fourteen_eight_origin_on hB hk⟩))
  · exact False.elim (C.b15_impossible hB)

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
