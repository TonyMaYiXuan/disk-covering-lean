module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapRoot
public import DiskCovering.N23.Lower.Classification.SharedEarPortGeometry
public import DiskCovering.N23.Lower.Classification.AssignedArcFootprint
public import DiskCovering.N23.Lower.Geometry.TallFanPhase

@[expose] public section

/-! The seven rim positions are in bijection with the seven actual
normal-face or short-ear-port charges. Their angle and phase sums use
the same origin star and the same original outside witnesses. -/
namespace DiskCovering.N23.Lower.Residual.R2.SingleCapFrame
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {P : D.B15Ear} (F : SingleCapFrame P)

abbrev star (_F : SingleCapFrame P) : OriginStar D := D.chosenOriginStar
abbrev shell (F : SingleCapFrame P) : ShellNeighbors D F.star :=
  single_deep_shell_neighbors D F.star F.deep

def chargeEquiv : Charge D F.star ≃ Fin 7 :=
  (Equiv.ofBijective (chargeEdge D F.star F.shell)
    (b15_chargeEdge_bijective D F.star P.boundary F.shell)).trans F.rimEquiv.symm

def chargeAt (i : Fin 7) : Charge D F.star := F.chargeEquiv.symm i

theorem chargeAt_edge (i : Fin 7) :
    chargeEdge D F.star F.shell (F.chargeAt i)=F.rimIndex i := by
  have h:=F.chargeEquiv.apply_symm_apply i
  change F.rimEquiv.symm (chargeEdge D F.star F.shell (F.chargeAt i))=i at h
  exact F.rimEquiv.symm.injective (h.trans (F.rimEquiv.symm_apply_apply i).symm)

theorem chargeAt_owner (i : Fin 7) :
    chargeOwner D F.star F.shell (F.chargeAt i)=D.supportOwner (F.rimIndex i) :=
  congrArg D.supportOwner (F.chargeAt_edge i)

def arcAt (i : Fin 7) : ℝ := capArcs D P.capOwners (D.supportOwner (F.rimIndex i))

def ownerAt (i : Fin 7) : Fin D.B := D.supportOwner (F.rimIndex i)

theorem ownerAt_injective : Function.Injective F.ownerAt :=
  (D.b15_support_injective P.boundary).comp F.rimEquiv.injective

theorem ownerAt_six : F.ownerAt 6=P.index 0 := by
  have h:=P.original_fanOwner F.outside F.base 0
  rw [F.first,D.fanOwner_first] at h
  have he : F.rimIndex 6=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary F.base := by
    have h := (F.rimIndex_previous 0).symm
    rw [F.rimIndex_zero] at h
    exact h
  simpa only [ownerAt,he,Classification.PeeledFifteen.gamma,ite_true] using h

theorem ownerAt_zero : F.ownerAt 0=P.index 2 := by
  have hl : P.fanOwner F.outside F.base (Fin.last (D.fanLength F.base))=1 := by
    rw [P.fanOwner_iterate, Fin.val_last, F.first]
    simp only [F.base_length]
    rfl
  have h:=P.original_fanOwner F.outside F.base (Fin.last (D.fanLength F.base))
  rw [hl,D.fanOwner_last] at h
  change D.supportOwner F.base=P.index 2 at h
  simpa only [ownerAt,F.rimIndex_zero] using h

theorem ownerAt_ne_tip (i : Fin 7) : F.ownerAt i≠P.index 1 := by
  have h:=D.short_ear_tip_not_support F.outside F.cap_start (F.rimIndex i)
  have he : Classification.B15ShortEars.advance (P.index 0) 1=P.index 1 := by
    exact (P.index_next 0).symm
  simpa only [he,ownerAt] using h

theorem ownerAt_mem_cap (i : Fin 7) : F.ownerAt i∈P.capOwners ↔ i=6 ∨ i=0 := by
  change F.ownerAt i∈({P.index 0,P.index 1,P.index 2} : Finset (Fin D.B)) ↔ _
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inl (F.ownerAt_injective (h.trans F.ownerAt_six.symm))
    · exact (F.ownerAt_ne_tip i h).elim
    · exact Or.inr (F.ownerAt_injective (h.trans F.ownerAt_zero.symm))
  · rintro (rfl | rfl)
    · exact Or.inl F.ownerAt_six
    · exact Or.inr (Or.inr F.ownerAt_zero)

theorem arcAt_of_cap (i : Fin 7) (hi : i=6 ∨ i=0) :
    F.arcAt i=D.ownerFootprint (F.ownerAt i) :=
  ite_eq_left ((F.ownerAt_mem_cap i).mpr hi)

theorem arcAt_of_outside (i : Fin 7) (hi : ¬(i=6 ∨ i=0)) :
    F.arcAt i=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (F.ownerAt i) :=
  ite_eq_right (fun h=>hi ((F.ownerAt_mem_cap i).mp h))

theorem owner_arc_le_footprint (o : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) o≤D.ownerFootprint o := by
  have hp:=(DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.near_unit (boundaryPoint_sqNorm _)
    (D.owner_anchor_upper o)).1
  have hK : ∀ j∈({o} : Finset (Fin D.B)),
      ∀ t∈Set.Icc (D.boundary.turns j.castSucc) (D.boundary.turns j.succ),
      DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap
        (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (D.center (D.boundary.owner o)))
        (DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 U (length (D.center (D.boundary.owner o)))) t := by
    intro j hj t ht
    have he : j=o := Finset.mem_singleton.mp hj
    subst j
    apply DiskCovering.Geometry.Circle.CircleDiskCapacity.disk_footprint (by norm_num) hp
    have h:=cell_distance_le D.covering (D.owns_closed_arc o t ht)
    have hu : D.rho^2≤U^2 := (sq_le_sq₀ D.radius_nonneg U_pos.le).mpr D.rho_lt.le
    simpa only [vsmul,one_mul] using h.trans hu
  have hh:=D.assigned_arc_mass_le_cap_width {o}
    (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (D.center (D.boundary.owner o)))
    (DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 U (length (D.center (D.boundary.owner o))))
    (DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem _) (DiskCovering.Geometry.Circle.CircleDiskCapacity.width_mem _ _ _) hK
  simpa only [Finset.sum_singleton,ownerFootprint,DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint,
    Energy.SupportCapacity.UnitCircleFootprint.share,Energy.SupportCapacity.UnitCircleFootprint.halfAngle,Energy.SupportCapacity.UnitCircleFootprint.cosine,
    DiskCovering.Geometry.Circle.CircleDiskCapacity.width,one_pow,mul_one] using hh

theorem arc_le_arcAt (i : Fin 7) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) (F.ownerAt i)≤F.arcAt i := by
  by_cases hi : i=6 ∨ i=0
  · rw [F.arcAt_of_cap i hi]
    exact owner_arc_le_footprint _
  · rw [F.arcAt_of_outside i hi]

theorem arcAt_physical (i : Fin 7) : F.arcAt i∈physicalDomain U :=
  cap_arcs_physical D P.capOwners _

theorem arcAt_radial (i : Fin 7) :
    U*radialT U (F.arcAt i)≤length (D.center (D.boundary.owner (D.supportOwner (F.rimIndex i)))) :=
  cap_arcs_radial D P.capOwners _

def chargeValue : Charge D F.star → ℝ
  | .inl f => edgeView D F.star f.val
  | .inr p => originalPort D F.star F.shell p.1 p.2

def chargePhase : Charge D F.star → ℝ
  | .inl f => edgePhase D F.star f.val
  | .inr p => edgePhase D F.star p.1.val/2

def valueAt (i : Fin 7) : ℝ := F.chargeValue (F.chargeAt i)
def phaseAt (i : Fin 7) : ℝ := F.chargePhase (F.chargeAt i)
def IsPort (i : Fin 7) : Prop := ∃ p : PatchFace D F.star × Fin 2,F.chargeAt i=.inr p

theorem value_demand : 1≤∑ i : Fin 7,F.valueAt i := by
  have hs : (∑ i : Fin 7,F.valueAt i)=∑ c : Charge D F.star,F.chargeValue c :=
    Equiv.sum_comp F.chargeEquiv.symm F.chargeValue
  rw [hs,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [chargeValue,Fin.sum_univ_two]
  have hd:=edgeView_demand D F.star F.shell
  rw [sum_faces D F.star] at hd
  have hp:=Finset.sum_le_sum (fun f (_ : f∈(Finset.univ : Finset (PatchFace D F.star))) =>
    original_ear_view D F.star F.shell f)
  linarith only [hd,hp]

theorem phase_budget : (∑ i : Fin 7,F.phaseAt i)≤2 := by
  have hs : (∑ i : Fin 7,F.phaseAt i)=∑ c : Charge D F.star,F.chargePhase c :=
    Equiv.sum_comp F.chargeEquiv.symm F.chargePhase
  rw [hs,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [chargePhase,Fin.sum_univ_two,add_halves]
  have h:=edgePhase_budget D F.star
  rw [sum_faces D F.star] at h
  exact h

theorem phase_nonneg (i : Fin 7) : 0≤F.phaseAt i := by
  unfold phaseAt chargePhase
  split
  · exact (edgePhase_mem D F.star _).1
  · exact div_nonneg (edgePhase_mem D F.star _).1 (by norm_num)

theorem port_not_both (i : Fin 7) (hi : F.IsPort i) :
    ¬(F.rootMask i=true ∧ F.rootMask (finRotate 7 i)=true) := by
  obtain ⟨p,hp⟩:=hi
  intro hn
  have h₀:=(F.rootMask_true i).mp hn.1
  have h₁:=(F.rootMask_true (finRotate 7 i)).mp hn.2
  rw [←r1_origin_eq_centralRoot D F.star F.deep] at h₀ h₁
  have he:=F.chargeAt_edge i
  rw [hp] at he
  change portEdge D F.star F.shell p.1.val p.2=F.rimIndex i at he
  apply nonnormal_port_unused D F.star F.shell p.1.val p.1.property p.2
  rw [he]
  exact both_neighbors_normal D F.star (F.rimIndex i) h₀ (by simpa only [F.rimIndex_next] using h₁)

theorem normal_both (i : Fin 7) (hi : ¬F.IsPort i) :
    F.rootMask i=true ∧ F.rootMask (finRotate 7 i)=true := by
  cases hc : F.chargeAt i with
  | inr p => exact (hi ⟨p,hc⟩).elim
  | inl f =>
    have he:=F.chargeAt_edge i
    rw [hc] at he
    change normalIndex D F.star f.val f.property=F.rimIndex i at he
    have hn:=normalIndex_normal D F.star f.val f.property
    rw [he] at hn
    have hv:=normal_vertices D F.star hn
    have ha : VoronoiAdjacent D.center F.star.site (D.centralBoundary.vertex (F.rimIndex i)) := by
      apply D.face_adjacent_members (D.centralBoundary.insideFace (F.rimIndex i)) (F.star.ne_rim _)
      · rw [hv];simp
      · rw [hv];simp
    have hb : VoronoiAdjacent D.center F.star.site
        (D.centralBoundary.vertex (finRotate D.centralBoundary.size (F.rimIndex i))) := by
      apply D.face_adjacent_members (D.centralBoundary.insideFace (F.rimIndex i)) (F.star.ne_rim _)
      · rw [hv];simp
      · rw [hv];simp
    rw [r1_origin_eq_centralRoot D F.star F.deep] at ha hb
    exact ⟨(F.rootMask_true i).mpr ha,(F.rootMask_true _).mpr
      (by simpa only [F.rimIndex_next] using hb)⟩

theorem isPort_iff (i : Fin 7) :
    F.IsPort i ↔ ¬(F.rootMask i=true ∧ F.rootMask (finRotate 7 i)=true) := by
  refine ⟨F.port_not_both i,?_⟩
  intro h
  by_contra hn
  exact h (F.normal_both i hn)

theorem normal_net {η : ℝ} (hη : η∈Set.Icc (0 : ℝ) (3/10))
    (i : Fin 7) (hi : ¬F.IsPort i) :
    F.valueAt i-η*F.phaseAt i≤pricedEnvelope .E U η (F.arcAt i) := by
  cases hc : F.chargeAt i with
  | inr p => exact (hi ⟨p,hc⟩).elim
  | inl f =>
    have he:=F.chargeAt_edge i
    rw [hc] at he
    have hr:=F.arcAt_radial i
    rw [←he] at hr
    have h:=normal_phase_shadow_at D F.star f (F.arcAt_physical i) hr hη
    simpa only [valueAt,phaseAt,chargeValue,chargePhase,hc] using h

theorem normal_view (i : Fin 7) (hi : ¬F.IsPort i) :
    F.valueAt i=viewShare (D.center (D.centralBoundary.vertex (F.rimIndex i)))
      (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 i)))) := by
  cases hc : F.chargeAt i with
  | inr p => exact (hi ⟨p,hc⟩).elim
  | inl f =>
    have he:=F.chargeAt_edge i
    rw [hc] at he
    change normalIndex D F.star f.val f.property=F.rimIndex i at he
    simp only [valueAt,chargeValue,hc,edgeView_opposite,
      normal_opposite D F.star f.val f.property,he,F.rimIndex_next]

theorem normal_phase (i : Fin 7) (hi : ¬F.IsPort i) :
    F.phaseAt i=phaseOf (D.center (D.centralBoundary.vertex (F.rimIndex i)))
      (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 i)))) := by
  cases hc : F.chargeAt i with
  | inr p => exact (hi ⟨p,hc⟩).elim
  | inl f =>
    have he:=F.chargeAt_edge i
    rw [hc] at he
    change normalIndex D F.star f.val f.property=F.rimIndex i at he
    simp only [phaseAt,chargePhase,hc,edgePhase_opposite,
      normal_opposite D F.star f.val f.property,he,F.rimIndex_next]

theorem normal_phase_mem (i : Fin 7) (hi : ¬F.IsPort i) :
    F.phaseAt i∈Set.Icc (0 : ℝ) (1/2) := by
  cases hc : F.chargeAt i with
  | inr p => exact (hi ⟨p,hc⟩).elim
  | inl f => simpa only [phaseAt,chargePhase,hc] using edgePhase_mem D F.star f.val

theorem normal_chord (i : Fin 7) (hi : ¬F.IsPort i) :
    edgeLength (D.center (D.centralBoundary.vertex (F.rimIndex i)))
      (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 i))))=
      2*U*Real.sin (Real.pi*F.phaseAt i) := by
  have hl:=DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering (D.centralRim_adjacent (F.rimIndex i))
  rw [F.rimIndex_next] at hl
  have hlen : edgeLength (D.center (D.centralBoundary.vertex (F.rimIndex i)))
      (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 i))))≤2*U := by
    change edgeLength _ _ ≤ 2*D.rho at hl
    linarith only [hl,D.rho_lt]
  rw [F.normal_phase i hi,phaseOf]
  rw [show Real.pi*(Real.arcsin (edgeLength
      (D.center (D.centralBoundary.vertex (F.rimIndex i)))
      (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 i))))/(2*U))/Real.pi)=
      Real.arcsin (edgeLength (D.center (D.centralBoundary.vertex (F.rimIndex i)))
        (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 i))))/(2*U)) by
    field_simp]
  have hU : 0 < 2 * U := mul_pos (by norm_num) U_pos
  rw [Real.sin_arcsin (by
    have h:=div_nonneg (length_nonneg (vsub
      (D.center (D.centralBoundary.vertex (F.rimIndex i)))
      (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 i))))))
      hU.le
    exact (show (-1 : ℝ)≤0 by norm_num).trans h)
    ((div_le_one hU).mpr hlen)]
  field_simp [U_pos.ne']

theorem normal_allowance (i : Fin 7) (hi : ¬F.IsPort i) :
    F.valueAt i≤DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal (F.arcAt i) := by
  rw [F.normal_view i hi,←F.rimIndex_next]
  apply DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal_bound (F.arcAt_physical i)
    (D.support_witness_shadow_radius_at _ (F.arcAt_radial i))
  · apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  · apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp

theorem tall_normal_net {η B : ℝ} (i j : Fin 7) (hi : ¬F.IsPort i)
    (hj : j=i ∨ j=finRotate 7 i)
    (hheight : DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U≤length (D.center (D.centralBoundary.vertex (F.rimIndex j))))
    (hprice : ∀ p∈Set.Icc (0 : ℝ) (1/2),DiskCovering.N23.Lower.Geometry.TallFanPhase.phase p-2*η*p≤B) :
    F.valueAt i-η*F.phaseAt i≤DiskCovering.N23.Lower.Geometry.TallFanPhase.mixedNormal B (F.arcAt i) := by
  have hphase:=F.normal_phase_mem i hi
  have hchord := (F.normal_chord i hi).le
  have hJ : F.valueAt i≤DiskCovering.N23.Lower.Geometry.TallFanPhase.phase (F.phaseAt i) := by
    rw [F.normal_view i hi]
    rcases hj with rfl | rfl
    · exact DiskCovering.N23.Lower.Geometry.TallFanPhase.incident_normal_bound hphase hheight hchord
    · rw [show viewShare
          (D.center (D.centralBoundary.vertex (F.rimIndex i)))
          (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 i))))=
          viewShare (D.center (D.centralBoundary.vertex (F.rimIndex (finRotate 7 i))))
            (D.center (D.centralBoundary.vertex (F.rimIndex i))) by
        unfold viewShare
        rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm]]
      apply DiskCovering.N23.Lower.Geometry.TallFanPhase.incident_normal_bound hphase hheight
      simpa only [edgeLength,length_vsub_swap] using hchord
  exact DiskCovering.N23.Lower.Geometry.TallFanPhase.mixed_normal_bound (F.normal_allowance i hi) hJ
    (hprice _ hphase)

theorem original_port_allowance (i : Fin 7)
    (p : PatchFace D F.star × Fin 2) (hp : F.chargeAt i=.inr p) :
    F.valueAt i≤DiskCovering.N23.Lower.Geometry.SharedEarShadow.port (F.arcAt i)-
      (4/125 : ℝ)*(1-Real.sin (Real.pi*edgePhase D F.star p.1.val)) := by
  have he:=F.chargeAt_edge i
  rw [hp] at he
  change portEdge D F.star F.shell p.1.val p.2=F.rimIndex i at he
  have hf:=b15_all_patches_short D F.star P.boundary F.shell p.1
  have hr:=D.support_witness_shadow_radius_at (F.rimIndex i) (F.arcAt_radial i)
  have rods:=port_original_rods D F.star F.shell p.1 hf p.2
  rw [he] at rods
  have h:=DiskCovering.N23.Lower.Geometry.SharedEarPort.phase_bound (F.arcAt_physical i)
    (edgePhase_mem D F.star p.1.val) hr rods.1 rods.2
  have hs:=DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort_le (F.arcAt_physical i)
    (edgePhase_mem D F.star p.1.val)
  have hl:=DiskCovering.N23.Lower.Geometry.SharedEarPhase.loss_lower (F.arcAt_physical i)
  have hm:=mul_le_mul_of_nonneg_right hl
    (sub_nonneg.mpr (Real.sin_le_one (Real.pi*edgePhase D F.star p.1.val)))
  change DiskCovering.N23.Lower.Geometry.SharedEarPort.original _ _ _ _≤_ at h
  have hval : F.valueAt i=DiskCovering.N23.Lower.Geometry.SharedEarPort.original
      (D.center (other p.1.val p.2)) (D.center (earVertex D F.star p.1))
      (D.witness (D.centralBoundary.outsideFace (F.rimIndex i)))
      (edgePhase D F.star p.1.val) := by
    simp only [valueAt,chargeValue,hp,originalPort,he]
  rw [hval]
  linarith only [h,hs,hm]

theorem port_net {η : ℝ} (hη : η≤Real.pi*(8/125)/2)
    (i : Fin 7) (hi : F.IsPort i) :
    F.valueAt i-η*F.phaseAt i≤DiskCovering.N23.Lower.Geometry.SharedEarShadow.port (F.arcAt i)-
      η/4+5*η^2/(192*(8/125 : ℝ)) := by
  obtain ⟨p,hp⟩:=hi
  have h:=DiskCovering.N23.Lower.Geometry.TallFanPhase.one_port_price (edgePhase_mem D F.star p.1.val) hη
    (F.original_port_allowance i p hp)
  simpa only [phaseAt,chargePhase,hp] using h

theorem tall_port_net {η : ℝ} (hη : η≤Real.pi*(8/125)/2)
    (i : Fin 7) (hi : F.IsPort i)
    (hheight : ∀ p : PatchFace D F.star × Fin 2,F.chargeAt i=.inr p →
      DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U≤length (D.center (earVertex D F.star p.1))) :
    F.valueAt i-η*F.phaseAt i≤DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort (F.arcAt i)-
      η/4+5*η^2/(192*(8/125 : ℝ)) := by
  obtain ⟨p,hp⟩:=hi
  have he:=F.chargeAt_edge i
  rw [hp] at he
  change portEdge D F.star F.shell p.1.val p.2=F.rimIndex i at he
  have hf:=b15_all_patches_short D F.star P.boundary F.shell p.1
  have rods:=port_original_rods D F.star F.shell p.1 hf p.2
  rw [he] at rods
  have hb:=DiskCovering.N23.Lower.Geometry.TallFanPhase.original_port_bound (F.arcAt_physical i)
    (edgePhase_mem D F.star p.1.val)
    (D.support_witness_shadow_radius_at _ (F.arcAt_radial i)) rods.1 rods.2 (hheight p hp)
  have h:=DiskCovering.N23.Lower.Geometry.TallFanPhase.one_port_price (edgePhase_mem D F.star p.1.val) hη hb
  simpa only [valueAt,phaseAt,chargeValue,chargePhase,hp,originalPort,he] using h

theorem net_demand {η : ℝ} (hη : 0≤η) (capacity : Fin 7→ℝ)
    (hb : ∀ i,F.valueAt i-η*F.phaseAt i≤capacity i) :
    1≤(∑ i : Fin 7,capacity i)+2*η := by
  have hs:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 7)))=>hb i)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hs
  have hp:=mul_le_mul_of_nonneg_left F.phase_budget hη
  linarith only [F.value_demand,hs,hp]

end
end DiskCovering.N23.Lower.Residual.R2.SingleCapFrame
