module

public import DiskCovering.N27.Lower.Classification.Bundle06
meta import DiskCovering.N27.Lower.Classification.Bundle06
public import DiskCovering.N27.Lower.Classification.ShortPathBounds
meta import DiskCovering.N27.Lower.Classification.ShortPathBounds
public import DiskCovering.N27.Lower.Residual.CellIncidence
meta import DiskCovering.N27.Lower.Residual.CellIncidence
public import DiskCovering.N27.Lower.Geometry.Bundle00
meta import DiskCovering.N27.Lower.Geometry.Bundle00

@[expose] public section


/-!
# Actual empty-support intervals for sixteen and seventeen owners

The enclosing actual shell meets every positive ray. A point of one of its
edges is within three covering radii of the actual switch of its physical
supporting owner. The certified inequality sin(4/5)>3U gives a ray cap of
half-width 4/5 radians. Ten remaining owner arcs cover less than 2π-8/5.
Consequently every six consecutive owners at B16, and every seven at B17,
contain an actual shell supporter. No annular support order is assumed.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseSupportGap
open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius)
open DiskCovering.Geometry.Basic (blend length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)

open DiskCovering.N27.Lower.Classification DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval Energy.Graph.Exact.CyclicAngleTransport DiskCovering.N27.Lower.Residual.CompetitorGeometry
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators

def cap : ℚ := 465791/1000000
def halfWidth : ℚ := 4/5
def piLower : ℚ := 314159265358979323846/100000000000000000000

def shift {n : ℕ} (base i : Fin (n+1)) : Fin (n+1) :=
  ⟨(base.val+i.val)%(n+1),Nat.mod_lt _ (by omega)⟩

def unshift {n : ℕ} (base i : Fin (n+1)) : Fin (n+1) :=
  ⟨(i.val+(n+1)-base.val)%(n+1),Nat.mod_lt _ (by omega)⟩

def rotation {n : ℕ} (base : Fin (n+1)) : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1) where
  reverse := false
  anchor := shift base
  gap := shift base
  inverseGap := unshift base
  base := base
  period := fun i => if n+1≤base.val+i.val then 1 else 0

theorem rotation16_check : ∀ base : Fin 16, (rotation base).check=true := by native_decide
theorem rotation17_check : ∀ base : Fin 17, (rotation base).check=true := by native_decide

def HitsEvery {n k : ℕ} (width : ℕ) (u : Fin k → Fin (n+1)) : Prop :=
  ∀ base : Fin (n+1), ∃ j : Fin k,
    1≤(unshift base (u j)).val ∧ (unshift base (u j)).val≤width

instance {n k : ℕ} (width : ℕ) (u : Fin k → Fin (n+1)) :
    Decidable (HitsEvery width u) := by
  unfold HitsEvery
  infer_instance

def lengthCheck (n width : ℕ) : Bool := decide (
  2*halfWidth+(∑ i : Fin (n+1), if width≤ i.val then cap else 0)<2*piLower)

theorem length16_check : lengthCheck 15 6=true := by native_decide
theorem length17_check : lengthCheck 16 7=true := by native_decide

theorem sine_gate : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (4/5) (7/10) (3/4)=true := by native_decide

noncomputable section
variable {R : ℝ} {n : ℕ} (C : ActualCompetitor R)

theorem pi_lower : (piLower : ℝ)<Real.pi := by
  have h := Real.pi_gt_d20
  norm_num [piLower] at h ⊢
  linarith

theorem arcsin_three_upper_le : Real.arcsin (3*upperRadius)≤(halfWidth : ℝ) := by
  have hs := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ sine_gate).1
  apply (Real.arcsin_le_iff_le_sin
    (show 3*upperRadius∈Set.Icc (-1 : ℝ) 1 by
      norm_num [upperRadius,upperRadiusQ])
    (show (halfWidth : ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      norm_num [halfWidth]
      constructor <;> linarith [Real.pi_gt_three])).2
  norm_num [halfWidth] at hs ⊢
  norm_num [upperRadius,upperRadiusQ]
  linarith

def gaps (hc : C.ownerCycle.count=n+1) (i : Fin (n+1)) : ℝ :=
  C.responsibilityAngle (cycleIndex C hc (SourcePathDomain.Cyclic.next i))

def phase (hc : C.ownerCycle.count=n+1) : ℝ := 2*Real.pi*phaseTurn C hc

theorem gap_turn (hc : C.ownerCycle.count=n+1) (i : Fin (n+1)) :
    gaps C hc i=2*Real.pi*DiskCovering.N27.Lower.Residual.PhaseFrame.gaps (CompetitorGeometry.FramedIncidence.actualTurn C hc) i := by
  rw [gaps,responsibility_eq_turns,← gauge_span]
  simp only [DiskCovering.N27.Lower.Residual.PhaseFrame.gaps,CompetitorGeometry.FramedIncidence.actualTurn,DiskCovering.N27.Lower.Residual.PathDomain.forwardSpan,gauge]
  ring

theorem prefix_scale {B : ℕ} (scalar : ℝ) (g : Fin B → ℝ) (i : Fin B) :
    anglePrefix (fun j => scalar*g j) i=scalar*anglePrefix g i := by
  rw [DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_eq_prefixAt,DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_eq_prefixAt]
  unfold DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem prefix_turn (hc : C.ownerCycle.count=n+1) (i : Fin (n+1)) :
    anglePrefix (gaps C hc) i=
      2*Real.pi*(CompetitorGeometry.FramedIncidence.actualTurn C hc i-CompetitorGeometry.FramedIncidence.actualTurn C hc 0) := by
  have hg : gaps C hc=fun i => 2*Real.pi*DiskCovering.N27.Lower.Residual.PhaseFrame.gaps (CompetitorGeometry.FramedIncidence.actualTurn C hc) i :=
    funext (gap_turn C hc)
  rw [hg,prefix_scale,DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_eq_prefixAt,DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_gaps]

theorem actual_domain (hc : C.ownerCycle.count=n+1) : Domain cap (gaps C hc) := by
  constructor
  · intro i
    refine ⟨(C.responsibilityAngle_pos _).le,?_⟩
    have h := C.ownerPhase_step_tight (cycleIndex C hc (SourcePathDomain.Cyclic.next i))
    change _≤(cap : ℝ)
    dsimp [gaps,Classification.ActualCompetitor.ownerPhase,Classification.ActualCompetitor.responsibilityAngle,
      DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc,cap] at h ⊢
    norm_num at ⊢
    linarith
  · simp_rw [gap_turn]
    rw [← Finset.mul_sum,DiskCovering.N27.Lower.Residual.PhaseFrame.gaps_sum (CompetitorGeometry.FramedIncidence.dimension_pos C hc)]
    ring

theorem anchor_circle (hc : C.ownerCycle.count=n+1) (i : Fin (n+1)) :
    anchor C hc i=circle (phase C hc+anglePrefix (gaps C hc) i) := by
  rw [prefix_turn,anchor_eq_turn]
  have he : phase C hc+2*Real.pi*(CompetitorGeometry.FramedIncidence.actualTurn C hc i-
      CompetitorGeometry.FramedIncidence.actualTurn C hc 0)=2*Real.pi*turnsAt C hc i.succ := by
    simp only [phase,phaseTurn,CompetitorGeometry.FramedIncidence.actualTurn,Fin.succ_zero_eq_one]
    ring
  rw [he]
  rfl

theorem rotated_anchor (hc : C.ownerCycle.count=n+1) (base i : Fin (n+1))
    (checked : (rotation base).check=true) :
    anchor C hc (shift base i)=circle (phase C hc+anglePrefix (gaps C hc) base+
      anglePrefix (fun j => gaps C hc (shift base j)) i) := by
  rw [anchor_circle]
  have h := Energy.Graph.Exact.CyclicAngleTransport.circle_transport (rotation base)
    (Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound checked)
    (gaps C hc) (actual_domain C hc).2 (phase C hc) i
  simpa only [rotation,reflect,Bool.false_eq_true,ite_false,
    Energy.Graph.Exact.CyclicAngleTransport.Data.sign,Rat.cast_one,one_mul] using h

theorem prefix_mono {B : ℕ} {g : Fin B → ℝ} (hg : ∀ i,0≤g i)
    {i j : Fin B} (hij : i.val≤j.val) : anglePrefix g i≤anglePrefix g j := by
  simp only [DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_eq_prefixAt,DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt]
  apply Finset.sum_le_sum
  intro k _
  by_cases hi : k.val< i.val
  · have hj : k.val<j.val := by omega
    simp [hi,hj]
  · by_cases hj : k.val<j.val
    · simp [hi,hj,hg k]
    · simp [hi,hj]

theorem prefix_le_sum {B : ℕ} {g : Fin B → ℝ} (hg : ∀ i,0≤g i) (i : Fin B) :
    anglePrefix g i≤∑ j,g j := by
  rw [DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_eq_prefixAt]
  unfold DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt
  apply Finset.sum_le_sum
  intro k _
  split_ifs <;> first | exact le_refl _ | exact hg k

theorem interval_long {width : ℕ} (hw : width<n+1) (checked : lengthCheck n width=true)
    {g : Fin (n+1) → ℝ} (hg : Domain cap g) :
    2*(halfWidth : ℝ)<anglePrefix g ⟨width,hw⟩ := by
  have hsplit : (∑ i,g i)=anglePrefix g ⟨width,hw⟩+
      ∑ i : Fin (n+1),if width≤ i.val then g i else 0 := by
    rw [DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_eq_prefixAt]
    unfold DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val<width <;> simp [hi,show (width≤ i.val)↔¬i.val<width by omega]
  have hout : (∑ i : Fin (n+1),if width≤ i.val then g i else 0)≤
      ∑ i : Fin (n+1),if width≤ i.val then (cap : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> first | exact (hg.1 i).2 | exact le_refl _
  have hc : 2*(halfWidth : ℝ)+
      (∑ i : Fin (n+1),if width≤ i.val then (cap : ℝ) else 0)<2*(piLower : ℝ) := by
    have hq : 2*halfWidth+(∑ i : Fin (n+1),if width≤ i.val then cap else 0)<2*piLower :=
      of_decide_eq_true checked
    have hr : ((2*halfWidth+(∑ i : Fin (n+1),if width≤ i.val then cap else 0) : ℚ) : ℝ)<
        ((2*piLower : ℚ) : ℝ) := Rat.cast_lt.mpr hq
    push_cast at hr
    simpa only [apply_ite,Rat.cast_zero] using hr
  rw [hg.2] at hsplit
  linarith [pi_lower]

def actualSupport (hc : C.ownerCycle.count=n+1)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (j : Fin D.size) : Fin (n+1) :=
  Fin.cast hc (C.supportCycleIndex D j)

theorem actualSupport_owner (hc : C.ownerCycle.count=n+1)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (j : Fin D.size) :
    owner C hc (actualSupport C hc D j)=D.support j := by
  have he : cycleIndex C hc (actualSupport C hc D j)=C.supportCycleIndex D j := by
    apply Fin.ext
    rfl
  simpa only [owner,he] using C.supportCycleIndex_label D j

theorem supported_ray_anchor_cap (hc : C.ownerCycle.count=n+1)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (j : Fin D.size)
    {t s theta angle : ℝ} (ht0 : 0≤t) (ht1 : t≤1) (hs : 0<s)
    (hray : blend t (C.centers (D.vertex j))
      (C.centers (D.vertex (finRotate D.size j)))=vsmul s (unitPoint theta))
    (hangle : anchor C hc (actualSupport C hc D j)=circle angle) :
    ∃ k : ℤ, |theta-(angle+(k : ℝ)*(2*Real.pi))|≤(halfWidth : ℝ) := by
  let p := blend t (C.centers (D.vertex j))
    (C.centers (D.vertex (finRotate D.size j)))
  let a := anchor C hc (actualSupport C hc D j)
  let w := C.faceWitness (D.outsideFace j)
  let o := C.centers (D.support j)
  have rods := C.boundarySupport_three_rods D j
  have hpw : length (vsub p w)≤C.coveringRadius := by
    apply length_le_radius_of_sqDist_le C.radius_nonneg
    exact Classification.SupportPrices.blend_in_disk ht0 ht1 rods.2.1 rods.2.2
  have hwo : length (vsub w o)≤C.coveringRadius :=
    length_le_radius_of_sqDist_le C.radius_nonneg rods.1
  have hao : length (vsub a o)≤C.coveringRadius := by
    apply length_le_radius_of_sqDist_le C.radius_nonneg
    have ha := (anchor_rods C hc (actualSupport C hc D j)).1
    simpa only [actualSupport_owner] using ha
  have hpa : length (vsub p a)≤3*upperRadius := by
    have h1 := length_vsub_triangle p w o
    have h2 := length_vsub_triangle p o a
    rw [length_vsub_swap o a] at h2
    linarith [C.below_upper]
  have hdist : sqDist p a≤(3*upperRadius)^2 := by
    have hn := length_nonneg (vsub p a)
    have he := length_sq (vsub p a)
    change (length (vsub p a))^2=sqDist p a at he
    nlinarith [upperRadius_pos]
  have hanorm : length a=1 := by
    have hn : sqNorm a=1 := by
      change sqNorm (anchor C hc (actualSupport C hc D j))=1
      rw [hangle]
      simpa only [circle,sqNorm] using Real.cos_sq_add_sin_sq angle
    nlinarith [length_sq a,length_nonneg a]
  have hcap := Classification.SupportPrices.angle_le_arcsin_of_disk
    (by linarith [upperRadius_pos] : 0≤3*upperRadius)
    (by rw [hanorm]; norm_num [upperRadius,upperRadiusQ] : 3*upperRadius<length a) hdist
  rw [hanorm,div_one] at hcap
  apply Classification.SupportPrices.integer_cap_of_ray
    (by rw [hanorm]; norm_num : 0<length a) ?_ hs hray
    (hcap.trans arcsin_three_upper_le)
  rw [hanorm]
  exact hangle.trans (by simp [circle,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint])

theorem actual_hits (hc : C.ownerCycle.count=n+1) {width : ℕ} (hw : width<n+1)
    (rotations : ∀ base : Fin (n+1),(rotation base).check=true)
    (checked : lengthCheck n width=true)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) :
    HitsEvery width (actualSupport C hc D) := by
  intro base
  by_contra hnot
  push Not at hnot
  let g : Fin (n+1) → ℝ := fun i => gaps C hc (shift base i)
  let origin : ℝ := phase C hc+anglePrefix (gaps C hc) base
  let index : Fin (n+1) := ⟨width,hw⟩
  let L : ℝ := anglePrefix g index
  let theta : ℝ := origin+L/2
  have valid := Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (rotations base)
  have hg : Domain cap g := (rotation base).domain valid (actual_domain C hc)
  have hL : 2*(halfWidth : ℝ)<L := interval_long hw checked hg
  have hunit : sqNorm (unitPoint theta)=1 := unitPoint_sqNorm theta
  obtain ⟨j,t,ht0,ht1,s,hs,hray⟩ := C.actualShell_ray_hit D (unitPoint theta) hunit
  let i : Fin (n+1) := unshift base (actualSupport C hc D j)
  have hi : i=0 ∨ width+1≤ i.val := by
    have h := hnot j
    have hiv := i.isLt
    by_cases hi0 : i.val=0
    · exact Or.inl (Fin.ext hi0)
    · exact Or.inr (by dsimp [i] at *; omega)
  let angle : ℝ := origin+anglePrefix g i+(if i=0 then 2*Real.pi else 0)
  have ha : anchor C hc (actualSupport C hc D j)=circle angle := by
    have h := rotated_anchor C hc base i (rotations base)
    have he : shift base i=actualSupport C hc D j := valid.2.1 _
    rw [he] at h
    change _=circle (origin+anglePrefix g i) at h
    rw [h]
    by_cases hi0 : i=0
    · simp only [angle,hi0,ite_true,circle]
      apply Prod.ext
      · exact (Real.cos_add_two_pi _).symm
      · exact (Real.sin_add_two_pi _).symm
    · simp only [angle,hi0,ite_false,add_zero]
  have hangle : origin+L≤angle ∧ angle≤origin+2*Real.pi := by
    have hupper := prefix_le_sum (fun i => (hg.1 i).1) i
    rw [hg.2] at hupper
    rcases hi with hi | hi
    · have hz : anglePrefix g 0=0 := by
        simp only [DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_eq_prefixAt,Fin.val_zero,DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt_zero]
      have hLupper := prefix_le_sum (fun i => (hg.1 i).1) index
      rw [hg.2] at hLupper
      have he : angle=origin+2*Real.pi := by
        change origin+anglePrefix g i+(if i=0 then 2*Real.pi else 0)=_
        rw [hi]
        simp only [hz,ite_true,add_zero]
      rw [he]
      constructor <;> linarith only [hLupper]
    · have hiz : i≠0 := by intro he; simp [he] at hi
      have hlower := prefix_mono (fun i => (hg.1 i).1) (i:=index) (j:=i) (by
        change width≤ i.val
        omega)
      simp only [angle,hiz,ite_false,add_zero]
      constructor <;> linarith
  have hcapi := supported_ray_anchor_cap C hc D j ht0 ht1 hs hray ha
  exact DiskCovering.N27.Lower.Geometry.PeriodicGap.no_cap (by linarith [Real.pi_pos] : 0<2*Real.pi)
    (by norm_num [halfWidth] : (0 : ℝ)≤halfWidth) hL hangle hcapi

theorem boundary_hits {k width : ℕ} (hB : C.owners.card=n+1)
    (hk : C.interfaceShell.card=k) (hw : width<n+1)
    (rotations : ∀ base : Fin (n+1),(rotation base).check=true)
    (checked : lengthCheck n width=true) : HitsEvery width (Classification.BoundaryLabels.support C hB hk) := by
  intro base
  let hc := Classification.BoundaryLabels.ownerCount C hB
  obtain ⟨j,hj⟩ := actual_hits C hc hw rotations checked C.actualBoundary base
  let i := (Classification.BoundaryLabels.shellEquiv C hk).symm j
  refine ⟨i,?_⟩
  have he : Classification.BoundaryLabels.support C hB hk i=actualSupport C hc C.actualBoundary j := by
    have hb : Classification.BoundaryLabels.shellEquiv C hk i=j :=
      (Classification.BoundaryLabels.shellEquiv C hk).apply_symm_apply j
    apply Fin.ext
    change (C.supportCycleIndex C.actualBoundary (Classification.BoundaryLabels.shellEquiv C hk i)).val=
      (C.supportCycleIndex C.actualBoundary j).val
    rw [hb]
  simpa only [he] using hj

theorem b16_hits_every_six {k : ℕ} (hB : C.owners.card=16)
    (hk : C.interfaceShell.card=k) : HitsEvery 6 (Classification.BoundaryLabels.support C hB hk) :=
  boundary_hits C hB hk (by decide) rotation16_check length16_check

theorem b17_hits_every_seven {k : ℕ} (hB : C.owners.card=17)
    (hk : C.interfaceShell.card=k) : HitsEvery 7 (Classification.BoundaryLabels.support C hB hk) :=
  boundary_hits C hB hk (by decide) rotation17_check length17_check


end
end DiskCovering.N27.Lower.Residual.PhaseSupportGap
