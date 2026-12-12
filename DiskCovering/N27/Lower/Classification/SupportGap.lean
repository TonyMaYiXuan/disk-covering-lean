module

public import DiskCovering.N27.Lower.Classification.Bundle06
meta import DiskCovering.N27.Lower.Classification.Bundle06
public import DiskCovering.N27.Lower.Classification.ShortPathBounds
meta import DiskCovering.N27.Lower.Classification.ShortPathBounds
public import DiskCovering.N27.Lower.Residual.CompetitorGeometry
meta import DiskCovering.N27.Lower.Residual.CompetitorGeometry
public import DiskCovering.Energy.Graph.CyclicAngleTransport
meta import DiskCovering.Energy.Graph.CyclicAngleTransport
public import DiskCovering.N27.Lower.Geometry.Bundle00
meta import DiskCovering.N27.Lower.Geometry.Bundle00

@[expose] public section


/-!
Every six consecutive owners include an actual shell supporter when B=15.
This uses the enclosing real shell, not a presumed annular support order.
A point on a supported shell segment is within 2s of its physical owner,
and within 3s of that owner's actual unit-circle switch. Such a switch
occupies a ray cap of half-width at most one radian. Six omitted owner
arcs have total width at least 2π-9*465791/10^6 > 2 radians, a contradiction.

The circle rotation changes only indices and the common angle origin.
No physical center, face witness, or responsibility gap is replaced.
-/
namespace DiskCovering.N27.Lower.Classification.SupportGap
open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius)
open DiskCovering.Geometry.Basic (blend length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Interval DiskCovering.Exact.Certificate Energy.Graph.Exact.CyclicAngleTransport
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators

def cap : ℚ := 465791/1000000
def next (i : Fin 15) : Fin 15 := ⟨(i.val+1)%15, Nat.mod_lt _ (by decide)⟩
def shift (base i : Fin 15) : Fin 15 := ⟨(base.val+i.val)%15,Nat.mod_lt _ (by decide)⟩
def unshift (base i : Fin 15) : Fin 15 := ⟨(i.val+15-base.val)%15,Nat.mod_lt _ (by decide)⟩

def rotation (base : Fin 15) : Energy.Graph.Exact.CyclicAngleTransport.Data 15 where
  reverse := false
  anchor := shift base
  gap := shift base
  inverseGap := unshift base
  base := base
  period := fun i => if 15 ≤ base.val+i.val then 1 else 0

theorem rotation_check : ∀ base : Fin 15, (rotation base).check=true := by native_decide
theorem shift_unshift : ∀ base i : Fin 15, shift base (unshift base i)=i := by decide +kernel

def HitsEverySix {k : ℕ} (u : Fin k → Fin 15) : Prop :=
  ∀ base : Fin 15, ∃ j : Fin k,
    1 ≤ (unshift base (u j)).val ∧ (unshift base (u j)).val ≤ 6

instance {k : ℕ} (u : Fin k → Fin 15) : Decidable (HitsEverySix u) := by
  unfold HitsEverySix
  infer_instance

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def gaps (hc : C.ownerCycle.count=15) (i : Fin 15) : ℝ :=
  C.responsibilityAngle (Residual.CompetitorGeometry.cycleIndex C hc (next i))

def phase (hc : C.ownerCycle.count=15) : ℝ :=
  2*Real.pi*Residual.CompetitorGeometry.phaseTurn C hc

theorem gap_turns (hc : C.ownerCycle.count=15) (i : Fin 15) :
    gaps C hc i = 2*Real.pi*(Residual.CompetitorGeometry.turnsAt C hc (next i).succ-
      Residual.CompetitorGeometry.turnsAt C hc (next i).castSucc) :=
  Residual.CompetitorGeometry.responsibility_eq_turns C hc (next i)

theorem prefix_turns (hc : C.ownerCycle.count=15) (i : Fin 15) :
    anglePrefix (gaps C hc) i =
      2*Real.pi*(Residual.CompetitorGeometry.turnsAt C hc i.succ-
        Residual.CompetitorGeometry.turnsAt C hc 1) := by
  have hgen : ∀ (m : ℕ) (hm : m < 15),
      anglePrefix (gaps C hc) ⟨m, hm⟩ =
        2*Real.pi*(Residual.CompetitorGeometry.turnsAt C hc ⟨m+1, by omega⟩-
          Residual.CompetitorGeometry.turnsAt C hc 1) := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hz : anglePrefix (gaps C hc) ⟨0, hm⟩ = 0 := by
          change (∑ k : Fin 15, if 0 ≤ k.val ∧ k.val < 0 then gaps C hc k else 0) = 0
          simp
        rw [hz]
        simp
    | succ m ih =>
        intro hm
        have hstep : anglePrefix (gaps C hc) ⟨m+1, hm⟩ =
            anglePrefix (gaps C hc) ⟨m, by omega⟩ + gaps C hc ⟨m, by omega⟩ := by
          change (∑ k : Fin 15, if 0 ≤ k.val ∧ k.val < m+1 then gaps C hc k else 0) =
            (∑ k : Fin 15, if 0 ≤ k.val ∧ k.val < m then gaps C hc k else 0) + gaps C hc ⟨m, by omega⟩
          have hsplit :
              (fun k : Fin 15 => if 0 ≤ k.val ∧ k.val < m+1 then gaps C hc k else 0) =
                fun k : Fin 15 =>
                  (if 0 ≤ k.val ∧ k.val < m then gaps C hc k else 0) +
                    (if k = ⟨m, by omega⟩ then gaps C hc ⟨m, by omega⟩ else 0) := by
            funext k
            by_cases hk : k = ⟨m, by omega⟩
            · subst hk
              simp
            · have hne : k.val ≠ m := fun h => hk (Fin.ext h)
              by_cases hlt : k.val < m
              · have hlt1 : k.val < m + 1 := by omega
                simp [hlt, hlt1, hk]
              · have hlt1 : ¬(k.val < m + 1) := by omega
                simp [hlt, hlt1, hk]
          rw [hsplit, Finset.sum_add_distrib]
          simp
        rw [hstep, ih (by omega), gap_turns]
        have hnc : (next ⟨m, by omega⟩).castSucc = ⟨m+1, by omega⟩ := by
          apply Fin.ext; simp [next, Nat.mod_eq_of_lt (by omega : m+1 < 15)]
        have hns : (next ⟨m, by omega⟩).succ = ⟨m+2, by omega⟩ := by
          apply Fin.ext; simp [next, Nat.mod_eq_of_lt (by omega : m+1 < 15)]
        rw [hnc, hns]
        ring
  rcases i with ⟨m, hm⟩
  exact hgen m hm

theorem actual_domain (hc : C.ownerCycle.count=15) : Domain cap (gaps C hc) := by
  constructor
  · intro i
    refine ⟨(C.responsibilityAngle_pos _).le,?_⟩
    have h := C.ownerPhase_step_tight (Residual.CompetitorGeometry.cycleIndex C hc (next i))
    change _ ≤ (cap : ℝ)
    dsimp [gaps,DiskCovering.N27.Lower.Classification.ActualCompetitor.ownerPhase,DiskCovering.N27.Lower.Classification.ActualCompetitor.responsibilityAngle,
      DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc,cap] at h ⊢
    norm_num at ⊢
    linarith
  · have hn : Function.Bijective next := by decide +kernel
    have hs := Equiv.sum_comp (Equiv.ofBijective next hn)
      (fun i => C.responsibilityAngle (Residual.CompetitorGeometry.cycleIndex C hc i))
    have ht := Equiv.sum_comp (finCongr hc.symm) C.responsibilityAngle
    calc
      (∑ i, gaps C hc i) =
          ∑ i, C.responsibilityAngle (Residual.CompetitorGeometry.cycleIndex C hc i) := hs
      _ = ∑ i, C.responsibilityAngle i := by
        simpa only [Residual.CompetitorGeometry.cycleIndex,finCongr_apply] using ht
      _ = 2*Real.pi := C.responsibilityAngle_sum

theorem anchor_circle (hc : C.ownerCycle.count=15) (i : Fin 15) :
    Residual.CompetitorGeometry.anchor C hc i = circle (phase C hc+anglePrefix (gaps C hc) i) := by
  rw [prefix_turns,Residual.CompetitorGeometry.anchor_eq_turn]
  have he : phase C hc+2*Real.pi*(Residual.CompetitorGeometry.turnsAt C hc i.succ-
      Residual.CompetitorGeometry.turnsAt C hc 1) =
      2*Real.pi*Residual.CompetitorGeometry.turnsAt C hc i.succ := by
    dsimp [phase,Residual.CompetitorGeometry.phaseTurn]
    ring
  rw [he]
  rfl

theorem rotated_anchor (hc : C.ownerCycle.count=15) (base i : Fin 15) :
    Residual.CompetitorGeometry.anchor C hc (shift base i) =
      circle (phase C hc+anglePrefix (gaps C hc) base+
        anglePrefix (fun j => gaps C hc (shift base j)) i) := by
  rw [anchor_circle]
  have h := Energy.Graph.Exact.CyclicAngleTransport.circle_transport (rotation base)
    (Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (rotation_check base))
    (gaps C hc) (actual_domain C hc).2 (phase C hc) i
  simpa only [rotation,reflect,Bool.false_eq_true,ite_false,
    Energy.Graph.Exact.CyclicAngleTransport.Data.sign,Rat.cast_one,one_mul] using h

theorem prefix_nonneg {g : Fin 15 → ℝ} (hg : ∀ i, 0 ≤ g i) (i : Fin 15) :
    0 ≤ anglePrefix g i := by
  change 0 ≤ ∑ k : Fin 15, if 0 ≤ k.val ∧ k.val< i.val then g k else 0
  exact Finset.sum_nonneg (fun k _ => by split_ifs <;> first | exact hg k | exact le_refl _)

theorem prefix_mono {g : Fin 15 → ℝ} (hg : ∀ i, 0 ≤ g i)
    {i j : Fin 15} (hij : i.val≤j.val) : anglePrefix g i≤anglePrefix g j := by
  change (∑ k : Fin 15, if 0 ≤ k.val ∧ k.val< i.val then g k else 0) ≤
    ∑ k : Fin 15, if 0 ≤ k.val ∧ k.val<j.val then g k else 0
  apply Finset.sum_le_sum
  intro k _
  by_cases hi : k.val< i.val
  · have hj : k.val<j.val := by omega
    simp [hi,hj]
  · by_cases hj : k.val<j.val
    · simp [hi,hj,hg k]
    · simp [hi,hj]

theorem prefix_le_sum {g : Fin 15 → ℝ} (hg : ∀ i, 0 ≤ g i) (i : Fin 15) :
    anglePrefix g i≤∑ j,g j := by
  change (∑ k : Fin 15, if 0 ≤ k.val ∧ k.val< i.val then g k else 0) ≤ _
  apply Finset.sum_le_sum
  intro k _
  split_ifs <;> first | exact le_refl _ | exact hg k

theorem six_gap_long {g : Fin 15 → ℝ} (hg : Domain cap g) : 2 < anglePrefix g 6 := by
  have hsplit : (∑ i,g i)=anglePrefix g 6+∑ i : Fin 15, if 6≤ i.val then g i else 0 := by
    change (∑ i,g i)=(∑ i : Fin 15, if 0≤ i.val ∧ i.val<6 then g i else 0)+_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val<6 <;> simp [hi,show (6≤ i.val)↔¬i.val<6 by omega]
  have hout : (∑ i : Fin 15, if 6≤ i.val then g i else 0)≤9*(cap : ℝ) := by
    calc
      _ ≤ ∑ i : Fin 15, if 6≤ i.val then (cap : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> first | exact (hg.1 i).2 | exact le_refl _
      _ = _ := by norm_num [Fin.sum_univ_succ]
  rw [hg.2] at hsplit
  have hpi := Real.pi_gt_d20
  norm_num [cap] at hout
  norm_num at hpi
  linarith

theorem sine_one_gate : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian 1 (4/5) 1=true := by native_decide

theorem arcsin_three_upper_le_one : Real.arcsin (3*upperRadius)≤1 := by
  have hs := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ sine_one_gate).1
  apply (Real.arcsin_le_iff_le_sin
    (show 3*upperRadius∈Set.Icc (-1 : ℝ) 1 by
      norm_num [upperRadius,upperRadiusQ])
    (show (1 : ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [Real.pi_gt_three])).2
  norm_num at hs
  norm_num [upperRadius,upperRadiusQ]
  linarith

def actualSupport (hc : C.ownerCycle.count=15)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (j : Fin D.size) : Fin 15 :=
  Fin.cast hc (C.supportCycleIndex D j)

theorem actualSupport_owner (hc : C.ownerCycle.count=15)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (j : Fin D.size) :
    Residual.CompetitorGeometry.owner C hc (actualSupport C hc D j)=D.support j := by
  have he : Residual.CompetitorGeometry.cycleIndex C hc (actualSupport C hc D j)=
      C.supportCycleIndex D j := by apply Fin.ext; rfl
  simpa only [Residual.CompetitorGeometry.owner,he] using C.supportCycleIndex_label D j

/-- Every ray meeting an actual supported shell segment is within one
radian of the real unit-circle switch of that same physical owner. -/
theorem supported_ray_anchor_cap (hc : C.ownerCycle.count=15)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (j : Fin D.size)
    {t s theta angle : ℝ} (ht0 : 0≤t) (ht1 : t≤1) (hs : 0<s)
    (hray : blend t (C.centers (D.vertex j))
      (C.centers (D.vertex (finRotate D.size j)))=vsmul s (unitPoint theta))
    (hangle : Residual.CompetitorGeometry.anchor C hc (actualSupport C hc D j)=circle angle) :
    ∃ k : ℤ, |theta-(angle+(k : ℝ)*(2*Real.pi))|≤1 := by
  let p := blend t (C.centers (D.vertex j))
    (C.centers (D.vertex (finRotate D.size j)))
  let a := Residual.CompetitorGeometry.anchor C hc (actualSupport C hc D j)
  let w := C.faceWitness (D.outsideFace j)
  let o := C.centers (D.support j)
  have rods := C.boundarySupport_three_rods D j
  have hpw : length (vsub p w)≤C.coveringRadius := by
    apply length_le_radius_of_sqDist_le C.radius_nonneg
    exact DiskCovering.N27.Lower.Classification.SupportPrices.blend_in_disk ht0 ht1 rods.2.1 rods.2.2
  have hwo : length (vsub w o)≤C.coveringRadius :=
    length_le_radius_of_sqDist_le C.radius_nonneg rods.1
  have hao : length (vsub a o)≤C.coveringRadius := by
    apply length_le_radius_of_sqDist_le C.radius_nonneg
    have ha := (Residual.CompetitorGeometry.anchor_rods C hc (actualSupport C hc D j)).1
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
      change sqNorm (Residual.CompetitorGeometry.anchor C hc (actualSupport C hc D j))=1
      rw [hangle]
      simpa only [circle,sqNorm] using Real.cos_sq_add_sin_sq angle
    nlinarith [length_sq a,length_nonneg a]
  have hcap := DiskCovering.N27.Lower.Classification.SupportPrices.angle_le_arcsin_of_disk
    (by linarith [upperRadius_pos] : 0≤3*upperRadius)
    (by rw [hanorm]; norm_num [upperRadius,upperRadiusQ] : 3*upperRadius<length a) hdist
  rw [hanorm,div_one] at hcap
  apply DiskCovering.N27.Lower.Classification.SupportPrices.integer_cap_of_ray
    (by rw [hanorm]; norm_num : 0<length a) ?_ hs hray
    (hcap.trans arcsin_three_upper_le_one)
  rw [hanorm]
  exact hangle.trans (by simp [circle,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint])

/-- The support labels of a complete actual shell hit every six-owner
interval. The statement includes all rotations of the original owner cycle. -/
theorem actual_hits_every_six (hc : C.ownerCycle.count=15)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) :
    HitsEverySix (actualSupport C hc D) := by
  intro base
  by_contra hnot
  push Not at hnot
  let g : Fin 15 → ℝ := fun i => gaps C hc (shift base i)
  let origin : ℝ := phase C hc+anglePrefix (gaps C hc) base
  let L : ℝ := anglePrefix g 6
  let theta : ℝ := origin+L/2
  have hg : Domain cap g :=
    (rotation base).domain (Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (rotation_check base))
      (actual_domain C hc)
  have hL : 2<L := six_gap_long hg
  have hunit : sqNorm (unitPoint theta)=1 := by
    simp [unitPoint, DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint, sqNorm]
  obtain ⟨j,t,ht0,ht1,s,hs,hray⟩ := C.actualShell_ray_hit D (unitPoint theta) hunit
  let i : Fin 15 := unshift base (actualSupport C hc D j)
  have hi : i=0 ∨ 7≤ i.val := by
    have h := hnot j
    have hiv := i.isLt
    by_cases hi0 : i.val=0
    · exact Or.inl (Fin.ext hi0)
    · exact Or.inr (by dsimp [i] at *; omega)
  let angle : ℝ := origin+anglePrefix g i+(if i=0 then 2*Real.pi else 0)
  have ha : Residual.CompetitorGeometry.anchor C hc (actualSupport C hc D j)=circle angle := by
    have h := rotated_anchor C hc base i
    rw [show shift base i=actualSupport C hc D j from shift_unshift base _] at h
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
        change (∑ k : Fin 15, if 0≤k.val ∧ k.val<0 then g k else 0)=0
        simp
      have hLupper := prefix_le_sum (fun i => (hg.1 i).1) (6 : Fin 15)
      rw [hg.2] at hLupper
      have ha_eq : angle=origin+2*Real.pi := by
        simp only [angle,hi,ite_true,hz,add_zero]
      rw [ha_eq]
      exact ⟨by linarith,le_rfl⟩
    · have hiz : i≠0 := by intro he; simp [he] at hi
      have hlower := prefix_mono (fun i => (hg.1 i).1)
        (i := (6 : Fin 15)) (j := i) (by omega)
      simp only [angle,hiz,ite_false,add_zero]
      constructor <;> linarith
  have hcapi := supported_ray_anchor_cap C hc D j ht0 ht1 hs hray ha
  exact DiskCovering.N27.Lower.Geometry.PeriodicGap.no_cap (by linarith [Real.pi_pos] : 0<2*Real.pi)
    (by norm_num : (0 : ℝ)≤1) (by simpa only [mul_one] using hL) hangle hcapi

theorem boundary_hits_every_six {k : ℕ} (hB : C.owners.card=15)
    (hk : C.interfaceShell.card=k) : HitsEverySix (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) := by
  intro base
  let hc := DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerCount C hB
  obtain ⟨j,hj⟩ := actual_hits_every_six C hc C.actualBoundary base
  let i := (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C hk).symm j
  refine ⟨i,?_⟩
  have he : DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk i=actualSupport C hc C.actualBoundary j := by
    have hb : DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C hk i=j :=
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C hk).apply_symm_apply j
    apply Fin.ext
    change (C.supportCycleIndex C.actualBoundary (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C hk i)).val=
      (C.supportCycleIndex C.actualBoundary j).val
    rw [hb]
  simpa only [he] using hj

end
end DiskCovering.N27.Lower.Classification.SupportGap
