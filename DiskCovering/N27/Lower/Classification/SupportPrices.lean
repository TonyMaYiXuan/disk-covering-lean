module

public import DiskCovering.N27.Lower.Classification.PhysicalSupports
public import DiskCovering.N27.Lower.Classification.PhysicalPrices
public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
public import DiskCovering.Geometry.FiniteComplex.FiniteIntervalCover

@[expose] public section

/-!
# Actual-owner pointwise support prices

The original scaled radius o=|c|/U is replaced by the identical unscaled
coordinate d=|c|. Thus q=asin(U/(d-U)), g=asin(2U/d), and the complete
boundary half-footprint is acos((1+d²-U²)/(2d)). The 512 closed cells cover
the entire interval [1-U,1]. The actual responsibility half-arc is proved
to lie below that footprint from its two actual endpoints.

The final charge uses one entry per physical owner, including owners whose
supporting edges are nonconsecutive. Global direction coverage is supplied
separately by the actual enclosing shell; it is not asserted by a scalar
certificate or multiplied by the number of repeated edges.
-/
namespace DiskCovering.N27.Classification
namespace SupportPrices

open SupportPriceData RelativeBoundaryAngle CircleArcConvexity
open scoped BigOperators
noncomputable section

theorem sqDist_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

/-- A genuine disk away from the origin occupies one cap centered on the
direction of its own center. This is a common cap, not a sum of endpoint
or pairwise angular diameters. -/
theorem angle_le_arcsin_of_disk {p c : Point} {r : ℝ}
    (hr : 0 ≤ r) (hc : r < length c) (hp : sqDist p c ≤ r^2) :
    VectorAngle.angle c p ≤ Real.arcsin (r/length c) := by
  let θ := VectorAngle.angle c p
  have hc0 : 0 < length c := hr.trans_lt hc
  have hsmall : r^2 < (length c)^2 := by nlinarith [length_nonneg c]
  have hdistance : sqDist p c = (length p)^2+(length c)^2-2*dot c p := by
    rw [length_sq,length_sq,sqDist_eq,dot_comm p c]
  have hdot : 0 < dot c p := by nlinarith [sq_nonneg (length p)]
  have hgram := VectorAngle.gram c p
  have hcos : 0 < Real.cos θ := by
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (length_nonneg c) (length_nonneg p)) hn
    change length c*length p*Real.cos (VectorAngle.angle c p) ≤ 0 at hm
    rw [← hgram] at hm
    linarith
  have hθ := VectorAngle.angle_mem_Icc c p
  have hhalf : θ ≤ Real.pi/2 := by
    by_contra! hn
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi/2) hθ.2 hn
    rw [Real.cos_pi_div_two] at h
    linarith
  have hcircle := congrArg (fun x : ℝ => (length c)^2*x)
    (Real.sin_sq_add_cos_sq θ)
  have hid : sqDist p c =
      (length p-length c*Real.cos θ)^2+(length c*Real.sin θ)^2 := by
    change dot c p = length c*length p*Real.cos θ at hgram
    nlinarith [hdistance,hgram,hcircle]
  have hsin0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hsinR : length c*Real.sin θ ≤ r := by
    have hn := mul_nonneg hc0.le hsin0
    nlinarith [hid,sq_nonneg (length p-length c*Real.cos θ)]
  have hsin : Real.sin θ ≤ r/length c :=
    (le_div_iff₀ hc0).2 (by nlinarith)
  have h := Real.arcsin_le_arcsin hsin
  rw [Real.arcsin_sin (by linarith [hθ.1,Real.pi_pos]) hhalf] at h
  exact h

theorem blend_in_disk {p q w : Point} {r t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : sqDist w p ≤ r^2) (hq : sqDist w q ≤ r^2) :
    sqDist (blend t p q) w ≤ r^2 := by
  have hid : sqDist (blend t p q) w =
      t*sqDist w p+(1-t)*sqDist w q-t*(1-t)*sqDist p q := by
    unfold sqDist blend
    ring
  have h0 := mul_le_mul_of_nonneg_left hp ht0
  have h1 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1-t by linarith)
  have h2 := mul_nonneg (mul_nonneg ht0 (show 0 ≤ 1-t by linarith))
    (sqNorm_nonneg (vsub p q))
  change 0 ≤ t*(1-t)*sqDist p q at h2
  nlinarith

/-- Equality of the real cosines supplies an actual integer full-turn
translation. The two sine factors retain both possible signs. -/
theorem exists_integer_shift_of_cos {δ η : ℝ} (hη : 0 ≤ η)
    (hcos : Real.cos δ = Real.cos η) :
    ∃ k : ℤ, |δ-(k : ℝ)*(2*Real.pi)| = η := by
  have hδ : δ = (δ+η)/2+(δ-η)/2 := by ring
  have hη' : η = (δ+η)/2-(δ-η)/2 := by ring
  have hc : Real.cos ((δ+η)/2+(δ-η)/2) =
      Real.cos ((δ+η)/2-(δ-η)/2) := by simpa only [← hδ,← hη'] using hcos
  rw [Real.cos_add,Real.cos_sub] at hc
  have hp : Real.sin ((δ-η)/2)*Real.sin ((δ+η)/2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with hm | hp
  · obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hm
    refine ⟨k,?_⟩
    have he : δ-(k : ℝ)*(2*Real.pi) = η := by linarith
    rw [he,abs_of_nonneg hη]
  · obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hp
    refine ⟨k,?_⟩
    have he : δ-(k : ℝ)*(2*Real.pi) = -η := by linarith
    rw [he,abs_neg,abs_of_nonneg hη]

/-- A common actual angular cap becomes a cap in one common real angle
coordinate, allowing an integer full-turn translation for each tested ray. -/
theorem integer_cap_of_ray {c p : Point} {φ θ s b : ℝ}
    (hc : 0 < length c)
    (hcphase : c = PolarChordDistance.polarPoint (length c) φ)
    (hs : 0 < s) (hpray : p = vsmul s (unitPoint θ))
    (hcap : VectorAngle.angle c p ≤ b) :
    ∃ k : ℤ, |θ-(φ+(k : ℝ)*(2*Real.pi))| ≤ b := by
  have hp : p = PolarChordDistance.polarPoint s θ := by
    rw [hpray]
    apply Prod.ext <;> simp [vsmul,unitPoint,PolarChordDistance.polarPoint]
  have hlength : length p = s := by
    have hn : sqNorm p = s^2 := by
      rw [hp,PolarChordDistance.sqNorm_polarPoint]
    nlinarith [length_sq p,length_nonneg p]
  have hd : dot c p = length c*s*Real.cos (θ-φ) := by
    calc
      _ = dot (PolarChordDistance.polarPoint (length c) φ)
          (PolarChordDistance.polarPoint s θ) := congrArg₂ dot hcphase hp
      _ = _ := PolarChordDistance.dot_polarPoint _ _ _ _
  have hg := VectorAngle.gram c p
  rw [hlength] at hg
  have hcos : Real.cos (θ-φ) = Real.cos (VectorAngle.angle c p) :=
    mul_left_cancel₀ (mul_ne_zero (ne_of_gt hc) (ne_of_gt hs)) (hd.symm.trans hg)
  obtain ⟨k,hk⟩ := exists_integer_shift_of_cos (VectorAngle.angle_mem_Icc c p).1 hcos
  refine ⟨k,?_⟩
  calc
    _ = |(θ-φ)-(k : ℝ)*(2*Real.pi)| := by congr 1 ; ring
    _ = VectorAngle.angle c p := hk
    _ ≤ b := hcap

end
end SupportPrices

namespace ActualCompetitor

open UnitDiskVoronoi RelativeBoundaryAngle SupportPrices
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- Every point of an actual supported shell segment lies in the actual
face-witness disk. The witness and the third owner retain their identities. -/
theorem supportSegment_in_witness_disk (i : Fin C.boundaryCycleOfBlock.length)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sqDist (blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
      (C.centers (C.boundaryCycleOfBlock.vertex
        (finRotate C.boundaryCycleOfBlock.length i))))
      (C.cycleSupportWitness i) ≤ C.coveringRadius^2 := by
  have h := C.cycleSupport_three_rods i
  exact SupportPrices.blend_in_disk ht0 ht1 h.1 h.2.1

theorem cycleSupportWitness_radial_lower (i : Fin C.boundaryCycleOfBlock.length) :
    C.ownerRadial (C.cycleSupportOwner i)-upperRadius ≤
      length (C.cycleSupportWitness i) := by
  have hrod := (C.cycleSupport_three_rods i).2.2
  have hlength := TwoLayerBoundaryCount.length_le_radius_of_sqDist_le
    C.radius_nonneg hrod
  have htriangle := length_vsub_triangle
    (C.centers (C.ownerEnumeration (C.cycleSupportOwner i)))
    (C.cycleSupportWitness i) (0,0)
  rw [TwoLayerBoundaryCount.length_vsub_zero,
    TwoLayerBoundaryCount.length_vsub_zero,
    length_vsub_swap (C.centers (C.ownerEnumeration (C.cycleSupportOwner i)))
      (C.cycleSupportWitness i)] at htriangle
  change C.ownerRadial (C.cycleSupportOwner i) ≤
    length (vsub (C.cycleSupportWitness i)
      (C.centers (C.ownerEnumeration (C.cycleSupportOwner i))))+
      length (C.cycleSupportWitness i) at htriangle
  linarith [C.below_upper]

/-- The single-edge cap is centered at its actual face witness. -/
theorem supportSegment_single_cap (i : Fin C.boundaryCycleOfBlock.length)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    VectorAngle.angle (C.cycleSupportWitness i)
      (blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
        (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i)))) ≤
      C.singleSupportCapacity (C.cycleSupportOwner i) := by
  have hd := (C.ownerRadial_mem (C.cycleSupportOwner i)).1
  have hw := C.cycleSupportWitness_radial_lower i
  have hden : 0 < C.ownerRadial (C.cycleSupportOwner i)-upperRadius := by
    linarith [upperRadius_lt_quarter]
  have hfar : upperRadius < length (C.cycleSupportWitness i) := by
    linarith [upperRadius_lt_quarter]
  have hrad : C.coveringRadius^2 ≤ upperRadius^2 := by
    nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]
  have h := SupportPrices.angle_le_arcsin_of_disk upperRadius_pos.le hfar
    ((C.supportSegment_in_witness_disk i ht0 ht1).trans hrad)
  apply h.trans
  apply Real.arcsin_le_arcsin
  apply (div_le_div_iff₀ (upperRadius_pos.trans hfar) hden).2
  nlinarith [upperRadius_pos]

/-- All segments assigned to one physical owner lie in this SAME angular
cap about that owner. Repeated or nonadjacent occurrences create no copies. -/
theorem supportSegment_multiple_cap (i : Fin C.boundaryCycleOfBlock.length)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    VectorAngle.angle (C.centers (C.ownerEnumeration (C.cycleSupportOwner i)))
      (blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
        (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i)))) ≤
      C.multipleSupportCapacity (C.cycleSupportOwner i) := by
  have hp := C.supportSegment_in_witness_disk i ht0 ht1
  have ho := (C.cycleSupport_three_rods i).2.2
  rw [SupportPrices.sqDist_swap] at ho
  have hdist := TwoDiskFiveCycle.same_disk_sqDist_le hp ho
  have hrad : 4*C.coveringRadius^2 ≤ (2*upperRadius)^2 := by
    nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]
  have hfar : 2*upperRadius < C.ownerRadial (C.cycleSupportOwner i) := by
    have h := (C.ownerRadial_mem (C.cycleSupportOwner i)).1
    linarith [upperRadius_lt_quarter]
  exact SupportPrices.angle_le_arcsin_of_disk (by linarith [upperRadius_pos]) hfar
    (hdist.trans hrad)

theorem singleSupport_price (o : Fin C.owners.card) :
    C.singleSupportCapacity o+(4/5)*C.ownerHalfAngle o < 107/200 := by
  have hp := SupportPrices.single_price (C.ownerRadial_mem o)
  have hb := C.ownerHalfAngle_le_footprint o
  dsimp [singleSupportCapacity]
  linarith

theorem multipleSupport_price (o : Fin C.owners.card) :
    C.multipleSupportCapacity o+(4/5)*C.ownerHalfAngle o < 73/100 := by
  have hp := SupportPrices.multiple_price (C.ownerRadial_mem o)
  have hb := C.ownerHalfAngle_le_footprint o
  dsimp [multipleSupportCapacity]
  linarith

/-- A single slot for each original owner label. The multi-edge branch
uses one common disk of radius 2U about that owner, not a sum of edge caps. -/
def physicalSupportCharge (o : Fin C.owners.card) : ℝ :=
  if SupportAccounting.multiplicity C.cycleSupportOwner o = 1 then
    C.singleSupportCapacity o else C.multipleSupportCapacity o

theorem physicalSupport_single_price (o : Fin C.owners.card)
    (ho : SupportAccounting.multiplicity C.cycleSupportOwner o = 1) :
    C.physicalSupportCharge o+(4/5)*C.ownerHalfAngle o < 107/200 := by
  simpa only [physicalSupportCharge,ho,ite_true] using C.singleSupport_price o

theorem physicalSupport_multiple_price (o : Fin C.owners.card)
    (ho : 2 ≤ SupportAccounting.multiplicity C.cycleSupportOwner o) :
    C.physicalSupportCharge o+(4/5)*C.ownerHalfAngle o < 73/100 := by
  have hn : SupportAccounting.multiplicity C.cycleSupportOwner o ≠ 1 := by omega
  simpa only [physicalSupportCharge,hn,ite_false] using C.multipleSupport_price o

theorem supportOwner_used (i : Fin C.boundaryCycleOfBlock.length) :
    C.cycleSupportOwner i ∈ SupportAccounting.used C.cycleSupportOwner :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩

theorem supportRepresentative_exists (o : Fin C.owners.card)
    (ho : o ∈ SupportAccounting.used C.cycleSupportOwner) :
    ∃ i : Fin C.boundaryCycleOfBlock.length, C.cycleSupportOwner i = o := by
  obtain ⟨i,_hi,hio⟩ := Finset.mem_image.mp ho
  exact ⟨i,hio⟩

def supportRepresentative (o : Fin C.owners.card)
    (ho : o ∈ SupportAccounting.used C.cycleSupportOwner) :
    Fin C.boundaryCycleOfBlock.length :=
  (C.supportRepresentative_exists o ho).choose

theorem supportRepresentative_owner (o : Fin C.owners.card)
    (ho : o ∈ SupportAccounting.used C.cycleSupportOwner) :
    C.cycleSupportOwner (C.supportRepresentative o ho) = o :=
  (C.supportRepresentative_exists o ho).choose_spec

theorem supportRepresentative_unique (o : Fin C.owners.card)
    (ho : o ∈ SupportAccounting.used C.cycleSupportOwner)
    (hm : SupportAccounting.multiplicity C.cycleSupportOwner o = 1)
    (i : Fin C.boundaryCycleOfBlock.length) (hi : C.cycleSupportOwner i = o) :
    i = C.supportRepresentative o ho := by
  have hf : (Finset.univ.filter fun j => C.cycleSupportOwner j = o).card = 1 := hm
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hf
  have hi' : i ∈ ({j} : Finset (Fin C.boundaryCycleOfBlock.length)) := by
    rw [← hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  have hj' : C.supportRepresentative o ho ∈
      ({j} : Finset (Fin C.boundaryCycleOfBlock.length)) := by
    rw [← hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.supportRepresentative_owner o ho⟩
  exact (Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hj').symm

/-- One cap center per physical owner: the unique supporting witness for
a single support, or the physical owner itself for all repeated supports. -/
def physicalCapCenter (o : Fin C.owners.card) : Point :=
  if ho : o ∈ SupportAccounting.used C.cycleSupportOwner then
    if SupportAccounting.multiplicity C.cycleSupportOwner o = 1 then
      C.cycleSupportWitness (C.supportRepresentative o ho)
    else C.centers (C.ownerEnumeration o)
  else C.centers (C.ownerEnumeration o)

theorem physicalCapCenter_pos (o : Fin C.owners.card) :
    0 < length (C.physicalCapCenter o) := by
  have hoPos : 0 < length (C.centers (C.ownerEnumeration o)) := by
    have h := (C.ownerRadial_mem o).1
    change 1-upperRadius ≤ length (C.centers (C.ownerEnumeration o)) at h
    linarith [upperRadius_lt_one]
  unfold physicalCapCenter
  split_ifs with ho hm
  · have h := C.cycleSupportWitness_radial_lower (C.supportRepresentative o ho)
    rw [C.supportRepresentative_owner] at h
    have hd := (C.ownerRadial_mem o).1
    linarith [upperRadius_lt_quarter]
  · exact hoPos
  · exact hoPos

def physicalCapPhase (o : Fin C.owners.card) : ℝ :=
  (FiniteSectorPacking.exists_phase (C.physicalCapCenter_pos o)).choose

theorem physicalCapPhase_mem (o : Fin C.owners.card) :
    C.physicalCapPhase o ∈ Set.Ico (0 : ℝ) (2*Real.pi) :=
  (FiniteSectorPacking.exists_phase (C.physicalCapCenter_pos o)).choose_spec.1

theorem physicalCapPhase_represents (o : Fin C.owners.card) :
    C.physicalCapCenter o = PolarChordDistance.polarPoint
      (length (C.physicalCapCenter o)) (C.physicalCapPhase o) :=
  (FiniteSectorPacking.exists_phase (C.physicalCapCenter_pos o)).choose_spec.2

theorem physicalSupportCharge_mem (o : Fin C.owners.card) :
    0 ≤ C.physicalSupportCharge o ∧ C.physicalSupportCharge o ≤ Real.pi := by
  have hd := (C.ownerRadial_mem o).1
  have hd0 : 0 < C.ownerRadial o := by linarith [upperRadius_lt_one]
  have hden : 0 < C.ownerRadial o-upperRadius := by linarith [upperRadius_lt_quarter]
  unfold physicalSupportCharge
  split_ifs
  · change 0 ≤ Real.arcsin (upperRadius/(C.ownerRadial o-upperRadius)) ∧
      Real.arcsin (upperRadius/(C.ownerRadial o-upperRadius)) ≤ Real.pi
    exact ⟨Real.arcsin_nonneg.mpr (div_nonneg upperRadius_pos.le hden.le),
      (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩
  · change 0 ≤ Real.arcsin (2*upperRadius/C.ownerRadial o) ∧
      Real.arcsin (2*upperRadius/C.ownerRadial o) ≤ Real.pi
    exact ⟨Real.arcsin_nonneg.mpr (div_nonneg (by linarith [upperRadius_pos]) hd0.le),
      (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩

theorem supportSegment_physical_cap (i : Fin C.boundaryCycleOfBlock.length)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    VectorAngle.angle (C.physicalCapCenter (C.cycleSupportOwner i))
      (blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
        (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i)))) ≤
      C.physicalSupportCharge (C.cycleSupportOwner i) := by
  have ho := C.supportOwner_used i
  by_cases hm : SupportAccounting.multiplicity C.cycleSupportOwner (C.cycleSupportOwner i) = 1
  · have he := C.supportRepresentative_unique (C.cycleSupportOwner i) ho hm i rfl
    simp only [physicalCapCenter,dite_eq_left ho,hm,ite_true,physicalSupportCharge]
    rw [← he]
    exact C.supportSegment_single_cap i ht0 ht1
  · simpa only [physicalCapCenter,dite_eq_left ho,hm,ite_false,physicalSupportCharge] using
      C.supportSegment_multiple_cap i ht0 ht1

/-- The single common direction coordinate and finite circle-cover theorem
sum the actual physical caps once. The input here is an actual shell-ray
intersection; no angular budget or winding equality is assumed. -/
theorem physical_direction_budget_of_shell_rays
    (hrays : ∀ u : Point, sqNorm u = 1 →
      ∃ i : Fin C.boundaryCycleOfBlock.length, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∃ s : ℝ, 0 < s ∧
        blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
          (C.centers (C.boundaryCycleOfBlock.vertex
            (finRotate C.boundaryCycleOfBlock.length i))) = vsmul s u) :
    Real.pi ≤ ∑ o ∈ SupportAccounting.used C.cycleSupportOwner,
      C.physicalSupportCharge o := by
  apply FiniteIntervalCover.pi_le_sum_of_circle_cover
    (SupportAccounting.used C.cycleSupportOwner) C.physicalCapPhase C.physicalSupportCharge
  · intro o _ho
    exact ⟨(C.physicalCapPhase_mem o).1,(C.physicalCapPhase_mem o).2.le⟩
  · intro o _ho
    exact C.physicalSupportCharge_mem o
  · intro θ _hθ0 _hθ1
    obtain ⟨i,t,ht0,ht1,s,hs,hpoint⟩ := hrays (unitPoint θ) (unitPoint_sqNorm θ)
    obtain ⟨k,hk⟩ := SupportPrices.integer_cap_of_ray
      (C.physicalCapCenter_pos (C.cycleSupportOwner i))
      (C.physicalCapPhase_represents (C.cycleSupportOwner i)) hs hpoint
      (C.supportSegment_physical_cap i ht0 ht1)
    exact ⟨C.cycleSupportOwner i,C.supportOwner_used i,k,hk⟩

/-- Only the actual shell's direction-cover theorem remains at this
interface. The two pointwise prices are now proved from the actual cover. -/
theorem interfaceShell_ge_nine_of_physical_directions (hB : C.owners.card ≤ 15)
    (hcover : Real.pi ≤ ∑ o ∈ SupportAccounting.used C.cycleSupportOwner,
      C.physicalSupportCharge o) : 9 ≤ C.interfaceShell.card := by
  apply C.interfaceShell_ge_nine_of_direction_prices hB C.physicalSupportCharge hcover
  · intro o _ho hm
    exact C.physicalSupport_single_price o hm
  · intro o _ho hm
    exact C.physicalSupport_multiple_price o hm

theorem interfaceShell_ge_nine_of_shell_rays (hB : C.owners.card ≤ 15)
    (hrays : ∀ u : Point, sqNorm u = 1 →
      ∃ i : Fin C.boundaryCycleOfBlock.length, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∃ s : ℝ, 0 < s ∧
        blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
          (C.centers (C.boundaryCycleOfBlock.vertex
            (finRotate C.boundaryCycleOfBlock.length i))) = vsmul s u) :
    9 ≤ C.interfaceShell.card :=
  C.interfaceShell_ge_nine_of_physical_directions hB
    (C.physical_direction_budget_of_shell_rays hrays)

end
end ActualCompetitor








end DiskCovering.N27.Classification
