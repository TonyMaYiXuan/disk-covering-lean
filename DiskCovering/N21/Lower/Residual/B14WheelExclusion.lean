module

public import DiskCovering.N21.Lower.Residual.B14WheelData
meta import DiskCovering.N21.Lower.Residual.B14WheelData
public import DiskCovering.N21.Lower.Residual.B14CommonChecks
meta import DiskCovering.N21.Lower.Residual.B14CommonChecks
public import DiskCovering.N21.Lower.Residual.B14CodecChecks
meta import DiskCovering.N21.Lower.Residual.B14CodecChecks

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.B14WheelExclusion
open Energy.Graph (weightedEnergy)
open Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B14WheelData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem input_shape : sources.size = 12 ∧
    (∀ j : Fin 12, (source j).word.size = 6 ∧ (source j).arcs.size = 14 ∧
      (source j).referenceArcs.size = 14 ∧
      (source j).nodes = 14 + (source j).centers + (source j).faces.size ∧
      (source j).rodCount = 3 * (source j).faces.size +
        2 * ((source j).arcs.toList.filter Option.isSome).length) := by
  native_decide

def rotateOrReflect (flip : Bool) (shift i : Fin 6) : Fin 6 :=
  ⟨(if flip then shift.val + 6 - i.val else shift.val + i.val) % 6,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maps_complete : ∀ g : Fin 6 → Fin 3,
    (∑ i, (g i).val) = 8 →
    ∃ j : Fin 12, ∃ flip : Bool, ∃ shift : Fin 6,
      ∀ i : Fin 6, (source j).word.getD i.val 0 =
        (g (rotateOrReflect flip shift i)).val := by
  native_decide

set_option maxHeartbeats 0 in
theorem payload_checked : payloadCheck = true := by native_decide

set_option maxHeartbeats 0 in
theorem raw_rods_in_range : ∀ (j : Fin 12)
    (k : Fin (rawRods (rawSources.getD j.val {})).size),
    ((rawRods (rawSources.getD j.val {})).getD k.val (0,0)).1 < (source j).nodes ∧
    ((rawRods (rawSources.getD j.val {})).getD k.val (0,0)).2 < (source j).nodes := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem easy_network_check : ∀ j : Fin 9,
    DiskCovering.N21.Lower.Residual.Network.check (networkCertificate (easyActual j)) = true := by native_decide

theorem easy_response_nonneg : ∀ (j : Fin 9) k, 0 ≤ (easy j).response k := by
  intro j k
  unfold B14WheelData.Source.response
  positivity

def easyQuadraticCheck (j : Fin 9) : Bool :=
  let nums := (easy j).responseNumerators
  DiskCovering.N21.Lower.Residual.B14Common.integerCheck (fun k => nums.getD k.val 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem easy_quadratic_check : ∀ j : Fin 9,
    easyQuadraticCheck j = true := by native_decide

def easyCheck (j : Fin 9) : Bool :=
  DiskCovering.N21.Lower.Residual.Network.check (networkCertificate (easyActual j)) &&
    DiskCovering.N21.Lower.Residual.AngleEnergy.checkTaylor (DiskCovering.N21.Lower.Residual.B14Common.angles (easy j).response) &&
      easyQuadraticCheck j

/-- The nine sources reuse the one complete B14 Taylor-shape proof. -/
theorem actual_easy_check (j : Fin 9) :
    easyCheck j = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨easy_network_check j,?_⟩,easy_quadratic_check j⟩
  exact DiskCovering.N21.Lower.Residual.B14Common.taylor_check _ (easy_response_nonneg j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_strong_check : ∀ j : Fin 3,
    DiskCovering.N21.Lower.Residual.WholeArcEnergy.certificateCheck deficitCap
      (makeCertificate (strong j) (strongAngles j)) (witnessOf (strong j)) = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facet_indices_valid : ∀ (j : Fin 3)
    (k : Fin (strong j).facetProducts.size),
    ((strong j).facetProducts.getD k.val (0,0,0)).1 < 28 ∧
    ((strong j).facetProducts.getD k.val (0,0,0)).2.1 < 28 := by
  native_decide

/-- Every stored facet is one of the actual arc inequalities after the
single affine change from arc lengths to deficits. -/
theorem facet_nonneg (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (deficitCap : ℝ))
    (hs : ∑ i, x i = 1) (i : ℕ) :
    0 ≤ ∑ h, x h * (facet i h : ℝ) := by
  have hslack : (0 : ℝ) < (slack : ℝ) := by norm_num [slack,arcCap]
  by_cases hi : i < 14
  · let index : Fin 14 := ⟨i,hi⟩
    have heq : (∑ h, x h * (facet i h : ℝ)) =
        (arcCap : ℝ) - (slack : ℝ) * x index := by
      have hvalue (h : Fin 14) : (facet i h : ℝ) =
          (arcCap : ℝ) - (if h = index then (slack : ℝ) else 0) := by
        by_cases hh : h.val = i
        · rw [ite_eq_left (show h = index from Fin.ext hh)]
          simp only [facet, ite_eq_left hi, ite_eq_left hh, mul_one, Rat.cast_sub]
        · rw [ite_eq_right (show h ≠ index from fun he => hh (congrArg Fin.val he))]
          simp only [facet, ite_eq_left hi, ite_eq_right hh, mul_zero, Rat.cast_sub, Rat.cast_zero]
      simp only [hvalue, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hs, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [heq]
    have hh := hc index
    change x index ≤ ((arcCap / slack : ℚ) : ℝ) at hh
    push_cast at hh
    have hmul := (le_div_iff₀ hslack).mp hh
    nlinarith
  · apply Finset.sum_nonneg
    intro h _
    apply mul_nonneg (hx h)
    simp only [facet,hi,ite_false,Rat.cast_mul]
    apply mul_nonneg hslack.le
    split_ifs <;> norm_num

private theorem easy_sound (s : Source)
    (hnetwork : DiskCovering.N21.Lower.Residual.Network.check (networkCertificate
      (makeCertificate s (DiskCovering.N21.Lower.Residual.B14Common.angles s.response))) = true)
    (hquadratic : DiskCovering.N21.Lower.Residual.B14Common.integerCheck (fun k => s.responseNumerators.getD k.val 0) = true) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (DiskCovering.N21.Lower.Residual.CappedMatrix.cap : ℝ))
    (hs : ∑ i, x i = 1) (z : Fin s.nodes → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (DiskCovering.N21.Lower.Residual.B14Common.U : ℝ))
    (hanchor : ∀ k,
      sqDist (z (s.anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1))
        (z (s.anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14Common.angles s.response) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14Common.angles s.response) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2))
    (hrods : ∀ k, sqDist (z (s.rods k).1) (z (s.rods k).2) ≤ ρ ^ 2) :
    False := by
  have hupper := DiskCovering.N21.Lower.Residual.Network.sound (networkCertificate (makeCertificate s (DiskCovering.N21.Lower.Residual.B14Common.angles s.response))) hnetwork
    z (ρ ^ 2) hrods
  have hlower := DiskCovering.N21.Lower.Residual.B14Common.integerCheck_sound
    (fun k => s.responseNumerators.getD k.val 0) hquadratic x hx hc hs
  have heq : Energy.Graph.networkEnergy (DiskCovering.N21.Lower.Residual.Network.castMat (networkCertificate (makeCertificate s (DiskCovering.N21.Lower.Residual.B14Common.angles s.response))).lower) z =
      weightedEnergy DiskCovering.N21.Lower.Residual.B14Common.pairs (fun k => (s.response k : ℝ))
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14Common.angles s.response) x) := by
    change Energy.Graph.networkEnergy
      (DiskCovering.N21.Lower.Residual.Network.castMat (DiskCovering.N21.Lower.Residual.Network.edgeMatrix (anchorPairs (makeCertificate s (DiskCovering.N21.Lower.Residual.B14Common.angles s.response)))
        s.response)) z = _
    rw [DiskCovering.N21.Lower.Residual.Network.edgeMatrix_cast, Energy.Graph.networkEnergy_edgeNetwork]
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro k _
    rw [show (anchorPairs (makeCertificate s (DiskCovering.N21.Lower.Residual.B14Common.angles s.response)) k).1 =
      s.anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1 from rfl,
      show (anchorPairs (makeCertificate s (DiskCovering.N21.Lower.Residual.B14Common.angles s.response)) k).2 =
        s.anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2 from rfl, hanchor k]
  rw [heq] at hupper
  have he := hlower.trans_le hupper
  have hsquare : ρ ^ 2 ≤ ((DiskCovering.N21.Lower.Residual.B14Common.U ^ 2 : ℚ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ hρ hsmall 2
  exact (not_lt_of_ge hsquare) he

theorem easy_not_realizable (j : Fin 9) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (DiskCovering.N21.Lower.Residual.CappedMatrix.cap : ℝ))
    (hs : ∑ i, x i = 1) (z : Fin (easy j).nodes → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (DiskCovering.N21.Lower.Residual.B14Common.U : ℝ))
    (hanchor : ∀ k,
      sqDist (z ((easy j).anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1))
        (z ((easy j).anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14Common.angles (easy j).response) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14Common.angles (easy j).response) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2))
    (hrods : ∀ k, sqDist (z ((easy j).rods k).1) (z ((easy j).rods k).2) ≤ ρ ^ 2) :
    False :=
  easy_sound (easy j) (easy_network_check j) (easy_quadratic_check j)
    x hx hc hs z ρ hρ hsmall hanchor hrods

private theorem strong_sound (s : Source) (angles : DiskCovering.N21.Lower.Residual.AngleEnergy.Data 14 14 91)
    (hcheck : DiskCovering.N21.Lower.Residual.WholeArcEnergy.certificateCheck deficitCap
      (makeCertificate s angles) (witnessOf s) = true)
    (htarget : angles.target = DiskCovering.N21.Lower.Residual.B14Common.U ^ 2)
    (x : Fin 14 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (deficitCap : ℝ))
    (hs : ∑ i, x i = 1)
    (z : Fin s.nodes → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (DiskCovering.N21.Lower.Residual.B14Common.U : ℝ))
    (hanchor : ∀ k,
      sqDist (z (s.anchor (angles.pairs k).1)) (z (s.anchor (angles.pairs k).2)) =
        sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point angles x (angles.pairs k).1)
          (DiskCovering.N21.Lower.Residual.AngleEnergy.point angles x (angles.pairs k).2))
    (hrods : ∀ k, sqDist (z (s.rods k).1) (z (s.rods k).2) ≤ ρ ^ 2) :
    False := by
  have hl (k : Fin s.facetProducts.size) : 0 ≤ ∑ i, x i * ((witnessOf s).left k i : ℝ) :=
    facet_nonneg x hx hc hs (s.facetProducts.getD k.val (0, 0, 0)).1
  have hr (k : Fin s.facetProducts.size) : 0 ≤ ∑ i, x i * ((witnessOf s).right k i : ℝ) :=
    facet_nonneg x hx hc hs (s.facetProducts.getD k.val (0, 0, 0)).2.1
  have he := DiskCovering.N21.Lower.Residual.WholeArcEnergy.certificate_sound deficitCap (makeCertificate s angles) (witnessOf s)
    hcheck x hx hc hs hl hr z (ρ ^ 2) hanchor hrods
  change (angles.target : ℝ) < ρ ^ 2 at he
  rw [htarget, Rat.cast_pow] at he
  exact (not_lt_of_ge (pow_le_pow_left₀ hρ hsmall 2)) he

private theorem strong_target (j : Fin 3) :
    (strongAngles j).target = DiskCovering.N21.Lower.Residual.B14Common.U ^ 2 := rfl

theorem strong_not_realizable (j : Fin 3) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (deficitCap : ℝ))
    (hs : ∑ i, x i = 1) (z : Fin (strong j).nodes → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (DiskCovering.N21.Lower.Residual.B14Common.U : ℝ))
    (hanchor : ∀ k,
      sqDist (z ((strong j).anchor ((strongAngles j).pairs k).1))
        (z ((strong j).anchor ((strongAngles j).pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point (strongAngles j) x ((strongAngles j).pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (strongAngles j) x ((strongAngles j).pairs k).2))
    (hrods : ∀ k, sqDist (z ((strong j).rods k).1) (z ((strong j).rods k).2) ≤ ρ ^ 2) :
    False :=
  strong_sound (strong j) (strongAngles j) (actual_strong_check j) (strong_target j)
    x hx hc hs z ρ hρ hsmall hanchor hrods

end DiskCovering.N21.Lower.Residual.B14WheelExclusion
