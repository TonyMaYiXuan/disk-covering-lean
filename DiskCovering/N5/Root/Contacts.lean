module

public import DiskCovering.N5.Root.Polynomial
public import DiskCovering.N5.Root.ContactGeometry
import DiskCovering.N5.Root.ContactPolynomial
import Mathlib.Tactic

@[expose] public section

/-! The recovered double root satisfies the original, unsquared contact
equation. Its branch signs are established on the retained atlas enclosure. -/

namespace DiskCovering.N5.Root

open DiskCovering.N5.Root.Construction

private noncomputable def K (r u : ℝ) : ℝ :=
  (1 + q r u^2 - r^2)*d r u + 2*q r u*cc r*(a u^2 - (r^2 - u^2))

private noncomputable def L (r u : ℝ) : ℝ := 8*q r u*r*a u

private noncomputable def KPartialU (r u : ℝ) : ℝ :=
  4*q r u*d r u - 2*(1 + q r u^2 - r^2) + 4*cc r*(a u^2 - (r^2 - u^2)) +
    2*q r u*cc r*(4*u-2)

private noncomputable def LPartialU (r u : ℝ) : ℝ := 8*r*(2*a u-q r u)

private theorem residual_scaled {r u : ℝ} (hd : d r u ≠ 0)
    (hb : b r u^2 = r^2 - u^2) :
    d r u * Construction.residual r u = K r u - L r u * (b r u * Real.sqrt (1-r^2)) := by
  calc
    _ = (1+q r u^2-r^2)*d r u + 2*q r u*(cc r*(a u^2-b r u^2) -
        (2*r*Real.sqrt (1-r^2))*(2*a u*b r u)) := by
      unfold Construction.residual x3 x2 y2 ss
      field_simp [hd]
      ring
    _ = _ := by
      rw [hb]
      unfold K L
      ring

private theorem squared_contact_identity (r u : ℝ) :
    K r u^2 - L r u^2*(r^2-u^2)*(1-r^2) = 16*r^2*contactPolynomial r u := by
  unfold K L q d cc a contactPolynomial
  ring

private theorem squared_contact_partial_identity (r u : ℝ) :
    2*K r u*KPartialU r u - 2*L r u*LPartialU r u*(r^2-u^2)*(1-r^2) +
      2*u*L r u^2*(1-r^2) = 16*r^2*contactPolynomialPartialU r u := by
  unfold K KPartialU L LPartialU q d cc a contactPolynomialPartialU
  ring

theorem radius_in_branch_box : 0.6093 < radius ∧ radius < 0.6095 := by
  constructor <;> linarith only [radius_isolated.1, radius_isolated.2]

theorem halfChord_in_branch_box : 0.4856 < halfChord ∧ halfChord < 0.4859 := by
  constructor <;> linarith only [halfChord_bounds.1, halfChord_bounds.2]

private theorem actual_radius_box : 0.609 < radius ∧ radius < 0.610 :=
  ⟨(by norm_num : (0.609 : ℝ) < _).trans radius_isolated.1,
    radius_isolated.2.trans (by norm_num)⟩

private theorem actual_halfChord_box : 0.485 < halfChord ∧ halfChord < 0.487 :=
  ⟨(by norm_num : (0.485 : ℝ) < _).trans halfChord_bounds.1,
    halfChord_bounds.2.trans (by norm_num)⟩

private theorem actual_b_sq : b radius halfChord^2 = radius^2 - halfChord^2 := by
  have hu : 0 ≤ halfChord := by linarith [actual_halfChord_box.1]
  have hr : halfChord ≤ radius := by
    linarith [actual_halfChord_box.2, actual_radius_box.1]
  exact Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ hu (hu.trans hr)).mpr hr))

private theorem actual_complementary_sq :
    Real.sqrt (1-radius^2)^2 = 1-radius^2 := by
  have hr : 0 ≤ radius := by linarith [actual_radius_box.1]
  have hr' : radius ≤ 1 := by linarith [actual_radius_box.2]
  have hs := (sq_le_sq₀ hr (by norm_num : (0:ℝ) ≤ 1)).mpr hr'
  exact Real.sq_sqrt (by nlinarith)

private theorem actual_d_pos : 0 < d radius halfChord := by
  unfold d
  nlinarith [actual_halfChord_box.2, sq_nonneg radius]

private theorem actual_L_pos : 0 < L radius halfChord := by
  have hq : 0 < q radius halfChord := by
    unfold q
    linarith [actual_halfChord_box.1, actual_radius_box.1]
  have hr : 0 < radius := by linarith [actual_radius_box.1]
  have ha : 0 < a halfChord := by
    unfold a
    linarith [actual_halfChord_box.2]
  unfold L
  positivity

private theorem actual_K_pos : 0 < K radius halfChord := by
  have hr0 : 0 ≤ radius := by linarith [actual_radius_box.1]
  have hu0 : 0 ≤ halfChord := by linarith [actual_halfChord_box.1]
  have hr := (sq_lt_sq₀ hr0 (by norm_num : (0 : ℝ) ≤ 0.610)).mpr actual_radius_box.2
  have hu := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 0.485) hu0).mpr actual_halfChord_box.1
  have ha0 : 0.513 < a halfChord := by
    unfold a
    linarith [actual_halfChord_box.2]
  have ha := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 0.513) (by linarith)).mpr ha0
  have hq : 0 < q radius halfChord := by
    unfold q
    linarith [actual_halfChord_box.1, actual_radius_box.1]
  have hc : 0 < cc radius := by unfold cc; nlinarith only [hr]
  have hfirst : 0 < 1+q radius halfChord^2-radius^2 := by
    nlinarith only [hr, sq_nonneg (q radius halfChord)]
  have hsecond : 0 < a halfChord^2-(radius^2-halfChord^2) := by nlinarith only [hr, hu, ha]
  unfold K
  have hd := actual_d_pos
  positivity

private theorem actual_b_pos : 0 < b radius halfChord := by
  have hu : 0 ≤ halfChord := by linarith [actual_halfChord_box.1]
  have hr : halfChord < radius := by linarith [actual_halfChord_box.2, actual_radius_box.1]
  exact Real.sqrt_pos.2 (sub_pos.mpr ((sq_lt_sq₀ hu (hu.trans hr.le)).mpr hr))

private theorem actual_complementary_pos : 0 < Real.sqrt (1-radius^2) := by
  have hr0 : 0 ≤ radius := by linarith [actual_radius_box.1]
  have hr1 : radius < 1 := by linarith [actual_radius_box.2]
  apply Real.sqrt_pos.2
  have hs := (sq_lt_sq₀ hr0 (by norm_num : (0 : ℝ) ≤ 1)).mpr hr1
  nlinarith only [hs]

private theorem actual_unsquared_identity :
    K radius halfChord = L radius halfChord * (b radius halfChord * Real.sqrt (1-radius^2)) := by
  have hp := contactPolynomial_zero radius_isRoot
  change contactPolynomial radius halfChord = 0 at hp
  have he := squared_contact_identity radius halfChord
  rw [hp, mul_zero, ← actual_b_sq, ← actual_complementary_sq, sub_eq_zero] at he
  have hs : K radius halfChord^2 =
      (L radius halfChord * (b radius halfChord * Real.sqrt (1-radius^2)))^2 := by
    calc
      _ = _ := he
      _ = _ := by ring
  have hK := actual_K_pos
  have hL := actual_L_pos
  have hb := actual_b_pos
  have hz := actual_complementary_pos
  exact (sq_eq_sq₀ hK.le (by positivity)).mp hs

/-- The left disk passes through the upper-left boundary join. -/
theorem boundary_contact : Construction.residual radius halfChord = 0 := by
  have hd := actual_d_pos.ne'
  have hs := residual_scaled hd actual_b_sq
  rw [actual_unsquared_identity, sub_self] at hs
  exact (mul_eq_zero.mp hs).resolve_left hd

private theorem stationarity_scaled {r u : ℝ} (hd : d r u ≠ 0)
    (hb₀ : b r u ≠ 0) (hb : b r u^2 = r^2 - u^2) :
    d r u * (4*q r u + 4*x3 r u - 2*q r u*y3 r u*(2*(r^2-u)/(b r u*d r u))) =
      2*Construction.residual r u + (KPartialU r u - LPartialU r u*b r u*Real.sqrt (1-r^2) +
        L r u*u*Real.sqrt (1-r^2)/b r u) := by
  set z := Real.sqrt (1-r^2)
  have h :
      (d r u * (4*q r u + 4*x3 r u - 2*q r u*y3 r u*(2*(r^2-u)/(b r u*d r u))) -
        (2*Construction.residual r u + (KPartialU r u - LPartialU r u*b r u*z +
          L r u*u*z/b r u))) * (b r u*d r u) =
        (-4*(-2*b r u*r^4 + 2*b r u*r^3 + 8*b r u*r^2*u - 3*b r u*r^2 -
          b r u*r - 4*b r u*u + 2*b r u + 2*r^2*u*z - 2*r^2*z +
          4*r*u^2*z - 6*r*u*z + 2*r*z)) * (b r u^2 - (r^2-u^2)) := by
    unfold Construction.residual x3 y3 x2 y2 ss KPartialU LPartialU L
    dsimp only [z]
    field_simp [hd, hb₀]
    unfold q d cc a
    ring
  rw [hb, sub_self, mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_ne_zero hb₀ hd))

/-- Stationarity of the contact residual with respect to the half-chord. -/
theorem stationary_contact :
    4*q radius halfChord + 4*x3 radius halfChord -
      2*q radius halfChord*y3 radius halfChord*
        (2*(radius^2-halfChord)/(b radius halfChord*d radius halfChord)) = 0 := by
  let r := radius
  let u := halfChord
  let z := Real.sqrt (1-r^2)
  have hL : 0 < L r u := actual_L_pos
  have hb : 0 < b r u := actual_b_pos
  have hz : 0 < z := actual_complementary_pos
  have hd : 0 < d r u := actual_d_pos
  have he := squared_contact_partial_identity r u
  have hp : contactPolynomialPartialU r u = 0 := contactPolynomialPartialU_zero radius_isRoot
  rw [hp, mul_zero, ← actual_b_sq, ← actual_complementary_sq, actual_unsquared_identity] at he
  have hh : 2*L r u*b r u*z *
      (KPartialU r u - LPartialU r u*b r u*z + L r u*u*z/b r u) = 0 := by
    convert he using 1
    field_simp [hb.ne']
    ring
  have hA := (mul_eq_zero.mp hh).resolve_left (ne_of_gt (by positivity))
  have hs := stationarity_scaled hd.ne' hb.ne' actual_b_sq
  rw [boundary_contact, hA, mul_zero, zero_add] at hs
  exact (mul_eq_zero.mp hs).resolve_left hd.ne'

end DiskCovering.N5.Root
