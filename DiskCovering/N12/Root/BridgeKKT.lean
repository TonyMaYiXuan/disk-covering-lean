module

public import DiskCovering.N12.Root.BridgeModel
public import DiskCovering.N12.Root.KKTData

@[expose] public section

/-! Forward map from the actual fourteen-variable zero.  The three reduced
stress equations are exact consequences of the original KKT equations.
They force the incidence Jacobian to be singular, without an analytic
stationarity assumption or an assumption of optimality. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Root.RootBridge
noncomputable section

def parameterA (x : Params) : ℝ := x 3/x 0
def parameterB (x : Params) : ℝ := x 2/x 0
def parameterQ (x : Params) : ℝ := x 6*x 1*x 5/x 0
def parameterR (x : Params) : ℝ := 1/x 0

theorem forwardX {x : Params} (hx : KKT x) (hr : x 0 ≠ 0) :
    chartX (parameterA x) (parameterR x) = x 1*x 4/x 0 := by
  have h := kkt_coordinate_relation hx
  dsimp [chartX, parameterA, parameterR]
  field_simp [hr]
  nlinarith only [h]

theorem f1_formula (a b q R : ℝ) :
    f1 a b q R = 4*(3*(chartX a R-R)^2+q^2-3) := by
  dsimp [f1,chartX]
  ring

theorem f2_formula (a b q R : ℝ) :
    f2 a b q R = b^2-(a+2)*b+a^2+a := by dsimp [f2]; ring

theorem f3_formula (a b q R : ℝ) :
    f3 a b q R = 4*((R^2+b^2-1)*(3*(chartX a R)^2+q^2) -
      b*R*(3*(chartX a R)^2-q^2+6*chartX a R*q)) := by
  dsimp [f3,chartX]
  ring

def bracketA (a q R : ℝ) : ℝ := 3*(chartX a R)^2-q^2+6*chartX a R*q
def bracketB (a q R : ℝ) : ℝ := 3*(chartX a R)^2-q^2-2*chartX a R*q

def reducedQ (a b q R Q D : ℝ) : ℝ :=
  2*R*Q*(R*chartX a R-chartT a q R)-D*(2*a-b+1)*chartT a q R
def reducedP (a b q R P D : ℝ) : ℝ :=
  P*(R*bracketA a q R-6*b*chartT a q R)-3*D*(2*b-2-a)*chartT a q R
def reducedT (a b q R P Q : ℝ) : ℝ :=
  2*chartT a q R*Q*q-P*b*bracketB a q R

theorem stationarityCondition_formula (a b q R : ℝ) :
    stationarityCondition a b q R =
      (2*a-b+1)*chartT a q R*q*(R*bracketA a q R-6*b*chartT a q R) -
      3*R*(2*b-2-a)*b*bracketB a q R*(R*chartX a R-chartT a q R) := by
  dsimp [stationarityCondition,chartT,chartX,bracketA,bracketB]
  ring

private theorem identity_f1 (x : Params) (hx : KKT x) :
    -12 * (x 0) ^ 2 + 12 * (x 1) ^ 2 * (x 4) ^ 2 + 4 * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + -24 * (x 1) * (x 4) + 12 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h5
  linear_combination (12 * (x 1) ^ 2)*h0 + (12)*h1 + (4 * (x 1) ^ 2 * (x 5) ^ 2)*h5

private theorem identity_f2 (x : Params) (hx : KKT x) :
    -2 * (x 0) * (x 2) + (x 0) * (x 3) + (x 2) ^ 2 + -1 * (x 2) * (x 3) + (x 3) ^ 2 = 0 := by
  have h4 := hx 4
  norm_num [kktResidual] at h4
  linear_combination (1)*h4

private theorem identity_f3 (x : Params) (hx : KKT x) :
    -12 * (x 0) ^ 2 * (x 1) ^ 2 * (x 4) ^ 2 + -4 * (x 0) ^ 2 * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + 12 * (x 1) ^ 2 * (x 2) ^ 2 * (x 4) ^ 2 + 4 * (x 1) ^ 2 * (x 2) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + -12 * (x 1) ^ 2 * (x 2) * (x 4) ^ 2 + -24 * (x 1) ^ 2 * (x 2) * (x 4) * (x 5) * (x 6) + 4 * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 + 12 * (x 1) ^ 2 * (x 4) ^ 2 + 4 * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 = 0 := by
  have h0 := hx 0
  have h2 := hx 2
  have h5 := hx 5
  norm_num [kktResidual] at h0 h2 h5
  linear_combination (-12 * (x 0) ^ 2 * (x 1) ^ 2 + 12 * (x 1) ^ 2 * (x 2) ^ 2 + 12 * (x 1) ^ 2)*h0 + (12 * (x 1) ^ 2)*h2 + (-4 * (x 0) ^ 2 * (x 1) ^ 2 * (x 5) ^ 2 + 4 * (x 1) ^ 2 * (x 2) ^ 2 * (x 5) ^ 2 + 4 * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 + 4 * (x 1) ^ 2 * (x 5) ^ 2)*h5

private theorem identity_gQ (x : Params) (hx : KKT x) :
    -1 * (x 0) * (x 1) ^ 2 * (x 4) ^ 2 * (x 13) + (-1 / 3) * (x 0) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + (x 1) ^ 2 * (x 2) * (x 4) ^ 2 * (x 13) + (1 / 3) * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + -2 * (x 1) ^ 2 * (x 3) * (x 4) ^ 2 * (x 13) + (-2 / 3) * (x 1) ^ 2 * (x 3) * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + -2 * (x 1) ^ 2 * (x 4) ^ 2 * (x 8) + (-2 / 3) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 * (x 8) + 2 * (x 1) * (x 4) * (x 8) = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h3 := hx 3
  have h5 := hx 5
  have h6 := hx 6
  have h9 := hx 9
  have h10 := hx 10
  have h11 := hx 11
  norm_num [kktResidual] at h0 h1 h3 h5 h6 h9 h10 h11
  linear_combination (-1 * (x 0) * (x 1) ^ 2 * (x 13) + (x 1) ^ 2 * (x 2) * (x 13) + -2 * (x 1) ^ 2 * (x 3) * (x 13) + -2 * (x 1) ^ 2 * (x 8))*h0 + ((x 1) ^ 2 * (x 10))*h1 + ((x 1) ^ 2 * (x 10))*h3 + ((-1 / 3) * (x 0) * (x 1) ^ 2 * (x 5) ^ 2 * (x 13) + (1 / 3) * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 13) + (-2 / 3) * (x 1) ^ 2 * (x 3) * (x 5) ^ 2 * (x 13) + (-2 / 3) * (x 1) ^ 2 * (x 5) ^ 2 * (x 8))*h5 + ((x 1) ^ 2)*h6 + (-1 * (x 1) ^ 2 + (x 1) * (x 4))*h9 + ((x 1))*h10 + ((x 1) ^ 2)*h11

private theorem identity_gP (x : Params) (hx : KKT x) :
    6 * (x 0) * (x 1) ^ 2 * (x 4) ^ 2 * (x 13) + 2 * (x 0) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + -6 * (x 1) ^ 2 * (x 2) * (x 4) ^ 2 * (x 7) + -6 * (x 1) ^ 2 * (x 2) * (x 4) ^ 2 * (x 13) + -2 * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 * (x 7) + -2 * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + 3 * (x 1) ^ 2 * (x 3) * (x 4) ^ 2 * (x 13) + (x 1) ^ 2 * (x 3) * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + 3 * (x 1) ^ 2 * (x 4) ^ 2 * (x 7) + 6 * (x 1) ^ 2 * (x 4) * (x 5) * (x 6) * (x 7) + -1 * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 * (x 7) = 0 := by
  have h0 := hx 0
  have h5 := hx 5
  have h7 := hx 7
  have h8 := hx 8
  norm_num [kktResidual] at h0 h5 h7 h8
  linear_combination (6 * (x 0) * (x 1) ^ 2 * (x 13) + -6 * (x 1) ^ 2 * (x 2) * (x 7) + -6 * (x 1) ^ 2 * (x 2) * (x 13) + 3 * (x 1) ^ 2 * (x 3) * (x 13))*h0 + (2 * (x 0) * (x 1) ^ 2 * (x 5) ^ 2 * (x 13) + -2 * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 7) + -2 * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 13) + (x 1) ^ 2 * (x 3) * (x 5) ^ 2 * (x 13) + -1 * (x 1) ^ 2 * (x 5) ^ 2 * (x 7))*h5 + (3 * (x 1) ^ 2)*h7 + (3 * (x 1) ^ 2)*h8

private theorem identity_gT (x : Params) (hx : KKT x) :
    2 * (x 1) ^ 3 * (x 4) ^ 2 * (x 5) * (x 6) * (x 8) + (2 / 3) * (x 1) ^ 3 * (x 5) ^ 3 * (x 6) ^ 3 * (x 8) + -3 * (x 1) ^ 2 * (x 2) * (x 4) ^ 2 * (x 7) + 2 * (x 1) ^ 2 * (x 2) * (x 4) * (x 5) * (x 6) * (x 7) + (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 * (x 7) = 0 := by
  have h0 := hx 0
  have h5 := hx 5
  have h12 := hx 12
  norm_num [kktResidual] at h0 h5 h12
  linear_combination (2 * (x 1) ^ 3 * (x 5) * (x 6) * (x 8))*h0 + ((2 / 3) * (x 1) ^ 3 * (x 5) ^ 3 * (x 6) * (x 8) + (x 1) ^ 2 * (x 2) * (x 4) ^ 2 * (x 7))*h5 + (2 * (x 1) ^ 2 * (x 6))*h12

theorem forward_f1 {x : Params} (hx : KKT x) (hr : x 0 ≠ 0) :
    f1 (parameterA x) (parameterB x) (parameterQ x) (parameterR x) = 0 := by
  have hid : (x 0)^2*(f1 (parameterA x) (parameterB x) (parameterQ x) (parameterR x)) =
      -12 * (x 0) ^ 2 + 12 * (x 1) ^ 2 * (x 4) ^ 2 + 4 * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + -24 * (x 1) * (x 4) + 12 := by
    rw [f1_formula]
    simp only [forwardX hx hr]
    dsimp [parameterA,parameterB,parameterQ,parameterR]
    field_simp [hr]
    ring
  have hp := identity_f1 x hx
  rw [← hid] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 hr)

theorem forward_f2 {x : Params} (hx : KKT x) (hr : x 0 ≠ 0) :
    f2 (parameterA x) (parameterB x) (parameterQ x) (parameterR x) = 0 := by
  have hid : (x 0)^2*(f2 (parameterA x) (parameterB x) (parameterQ x) (parameterR x)) =
      -2 * (x 0) * (x 2) + (x 0) * (x 3) + (x 2) ^ 2 + -1 * (x 2) * (x 3) + (x 3) ^ 2 := by
    rw [f2_formula]
    dsimp [parameterA,parameterB,parameterQ,parameterR]
    field_simp [hr]
    ring
  have hp := identity_f2 x hx
  rw [← hid] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 hr)

theorem forward_f3 {x : Params} (hx : KKT x) (hr : x 0 ≠ 0) :
    f3 (parameterA x) (parameterB x) (parameterQ x) (parameterR x) = 0 := by
  have hid : (x 0)^4*(f3 (parameterA x) (parameterB x) (parameterQ x) (parameterR x)) =
      -12 * (x 0) ^ 2 * (x 1) ^ 2 * (x 4) ^ 2 + -4 * (x 0) ^ 2 * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + 12 * (x 1) ^ 2 * (x 2) ^ 2 * (x 4) ^ 2 + 4 * (x 1) ^ 2 * (x 2) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + -12 * (x 1) ^ 2 * (x 2) * (x 4) ^ 2 + -24 * (x 1) ^ 2 * (x 2) * (x 4) * (x 5) * (x 6) + 4 * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 + 12 * (x 1) ^ 2 * (x 4) ^ 2 + 4 * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 := by
    rw [f3_formula]
    simp only [forwardX hx hr]
    dsimp [parameterA,parameterB,parameterQ,parameterR]
    field_simp [hr]
    ring
  have hp := identity_f3 x hx
  rw [← hid] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 4 hr)

theorem forward_gQ {x : Params} (hx : KKT x) (hr : x 0 ≠ 0) :
    reducedQ (parameterA x) (parameterB x) (parameterQ x) (parameterR x) (x 8) (x 13) = 0 := by
  have hid : (x 0)^3*(reducedQ (parameterA x) (parameterB x) (parameterQ x) (parameterR x) (x 8) (x 13)) =
      -1 * (x 0) * (x 1) ^ 2 * (x 4) ^ 2 * (x 13) + (-1 / 3) * (x 0) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + (x 1) ^ 2 * (x 2) * (x 4) ^ 2 * (x 13) + (1 / 3) * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + -2 * (x 1) ^ 2 * (x 3) * (x 4) ^ 2 * (x 13) + (-2 / 3) * (x 1) ^ 2 * (x 3) * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + -2 * (x 1) ^ 2 * (x 4) ^ 2 * (x 8) + (-2 / 3) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 * (x 8) + 2 * (x 1) * (x 4) * (x 8) := by
    dsimp [reducedQ,chartT,bracketA,bracketB]
    simp only [forwardX hx hr]
    dsimp [parameterA,parameterB,parameterQ,parameterR]
    field_simp [hr]
    ring
  have hp := identity_gQ x hx
  rw [← hid] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 3 hr)

theorem forward_gP {x : Params} (hx : KKT x) (hr : x 0 ≠ 0) :
    reducedP (parameterA x) (parameterB x) (parameterQ x) (parameterR x) (x 7) (x 13) = 0 := by
  have hid : (x 0)^3*(reducedP (parameterA x) (parameterB x) (parameterQ x) (parameterR x) (x 7) (x 13)) =
      6 * (x 0) * (x 1) ^ 2 * (x 4) ^ 2 * (x 13) + 2 * (x 0) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + -6 * (x 1) ^ 2 * (x 2) * (x 4) ^ 2 * (x 7) + -6 * (x 1) ^ 2 * (x 2) * (x 4) ^ 2 * (x 13) + -2 * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 * (x 7) + -2 * (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + 3 * (x 1) ^ 2 * (x 3) * (x 4) ^ 2 * (x 13) + (x 1) ^ 2 * (x 3) * (x 5) ^ 2 * (x 6) ^ 2 * (x 13) + 3 * (x 1) ^ 2 * (x 4) ^ 2 * (x 7) + 6 * (x 1) ^ 2 * (x 4) * (x 5) * (x 6) * (x 7) + -1 * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 * (x 7) := by
    dsimp [reducedP,chartT,bracketA,bracketB]
    simp only [forwardX hx hr]
    dsimp [parameterA,parameterB,parameterQ,parameterR]
    field_simp [hr]
    ring
  have hp := identity_gP x hx
  rw [← hid] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 3 hr)

theorem forward_gT {x : Params} (hx : KKT x) (hr : x 0 ≠ 0) :
    reducedT (parameterA x) (parameterB x) (parameterQ x) (parameterR x) (x 7) (x 8) = 0 := by
  have hid : (x 0)^3*(reducedT (parameterA x) (parameterB x) (parameterQ x) (parameterR x) (x 7) (x 8)) =
      2 * (x 1) ^ 3 * (x 4) ^ 2 * (x 5) * (x 6) * (x 8) + (2 / 3) * (x 1) ^ 3 * (x 5) ^ 3 * (x 6) ^ 3 * (x 8) + -3 * (x 1) ^ 2 * (x 2) * (x 4) ^ 2 * (x 7) + 2 * (x 1) ^ 2 * (x 2) * (x 4) * (x 5) * (x 6) * (x 7) + (x 1) ^ 2 * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 * (x 7) := by
    dsimp [reducedT,chartT,bracketA,bracketB]
    simp only [forwardX hx hr]
    dsimp [parameterA,parameterB,parameterQ,parameterR]
    field_simp [hr]
    ring
  have hp := identity_gT x hx
  rw [← hid] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 3 hr)

theorem forward_parameters_positive {x : Params} (hb : RootBox x) :
    0 < parameterA x ∧ 0 < parameterB x ∧ 0 < parameterQ x ∧ 0 < parameterR x := by
  have hr := rootBox_positive hb 0
  have ha := rootBox_positive hb 3
  have hv := rootBox_positive hb 2
  have hz := rootBox_positive hb 6
  have hu := rootBox_positive hb 1
  have hs := rootBox_positive hb 5
  dsimp [parameterA,parameterB,parameterQ,parameterR]
  exact ⟨div_pos ha hr,div_pos hv hr,div_pos (mul_pos (mul_pos hz hu) hs) hr,one_div_pos.mpr hr⟩

theorem forward_chartT_positive {x : Params} (hb : RootBox x) :
    0 < chartT (parameterA x) (parameterQ x) (parameterR x) := by
  have hp := forward_parameters_positive hb
  have hx : 0 < chartX (parameterA x) (parameterR x) := by
    dsimp [chartX]
    linarith [hp.1,hp.2.2.2]
  dsimp [chartT]
  nlinarith [sq_pos_of_pos hx,sq_nonneg (parameterQ x)]

theorem reduced_stress_implies_stationarity {a b q R P Q D : ℝ}
    (hgQ : reducedQ a b q R Q D = 0)
    (hgP : reducedP a b q R P D = 0)
    (hgT : reducedT a b q R P Q = 0)
    (hD : D ≠ 0) (hT : chartT a q R ≠ 0) : stationarityCondition a b q R = 0 := by
  have hm : (2*D*chartT a q R)*stationarityCondition a b q R = 0 := by
    rw [stationarityCondition_formula]
    dsimp [reducedQ,reducedP,reducedT] at hgQ hgP hgT
    linear_combination
      -(2*chartT a q R*q*(R*bracketA a q R-6*b*chartT a q R))*hgQ +
      (b*bracketB a q R*(2*R*(R*chartX a R-chartT a q R)))*hgP +
      (2*R*(R*chartX a R-chartT a q R)*(R*bracketA a q R-6*b*chartT a q R))*hgT
  exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hD) hT)

theorem forward_jacobian_zero {x : Params} (hx : KKT x) (hb : RootBox x) :
    jacobian (parameterA x) (parameterB x) (parameterQ x) (parameterR x) = 0 := by
  have hr := (rootBox_positive hb 0).ne'
  have hT := (forward_chartT_positive hb).ne'
  have hc := reduced_stress_implies_stationarity
    (forward_gQ hx hr) (forward_gP hx hr) (forward_gT hx hr)
    (rootBox_positive hb 13).ne' hT
  have hid := jacobian_stationarity_identity
    (parameterA x) (parameterB x) (parameterQ x) (parameterR x)
  rw [hc,forward_f3 hx hr] at hid
  have hm : chartT (parameterA x) (parameterQ x) (parameterR x) *
      jacobian (parameterA x) (parameterB x) (parameterQ x) (parameterR x) = 0 := by
    nlinarith only [hid]
  exact (mul_eq_zero.mp hm).resolve_left hT

end
end DiskCovering.N12.Root.RootBridge
