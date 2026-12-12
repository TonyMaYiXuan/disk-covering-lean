module

public import DiskCovering.N6.Lower.Classification.Path.AngleCap
public import DiskCovering.Energy.Simplex.QuarticSimplex
public import DiskCovering.Energy.Analytic.CosinePolynomial
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Exact transportation of the six lifted gaps to one common simplex.
The angular cap is a parameter. No candidate symmetry or independent
optimization of the different Fourier phases is used. -/

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

namespace DiskCovering.N6.Lower.Classification.Fan.AngleSimplex

open scoped BigOperators
noncomputable section

def gap (θ : Fin 7 → ℝ) (i : Fin 6) : ℝ :=
  θ i.succ - θ i.castSucc

def surplus (cap : ℝ) : ℝ := 6*cap - 2*Real.pi

def coordinates (cap : ℝ) (θ : Fin 7 → ℝ) (i : Fin 6) : ℝ :=
  (cap - gap θ i) / surplus cap

def phaseIndex (ν : Fin 6 → ℤ) : ℝ :=
  ∑ i, (i.val : ℝ) * (ν i : ℝ)

def phaseCenter (ν : Fin 6 → ℤ) : ℝ := phaseIndex ν * Real.pi/3

def suffix (ν : Fin 6 → ℤ) (j : Fin 6) : ℝ :=
  ∑ i, if j.val < i.val then (ν i : ℝ) else 0

def phaseVertex (cap : ℝ) (ν : Fin 6 → ℤ) (j : Fin 6) : ℝ :=
  surplus cap * (phaseIndex ν/6 - suffix ν j)

theorem gap_sum (θ : Fin 7 → ℝ) :
    ∑ i, gap θ i = θ 6 - θ 0 := by
  norm_num [gap, Fin.sum_univ_succ, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  ring

theorem coordinates_nonneg {cap : ℝ} {θ : Fin 7 → ℝ}
    (hcap : 0 < surplus cap) (hgap : ∀ i, gap θ i ≤ cap) :
    ∀ i, 0 ≤ coordinates cap θ i := by
  intro i
  exact div_nonneg (sub_nonneg.mpr (hgap i)) hcap.le

theorem coordinates_sum {cap : ℝ} {θ : Fin 7 → ℝ}
    (hcap : 0 < surplus cap) (hcycle : θ 6 = θ 0 + 2*Real.pi) :
    ∑ i, coordinates cap θ i = 1 := by
  simp only [coordinates, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [gap_sum, hcycle]
  have hn : (∑ _i : Fin 6, cap) - (θ 0+2*Real.pi-θ 0) = surplus cap := by
    simp [surplus]
  rw [hn, div_self hcap.ne']

/-- Prefix sums reconstruct the original angles, retaining their common
initial angle. This identity also shows that the parametrization does not
replace the six gaps by independent phase variables. -/
theorem angle_reconstruction {cap : ℝ} (θ : Fin 7 → ℝ)
    (hcap : 0 < surplus cap) (i : Fin 6) :
    θ i.castSucc - θ 0 = (i.val : ℝ)*cap - surplus cap *
      ∑ j : Fin 6, if j.val < i.val then coordinates cap θ j else 0 := by
  have hd : surplus cap ≠ 0 := hcap.ne'
  fin_cases i <;>
    norm_num [coordinates, gap, Fin.sum_univ_succ, Fin.succ, Fin.castSucc,
      Fin.castAdd, Fin.castLE] <;>
    field_simp [hd] <;> ring

/-- The exact affine phase identity at the regular-hexagon center.
It is valid before removing the common rotation. -/
theorem phase_formula {cap : ℝ} (θ : Fin 7 → ℝ) (ν : Fin 6 → ℤ)
    (hcap : 0 < surplus cap) (hcycle : θ 6 = θ 0+2*Real.pi) :
    Energy.Analytic.CosinePolynomial.phase (fun i => (ν i : ℝ)) (fun i => θ i.castSucc) =
      θ 0*(∑ i, (ν i : ℝ)) + phaseCenter ν +
        ∑ j, coordinates cap θ j * phaseVertex cap ν j := by
  have hd : 6*cap-2*Real.pi ≠ 0 := by simpa [surplus] using hcap.ne'
  have hcancel (x y : ℝ) :
      (cap-x)/(6*cap-2*Real.pi) * ((6*cap-2*Real.pi)*y) = (cap-x)*y := by
    calc
      _ = ((cap-x)/(6*cap-2*Real.pi) * (6*cap-2*Real.pi))*y := by ring
      _ = (cap-x)*y := by rw [div_mul_cancel₀ _ hd]
  simp only [coordinates, phaseVertex, surplus]
  simp_rw [hcancel]
  norm_num [Energy.Analytic.CosinePolynomial.phase, phaseCenter, phaseIndex, phaseVertex,
    suffix, coordinates, gap, surplus, Fin.sum_univ_succ,
    Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.val_mk, Fin.val_ofNat]
  rw [hcycle]
  ring

theorem phase_of_start_zero {cap : ℝ} (θ : Fin 7 → ℝ) (ν : Fin 6 → ℤ)
    (hcap : 0 < surplus cap) (hcycle : θ 6 = θ 0+2*Real.pi)
    (hzero : θ 0 = 0) :
    Energy.Analytic.CosinePolynomial.phase (fun i => (ν i : ℝ)) (fun i => θ i.castSucc) =
      phaseCenter ν + ∑ j, coordinates cap θ j * phaseVertex cap ν j := by
  rw [phase_formula θ ν hcap hcycle, hzero, zero_mul, zero_add]

/-- Every frequency in a distance polynomial has total coefficient zero,
so the same formula can also be used without normalizing the rotation. -/
theorem phase_of_sum_zero {cap : ℝ} (θ : Fin 7 → ℝ) (ν : Fin 6 → ℤ)
    (hcap : 0 < surplus cap) (hcycle : θ 6 = θ 0+2*Real.pi)
    (hν : ∑ i, ν i = 0) :
    Energy.Analytic.CosinePolynomial.phase (fun i => (ν i : ℝ)) (fun i => θ i.castSucc) =
      phaseCenter ν + ∑ j, coordinates cap θ j * phaseVertex cap ν j := by
  have hr : (∑ i, (ν i : ℝ)) = 0 := by exact_mod_cast hν
  rw [phase_formula θ ν hcap hcycle, hr, mul_zero, zero_add]

theorem phase_deviation_bound {cap : ℝ} (θ : Fin 7 → ℝ) (ν : Fin 6 → ℤ)
    (hcap : 0 < surplus cap) (hcycle : θ 6 = θ 0+2*Real.pi)
    (hgap : ∀ i, gap θ i ≤ cap) (R : ℝ)
    (hvertex : ∀ j, |phaseVertex cap ν j| ≤ R) :
    |∑ j, coordinates cap θ j * phaseVertex cap ν j| ≤ R :=
  Energy.Simplex.QuarticSimplex.phase_abs_le (coordinates cap θ) (phaseVertex cap ν)
    (coordinates_nonneg hcap hgap) (coordinates_sum hcap hcycle) R hvertex

def normalized (θ : Fin 7 → ℝ) : Fin 7 → ℝ := fun i => θ i-θ 0

@[simp] theorem normalized_start (θ : Fin 7 → ℝ) : normalized θ 0 = 0 := by
  simp [normalized]

theorem normalized_cycle {θ : Fin 7 → ℝ} (hcycle : θ 6=θ 0+2*Real.pi) :
    normalized θ 6 = normalized θ 0+2*Real.pi := by
  simp [normalized,hcycle]

@[simp] theorem normalized_gap (θ : Fin 7 → ℝ) (i : Fin 6) :
    gap (normalized θ) i = gap θ i := by
  simp only [gap,normalized]
  ring

def segment (θ η : Fin 7 → ℝ) (t : ℝ) : Fin 7 → ℝ :=
  fun i => θ i + t*(η i-θ i)

@[simp] theorem segment_zero (θ η : Fin 7 → ℝ) : segment θ η 0 = θ := by
  funext i
  simp [segment]

@[simp] theorem segment_one (θ η : Fin 7 → ℝ) : segment θ η 1 = η := by
  funext i
  simp [segment]

theorem segment_start {θ η : Fin 7 → ℝ} (hθ : θ 0=0) (hη : η 0=0)
    (t : ℝ) : segment θ η t 0 = 0 := by simp [segment,hθ,hη]

theorem segment_cycle {θ η : Fin 7 → ℝ}
    (hθ : θ 6=θ 0+2*Real.pi) (hη : η 6=η 0+2*Real.pi) (t : ℝ) :
    segment θ η t 6 = segment θ η t 0+2*Real.pi := by
  simp only [segment,hθ,hη]
  ring

theorem segment_gap {θ η : Fin 7 → ℝ} {cap t : ℝ}
    (hθ : ∀ i, gap θ i ≤ cap) (hη : ∀ i, gap η i ≤ cap)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, gap (segment θ η t) i ≤ cap := by
  intro i
  have hid : gap (segment θ η t) i = (1-t)*gap θ i+t*gap η i := by
    simp only [gap,segment]
    ring
  rw [hid]
  have h1 := mul_le_mul_of_nonneg_left (hθ i) (sub_nonneg.mpr ht.2)
  have h2 := mul_le_mul_of_nonneg_left (hη i) ht.1
  nlinarith

theorem actual_surplus_pos : 0 < surplus (59/50 : ℝ) := by
  have hp : Real.pi < (16/5 : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  dsimp [surplus]
  linarith

end
end DiskCovering.N6.Lower.Classification.Fan.AngleSimplex
