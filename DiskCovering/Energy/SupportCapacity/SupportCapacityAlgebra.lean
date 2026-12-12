module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic

@[expose] public section

/-! Radius-independent algebra for the five support-circle capacities.
The radial comparison is proved by a positive polynomial identity on the
entire parameter region, without numerical samples or graph data. -/
namespace DiskCovering.Energy.SupportCapacity

inductive BasicKind where
  | F | C | G | D | H
  deriving DecidableEq,Repr

def BasicKind.shift : BasicKind → ℕ
  | .F => 1 | .C => 1 | .G => 0 | .D => 0 | .H => 2

def BasicKind.span : BasicKind → ℕ
  | .F => 1 | .C => 2 | .G => 2 | .D => 1 | .H => 1

noncomputable section

theorem nonneg_eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2=y^2) : x=y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact h
  · linarith

theorem nonneg_le_of_sq_le {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra hn
  have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) (show 0 < x+y by linarith)
  nlinarith

theorem nonneg_lt_of_sq_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 < y^2) : x < y := by
  by_contra hn
  have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (show 0 ≤ x+y by linarith)
  nlinarith

def radialRatio (T k : ℝ) : ℝ := (T+2*k-k^3)/(T*k*(1-k^2))
def comparisonB (y : ℝ) : ℝ := (2*y^2-1)/(y*(y^2-1))
def profileRatio (j c T : ℝ) : ℝ :=
  1/(T-j)+1/(2*(T-j-c))+1/(2*(T-j+c))

def marginNumerator (T k : ℝ) : ℝ :=
  ((1+k^2)*T+2*k*(2-k^2))*(T-2)*((T-2)^2-1)-
    2*T*k*(1-k^2)*(2*(T-2)^2-1)

/-- Positive expansion after the only substitution s=T+k−4. The constant
coefficient is (1−k) times the quintic in the parameter-uniform proof. -/
def positiveNumerator (k s : ℝ) : ℝ :=
  (24*(1-k)^6+62*k*(1-k)^5+43*k^2*(1-k)^4+
    8*k^3*(1-k)^3+6*k^4*(1-k)^2+4*k^5*(1-k)) +
  s*(50*(1-k)^5+146*k*(1-k)^4+180*k^2*(1-k)^3+
    146*k^3*(1-k)^2+76*k^4*(1-k)+16*k^5) +
  s^2*(35*(1-k)^3+67*k*(1-k)^2+70*k^2*(1-k)+28*k^3) +
  s^3*(10*(1-k)^3+26*k*(1-k)^2+32*k^2*(1-k)+14*k^3) +
  s^4*((1-k)^2+2*k*(1-k)+2*k^2)

theorem marginNumerator_shift (k s : ℝ) :
    marginNumerator (4-k+s) k = positiveNumerator k s := by
  unfold marginNumerator positiveNumerator
  ring

theorem positiveNumerator_pos {k s : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hs : 0 ≤ s) :
    0 < positiveNumerator k s := by
  have hk : 0 < 1-k := sub_pos.mpr hk1
  unfold positiveNumerator
  positivity

theorem radial_margin {T k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hT : 4-k ≤ T) : comparisonB (T-2)+1/(2*k) < radialRatio T k := by
  have hT3 : 3 < T := by linarith
  have hTp : 0 < T := by linarith
  have hy : 0 < T-2 := by linarith
  have hy2 : 0 < (T-2)^2-1 := by nlinarith
  have hk2 : 0 < 1-k^2 := by
    have h := mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1+k)
    nlinarith
  have hs : 0 ≤ T+k-4 := by linarith
  have hN : 0 < marginNumerator T k := by
    rw [show T = 4-k+(T+k-4) by ring,marginNumerator_shift]
    exact positiveNumerator_pos hk0 hk1 hs
  have hD : 0 < 2*T*k*(1-k^2)*(T-2)*((T-2)^2-1) := by positivity
  have hid : radialRatio T k-1/(2*k)-comparisonB (T-2) =
      marginNumerator T k/(2*T*k*(1-k^2)*(T-2)*((T-2)^2-1)) := by
    unfold radialRatio comparisonB marginNumerator
    field_simp [hTp.ne',hk0.ne',hk2.ne',hy.ne',hy2.ne']
    ring
  have h := div_pos hN hD
  rw [← hid] at h
  linarith

theorem comparisonB_decompose {y : ℝ} (hy : 1 < y) :
    comparisonB y = 1/y+1/(2*(y-1))+1/(2*(y+1)) := by
  have hy0 : y ≠ 0 := by linarith
  have hym : y-1 ≠ 0 := by linarith
  have hyp : y+1 ≠ 0 := by linarith
  have hy2 : y^2-1 ≠ 0 := by nlinarith
  unfold comparisonB
  field_simp [hy0,hym,hyp,hy2]
  ring

theorem profileRatio_le_comparisonB {j c T : ℝ}
    (hj : j ≤ 2) (hplus : j+c ≤ 3) (hminus : j-c ≤ 1) (hT : 3 < T) :
    profileRatio j c T ≤ comparisonB (T-2) := by
  have h₁ : (1 : ℝ)/(T-j) ≤ 1/(T-2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h₂ : (1 : ℝ)/(2*(T-j-c)) ≤ 1/(2*((T-2)-1)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h₃ : (1 : ℝ)/(2*(T-j+c)) ≤ 1/(2*((T-2)+1)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [comparisonB_decompose (by linarith : 1 < T-2)]
  unfold profileRatio
  linarith

theorem BasicKind.parameters (kind : BasicKind) :
    (0 : ℝ) < kind.span ∧ (kind.shift : ℝ) ≤ 2 ∧
      (kind.shift : ℝ)+(kind.span : ℝ) ≤ 3 ∧
      (kind.shift : ℝ)-(kind.span : ℝ) ≤ 1 := by
  cases kind <;> norm_num [BasicKind.shift,BasicKind.span]

theorem basic_ratio_lt_radial (kind : BasicKind) {T k : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hT : 4-k ≤ T) :
    profileRatio kind.shift kind.span T < radialRatio T k := by
  obtain ⟨_,hj,hplus,hminus⟩ := kind.parameters
  have hlow := profileRatio_le_comparisonB hj hplus hminus (by linarith : 3 < T)
  have hmargin := radial_margin hk0 hk1 hT
  have hpos : 0 < (1 : ℝ)/(2*k) := by positivity
  linarith

end
end DiskCovering.Energy.SupportCapacity
