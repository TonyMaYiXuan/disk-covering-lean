module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCellPacking

/-- Multiplicities in source order (4,1), (6,1), (6,2), (8,3), (8,4).
The two components of a cell label count rods and zero-load owners. -/
structure Counts where
  fourOne : Nat
  sixOne : Nat
  sixTwo : Nat
  eightThree : Nat
  eightFour : Nat
  deriving DecidableEq

def allowed (n : Counts) : Prop :=
  n = ⟨0,0,0,0,0⟩ ∨ n = ⟨1,0,0,0,0⟩ ∨ n = ⟨0,1,0,0,0⟩ ∨
  n = ⟨0,0,1,0,0⟩ ∨ n = ⟨0,0,0,1,0⟩ ∨ n = ⟨0,0,0,0,1⟩ ∨
  n = ⟨1,0,1,0,0⟩ ∨ n = ⟨0,0,2,0,0⟩

/-- The whole-circle half-angle budget already bounds every multiplicity;
there is no artificial cutoff on the number of cells. -/
theorem packing (n : Counts)
    (h : Real.pi ≤ (n.fourOne:ℝ)*(113/250)+(n.sixOne:ℝ)*(13/40)+
       (n.sixTwo:ℝ)*(357/500)+(n.eightThree:ℝ)*(3/4)+(n.eightFour:ℝ)*(53/50)+
       (16-3*(n.fourOne:ℝ)-3*(n.sixOne:ℝ)-4*(n.sixTwo:ℝ)-
         5*(n.eightThree:ℝ)-6*(n.eightFour:ℝ))*(11/50)) :
    allowed n := by
  rcases n with ⟨a,b,c,d,e⟩
  dsimp at h
  have hreal : 208*(a:ℝ)+335*(b:ℝ)+166*(c:ℝ)+350*(d:ℝ)+260*(e:ℝ)<380 := by
    linarith [Real.pi_gt_d2]
  have hz : 208*a+335*b+166*c+350*d+260*e<380 := by exact_mod_cast hreal
  simp only [allowed, Counts.mk.injEq]
  omega

def derivativePolynomial (m s z q : ℝ) : ℝ :=
  s^2*m^2*(q-1)^4 - z*q^2*(4*(m-1)^2*(q^2-1)+s^2*(q-1)^4)

theorem derivative_m3_s1 {q : ℝ} (h₀ : 9/2 ≤ q) (h₁ : q ≤ 5) :
    0 < derivativePolynomial 3 1 (11/100) q := by
  let x := 2*q-9
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hc : 0 ≤ 1-x := by dsimp [x]; linarith
  have hid : derivativePolynomial 3 1 (11/100) q = (2113461/6400) +
      (619587/3200)*x^1*(1-x)^5 +
      (6354921/6400)*x^2*(1-x)^4 +
      (3251287/1600)*x^3*(1-x)^3 +
      (2654177/1280)*x^4*(1-x)^2 +
      (3374817/3200)*x^5*(1-x)^1 +
      (1368139/6400)*x^6*(1-x)^0 := by
    dsimp [derivativePolynomial,x]
    ring
  rw [hid]
  positivity

theorem derivative_m4_s1 {q : ℝ} (h₀ : 9/2 ≤ q) (h₁ : q ≤ 5) :
    0 < derivativePolynomial 4 1 (3/50) q := by
  let x := 2*q-9
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hc : 0 ≤ 1-x := by dsimp [x]; linarith
  have hid : derivativePolynomial 4 1 (3/50) q = (4405373/3200) +
      (1349371/1600)*x^1*(1-x)^5 +
      (14073553/3200)*x^2*(1-x)^4 +
      (7338511/800)*x^3*(1-x)^3 +
      (6121673/640)*x^4*(1-x)^2 +
      (7977481/1600)*x^5*(1-x)^1 +
      (3325827/3200)*x^6*(1-x)^0 := by
    dsimp [derivativePolynomial,x]
    ring
  rw [hid]
  positivity

theorem derivative_m4_s2 {q : ℝ} (h₀ : 9/2 ≤ q) (h₁ : q ≤ 5) :
    0 < derivativePolynomial 4 2 (23/100) q := by
  let x := 2*q-9
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hc : 0 ≤ 1-x := by dsimp [x]; linarith
  have hid : derivativePolynomial 4 2 (23/100) q = (5729101/1600) +
      (1437959/800)*x^1*(1-x)^5 +
      (14691141/1600)*x^2*(1-x)^4 +
      (1497467/80)*x^3*(1-x)^3 +
      (30445709/1600)*x^4*(1-x)^2 +
      (7713657/800)*x^5*(1-x)^1 +
      (3115699/1600)*x^6*(1-x)^0 := by
    dsimp [derivativePolynomial,x]
    ring
  rw [hid]
  positivity

theorem derivative_m4_s3 {q : ℝ} (h₀ : 9/2 ≤ q) (h₁ : q ≤ 5) :
    0 < derivativePolynomial 4 3 (93/200) q := by
  let x := 2*q-9
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hc : 0 ≤ 1-x := by dsimp [x]; linarith
  have hid : derivativePolynomial 4 3 (93/200) q = (36) +
      (29827899/12800)*x^0*(1-x)^6 +
      (42435999/3200)*x^1*(1-x)^5 +
      (96525711/3200)*x^2*(1-x)^4 +
      (34281)*x^3*(1-x)^3 +
      (3893139/200)*x^4*(1-x)^2 +
      (44181/10)*x^5*(1-x)^1 := by
    dsimp [derivativePolynomial,x]
    ring
  rw [hid]
  positivity

end DiskCovering.N30.Lower.B16.LongCellPacking
