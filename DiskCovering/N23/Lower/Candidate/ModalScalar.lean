module

public import DiskCovering.N23.Lower.Candidate.Modal
public import DiskCovering.N23.Lower.Candidate.ChebyshevInput
public import DiskCovering.Energy.Graph.IntervalMatrixPositive

@[expose] public section

/-! Pure rational scalar checks for the original Taylor12/Chebyshev6 gate.
There are only two radius classes, 56 polynomial rows and 66 reused angle
intervals. The 5,670 modes reuse those checked scalar inputs. -/
namespace DiskCovering.N23.Lower.Candidate.ModalScalar
open Root (U candidateAngleCap)
open scoped BigOperators
open DiskCovering.N23.Lower.Candidate.Modal Exact.Interval

abbrev Class := Fin 2

def classNumber (cl : Class) : ℕ := cl.val+1
noncomputable def range (cl : Class) : ℝ :=
  Real.pi*(DiskCovering.N23.Lower.Candidate.AngleSimplex.slack : ℝ)*(classNumber cl : ℝ)
def rangeBounds (cl : Class) : Bounds :=
  scaleBounds Exact.Interval.RationalTrig50.piBounds (DiskCovering.N23.Lower.Candidate.AngleSimplex.slack*(classNumber cl : ℚ))

theorem range_contains (cl : Class) : Contains (rangeBounds cl) (range cl) := by
  have h := scaleBounds_contains Exact.Interval.RationalTrig50.piBounds_contains
    (DiskCovering.N23.Lower.Candidate.AngleSimplex.slack*(classNumber cl : ℚ))
  simpa [range, rangeBounds, mul_assoc] using h

theorem range_nonneg (cl : Class) : 0 ≤ range cl := by
  unfold range
  have hs : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Candidate.AngleSimplex.slack : ℝ) := by
    norm_num [DiskCovering.N23.Lower.Candidate.AngleSimplex.slack,DiskCovering.N23.Lower.Candidate.AngleSimplex.cap,candidateAngleCap]
  exact mul_nonneg (mul_nonneg Real.pi_pos.le hs) (Nat.cast_nonneg _)

def elementary (p n : ℕ) (k : Fin 7) : ℚ :=
  ((∑ j ∈ Finset.range (k.val+1),
    (-1 : ℤ)^j*(Nat.choose n j : ℤ)*(Nat.choose p (k.val-j) : ℤ)) : ℚ)/
      (Nat.choose 6 k.val : ℚ)

def polynomialBounds (polys : Fin 7 → List ℚ) (cl : Class) (p n : ℕ) : Bounds :=
  Energy.Graph.IntervalMatrixPositive.sumBounds (fun k =>
    scaleBounds (DiskCovering.N23.Lower.Candidate.ChebyshevInput.enclose (polys k) (rangeBounds cl)) (elementary p n k))

noncomputable def polynomialValue (polys : Fin 7 → List ℚ)
    (cl : Class) (p n : ℕ) : ℝ :=
  ∑ k, DiskCovering.N23.Lower.Candidate.ChebyshevInput.eval (polys k) (range cl)*(elementary p n k : ℝ)

theorem polynomial_contains (polys : Fin 7 → List ℚ)
    (cl : Class) (p n : ℕ) :
    Contains (polynomialBounds polys cl p n) (polynomialValue polys cl p n) := by
  exact Energy.Graph.IntervalMatrixPositive.sumBounds_contains
    (fun k => scaleBounds_contains
      (DiskCovering.N23.Lower.Candidate.ChebyshevInput.enclose_sound (polys k) (range_contains cl)) (elementary p n k))

def roundedBounds (a : ℤ) (D : ℚ) : Bounds := ⟨(a-1 : ℚ)/D,(a+1 : ℚ)/D⟩

def tableCheck (c : Cert) : Bool := decide (∀ cl : Class, ∀ p n : Fin 7,
  p.val+n.val ≤ 6 →
    CheckSubset (polynomialBounds DiskCovering.N23.Lower.Candidate.ChebyshevInput.cosPower cl p.val n.val)
      (roundedBounds (polynomialCos c (classNumber cl) p.val n.val) (10^11)) ∧
    CheckSubset (polynomialBounds DiskCovering.N23.Lower.Candidate.ChebyshevInput.sinPower cl p.val n.val)
      (roundedBounds (polynomialSin c (classNumber cl) p.val n.val) (10^11)))

theorem table_sound (c : Cert) (hc : tableCheck c = true) (cl : Class)
    (p n : Fin 7) (hpn : p.val+n.val ≤ 6) :
    Contains (roundedBounds (polynomialCos c (classNumber cl) p.val n.val) (10^11))
      (∑ j, DiskCovering.N23.Lower.Candidate.Chebyshev.cosPower (range cl) j*(elementary p.val n.val j : ℝ)) ∧
    Contains (roundedBounds (polynomialSin c (classNumber cl) p.val n.val) (10^11))
      (∑ j, DiskCovering.N23.Lower.Candidate.Chebyshev.sinPower (range cl) j*(elementary p.val n.val j : ℝ)) := by
  have h := of_decide_eq_true hc cl p n hpn
  constructor
  · have hs := subset h.1 (polynomial_contains DiskCovering.N23.Lower.Candidate.ChebyshevInput.cosPower cl p.val n.val)
    simpa only [polynomialValue, DiskCovering.N23.Lower.Candidate.ChebyshevInput.cosPower_eq] using hs
  · have hs := subset h.2 (polynomial_contains DiskCovering.N23.Lower.Candidate.ChebyshevInput.sinPower cl p.val n.val)
    simpa only [polynomialValue, DiskCovering.N23.Lower.Candidate.ChebyshevInput.sinPower_eq] using hs

def cosTailUpper (cl : Class) : ℚ :=
  ∑ j : Fin 6, absUpper (DiskCovering.N23.Lower.Candidate.ChebyshevInput.enclose
    (DiskCovering.N23.Lower.Candidate.ChebyshevInput.cosCheb ⟨j.val+7, by omega⟩) (rangeBounds cl))
def sinTailUpper (cl : Class) : ℚ :=
  ∑ j : Fin 6, absUpper (DiskCovering.N23.Lower.Candidate.ChebyshevInput.enclose
    (DiskCovering.N23.Lower.Candidate.ChebyshevInput.sinCheb ⟨j.val+7, by omega⟩) (rangeBounds cl))

theorem cosTail_upper (cl : Class) :
    DiskCovering.N23.Lower.Candidate.Chebyshev.cosError (range cl) ≤ (cosTailUpper cl : ℝ) := by
  unfold DiskCovering.N23.Lower.Candidate.Chebyshev.cosError cosTailUpper
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := absUpper_sound (DiskCovering.N23.Lower.Candidate.ChebyshevInput.enclose_sound
    (DiskCovering.N23.Lower.Candidate.ChebyshevInput.cosCheb ⟨j.val+7, by omega⟩) (range_contains cl))
  simpa only [DiskCovering.N23.Lower.Candidate.ChebyshevInput.cosCheb_eq] using h

theorem sinTail_upper (cl : Class) :
    DiskCovering.N23.Lower.Candidate.Chebyshev.sinError (range cl) ≤ (sinTailUpper cl : ℝ) := by
  unfold DiskCovering.N23.Lower.Candidate.Chebyshev.sinError sinTailUpper
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := absUpper_sound (DiskCovering.N23.Lower.Candidate.ChebyshevInput.enclose_sound
    (DiskCovering.N23.Lower.Candidate.ChebyshevInput.sinCheb ⟨j.val+7, by omega⟩) (range_contains cl))
  simpa only [DiskCovering.N23.Lower.Candidate.ChebyshevInput.sinCheb_eq] using h

def modeClass (c : Cert) (m : Mode) : Class := if rangeCode c m = 1 then 0 else 1
def modeTrig (c : Cert) (m : Mode) : TrigKey := ⟨trigIndex c m % 66, Nat.mod_lt _ (by decide)⟩
def sourceCoefficient (c : Cert) (m : Mode) : ℚ :=
  (numerator c m : ℚ)/DiskCovering.N23.Lower.Candidate.ModalInput.modeDenominator

def remainderUpper (c : Cert) (m : Mode) : ℚ :=
  |sourceCoefficient c m| *(
    absUpper (cosineBounds c (modeTrig c m))*cosTailUpper (modeClass c m)+
    absUpper (sineBounds c (modeTrig c m))*sinTailUpper (modeClass c m)+
    (rangeBounds (modeClass c m)).hi^13/6227020800)

def modeRoundingCheck (c : Cert) : Bool := decide (∀ m : Mode,
  CheckSubset (scaleBounds (cosineBounds c (modeTrig c m)) (-sourceCoefficient c m))
    (roundedBounds (u c m) (10^13)) ∧
  CheckSubset (scaleBounds (sineBounds c (modeTrig c m)) (sourceCoefficient c m))
    (roundedBounds (v c m) (10^13)) ∧
  remainderUpper c m ≤ (remainder c m : ℚ)/(10^24))

/-- Separate gates keep the cheap scalar checks independent of the heavy
matrix family and of the exact-root response perturbation. -/
def check (c : Cert) : Bool := tableCheck c && modeRoundingCheck c

theorem roundedBounds_scaled {D : ℚ} (hD : 0 < D) (a : ℤ) {x : ℝ}
    (hx : Contains (roundedBounds a D) x) : |(D : ℝ)*x-(a : ℝ)| ≤ 1 := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hbounds : ((a : ℝ)-1)/(D : ℝ) ≤ x ∧ x ≤ ((a : ℝ)+1)/(D : ℝ) := by
    simpa only [Contains, roundedBounds, Rat.cast_div, Rat.cast_sub,
      Rat.cast_add, Rat.cast_intCast, Rat.cast_one] using! hx
  have hlo := (div_le_iff₀ hDR).mp hbounds.1
  have hhi := (le_div_iff₀ hDR).mp hbounds.2
  rw [_root_.abs_le]
  constructor <;> nlinarith [hlo,hhi]

/-- Rounding two factors spends precisely 1+|u|+|v| integer units.
Applied to both sine and cosine pieces this gives the original modal
error numerator maxCos+maxSin+2+|u|+|v|. -/
theorem rounded_product {a b U V : ℝ} (u v : ℤ)
    (hU : 0 < U) (hV : 0 < V)
    (ha : |U*a-(u : ℝ)| ≤ 1) (hb : |V*b-(v : ℝ)| ≤ 1) :
    |a*b-(u : ℝ)*(v : ℝ)/(U*V)| ≤
      (1+|(u : ℝ)|+|(v : ℝ)|)/(U*V) := by
  let da := U*a-(u : ℝ)
  let db := V*b-(v : ℝ)
  have hd : U*V*(a*b)-(u : ℝ)*(v : ℝ) = da*db+da*(v : ℝ)+(u : ℝ)*db := by
    dsimp [da,db]
    ring
  have h1 : |da*db| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have h2 : |da*(v : ℝ)| ≤ |(v : ℝ)| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg (v : ℝ))
  have h3 : |(u : ℝ)*db| ≤ |(u : ℝ)| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hb (abs_nonneg (u : ℝ))
  have hh : |U*V*(a*b)-(u : ℝ)*(v : ℝ)| ≤ 1+|(u : ℝ)|+|(v : ℝ)| := by
    rw [hd]
    have htriangle := (abs_add_le (da*db+da*(v : ℝ)) ((u : ℝ)*db)).trans
      (add_le_add_left (abs_add_le (da*db) (da*(v : ℝ))) _)
    linarith
  have hUV : 0 < U*V := mul_pos hU hV
  have hid : a*b-(u : ℝ)*(v : ℝ)/(U*V) =
      (U*V*(a*b)-(u : ℝ)*(v : ℝ))/(U*V) := by field_simp
  rw [hid, abs_div, abs_of_pos hUV]
  exact div_le_div_of_nonneg_right hh hUV.le

end DiskCovering.N23.Lower.Candidate.ModalScalar
