module

public import DiskCovering.N23.Lower.Candidate.PolarCounts

@[expose] public section

/-! The finite Chebyshev gate controls every point of the closed outer
simplex.  This module binds the integer rounding budgets to the genuine
trigonometric second derivative.  No local angle box replaces the domain.
-/
namespace DiskCovering.N23.Lower.Candidate.ModalCurvature
open scoped BigOperators
open DiskCovering.N23.Lower.Candidate.Modal DiskCovering.N23.Lower.Candidate.ModalScalar DiskCovering.N23.Lower.Candidate.ModalMatrices Exact.Interval Energy.Analytic.CosinePolynomial
noncomputable section

structure ScalarChecks (c : Cert) : Prop where
  format : formatCheck c = true
  phase : phaseCheck c = true
  trigonometry : trigonometryCheck c = true
  table : tableCheck c = true
  rounding : modeRoundingCheck c = true

theorem mode_format (c : Cert) (hc : ScalarChecks c) (m : Mode) :
    (rangeCode c m = 1 ∨ rangeCode c m = 2) ∧ 0 ≤ remainder c m ∧
    (∀ i, code c m i = -1 ∨ code c m i = 0 ∨ code c m i = 1) ∧
    (∀ i, -2 ≤ frequency c m i ∧ frequency c m i ≤ 2) ∧ trigIndex c m < 66 := by
  rcases of_decide_eq_true hc.format with ⟨_,_,_,_,_,_,_,h,_⟩
  exact h m

theorem class_number (c : Cert) (hc : ScalarChecks c) (m : Mode) :
    (classNumber (modeClass c m) : ℤ) = rangeCode c m := by
  rcases (mode_format c hc m).1 with h | h <;>
    norm_num [modeClass,classNumber,h]

theorem class_toNat (c : Cert) (hc : ScalarChecks c) (m : Mode) :
    (rangeCode c m).toNat = classNumber (modeClass c m) := by
  rcases (mode_format c hc m).1 with h | h <;>
    norm_num [modeClass,classNumber,h]

def center (c : Cert) (m : Mode) : ℝ := 2*Real.pi*(centerTurn c m : ℝ)
def coefficient (c : Cert) (m : Mode) : ℝ := (sourceCoefficient c m : ℝ)
def frequencyR (c : Cert) (m : Mode) (i : Direction) : ℝ := (frequency c m i : ℝ)
def theta (x : Angle → ℝ) (i : Direction) : ℝ := DiskCovering.N23.Lower.Candidate.AngleSimplex.angle x i.succ

theorem center_angle (c : Cert) (hc : ScalarChecks c) (m : Mode) :
    Real.pi*(trigAngle c (modeTrig c m) : ℝ) = center c m := by
  have hp := (of_decide_eq_true hc.phase).2 m
  have hi := (mode_format c hc m).2.2.2.2
  have ht : trigAngle c (modeTrig c m) = 2*centerTurn c m := by
    simpa [trigAngle,modeTrig,Nat.mod_eq_of_lt hi] using hp.symm
  rw [ht,center]
  push_cast
  ring

theorem center_trigonometry (c : Cert) (hc : ScalarChecks c) (m : Mode) :
    Contains (sineBounds c (modeTrig c m)) (Real.sin (center c m)) ∧
    Contains (cosineBounds c (modeTrig c m)) (Real.cos (center c m)) := by
  have h := trigonometry_sound c hc.trigonometry (modeTrig c m)
  simpa only [center_angle c hc m] using h

theorem phase_eq (c : Cert) (hc : ScalarChecks c) (m : Mode)
    (x : Angle → ℝ) (hx : DiskCovering.N23.Lower.Candidate.AngleSimplex.Simplex x) :
    phase (frequencyR c m) (theta x) = center c m+
      range (modeClass c m)*(∑ i, x i*(code c m i : ℝ)) := by
  have hp := DiskCovering.N23.Lower.Candidate.AngleSimplex.centered_phase (fullFrequency c m) (midpoint c m)
    (rangeCode c m) (code c m) ((of_decide_eq_true hc.phase).1 m) x hx.2
  have hr : (rangeCode c m : ℝ) = (classNumber (modeClass c m) : ℝ) := by
    exact_mod_cast (class_number c hc m).symm
  have hl : phase (fun i => (fullFrequency c m i : ℝ)) (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle x) =
      phase (frequencyR c m) (theta x) := by
    simp [phase,fullFrequency,Fin.sum_univ_succ,frequencyR,theta,DiskCovering.N23.Lower.Candidate.AngleSimplex.angle_zero]
  rw [hl] at hp
  rw [hp]
  simp only [center,centerTurn,range,hr,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem code_abs (c : Cert) (hc : ScalarChecks c) (m : Mode) (i : Angle) :
    |(code c m i : ℝ)| ≤ 1 := by
  rcases (mode_format c hc m).2.2.1 i with h | h | h <;> simp [h]

def magnitude (c : Cert) (cl : ℕ) (f : Cert → ℕ → ℕ → ℕ → ℤ) : ℤ :=
  (Finset.univ : Finset (Fin 7 × Fin 7)).sup' Finset.univ_nonempty fun p =>
    if p.1.val+p.2.val ≤ 6 then |f c cl p.1.val p.2.val| else 0

theorem magnitude_bound (c : Cert) (cl : ℕ) (f : Cert → ℕ → ℕ → ℕ → ℤ)
    (p n : Fin 7) (hpn : p.val+n.val ≤ 6) :
    |f c cl p.val n.val| ≤ magnitude c cl f := by
  have h := Finset.le_sup' (fun q : Fin 7 × Fin 7 =>
    if q.1.val+q.2.val ≤ 6 then |f c cl q.1.val q.2.val| else 0)
      (Finset.mem_univ (p,n))
  simpa only [magnitude,hpn,ite_true] using! h

theorem magnitude_nonneg (c : Cert) (cl : ℕ) (f : Cert → ℕ → ℕ → ℕ → ℤ) :
    0 ≤ magnitude c cl f :=
  (abs_nonneg _).trans (magnitude_bound c cl f 0 0 (by decide))

def roundingNumerator (c : Cert) (m : Mode) : ℤ :=
  magnitude c (rangeCode c m).toNat polynomialCos+
  magnitude c (rangeCode c m).toNat polynomialSin+2+|u c m|+|v c m|
def roundingError (c : Cert) (m : Mode) : ℚ := (roundingNumerator c m : ℚ)/10^24
def roundingBudget (c : Cert) : ℚ :=
  ∑ m : Mode, roundingError c m*(∑ i : Direction, (frequency c m i : ℚ)^2)
def roundingBudgetCheck (c : Cert) : Bool := decide (roundingBudget c ≤ 1/10^8)

theorem roundingError_nonneg (c : Cert) (m : Mode) : 0 ≤ roundingError c m := by
  apply div_nonneg
  · exact_mod_cast add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (magnitude_nonneg _ _ _) (magnitude_nonneg _ _ _))
        (by norm_num)) (abs_nonneg _)) (abs_nonneg _)
  · norm_num

set_option maxRecDepth 20000 in
private theorem rounding_facts (c : Cert) (hc : ScalarChecks c) (m : Mode) :
    CheckSubset (scaleBounds (cosineBounds c (modeTrig c m)) (-sourceCoefficient c m))
      (roundedBounds (u c m) (10^13)) ∧
    CheckSubset (scaleBounds (sineBounds c (modeTrig c m)) (sourceCoefficient c m))
      (roundedBounds (v c m) (10^13)) ∧
    remainderUpper c m ≤ (remainder c m : ℚ)/(10^24) := by
  have h := hc.rounding
  unfold modeRoundingCheck at h
  exact (of_decide_eq_true h) m

theorem remainder_bound (c : Cert) (hc : ScalarChecks c) (m : Mode) :
    |coefficient c m| *DiskCovering.N23.Lower.Candidate.Chebyshev.error (center c m) (range (modeClass c m)) ≤
      (remainder c m : ℝ)/10^24 := by
  have ht := center_trigonometry c hc m
  have hcos := absUpper_sound ht.2
  have hsin := absUpper_sound ht.1
  have hec : 0 ≤ DiskCovering.N23.Lower.Candidate.Chebyshev.cosError (range (modeClass c m)) :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hes : 0 ≤ DiskCovering.N23.Lower.Candidate.Chebyshev.sinError (range (modeClass c m)) :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hcu : (0 : ℝ) ≤ (absUpper (cosineBounds c (modeTrig c m)) : ℝ) := by
    exact_mod_cast absUpper_nonneg _
  have hsu : (0 : ℝ) ≤ (absUpper (sineBounds c (modeTrig c m)) : ℝ) := by
    exact_mod_cast absUpper_nonneg _
  have h1 := mul_le_mul hcos (cosTail_upper (modeClass c m)) hec hcu
  have h2 := mul_le_mul hsin (sinTail_upper (modeClass c m)) hes hsu
  have h3 : range (modeClass c m)^13/6227020800 ≤
      (((rangeBounds (modeClass c m)).hi : ℝ)^13/6227020800) := by
    gcongr
    · exact range_nonneg _
    · exact (range_contains _).2
  have hh : DiskCovering.N23.Lower.Candidate.Chebyshev.error (center c m) (range (modeClass c m)) ≤
      ((absUpper (cosineBounds c (modeTrig c m))*cosTailUpper (modeClass c m)+
        absUpper (sineBounds c (modeTrig c m))*sinTailUpper (modeClass c m)+
        (rangeBounds (modeClass c m)).hi^13/6227020800 : ℚ) : ℝ) := by
    unfold DiskCovering.N23.Lower.Candidate.Chebyshev.error
    push_cast
    linarith
  have hr : (remainderUpper c m : ℝ) ≤ (remainder c m : ℝ)/10^24 := by
    exact_mod_cast (rounding_facts c hc m).2.2
  have hmul := mul_le_mul_of_nonneg_left hh (abs_nonneg (coefficient c m))
  have hid : |coefficient c m| *
      ((absUpper (cosineBounds c (modeTrig c m))*cosTailUpper (modeClass c m)+
        absUpper (sineBounds c (modeTrig c m))*sinTailUpper (modeClass c m)+
        (rangeBounds (modeClass c m)).hi^13/6227020800 : ℚ) : ℝ) =
        (remainderUpper c m : ℝ) := by
    simp [remainderUpper,coefficient]
  rw [hid] at hmul
  exact hmul.trans hr

theorem rounded_cosine (c : Cert) (hc : ScalarChecks c) (m : Mode) :
    |(10 : ℝ)^13*(-coefficient c m*Real.cos (center c m))-(u c m : ℝ)| ≤ 1 := by
  have hs := subset (rounding_facts c hc m).1
    (scaleBounds_contains (center_trigonometry c hc m).2 (-sourceCoefficient c m))
  have h := roundedBounds_scaled (D := 10^13) (by norm_num) (u c m) hs
  convert h using 1; simp [coefficient]; ring_nf

theorem rounded_sine (c : Cert) (hc : ScalarChecks c) (m : Mode) :
    |(10 : ℝ)^13*(coefficient c m*Real.sin (center c m))-(v c m : ℝ)| ≤ 1 := by
  have hs := subset (rounding_facts c hc m).2.1
    (scaleBounds_contains (center_trigonometry c hc m).1 (sourceCoefficient c m))
  have h := roundedBounds_scaled (D := 10^13) (by norm_num) (v c m) hs
  convert h using 1; simp [coefficient]; ring_nf

/-- One coefficient pays exactly the original two product-rounding
budgets and the original Taylor/Chebyshev tail. -/
theorem scalar_lower (c : Cert) (hc : ScalarChecks c) (m : Mode) (t : Fin 6 → Angle) :
    (scalar c m (Energy.Simplex.SimplexBernstein.tupleSimplexIndex t) : ℝ)/10^24-
      (roundingError c m : ℝ) ≤
    -coefficient c m*DiskCovering.N23.Lower.Candidate.Chebyshev.polar (fun i => (code c m i : ℝ))
      (center c m) (range (modeClass c m)) t-
      |coefficient c m| *DiskCovering.N23.Lower.Candidate.Chebyshev.error (center c m) (range (modeClass c m)) := by
  let p := DiskCovering.N23.Lower.Candidate.PolarCounts.pos (code c m) t
  let n := DiskCovering.N23.Lower.Candidate.PolarCounts.neg (code c m) t
  have hpn : p+n ≤ 6 := DiskCovering.N23.Lower.Candidate.PolarCounts.counts_bound (code c m) (mode_format c hc m).2.2.1 t
  let pp : Fin 7 := ⟨p,by omega⟩
  let nn : Fin 7 := ⟨n,by omega⟩
  let cp := ∑ k, DiskCovering.N23.Lower.Candidate.Chebyshev.cosPower (range (modeClass c m)) k*(elementary p n k : ℝ)
  let sp := ∑ k, DiskCovering.N23.Lower.Candidate.Chebyshev.sinPower (range (modeClass c m)) k*(elementary p n k : ℝ)
  let ci := polynomialCos c (rangeCode c m).toNat p n
  let si := polynomialSin c (rangeCode c m).toNat p n
  have htable := table_sound c hc.table (modeClass c m) pp nn hpn
  rw [← class_toNat c hc m] at htable
  have hcp : |(10 : ℝ)^11*cp-(ci : ℝ)| ≤ 1 := by
    simpa only [Rat.cast_pow, Rat.cast_ofNat] using!
      roundedBounds_scaled (D := 10^11) (by norm_num) ci htable.1
  have hsp : |(10 : ℝ)^11*sp-(si : ℝ)| ≤ 1 := by
    simpa only [Rat.cast_pow, Rat.cast_ofNat] using!
      roundedBounds_scaled (D := 10^11) (by norm_num) si htable.2
  have hcprod := rounded_product (u c m) ci (by norm_num : (0 : ℝ) < 10^13)
    (by norm_num : (0 : ℝ) < 10^11) (rounded_cosine c hc m) hcp
  have hsprod := rounded_product (v c m) si (by norm_num : (0 : ℝ) < 10^13)
    (by norm_num : (0 : ℝ) < 10^11) (rounded_sine c hc m) hsp
  have hmaxc : |(ci : ℝ)| ≤ (magnitude c (rangeCode c m).toNat polynomialCos : ℝ) := by
    exact_mod_cast magnitude_bound c (rangeCode c m).toNat polynomialCos pp nn hpn
  have hmaxs : |(si : ℝ)| ≤ (magnitude c (rangeCode c m).toNat polynomialSin : ℝ) := by
    exact_mod_cast magnitude_bound c (rangeCode c m).toNat polynomialSin pp nn hpn
  have hrem := remainder_bound c hc m
  rw [DiskCovering.N23.Lower.Candidate.PolarCounts.chebyshev_polar_eq (code c m) (mode_format c hc m).2.2.1]
  have hscalar : (scalar c m (Energy.Simplex.SimplexBernstein.tupleSimplexIndex t) : ℝ) =
      (u c m : ℝ)*(ci : ℝ)+(v c m : ℝ)*(si : ℝ)-(remainder c m : ℝ) := by
    simp [scalar,positiveCount,negativeCount,p,n,ci,si,DiskCovering.N23.Lower.Candidate.PolarCounts.pos,DiskCovering.N23.Lower.Candidate.PolarCounts.neg]
  rw [hscalar]
  change _ ≤ -coefficient c m*(Real.cos (center c m)*cp-Real.sin (center c m)*sp)-_
  have hlowc := (abs_le.mp hcprod).1
  have hlows := (abs_le.mp hsprod).1
  norm_num only [show (10 : ℝ)^13*10^11 = 10^24 by norm_num] at hlowc hlows
  dsimp [roundingError,roundingNumerator]
  push_cast
  nlinarith [hlowc,hlows,hrem,hmaxc,hmaxs]

theorem direction_sq_bound (f h : Direction → ℝ) :
    (phase f h)^2 ≤ (∑ i, f i^2)*(∑ i, h i^2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f h

theorem summed_rounding (c : Cert) (h : Direction → ℝ) :
    (∑ m : Mode, (roundingError c m : ℝ)*(phase (frequencyR c m) h)^2) ≤
      (roundingBudget c : ℝ)*(∑ i, h i^2) := by
  calc
    _ ≤ ∑ m : Mode, (roundingError c m : ℝ)*
        ((∑ i, frequencyR c m i^2)*(∑ i, h i^2)) := by
      apply Finset.sum_le_sum
      intro m _
      exact mul_le_mul_of_nonneg_left (direction_sq_bound _ _) (by
        exact_mod_cast roundingError_nonneg c m)
    _ = _ := by
      simp [roundingBudget,frequencyR,Finset.sum_mul,mul_assoc]

theorem polar_coefficient_lower (c : Cert) (hc : ScalarChecks c)
    (hmat : DiskCovering.N23.Lower.Candidate.ModalMatrices.check c = true) (t : Fin 6 → Angle) (h : Direction → ℝ) :
    (1/10000-(roundingBudget c : ℝ))*(∑ i, h i^2) ≤
      ∑ m : Mode, (-coefficient c m*DiskCovering.N23.Lower.Candidate.Chebyshev.polar (fun i => (code c m i : ℝ))
        (center c m) (range (modeClass c m)) t-
        |coefficient c m| *DiskCovering.N23.Lower.Candidate.Chebyshev.error (center c m) (range (modeClass c m)))*
          (phase (frequencyR c m) h)^2 := by
  have hfinite := modal_lower c hmat t h
  have hround := summed_rounding c h
  have hs := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset Mode)) =>
    mul_le_mul_of_nonneg_right (scalar_lower c hc m t) (sq_nonneg (phase (frequencyR c m) h))
  change _ ≤ ∑ m : Mode, (scalar c m (Energy.Simplex.SimplexBernstein.tupleSimplexIndex t) : ℝ)/10^24 *
    phase (frequencyR c m) h ^ 2 at hfinite
  simp only [sub_mul,Finset.sum_sub_distrib] at hs ⊢
  linarith only [hfinite,hround,hs]

theorem full_simplex_curvature (c : Cert) (hc : ScalarChecks c)
    (hmat : DiskCovering.N23.Lower.Candidate.ModalMatrices.check c = true) (x : Angle → ℝ) (hx : DiskCovering.N23.Lower.Candidate.AngleSimplex.Simplex x)
    (h : Direction → ℝ) :
    (1/10000-(roundingBudget c : ℝ))*(∑ i, h i^2) ≤
      second (frequencyR c) (coefficient c) (theta x) h := by
  have hh := DiskCovering.N23.Lower.Candidate.Chebyshev.second_lower x hx.1 hx.2 (coefficient c) (center c)
    (fun m => range (modeClass c m)) (fun m i => (code c m i : ℝ))
    (frequencyR c) h (1/10000-(roundingBudget c : ℝ))
    (fun m => range_nonneg _) (code_abs c hc)
    (fun t => polar_coefficient_lower c hc hmat t h)
  simpa only [← phase_eq c hc _ x hx,second] using hh

end
end DiskCovering.N23.Lower.Candidate.ModalCurvature
