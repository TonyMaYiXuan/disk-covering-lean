module

public import DiskCovering.N27.Lower.NativeKernel
public import DiskCovering.Exact.Interval.QuadraticCircleCap
public import DiskCovering.Geometry.Circle.HarmonicCapTree
public import DiskCovering.Exact.Interval.AffineBound
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Energy.Analytic.CosineCurvature

@[expose] public section

/-! Soundness bridges connecting the pure `Init`-only precompiled checkers in
`DiskCovering.N27.DiskCovering.N27.Lower.NativeKernel` to the shared exact rational,
trigonometric, interval, Gram, affine-dual, and harmonic-cap specifications. -/
namespace DiskCovering.N27.Lower.Classification.NativeKernelBridge

open scoped BigOperators
open Exact.Interval

/-! ## Exact rational & interval primitive bridges -/

theorem rle_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rle a b = decide (a ≤ b) := by
  unfold DiskCovering.N27.Lower.NativeKernel.rle
  by_cases h : b < a
  · have h1 : ¬(a ≤ b) := not_le.mpr h
    have h2 : Rat.blt b a = true := by change decide (b < a) = true; simp [h]
    simp [h1, h2]
  · have h1 : a ≤ b := not_lt.mp h
    have h2 : Rat.blt b a = false := by change decide (b < a) = false; simp [h]
    simp [h1, h2]

theorem rlt_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rlt a b = decide (a < b) := rfl

theorem rmin_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rmin a b = min a b := by
  unfold DiskCovering.N27.Lower.NativeKernel.rmin
  by_cases h : b < a
  · have h2 : Rat.blt b a = true := by change decide (b < a) = true; simp [h]
    simp [h2, min_eq_right h.le]
  · have h2 : Rat.blt b a = false := by change decide (b < a) = false; simp [h]
    simp [h2, min_eq_left (not_lt.mp h)]

theorem rmax_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rmax a b = max a b := by
  unfold DiskCovering.N27.Lower.NativeKernel.rmax
  by_cases h : b < a
  · have h2 : Rat.blt b a = true := by change decide (b < a) = true; simp [h]
    simp [h2, max_eq_left h.le]
  · have h2 : Rat.blt b a = false := by change decide (b < a) = false; simp [h]
    simp [h2, max_eq_right (not_lt.mp h)]

theorem rabs_eq (a : ℚ) : DiskCovering.N27.Lower.NativeKernel.rabs a = |a| := by
  unfold DiskCovering.N27.Lower.NativeKernel.rabs
  by_cases h : a < 0
  · have h2 : Rat.blt a 0 = true := by change decide (a < 0) = true; simp [h]
    simp [abs_of_neg h, h2]; rfl
  · have h2 : Rat.blt a 0 = false := by change decide (a < 0) = false; simp [h]
    simp [abs_of_nonneg (not_lt.mp h), h2]

@[inline] def toRB (b : Bounds) : DiskCovering.N27.Lower.NativeKernel.RBounds := ⟨b.lo, b.hi⟩

theorem rbPoint_eq (q : ℚ) : DiskCovering.N27.Lower.NativeKernel.rbPoint q = toRB (pointBounds q) := rfl

theorem rbAdd_eq (a b : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbAdd (toRB a) (toRB b) = toRB (addBounds a b) := rfl

theorem rbNeg_eq (a : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbNeg (toRB a) = toRB (negBounds a) := rfl

theorem rbSub_eq (a b : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbSub (toRB a) (toRB b) = toRB (subBounds a b) := rfl

theorem rbMul_eq (a b : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbMul (toRB a) (toRB b) = toRB (mulBounds a b) := by
  simp only [DiskCovering.N27.Lower.NativeKernel.rbMul, toRB, mulBounds, rmin_eq, rmax_eq]
  rfl

theorem rbScale_eq (a : Bounds) (q : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.rbScale (toRB a) q = toRB (scaleBounds a q) := by
  rw [DiskCovering.N27.Lower.NativeKernel.rbScale, rbPoint_eq, rbMul_eq]; rfl

theorem rbPosInv_eq (a : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbPosInv (toRB a) = toRB (Exact.Interval.IntervalPolynomial.positiveInverse a) := rfl

theorem rbMid_eq (a : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbMid (toRB a) = Geometry.Circle.HarmonicCapTree.midpoint a := rfl

theorem rbLeft_eq (a : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbLeft (toRB a) = toRB (Geometry.Circle.HarmonicCapTree.leftHalf a) := rfl

theorem rbRight_eq (a : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbRight (toRB a) = toRB (Geometry.Circle.HarmonicCapTree.rightHalf a) := rfl

theorem rbEnclose_eq (coeffs : List Bounds) (x : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbEnclose (coeffs.map toRB) (toRB x) =
      toRB (Exact.Interval.IntervalPolynomial.enclose coeffs x) := by
  induction coeffs with
  | nil => rfl
  | cons c cs ih =>
    simp only [DiskCovering.N27.Lower.NativeKernel.rbEnclose, Exact.Interval.IntervalPolynomial.enclose, List.map_cons,
      List.foldr_cons] at ih ⊢
    rw [ih, rbMul_eq, rbAdd_eq]

/-! ## Rational Taylor trig & circle-cap bridges (zero-GCD integer Horner) -/

private theorem cosTaylorHorner_spec (p : ℤ) (q : ℕ) (hq : 0 < q) :
    ∀ (k : ℕ) (num : ℤ) (den : ℕ), 0 < den →
      let res := DiskCovering.N27.Lower.NativeKernel.cosTaylorHorner (p * p) (q * q) k num den
      0 < res.2 ∧
      (res.1 : ℚ) / (res.2 : ℚ) =
        (Exact.Interval.RationalTrig.cosTaylorState ((p : ℚ) / q) k).2 -
        (Exact.Interval.RationalTrig.cosTaylorState ((p : ℚ) / q) k).1 +
        (Exact.Interval.RationalTrig.cosTaylorState ((p : ℚ) / q) k).1 * ((num : ℚ) / den)
  | 0, num, den, hden => by
    refine ⟨hden, ?_⟩
    simp [DiskCovering.N27.Lower.NativeKernel.cosTaylorHorner, Exact.Interval.RationalTrig.cosTaylorState]
  | k + 1, num, den, hden => by
    unfold DiskCovering.N27.Lower.NativeKernel.cosTaylorHorner
    set m : ℕ := (2 * k + 1) * (2 * k + 2) * (q * q)
    have hm : 0 < m := by positivity
    have hden' : 0 < den * m := Nat.mul_pos hden hm
    obtain ⟨hpos, hval⟩ := cosTaylorHorner_spec p q hq k
      (((den * m : ℕ) : ℤ) - p * p * num) (den * m) hden'
    refine ⟨hpos, ?_⟩
    rw [hval]
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    have hd0 : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
    have h1 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
    simp only [Exact.Interval.RationalTrig.cosTaylorState, m]
    push_cast
    field_simp
    ring

private theorem sinTaylorHorner_spec (p : ℤ) (q : ℕ) (hq : 0 < q) :
    ∀ (k : ℕ) (num : ℤ) (den : ℕ), 0 < den →
      let res := DiskCovering.N27.Lower.NativeKernel.sinTaylorHorner (p * p) (q * q) k num den
      0 < res.2 ∧
      (res.1 : ℚ) * ((p : ℚ) / q) / (res.2 : ℚ) =
        (Exact.Interval.RationalTrig.sinTaylorState ((p : ℚ) / q) k).2 -
        (Exact.Interval.RationalTrig.sinTaylorState ((p : ℚ) / q) k).1 +
        (Exact.Interval.RationalTrig.sinTaylorState ((p : ℚ) / q) k).1 * ((num : ℚ) / den)
  | 0, num, den, hden => by
    refine ⟨hden, ?_⟩
    simp only [DiskCovering.N27.Lower.NativeKernel.sinTaylorHorner, Exact.Interval.RationalTrig.sinTaylorState]
    ring
  | k + 1, num, den, hden => by
    unfold DiskCovering.N27.Lower.NativeKernel.sinTaylorHorner
    set m : ℕ := (2 * k + 2) * (2 * k + 3) * (q * q)
    have hm : 0 < m := by positivity
    have hden' : 0 < den * m := Nat.mul_pos hden hm
    obtain ⟨hpos, hval⟩ := sinTaylorHorner_spec p q hq k
      (((den * m : ℕ) : ℤ) - p * p * num) (den * m) hden'
    refine ⟨hpos, ?_⟩
    rw [hval]
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    have hd0 : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
    have h1 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
    have h2 : (2 * (k : ℚ) + 3) ≠ 0 := by positivity
    simp only [Exact.Interval.RationalTrig.sinTaylorState, m]
    push_cast
    field_simp
    ring

private theorem cosTaylorFrac_spec (x : ℚ) :
    0 < (DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac x.num x.den).2 ∧
    ((DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac x.num x.den).1 : ℚ) /
      ((DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac x.num x.den).2 : ℚ) = Exact.Interval.RationalTrig.cosTaylor x := by
  unfold DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac
  obtain ⟨hpos, hval⟩ := cosTaylorHorner_spec x.num x.den x.den_pos 24 1 1 Nat.one_pos
  refine ⟨hpos, ?_⟩
  rw [hval, Rat.num_div_den x]
  simp [Exact.Interval.RationalTrig.cosTaylor]

private theorem sinTaylorFrac_spec (x : ℚ) :
    0 < (DiskCovering.N27.Lower.NativeKernel.sinTaylorFrac x.num x.den).2 ∧
    ((DiskCovering.N27.Lower.NativeKernel.sinTaylorFrac x.num x.den).1 : ℚ) /
      ((DiskCovering.N27.Lower.NativeKernel.sinTaylorFrac x.num x.den).2 : ℚ) = Exact.Interval.RationalTrig.sinTaylor x := by
  unfold DiskCovering.N27.Lower.NativeKernel.sinTaylorFrac
  obtain ⟨hpos, hval⟩ := sinTaylorHorner_spec x.num x.den x.den_pos 24 1 1 Nat.one_pos
  dsimp only
  refine ⟨Nat.mul_pos hpos x.den_pos, ?_⟩
  have hrew : (((DiskCovering.N27.Lower.NativeKernel.sinTaylorHorner (x.num * x.num) (x.den * x.den) 24 1 1).1 * x.num : ℤ) : ℚ) /
      (((DiskCovering.N27.Lower.NativeKernel.sinTaylorHorner (x.num * x.num) (x.den * x.den) 24 1 1).2 * x.den : ℕ) : ℚ) =
      ((DiskCovering.N27.Lower.NativeKernel.sinTaylorHorner (x.num * x.num) (x.den * x.den) 24 1 1).1 : ℚ) *
        ((x.num : ℚ) / (x.den : ℚ)) /
        ((DiskCovering.N27.Lower.NativeKernel.sinTaylorHorner (x.num * x.num) (x.den * x.den) 24 1 1).2 : ℚ) := by
    push_cast; ring
  rw [hrew, hval, Rat.num_div_den x]
  simp [Exact.Interval.RationalTrig.sinTaylor]

private theorem piApprox_eq : DiskCovering.N27.Lower.NativeKernel.piApprox = Exact.Interval.RationalTrig.piApprox := by
  unfold DiskCovering.N27.Lower.NativeKernel.piApprox Exact.Interval.RationalTrig.piApprox
  rw [Rat.divInt_eq_div]; norm_num

private theorem threeHalves_eq : DiskCovering.N27.Lower.NativeKernel.threeHalves = (3 / 2 : ℚ) := by
  unfold DiskCovering.N27.Lower.NativeKernel.threeHalves
  rw [Rat.divInt_eq_div]; norm_num

private theorem fracLeRat_eq (num : ℤ) (den : ℕ) (hden : 0 < den) (r : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.fracLeRat num den r = decide ((num : ℚ) / (den : ℚ) ≤ r) := by
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.fracLeRat
  simp only [decide_eq_true_eq]
  have hd : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr hden
  have hr : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  conv_rhs => rw [← Rat.num_div_den r]
  rw [div_le_div_iff₀ hd hr]
  constructor <;> (intro h; exact_mod_cast h)

private theorem ratLeFrac_eq (r : ℚ) (num : ℤ) (den : ℕ) (hden : 0 < den) :
    DiskCovering.N27.Lower.NativeKernel.ratLeFrac r num den = decide (r ≤ (num : ℚ) / (den : ℚ)) := by
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.ratLeFrac
  simp only [decide_eq_true_eq]
  have hd : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr hden
  have hr : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  conv_rhs => rw [← Rat.num_div_den r]
  rw [div_le_div_iff₀ hr hd]
  constructor <;> (intro h; exact_mod_cast h)

theorem checkSinRadian_eq (x lo hi : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.checkSinRadian x lo hi = Exact.Interval.RationalTrig.checkSinRadian x lo hi := by
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.checkSinRadian Exact.Interval.RationalTrig.checkSinRadian Exact.Interval.RationalTrig.sinRadianBounds
  dsimp only
  simp only [rabs_eq, rle_eq]
  obtain ⟨hpos, hval⟩ := sinTaylorFrac_spec x
  set cn := (DiskCovering.N27.Lower.NativeKernel.sinTaylorFrac x.num x.den).1
  set cd := (DiskCovering.N27.Lower.NativeKernel.sinTaylorFrac x.num x.den).2
  have hE : 0 < DiskCovering.N27.Lower.NativeKernel.radErrDen := by decide
  have hdE : 0 < cd * DiskCovering.N27.Lower.NativeKernel.radErrDen := Nat.mul_pos hpos hE
  have hcd0 : (cd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hE0 : (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℚ) ≠ 0 := by
    unfold DiskCovering.N27.Lower.NativeKernel.radErrDen; norm_num
  have hlo : ((cn * (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℤ) - (cd : ℤ) : ℤ) : ℚ) /
      ((cd * DiskCovering.N27.Lower.NativeKernel.radErrDen : ℕ) : ℚ) = Exact.Interval.RationalTrig.sinTaylor x - Exact.Interval.RationalTrig.radianError := by
    rw [← hval]; unfold Exact.Interval.RationalTrig.radianError DiskCovering.N27.Lower.NativeKernel.radErrDen
    push_cast; field_simp
  have hhi : ((cn * (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℤ) + (cd : ℤ) : ℤ) : ℚ) /
      ((cd * DiskCovering.N27.Lower.NativeKernel.radErrDen : ℕ) : ℚ) = Exact.Interval.RationalTrig.sinTaylor x + Exact.Interval.RationalTrig.radianError := by
    rw [← hval]; unfold Exact.Interval.RationalTrig.radianError DiskCovering.N27.Lower.NativeKernel.radErrDen
    push_cast; field_simp
  rw [ratLeFrac_eq lo _ _ hdE, fracLeRat_eq _ _ hdE hi, hlo, hhi]
  change (if decide (|x| ≤ 7) then decide (lo ≤ Exact.Interval.RationalTrig.sinTaylor x - Exact.Interval.RationalTrig.radianError) &&
      decide (Exact.Interval.RationalTrig.sinTaylor x + Exact.Interval.RationalTrig.radianError ≤ hi) else false) = true ↔ _
  by_cases hx : |x| ≤ 7 <;> simp [hx]

theorem checkCosRadian_eq (x lo hi : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.checkCosRadian x lo hi = Exact.Interval.RationalTrig.checkCosRadian x lo hi := by
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.checkCosRadian Exact.Interval.RationalTrig.checkCosRadian Exact.Interval.RationalTrig.cosRadianBounds
  dsimp only
  simp only [rabs_eq, rle_eq]
  obtain ⟨hpos, hval⟩ := cosTaylorFrac_spec x
  set cn := (DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac x.num x.den).1
  set cd := (DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac x.num x.den).2
  have hE : 0 < DiskCovering.N27.Lower.NativeKernel.radErrDen := by decide
  have hdE : 0 < cd * DiskCovering.N27.Lower.NativeKernel.radErrDen := Nat.mul_pos hpos hE
  have hcd0 : (cd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hE0 : (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℚ) ≠ 0 := by
    unfold DiskCovering.N27.Lower.NativeKernel.radErrDen; norm_num
  have hlo : ((cn * (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℤ) - (cd : ℤ) : ℤ) : ℚ) /
      ((cd * DiskCovering.N27.Lower.NativeKernel.radErrDen : ℕ) : ℚ) = Exact.Interval.RationalTrig.cosTaylor x - Exact.Interval.RationalTrig.radianError := by
    rw [← hval]; unfold Exact.Interval.RationalTrig.radianError DiskCovering.N27.Lower.NativeKernel.radErrDen
    push_cast; field_simp
  have hhi : ((cn * (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℤ) + (cd : ℤ) : ℤ) : ℚ) /
      ((cd * DiskCovering.N27.Lower.NativeKernel.radErrDen : ℕ) : ℚ) = Exact.Interval.RationalTrig.cosTaylor x + Exact.Interval.RationalTrig.radianError := by
    rw [← hval]; unfold Exact.Interval.RationalTrig.radianError DiskCovering.N27.Lower.NativeKernel.radErrDen
    push_cast; field_simp
  rw [ratLeFrac_eq lo _ _ hdE, fracLeRat_eq _ _ hdE hi, hlo, hhi]
  change (if decide (|x| ≤ 7) then decide (lo ≤ Exact.Interval.RationalTrig.cosTaylor x - Exact.Interval.RationalTrig.radianError) &&
      decide (Exact.Interval.RationalTrig.cosTaylor x + Exact.Interval.RationalTrig.radianError ≤ hi) else false) = true ↔ _
  by_cases hx : |x| ≤ 7 <;> simp [hx]

theorem checkSinTurn_eq (u lo hi : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.checkSinTurn u lo hi = Exact.Interval.RationalTrig.checkSinTurn u lo hi := by
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.checkSinTurn Exact.Interval.RationalTrig.checkSinTurn Exact.Interval.RationalTrig.sinTurnBounds
    Exact.Interval.RationalTrig.sinTurnCenter Exact.Interval.RationalTrig.turnError
  dsimp only
  simp only [piApprox_eq, rle_eq]
  have harg : Rat.mul (Rat.mul (DiskCovering.N27.Lower.NativeKernel.rnat 2) Exact.Interval.RationalTrig.piApprox) u =
      2 * Exact.Interval.RationalTrig.piApprox * u := rfl
  rw [harg]
  set x := 2 * Exact.Interval.RationalTrig.piApprox * u
  obtain ⟨hpos, hval⟩ := sinTaylorFrac_spec x
  set cn := (DiskCovering.N27.Lower.NativeKernel.sinTaylorFrac x.num x.den).1
  set cd := (DiskCovering.N27.Lower.NativeKernel.sinTaylorFrac x.num x.den).2
  have hE : 0 < DiskCovering.N27.Lower.NativeKernel.radErrDen := by decide
  have heDen : 0 < DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den := Nat.mul_pos hE u.den_pos
  have hdE : 0 < cd * (DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den) := Nat.mul_pos hpos heDen
  have hcd0 : (cd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hu0 : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt u.den_pos)
  have herr : (((10 : ℤ) * u.num + (u.den : ℤ) : ℤ) : ℚ) /
      ((DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den : ℕ) : ℚ) =
      u / 100000000000000000000 + 1 / 1000000000000000000000 := by
    conv_rhs => rw [← Rat.num_div_den u]
    unfold DiskCovering.N27.Lower.NativeKernel.radErrDen; push_cast; field_simp; ring
  have hlo : ((cn * ((DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den : ℕ) : ℤ) -
        (cd : ℤ) * ((10 : ℤ) * u.num + (u.den : ℤ)) : ℤ) : ℚ) /
      ((cd * (DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den) : ℕ) : ℚ) =
      Exact.Interval.RationalTrig.sinTaylor x - (u / 100000000000000000000 + 1 / 1000000000000000000000) := by
    rw [← hval, ← herr]
    have h0 : ((DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt heDen)
    push_cast; field_simp
  have hhi : ((cn * ((DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den : ℕ) : ℤ) +
        (cd : ℤ) * ((10 : ℤ) * u.num + (u.den : ℤ)) : ℤ) : ℚ) /
      ((cd * (DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den) : ℕ) : ℚ) =
      Exact.Interval.RationalTrig.sinTaylor x + (u / 100000000000000000000 + 1 / 1000000000000000000000) := by
    rw [← hval, ← herr]
    have h0 : ((DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt heDen)
    push_cast; field_simp
  rw [ratLeFrac_eq lo _ _ hdE, fracLeRat_eq _ _ hdE hi, hlo, hhi]
  by_cases h0 : 0 ≤ u ∧ u ≤ 1
  · simp [h0.1, h0.2]
  · have hf : (decide (0 ≤ u) && decide (u ≤ 1)) = false := by
      apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h0 h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, false_iff, decide_eq_true_eq]
    rintro ⟨h1, h2, _, _⟩
    exact h0 ⟨h1, h2⟩

theorem checkCosTurn_eq (u lo hi : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.checkCosTurn u lo hi = Exact.Interval.RationalTrig.checkCosTurn u lo hi := by
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.checkCosTurn Exact.Interval.RationalTrig.checkCosTurn Exact.Interval.RationalTrig.cosTurnBounds
    Exact.Interval.RationalTrig.cosTurnCenter Exact.Interval.RationalTrig.turnError
  dsimp only
  simp only [piApprox_eq, rle_eq]
  have harg : Rat.mul (Rat.mul (DiskCovering.N27.Lower.NativeKernel.rnat 2) Exact.Interval.RationalTrig.piApprox) u =
      2 * Exact.Interval.RationalTrig.piApprox * u := rfl
  rw [harg]
  set x := 2 * Exact.Interval.RationalTrig.piApprox * u
  obtain ⟨hpos, hval⟩ := cosTaylorFrac_spec x
  set cn := (DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac x.num x.den).1
  set cd := (DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac x.num x.den).2
  have hE : 0 < DiskCovering.N27.Lower.NativeKernel.radErrDen := by decide
  have heDen : 0 < DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den := Nat.mul_pos hE u.den_pos
  have hdE : 0 < cd * (DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den) := Nat.mul_pos hpos heDen
  have hcd0 : (cd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hu0 : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt u.den_pos)
  have herr : (((10 : ℤ) * u.num + (u.den : ℤ) : ℤ) : ℚ) /
      ((DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den : ℕ) : ℚ) =
      u / 100000000000000000000 + 1 / 1000000000000000000000 := by
    conv_rhs => rw [← Rat.num_div_den u]
    unfold DiskCovering.N27.Lower.NativeKernel.radErrDen; push_cast; field_simp; ring
  have hlo : ((cn * ((DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den : ℕ) : ℤ) -
        (cd : ℤ) * ((10 : ℤ) * u.num + (u.den : ℤ)) : ℤ) : ℚ) /
      ((cd * (DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den) : ℕ) : ℚ) =
      Exact.Interval.RationalTrig.cosTaylor x - (u / 100000000000000000000 + 1 / 1000000000000000000000) := by
    rw [← hval, ← herr]
    have h0 : ((DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt heDen)
    push_cast; field_simp
  have hhi : ((cn * ((DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den : ℕ) : ℤ) +
        (cd : ℤ) * ((10 : ℤ) * u.num + (u.den : ℤ)) : ℤ) : ℚ) /
      ((cd * (DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den) : ℕ) : ℚ) =
      Exact.Interval.RationalTrig.cosTaylor x + (u / 100000000000000000000 + 1 / 1000000000000000000000) := by
    rw [← hval, ← herr]
    have h0 : ((DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt heDen)
    push_cast; field_simp
  rw [ratLeFrac_eq lo _ _ hdE, fracLeRat_eq _ _ hdE hi, hlo, hhi]
  by_cases h0 : 0 ≤ u ∧ u ≤ 1
  · simp [h0.1, h0.2]
  · have hf : (decide (0 ≤ u) && decide (u ≤ 1)) = false := by
      apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h0 h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, false_iff, decide_eq_true_eq]
    rintro ⟨h1, h2, _, _⟩
    exact h0 ⟨h1, h2⟩

theorem cosineCurvature_check_eq (lo hi lower : ℚ) :
    (DiskCovering.N27.Lower.NativeKernel.rle 0 lo && DiskCovering.N27.Lower.NativeKernel.rle lo hi && DiskCovering.N27.Lower.NativeKernel.rle hi 1 &&
      (if DiskCovering.N27.Lower.NativeKernel.rle hi (Rat.divInt 1 2) then DiskCovering.N27.Lower.NativeKernel.checkCosTurn hi lower 2
       else if DiskCovering.N27.Lower.NativeKernel.rle (Rat.divInt 1 2) lo then DiskCovering.N27.Lower.NativeKernel.checkCosTurn lo lower 2
       else DiskCovering.N27.Lower.NativeKernel.rle lower (-1))) =
    Energy.Analytic.CosineCurvature.check lo hi lower := by
  have hhalf : Rat.divInt 1 2 = (1 / 2 : ℚ) := by rw [Rat.divInt_eq_div]; norm_num
  simp only [hhalf, checkCosTurn_eq, rle_eq]
  unfold Energy.Analytic.CosineCurvature.check
  rw [Bool.eq_iff_iff]
  by_cases hbox : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1
  · simp only [hbox.1, hbox.2.1, hbox.2.2, decide_true, Bool.and_self, Bool.true_and, and_self]
    by_cases hh : hi ≤ 1 / 2
    · simp only [hh, decide_true, ↓reduceIte]
    · simp only [hh, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hl : 1 / 2 ≤ lo
      · simp only [hl, decide_true, ↓reduceIte]
      · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
  · have hf : (decide (0 ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ 1)) = false := by
      apply Bool.eq_false_iff.mpr; intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hbox ⟨h.1.1, h.1.2, h.2⟩
    simp [hf, hbox]

theorem acosCheck_eq (lower angle : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.acosCheck lower angle = Exact.Interval.InverseTrigUpper.acosCheck lower angle := by
  unfold DiskCovering.N27.Lower.NativeKernel.acosCheck Exact.Interval.InverseTrigUpper.acosCheck
  simp only [rle_eq, threeHalves_eq, checkCosRadian_eq]
  by_cases h1 : 1 ≤ lower
  · simp [h1]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.eq_iff_iff]
    simp [Bool.and_eq_true, and_assoc]

theorem asinCheck_eq (upper angle : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.asinCheck upper angle = Exact.Interval.InverseTrigUpper.asinCheck upper angle := by
  unfold DiskCovering.N27.Lower.NativeKernel.asinCheck Exact.Interval.InverseTrigUpper.asinCheck
  simp only [rle_eq, threeHalves_eq, checkSinRadian_eq]
  rw [Bool.eq_iff_iff]
  simp [Bool.and_eq_true, and_assoc]

private theorem quadMinNonnegFrac_eq (radius : ℚ) (qn : ℤ) (qd : ℕ) (hqd : 0 < qd) (lo hi : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.quadMinNonnegFrac radius qn qd lo hi =
      decide (0 ≤ Exact.Interval.QuadraticCircleCap.quadraticMinimum radius ((qn : ℚ) / qd) lo hi) := by
  unfold DiskCovering.N27.Lower.NativeKernel.quadMinNonnegFrac Exact.Interval.QuadraticCircleCap.quadraticMinimum
  dsimp only
  have hrqD : 0 < radius.den * qd := Nat.mul_pos radius.den_pos hqd
  have hrq : ((radius.num * qn : ℤ) : ℚ) / ((radius.den * qd : ℕ) : ℚ) =
      radius * ((qn : ℚ) / qd) := by
    conv_rhs => rw [← Rat.num_div_den radius]
    push_cast; ring
  have h1 : decide (radius.num * qn * (lo.den : ℤ) ≤ lo.num * ((radius.den * qd : ℕ) : ℤ)) =
      decide (radius * ((qn : ℚ) / qd) ≤ lo) := by
    rw [← hrq]; exact fracLeRat_eq _ _ hrqD lo
  have h2 : decide (hi.num * ((radius.den * qd : ℕ) : ℤ) ≤ radius.num * qn * (hi.den : ℤ)) =
      decide (hi ≤ radius * ((qn : ℚ) / qd)) := by
    rw [← hrq]; exact ratLeFrac_eq hi _ _ hrqD
  rw [h1]
  by_cases hc1 : radius * ((qn : ℚ) / qd) ≤ lo
  · simp only [hc1, decide_true, ↓reduceIte]
    let base : ℚ := Rat.add (Rat.mul lo lo) (Rat.sub (Rat.mul radius radius) 1)
    have hbase : base = lo ^ 2 + (radius ^ 2 - 1) := by
      change lo * lo + (radius * radius - 1) = _; ring
    have hbd : 0 < radius.den * qd * lo.den := Nat.mul_pos hrqD lo.den_pos
    have hcmp := fracLeRat_eq (2 * (radius.num * qn) * lo.num) (radius.den * qd * lo.den) hbd base
    have hlhs : (((2 : ℤ) * (radius.num * qn) * lo.num : ℤ) : ℚ) /
        ((radius.den * qd * lo.den : ℕ) : ℚ) = 2 * (radius * ((qn : ℚ) / qd)) * lo := by
      rw [← hrq]; conv_rhs => rw [← Rat.num_div_den lo]
      push_cast; ring
    rw [hlhs] at hcmp
    conv_rhs at hcmp => rw [hbase]
    change DiskCovering.N27.Lower.NativeKernel.fracLeRat ((2 : ℤ) * (radius.num * qn) * lo.num)
      (radius.den * qd * lo.den) base = _
    rw [hcmp, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor <;> intro h <;> linarith
  · simp only [hc1, decide_false, Bool.false_eq_true, ↓reduceIte, h2]
    by_cases hc2 : hi ≤ radius * ((qn : ℚ) / qd)
    · simp only [hc2, decide_true, ↓reduceIte]
      let base : ℚ := Rat.add (Rat.mul hi hi) (Rat.sub (Rat.mul radius radius) 1)
      have hbase : base = hi ^ 2 + (radius ^ 2 - 1) := by
        change hi * hi + (radius * radius - 1) = _; ring
      have hbd : 0 < radius.den * qd * hi.den := Nat.mul_pos hrqD hi.den_pos
      have hcmp := fracLeRat_eq (2 * (radius.num * qn) * hi.num) (radius.den * qd * hi.den) hbd base
      have hlhs : (((2 : ℤ) * (radius.num * qn) * hi.num : ℤ) : ℚ) /
          ((radius.den * qd * hi.den : ℕ) : ℚ) = 2 * (radius * ((qn : ℚ) / qd)) * hi := by
        rw [← hrq]; conv_rhs => rw [← Rat.num_div_den hi]
        push_cast; ring
      rw [hlhs] at hcmp
      conv_rhs at hcmp => rw [hbase]
      change DiskCovering.N27.Lower.NativeKernel.fracLeRat ((2 : ℤ) * (radius.num * qn) * hi.num)
        (radius.den * qd * hi.den) base = _
      rw [hcmp, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      constructor <;> intro h <;> linarith
    · simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte]
      let r2m1 : ℚ := Rat.sub (Rat.mul radius radius) 1
      have hr2m1 : r2m1 = radius ^ 2 - 1 := by change radius * radius - 1 = _; ring
      have hbd : 0 < (radius.den * qd) * (radius.den * qd) := Nat.mul_pos hrqD hrqD
      have hcmp := fracLeRat_eq ((radius.num * qn) * (radius.num * qn))
        ((radius.den * qd) * (radius.den * qd)) hbd r2m1
      have hlhs : (((radius.num * qn) * (radius.num * qn) : ℤ) : ℚ) /
          (((radius.den * qd) * (radius.den * qd) : ℕ) : ℚ) = (radius * ((qn : ℚ) / qd)) ^ 2 := by
        rw [← hrq]; push_cast; ring
      rw [hlhs] at hcmp
      conv_rhs at hcmp => rw [hr2m1]
      change DiskCovering.N27.Lower.NativeKernel.fracLeRat ((radius.num * qn) * (radius.num * qn))
        ((radius.den * qd) * (radius.den * qd)) r2m1 = _
      rw [hcmp, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      constructor <;> intro h <;> linarith

theorem quadCircleCapCheck_eq (radius : ℚ) (box : Bounds) (angle : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.quadCircleCapCheck radius (toRB box) angle =
      Exact.Interval.QuadraticCircleCap.check radius box angle := by
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.quadCircleCapCheck Exact.Interval.QuadraticCircleCap.check Exact.Interval.RationalTrig.checkCosRadian
    Exact.Interval.RationalTrig.cosRadianBounds
  dsimp only
  simp only [threeHalves_eq, rlt_eq, rle_eq, rabs_eq, toRB]
  obtain ⟨hpos, hval⟩ := cosTaylorFrac_spec angle
  set cn := (DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac angle.num angle.den).1
  set cd := (DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac angle.num angle.den).2
  have hE : 0 < DiskCovering.N27.Lower.NativeKernel.radErrDen := by decide
  have hdE : 0 < cd * DiskCovering.N27.Lower.NativeKernel.radErrDen := Nat.mul_pos hpos hE
  have hcd0 : (cd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hE0 : (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℚ) ≠ 0 := by
    unfold DiskCovering.N27.Lower.NativeKernel.radErrDen; norm_num
  have hlo : ((cn * (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℤ) - (cd : ℤ) : ℤ) : ℚ) /
      ((cd * DiskCovering.N27.Lower.NativeKernel.radErrDen : ℕ) : ℚ) =
      Exact.Interval.RationalTrig.cosTaylor angle - Exact.Interval.RationalTrig.radianError := by
    rw [← hval]; unfold Exact.Interval.RationalTrig.radianError DiskCovering.N27.Lower.NativeKernel.radErrDen
    push_cast; field_simp
  have hhi : ((cn * (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℤ) + (cd : ℤ) : ℤ) : ℚ) /
      ((cd * DiskCovering.N27.Lower.NativeKernel.radErrDen : ℕ) : ℚ) =
      Exact.Interval.RationalTrig.cosTaylor angle + Exact.Interval.RationalTrig.radianError := by
    rw [← hval]; unfold Exact.Interval.RationalTrig.radianError DiskCovering.N27.Lower.NativeKernel.radErrDen
    push_cast; field_simp
  have hneg1 : decide (-((cd * DiskCovering.N27.Lower.NativeKernel.radErrDen : ℕ) : ℤ) ≤
        cn * (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℤ) - (cd : ℤ)) =
      decide ((-1 : ℚ) ≤ Exact.Interval.RationalTrig.cosTaylor angle - Exact.Interval.RationalTrig.radianError) := by
    have h := ratLeFrac_eq (-1 : ℚ) (cn * (DiskCovering.N27.Lower.NativeKernel.radErrDen : ℤ) - (cd : ℤ))
      (cd * DiskCovering.N27.Lower.NativeKernel.radErrDen) hdE
    rw [hlo] at h
    unfold DiskCovering.N27.Lower.NativeKernel.ratLeFrac at h
    have hnum : (-1 : ℚ).num = -1 := rfl
    have hden1 : (-1 : ℚ).den = 1 := rfl
    simpa only [hnum, hden1, Nat.cast_one, mul_one, neg_mul, one_mul] using h
  rw [hneg1, quadMinNonnegFrac_eq radius _ _ hdE box.lo box.hi, hhi]
  by_cases hpre : 0 < radius ∧ 0 < box.lo ∧ box.lo ≤ box.hi ∧ 0 ≤ angle ∧ angle ≤ 3 / 2 ∧ |angle| ≤ 7
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpre
    have h6' : decide (|angle| ≤ DiskCovering.N27.Lower.NativeKernel.rnat 7) = true := by
      rw [decide_eq_true_eq]; exact h6
    simp only [h1, h2, h3, h4, h5, h6, h6', decide_true, Bool.and_self, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, and_self, true_and, and_true, le_refl]
  · have hf : (decide (0 < radius) && decide (0 < box.lo) && decide (box.lo ≤ box.hi) &&
        decide (0 ≤ angle) && decide (angle ≤ 3 / 2) && decide (|angle| ≤ DiskCovering.N27.Lower.NativeKernel.rnat 7)) = false := by
      apply Bool.eq_false_iff.mpr; intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hpre ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    simp only [hf, Bool.false_eq_true, ↓reduceIte, false_iff, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, _⟩⟩, _⟩
    exact hpre ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Harmonic cap tree bridge (`OneDeepStarChecker`) -/

def compileCapMode : Geometry.Circle.HarmonicCapTree.Mode → DiskCovering.N27.Lower.NativeKernel.CapMode
  | .direct => .direct
  | .increasing => .increasing
  | .decreasing => .decreasing

def compileCapTree : Geometry.Circle.HarmonicCapTree.Tree → DiskCovering.N27.Lower.NativeKernel.CapTree
  | .leaf mode v => .leaf (compileCapMode mode) v.angle (toRB v.root)
  | .split l r => .split (compileCapTree l) (compileCapTree r)

private theorem capValueCheck_eq (v : Geometry.Circle.HarmonicCapTree.ValueCertificate)
    (a : Fin 4 → Bounds) (z s : Bounds) (bound : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.capValueCheck v.angle (toRB v.root)
      (toRB (a 0)) (toRB (a 1)) (toRB (a 2)) (toRB (a 3)) (toRB z) (toRB s) bound =
    v.check a z s bound := by
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.capValueCheck Geometry.Circle.HarmonicCapTree.ValueCertificate.check
  have hpoly : DiskCovering.N27.Lower.NativeKernel.rbEnclose [toRB (a 0), toRB (a 1), toRB (a 2), toRB (a 3)] (toRB s) =
      toRB (Exact.Interval.IntervalPolynomial.enclose (Geometry.Circle.HarmonicCapTree.coefficients a) s) :=
    rbEnclose_eq [a 0, a 1, a 2, a 3] s
  have hser : DiskCovering.N27.Lower.NativeKernel.rbAdd (toRB (Exact.Interval.IntervalPolynomial.enclose (Geometry.Circle.HarmonicCapTree.coefficients a) s))
      (DiskCovering.N27.Lower.NativeKernel.rbMul (toRB z) (DiskCovering.N27.Lower.NativeKernel.rbPosInv (toRB s))) =
      toRB (Geometry.Circle.HarmonicCapTree.seriesBounds a z s) := by
    rw [rbPosInv_eq, rbMul_eq, rbAdd_eq]; rfl
  have hprod : DiskCovering.N27.Lower.NativeKernel.rbMul (toRB v.root) (toRB (Geometry.Circle.HarmonicCapTree.seriesBounds a z s)) =
      toRB (mulBounds v.root (Geometry.Circle.HarmonicCapTree.seriesBounds a z s)) := rbMul_eq _ _
  have hpow (q : ℚ) : Rat.mul q q = q ^ 2 := by change q * q = q ^ 2; ring
  have hr4 : DiskCovering.N27.Lower.NativeKernel.rnat 4 = (4 : ℚ) := rfl
  have hr2 : DiskCovering.N27.Lower.NativeKernel.rnat 2 = (2 : ℚ) := rfl
  dsimp only
  rw [hpoly, hser, hprod]
  simp only [hr4, hr2, toRB, hpow, rlt_eq, rle_eq, acosCheck_eq]
  by_cases h1 : 0 < s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 2 ∧ 0 ≤ v.root.lo ∧ 0 ≤ v.root.hi ∧
      v.root.lo ^ 2 ≤ 1 - s.hi ^ 2 / 4 ∧ 1 - s.lo ^ 2 / 4 ≤ v.root.hi ^ 2
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h1
    change (if !(decide (0 < s.lo) && decide (s.lo ≤ s.hi) && decide (s.hi ≤ 2) &&
        decide (0 ≤ v.root.lo) && decide (0 ≤ v.root.hi) &&
        decide (v.root.lo ^ 2 ≤ 1 - s.hi ^ 2 / 4) &&
        decide (1 - s.lo ^ 2 / 4 ≤ v.root.hi ^ 2)) then false
      else if !decide (v.angle + (mulBounds v.root (Geometry.Circle.HarmonicCapTree.seriesBounds a z s)).hi ≤ bound)
        then false else Exact.Interval.InverseTrigUpper.acosCheck (s.lo / 2) v.angle) = true ↔ _
    simp only [c1, c2, c3, c4, c5, c6, c7, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, true_and]
    by_cases h2 : v.angle + (mulBounds v.root (Geometry.Circle.HarmonicCapTree.seriesBounds a z s)).hi ≤ bound <;>
      simp [h2]
  · change (if !(decide (0 < s.lo) && decide (s.lo ≤ s.hi) && decide (s.hi ≤ 2) &&
        decide (0 ≤ v.root.lo) && decide (0 ≤ v.root.hi) &&
        decide (v.root.lo ^ 2 ≤ 1 - s.hi ^ 2 / 4) &&
        decide (1 - s.lo ^ 2 / 4 ≤ v.root.hi ^ 2)) then false else _) = true ↔ _
    have hf : (decide (0 < s.lo) && decide (s.lo ≤ s.hi) && decide (s.hi ≤ 2) &&
        decide (0 ≤ v.root.lo) && decide (0 ≤ v.root.hi) &&
        decide (v.root.lo ^ 2 ≤ 1 - s.hi ^ 2 / 4) &&
        decide (1 - s.lo ^ 2 / 4 ≤ v.root.hi ^ 2)) = false := by
      apply Bool.eq_false_iff.mpr; intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h1 ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff,
      Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨c1, c2, c3, c4, c5, c6, c7, _⟩, _⟩
    exact h1 ⟨c1, c2, c3, c4, c5, c6, c7⟩

private theorem capTreeCheckAux_eq (a : Fin 4 → Bounds) (z s : Bounds) (bound : ℚ)
    (t : Geometry.Circle.HarmonicCapTree.Tree) :
    DiskCovering.N27.Lower.NativeKernel.capTreeCheckAux
      (toRB (a 0)) (toRB (a 1)) (toRB (a 2)) (toRB (a 3)) (toRB z)
      ((Geometry.Circle.HarmonicCapTree.derivativeCoefficients a z).map toRB) bound (toRB s) (compileCapTree t) =
    t.check a z s bound := by
  induction t generalizing s with
  | leaf mode v =>
    cases mode with
    | direct =>
      exact capValueCheck_eq v a z s bound
    | increasing =>
      unfold compileCapTree compileCapMode DiskCovering.N27.Lower.NativeKernel.capTreeCheckAux Geometry.Circle.HarmonicCapTree.Tree.check
      rw [rbEnclose_eq, rbPoint_eq, capValueCheck_eq, rlt_eq, rle_eq, rle_eq, rle_eq]
      rw [Bool.eq_iff_iff]
      by_cases hc : 0 < s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 2 ∧
          0 ≤ (Geometry.Circle.HarmonicCapTree.derivativeBounds a z s).lo
      · obtain ⟨h1, h2, h3, h4⟩ := hc
        change (if decide (0 < s.lo) && decide (s.lo ≤ s.hi) && decide (s.hi ≤ 2) &&
            decide (0 ≤ (Geometry.Circle.HarmonicCapTree.derivativeBounds a z s).lo) then _ else false) = true ↔ _
        simp [h1, h2, h3, h4, toRB]
      · change (if decide (0 < s.lo) && decide (s.lo ≤ s.hi) && decide (s.hi ≤ 2) &&
            decide (0 ≤ (Geometry.Circle.HarmonicCapTree.derivativeBounds a z s).lo) then _ else false) = true ↔ _
        have hf : (decide (0 < s.lo) && decide (s.lo ≤ s.hi) && decide (s.hi ≤ 2) &&
            decide (0 ≤ (Geometry.Circle.HarmonicCapTree.derivativeBounds a z s).lo)) = false := by
          apply Bool.eq_false_iff.mpr; intro h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hc ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
        simp [hf, hc]
    | decreasing =>
      unfold compileCapTree compileCapMode DiskCovering.N27.Lower.NativeKernel.capTreeCheckAux Geometry.Circle.HarmonicCapTree.Tree.check
      rw [rbEnclose_eq, rbPoint_eq, capValueCheck_eq, rlt_eq, rle_eq, rle_eq, rle_eq]
      rw [Bool.eq_iff_iff]
      by_cases hc : 0 < s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 2 ∧
          (Geometry.Circle.HarmonicCapTree.derivativeBounds a z s).hi ≤ 0
      · obtain ⟨h1, h2, h3, h4⟩ := hc
        change (if decide (0 < s.lo) && decide (s.lo ≤ s.hi) && decide (s.hi ≤ 2) &&
            decide ((Geometry.Circle.HarmonicCapTree.derivativeBounds a z s).hi ≤ 0) then _ else false) = true ↔ _
        simp [h1, h2, h3, h4, toRB]
      · change (if decide (0 < s.lo) && decide (s.lo ≤ s.hi) && decide (s.hi ≤ 2) &&
            decide ((Geometry.Circle.HarmonicCapTree.derivativeBounds a z s).hi ≤ 0) then _ else false) = true ↔ _
        have hf : (decide (0 < s.lo) && decide (s.lo ≤ s.hi) && decide (s.hi ≤ 2) &&
            decide ((Geometry.Circle.HarmonicCapTree.derivativeBounds a z s).hi ≤ 0)) = false := by
          apply Bool.eq_false_iff.mpr; intro h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hc ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
        simp [hf, hc]
  | split l r ihl ihr =>
    unfold compileCapTree DiskCovering.N27.Lower.NativeKernel.capTreeCheckAux Geometry.Circle.HarmonicCapTree.Tree.check
    rw [rbLeft_eq, rbRight_eq, ihl, ihr]

theorem capTreeCheck_eq (a : Fin 4 → Bounds) (z s : Bounds) (bound : ℚ)
    (t : Geometry.Circle.HarmonicCapTree.Tree) :
    DiskCovering.N27.Lower.NativeKernel.capTreeCheck
      (toRB (a 0)) (toRB (a 1)) (toRB (a 2)) (toRB (a 3)) (toRB z) (toRB s) bound
      (compileCapTree t) =
    t.check a z s bound := by
  unfold DiskCovering.N27.Lower.NativeKernel.capTreeCheck
  have hd :
      [DiskCovering.N27.Lower.NativeKernel.rbScale (toRB z) (-4),
       DiskCovering.N27.Lower.NativeKernel.rbPoint 0,
       DiskCovering.N27.Lower.NativeKernel.rbSub (DiskCovering.N27.Lower.NativeKernel.rbScale (toRB (a 1)) (DiskCovering.N27.Lower.NativeKernel.rnat 4))
         (DiskCovering.N27.Lower.NativeKernel.rbPoint (DiskCovering.N27.Lower.NativeKernel.rnat 2)),
       DiskCovering.N27.Lower.NativeKernel.rbSub (DiskCovering.N27.Lower.NativeKernel.rbScale (toRB (a 2)) (DiskCovering.N27.Lower.NativeKernel.rnat 8)) (toRB (a 0)),
       DiskCovering.N27.Lower.NativeKernel.rbSub (DiskCovering.N27.Lower.NativeKernel.rbScale (toRB (a 3)) (DiskCovering.N27.Lower.NativeKernel.rnat 12))
         (DiskCovering.N27.Lower.NativeKernel.rbScale (toRB (a 1)) (DiskCovering.N27.Lower.NativeKernel.rnat 2)),
       DiskCovering.N27.Lower.NativeKernel.rbScale (toRB (a 2)) (-3),
       DiskCovering.N27.Lower.NativeKernel.rbScale (toRB (a 3)) (-4)] =
      (Geometry.Circle.HarmonicCapTree.derivativeCoefficients a z).map toRB := by
    simp only [Geometry.Circle.HarmonicCapTree.derivativeCoefficients, List.map_cons, List.map_nil,
      rbScale_eq, rbPoint_eq, rbSub_eq]
    rfl
  dsimp only
  rw [hd]
  exact capTreeCheckAux_eq a z s bound t

/-! ## Gram domination & affine dual bridges (`PhaseLeaf` / `CorrectedLeaf`) -/

def flatMat {m n : ℕ} (M : Fin m → Fin n → ℚ) : Array ℚ :=
  Array.ofFn (fun k : Fin (m * n) =>
    if hn : 0 < n then
      M ⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m n))⟩
        ⟨k.val % n, Nat.mod_lt _ hn⟩
    else 0)

theorem flatMat_get {m n : ℕ} (M : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) :
    (flatMat M)[i.val * n + j.val]! = M i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hlt : i.val * n + j.val < m * n := by
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
  rw [flatMat, getElem!_pos _ _ (by simp [hlt]), Array.getElem_ofFn]
  simp only [hn, ↓reduceDIte]
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> apply Fin.ext <;> assumption

private theorem array_set_get {α : Type} [Inhabited α] (arr : Array α) (idx k : Nat)
    (v : α) (hk : k < arr.size) :
    (arr.set! idx v)[k]! = if idx = k then v else arr[k]! := by
  rw [Array.set!_eq_setIfInBounds]
  have hk' : k < (arr.setIfInBounds idx v).size := by simp [hk]
  rw [getElem!_pos (arr.setIfInBounds idx v) k hk', getElem!_pos arr k hk,
    Array.getElem_setIfInBounds]

private theorem gramCheckPivots_iff {r : ℕ} (pivot : Fin r → ℚ) (k : Nat) :
    DiskCovering.N27.Lower.NativeKernel.gramCheckPivots (Array.ofFn pivot) r k = true ↔
      ∀ j : Fin r, k ≤ j.val → 0 ≤ pivot j := by
  unfold DiskCovering.N27.Lower.NativeKernel.gramCheckPivots
  split
  · rename_i hk
    have hp : (Array.ofFn pivot)[k]! = pivot ⟨k, hk⟩ := by
      rw [getElem!_pos _ _ (by simp [hk]), Array.getElem_ofFn]
    rw [hp, rle_eq]
    have ih := gramCheckPivots_iff pivot (k + 1)
    split
    · rename_i hcond
      rw [ih]
      have h0 : 0 ≤ pivot ⟨k, hk⟩ := of_decide_eq_true hcond
      constructor
      · intro hrest j hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact h0
        · exact hrest j hgt
      · intro hall j hgt
        exact hall j (by omega)
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (decide_eq_true (hall ⟨k, hk⟩ le_rfl))
  · rename_i hk
    simp only [true_iff]
    intro j hle; omega
termination_by r - k

private theorem gramDot_eq {n r : ℕ} (factor : Fin r → Fin n → ℚ) (pivot : Fin r → ℚ)
    (i j : Fin n) (k : Nat) (acc : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.gramDot n r (flatMat factor) (Array.ofFn pivot) i.val j.val k acc =
      acc + ∑ t : Fin r, if k ≤ t.val then pivot t * factor t i * factor t j else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.gramDot
  split
  · rename_i hk
    let kf : Fin r := ⟨k, hk⟩
    have hfki : (flatMat factor)[k * n + i.val]! = factor kf i := flatMat_get factor kf i
    have hfkj : (flatMat factor)[k * n + j.val]! = factor kf j := flatMat_get factor kf j
    have hpiv : (Array.ofFn pivot)[k]! = pivot kf := by
      rw [getElem!_pos _ _ (by simp [hk]), Array.getElem_ofFn]
    dsimp only
    rw [hfki, hfkj, hpiv]
    have hterm : (if factor kf i == 0 then acc
        else if factor kf j == 0 then acc
        else Rat.add acc (Rat.mul (Rat.mul (pivot kf) (factor kf i)) (factor kf j))) =
        acc + pivot kf * factor kf i * factor kf j := by
      by_cases hi0 : factor kf i = 0
      · simp [hi0]
      · simp only [beq_iff_eq, hi0, ↓reduceIte]
        by_cases hj0 : factor kf j = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte]; rfl
    rw [hterm, gramDot_eq factor pivot i j (k + 1)]
    have hsplit : (∑ t : Fin r, if k ≤ t.val then pivot t * factor t i * factor t j else 0) =
        pivot kf * factor kf i * factor kf j +
        ∑ t : Fin r, if k + 1 ≤ t.val then pivot t * factor t i * factor t j else 0 := by
      have hfun : (fun t : Fin r => if k ≤ t.val then pivot t * factor t i * factor t j else 0) =
          fun t : Fin r =>
            (if t = kf then pivot t * factor t i * factor t j else 0) +
            (if k + 1 ≤ t.val then pivot t * factor t i * factor t j else 0) := by
        funext t
        by_cases ht : t = kf
        · subst ht; simp [kf]
        · have hne : t.val ≠ k := fun h => ht (Fin.ext h)
          by_cases hle : k ≤ t.val
          · simp [ht, hle, show k + 1 ≤ t.val by omega]
          · simp [ht, hle, show ¬(k + 1 ≤ t.val) by omega]
      rw [hfun, Finset.sum_add_distrib]
      simp
    rw [hsplit, add_assoc]
  · rename_i hk
    have hzero : (∑ t : Fin r, if k ≤ t.val then pivot t * factor t i * factor t j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have hnot : ¬(k ≤ t.val) := by omega
      simp [hnot]
    rw [hzero, add_zero]
termination_by r - k

private theorem gramCheckRow_iff {n r : ℕ} (A : Fin n → Fin n → ℚ)
    (cert : Energy.Graph.GramDomination.Certificate n r) (i : Fin n) (j : Nat) :
    DiskCovering.N27.Lower.NativeKernel.gramCheckRow n r (flatMat A) (flatMat cert.factor)
      (Array.ofFn cert.pivot) i.val j = true ↔
    ∀ k : Fin n, j ≤ k.val →
      A i k = ∑ t, cert.pivot t * cert.factor t i * cert.factor t k := by
  unfold DiskCovering.N27.Lower.NativeKernel.gramCheckRow
  split
  · rename_i hj
    let jf : Fin n := ⟨j, hj⟩
    rw [gramDot_eq cert.factor cert.pivot i jf 0 0, flatMat_get A i jf]
    simp only [Nat.zero_le, ↓reduceIte, zero_add]
    have ih := gramCheckRow_iff A cert i (j + 1)
    split
    · rename_i hcond
      have heq : A i jf = ∑ t, cert.pivot t * cert.factor t i * cert.factor t jf :=
        (beq_iff_eq.mp hcond).symm
      rw [ih]
      constructor
      · intro hrest k hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact heq
        · exact hrest k hgt
      · intro hall k hgt
        exact hall k (by omega)
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (beq_iff_eq.mpr (hall jf le_rfl).symm)
  · rename_i hj
    simp only [true_iff]
    intro k hle; omega
termination_by n - j

private theorem gramCheckLoop_iff {n r : ℕ} (A : Fin n → Fin n → ℚ)
    (cert : Energy.Graph.GramDomination.Certificate n r) (i : Nat) :
    DiskCovering.N27.Lower.NativeKernel.gramCheckLoop n r (flatMat A) (flatMat cert.factor)
      (Array.ofFn cert.pivot) i = true ↔
    ∀ a : Fin n, i ≤ a.val → ∀ b : Fin n,
      A a b = ∑ t, cert.pivot t * cert.factor t a * cert.factor t b := by
  unfold DiskCovering.N27.Lower.NativeKernel.gramCheckLoop
  split
  · rename_i hi
    let af : Fin n := ⟨i, hi⟩
    have hrow := gramCheckRow_iff A cert af 0
    have ih := gramCheckLoop_iff A cert (i + 1)
    split
    · rename_i hcond
      rw [ih]
      constructor
      · intro hrest a hle b
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact hrow.mp hcond b (Nat.zero_le _)
        · exact hrest a hgt b
      · intro hall a hgt b
        exact hall a (by omega) b
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (hrow.mpr (fun b _ => hall af le_rfl b))
  · rename_i hi
    simp only [true_iff]
    intro a hle; omega
termination_by n - i

theorem gramCheckCore_eq {n r : ℕ} (A : Fin n → Fin n → ℚ)
    (cert : Energy.Graph.GramDomination.Certificate n r) :
    DiskCovering.N27.Lower.NativeKernel.gramCheckCore n r (flatMat A) (flatMat cert.factor) (Array.ofFn cert.pivot) =
      Energy.Graph.GramDomination.check A cert := by
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.gramCheckCore Energy.Graph.GramDomination.check
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      gramCheckPivots_iff, gramCheckLoop_iff]
  constructor
  · rintro ⟨hp, hf⟩
    exact ⟨fun a b => hf a (Nat.zero_le _) b, fun k => hp k (Nat.zero_le _)⟩
  · rintro ⟨hf, hp⟩
    exact ⟨fun k _ => hp k, fun a _ b => hf a b⟩

private theorem affineCheckPrices_iff {m : ℕ} (price : Fin m → ℚ) (j : Nat) :
    DiskCovering.N27.Lower.NativeKernel.affineCheckPrices (Array.ofFn price) m j = true ↔
      ∀ k : Fin m, j ≤ k.val → 0 ≤ price k := by
  unfold DiskCovering.N27.Lower.NativeKernel.affineCheckPrices
  split
  · rename_i hj
    have hp : (Array.ofFn price)[j]! = price ⟨j, hj⟩ := by
      rw [getElem!_pos _ _ (by simp [hj]), Array.getElem_ofFn]
    rw [hp, rle_eq]
    have ih := affineCheckPrices_iff price (j + 1)
    split
    · rename_i hcond
      rw [ih]
      have h0 : 0 ≤ price ⟨j, hj⟩ := of_decide_eq_true hcond
      constructor
      · intro hrest k hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact h0
        · exact hrest k hgt
      · intro hall k hgt
        exact hall k (by omega)
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (decide_eq_true (hall ⟨j, hj⟩ le_rfl))
  · rename_i hj
    simp only [true_iff]
    intro k hle; omega
termination_by m - j

private theorem affineAddPricedRow_spec {n m : ℕ} (pj : ℚ) (A : Fin m → Fin n → ℚ)
    (j : Fin m) (i : Nat) (priced : Array ℚ) (hp : priced.size = n) :
    let p' := DiskCovering.N27.Lower.NativeKernel.affineAddPricedRow n pj (flatMat A) (j.val * n) i priced
    p'.size = n ∧
    ∀ r : Fin n, p'[r.val]! = priced[r.val]! + (if i ≤ r.val then pj * A j r else 0) := by
  unfold DiskCovering.N27.Lower.NativeKernel.affineAddPricedRow
  split
  · rename_i hi
    let if_ : Fin n := ⟨i, hi⟩
    have ha : (flatMat A)[j.val * n + i]! = A j if_ := flatMat_get A j if_
    dsimp only
    rw [ha]
    have hp1 : (if A j if_ == 0 then priced
        else priced.set! i (Rat.add priced[i]! (Rat.mul pj (A j if_)))).size = n := by
      split <;> simp [hp]
    have ih := affineAddPricedRow_spec pj A j (i + 1) _ hp1
    refine ⟨ih.1, fun r => ?_⟩
    rw [ih.2 r]
    by_cases hr : r = if_
    · subst hr
      by_cases hz : A j if_ = 0
      · simp [if_, hz]
      · simp only [beq_iff_eq, hz, ↓reduceIte, if_,
          array_set_get priced i i _ (by rw [hp]; exact hi),
          show ¬(i + 1 ≤ i) by omega, add_zero, le_rfl]
        rfl
    · have hne : i ≠ r.val := fun h => hr (Fin.ext h.symm)
      have hstep : (if A j if_ == 0 then priced
          else priced.set! i (Rat.add priced[i]! (Rat.mul pj (A j if_))))[r.val]! = priced[r.val]! := by
        split
        · rfl
        · rw [array_set_get priced i r.val _ (by rw [hp]; exact r.isLt)]; simp [hne]
      rw [hstep]
      by_cases hle : i ≤ r.val
      · simp [hle, show i + 1 ≤ r.val by omega]
      · simp [hle, show ¬(i + 1 ≤ r.val) by omega]
  · rename_i hi
    refine ⟨hp, fun r => ?_⟩
    have : ¬(i ≤ r.val) := by omega
    simp [this]
termination_by n - i

private theorem affineAccumPriced_spec {n m : ℕ} (A : Fin m → Fin n → ℚ)
    (price : Fin m → ℚ) (j : Nat) (priced : Array ℚ) (hp : priced.size = n) :
    let p' := DiskCovering.N27.Lower.NativeKernel.affineAccumPriced n m (flatMat A) (Array.ofFn price) j priced
    p'.size = n ∧
    ∀ r : Fin n, p'[r.val]! = priced[r.val]! +
      ∑ k : Fin m, if j ≤ k.val then price k * A k r else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.affineAccumPriced
  split
  · rename_i hj
    let jf : Fin m := ⟨j, hj⟩
    have hpj : (Array.ofFn price)[j]! = price jf := by
      rw [getElem!_pos _ _ (by simp [hj]), Array.getElem_ofFn]
    dsimp only
    rw [hpj]
    have hsplit (r : Fin n) :
        (∑ k : Fin m, if j ≤ k.val then price k * A k r else 0) =
        price jf * A jf r + ∑ k : Fin m, if j + 1 ≤ k.val then price k * A k r else 0 := by
      have hfun : (fun k : Fin m => if j ≤ k.val then price k * A k r else 0) =
          fun k : Fin m => (if k = jf then price k * A k r else 0) +
            (if j + 1 ≤ k.val then price k * A k r else 0) := by
        funext k
        by_cases hk : k = jf
        · subst hk; simp [jf]
        · have hne : k.val ≠ j := fun h => hk (Fin.ext h)
          by_cases hle : j ≤ k.val
          · simp [hk, hle, show j + 1 ≤ k.val by omega]
          · simp [hk, hle, show ¬(j + 1 ≤ k.val) by omega]
      rw [hfun, Finset.sum_add_distrib]; simp [jf]
    by_cases hz : price jf = 0
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      have ih := affineAccumPriced_spec A price (j + 1) priced hp
      refine ⟨ih.1, fun r => ?_⟩
      rw [ih.2 r, hsplit r, hz, zero_mul, zero_add]
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      have hrow := affineAddPricedRow_spec (price jf) A jf 0 priced hp
      have ih := affineAccumPriced_spec A price (j + 1) _ hrow.1
      refine ⟨ih.1, fun r => ?_⟩
      rw [ih.2 r, hrow.2 r, hsplit r]
      simp only [Nat.zero_le, ↓reduceIte, add_assoc]
  · rename_i hj
    refine ⟨hp, fun r => ?_⟩
    have hzero : (∑ k : Fin m, if j ≤ k.val then price k * A k r else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hnot : ¬(j ≤ k.val) := by omega
      simp [hnot]
    rw [hzero, add_zero]
termination_by m - j

private theorem affineCheckPayments_iff {n m : ℕ} (S : Exact.Interval.AffineBound.System n m)
    (g : Fin n → Bounds) (c : Exact.Interval.AffineBound.Certificate n m) (priced : Array ℚ)
    (hpr : ∀ i : Fin n, priced[i.val]! = ∑ j, c.price j * S.A j i) (i : Nat) :
    DiskCovering.N27.Lower.NativeKernel.affineCheckPayments n (Array.ofFn fun r => toRB (S.box r))
      (Array.ofFn fun r => toRB (g r)) priced (Array.ofFn c.payment) i = true ↔
    ∀ r : Fin n, i ≤ r.val →
      c.payment r ≤ (Exact.Interval.AffineBound.residual S g c r).lo * (S.box r).lo ∧
      c.payment r ≤ (Exact.Interval.AffineBound.residual S g c r).lo * (S.box r).hi ∧
      c.payment r ≤ (Exact.Interval.AffineBound.residual S g c r).hi * (S.box r).lo ∧
      c.payment r ≤ (Exact.Interval.AffineBound.residual S g c r).hi * (S.box r).hi := by
  unfold DiskCovering.N27.Lower.NativeKernel.affineCheckPayments
  split
  · rename_i hi
    let rf : Fin n := ⟨i, hi⟩
    have hpay : (Array.ofFn c.payment)[i]! = c.payment rf := by
      rw [getElem!_pos _ _ (by simp [hi]), Array.getElem_ofFn]
    have hg : (Array.ofFn fun r => toRB (g r))[i]! = toRB (g rf) := by
      rw [getElem!_pos _ _ (by simp [hi]), Array.getElem_ofFn]
    have hbox : (Array.ofFn fun r => toRB (S.box r))[i]! = toRB (S.box rf) := by
      rw [getElem!_pos _ _ (by simp [hi]), Array.getElem_ofFn]
    dsimp only
    rw [hpay, hg, hbox, hpr rf, rle_eq, rle_eq, rle_eq, rle_eq]
    have hcond_iff :
        (decide (c.payment rf ≤ Rat.mul (Rat.sub (g rf).lo (∑ j, c.price j * S.A j rf)) (S.box rf).lo) &&
         decide (c.payment rf ≤ Rat.mul (Rat.sub (g rf).lo (∑ j, c.price j * S.A j rf)) (S.box rf).hi) &&
         decide (c.payment rf ≤ Rat.mul (Rat.sub (g rf).hi (∑ j, c.price j * S.A j rf)) (S.box rf).lo) &&
         decide (c.payment rf ≤ Rat.mul (Rat.sub (g rf).hi (∑ j, c.price j * S.A j rf)) (S.box rf).hi)) = true ↔
        (c.payment rf ≤ (Exact.Interval.AffineBound.residual S g c rf).lo * (S.box rf).lo ∧
         c.payment rf ≤ (Exact.Interval.AffineBound.residual S g c rf).lo * (S.box rf).hi ∧
         c.payment rf ≤ (Exact.Interval.AffineBound.residual S g c rf).hi * (S.box rf).lo ∧
         c.payment rf ≤ (Exact.Interval.AffineBound.residual S g c rf).hi * (S.box rf).hi) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Exact.Interval.AffineBound.residual, and_assoc]
      rfl
    have ih := affineCheckPayments_iff S g c priced hpr (i + 1)
    split
    · rename_i hcond
      rw [ih]
      have hcur := hcond_iff.mp hcond
      constructor
      · intro hrest r hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact hcur
        · exact hrest r hgt
      · intro hall r hgt
        exact hall r (by omega)
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (hcond_iff.mpr (hall rf le_rfl))
  · rename_i hi
    simp only [true_iff]
    intro r hle; omega
termination_by n - i

theorem affineBoundCheckCore_eq {n m : ℕ} (S : Exact.Interval.AffineBound.System n m)
    (g : Fin n → Bounds) (c : Exact.Interval.AffineBound.Certificate n m) :
    DiskCovering.N27.Lower.NativeKernel.affineBoundCheckCore n m (flatMat S.A)
      (Array.ofFn fun r => toRB (S.box r)) (Array.ofFn fun r => toRB (g r))
      (Array.ofFn c.price) (Array.ofFn c.payment) =
    Exact.Interval.AffineBound.check S g c := by
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.affineBoundCheckCore Exact.Interval.AffineBound.check
  rw [decide_eq_true_eq]
  have hpr := affineAccumPriced_spec S.A c.price 0 (Array.replicate n (0 : ℚ)) (by simp)
  have hpr_eq (r : Fin n) :
      (DiskCovering.N27.Lower.NativeKernel.affineAccumPriced n m (flatMat S.A) (Array.ofFn c.price) 0
        (Array.replicate n 0))[r.val]! = ∑ j, c.price j * S.A j r := by
    have hrep : (Array.replicate n (0 : ℚ))[r.val]! = 0 := by
      rw [getElem!_pos _ _ (by simp [r.isLt]), Array.getElem_replicate]
    simpa [hrep] using hpr.2 r
  by_cases hp : ∀ j : Fin m, 0 ≤ c.price j
  · have hpb : DiskCovering.N27.Lower.NativeKernel.affineCheckPrices (Array.ofFn c.price) m 0 = true :=
      (affineCheckPrices_iff c.price 0).mpr (fun j _ => hp j)
    simp only [hpb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, implies_true, true_and]
    rw [affineCheckPayments_iff S g c _ hpr_eq 0]
    constructor
    · intro h r; exact h r (Nat.zero_le _)
    · intro h r _; exact h r
  · have hpb : DiskCovering.N27.Lower.NativeKernel.affineCheckPrices (Array.ofFn c.price) m 0 = false :=
      Bool.eq_false_iff.mpr (fun h => hp (fun j => (affineCheckPrices_iff c.price 0).mp h j (Nat.zero_le _)))
    simp [hpb, hp]

private theorem affineSumPriceRhs_eq {m : ℕ} (rhs price : Fin m → ℚ) (j : Nat) (acc : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.affineSumPriceRhs m (Array.ofFn rhs) (Array.ofFn price) j acc =
      acc + ∑ k : Fin m, if j ≤ k.val then price k * rhs k else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.affineSumPriceRhs
  split
  · rename_i hj
    let jf : Fin m := ⟨j, hj⟩
    have hp : (Array.ofFn price)[j]! = price jf := by
      rw [getElem!_pos _ _ (by simp [hj]), Array.getElem_ofFn]
    have hr : (Array.ofFn rhs)[j]! = rhs jf := by
      rw [getElem!_pos _ _ (by simp [hj]), Array.getElem_ofFn]
    dsimp only
    rw [hp, hr]
    have hterm : (if price jf == 0 then acc else Rat.add acc (Rat.mul (price jf) (rhs jf))) =
        acc + price jf * rhs jf := by
      by_cases hz : price jf = 0
      · simp [hz]
      · simp [hz]; rfl
    rw [hterm, affineSumPriceRhs_eq rhs price (j + 1)]
    have hsplit : (∑ k : Fin m, if j ≤ k.val then price k * rhs k else 0) =
        price jf * rhs jf + ∑ k : Fin m, if j + 1 ≤ k.val then price k * rhs k else 0 := by
      have hfun : (fun k : Fin m => if j ≤ k.val then price k * rhs k else 0) =
          fun k : Fin m => (if k = jf then price k * rhs k else 0) +
            (if j + 1 ≤ k.val then price k * rhs k else 0) := by
        funext k
        by_cases hk : k = jf
        · subst hk; simp [jf]
        · have hne : k.val ≠ j := fun h => hk (Fin.ext h)
          by_cases hle : j ≤ k.val
          · simp [hk, hle, show j + 1 ≤ k.val by omega]
          · simp [hk, hle, show ¬(j + 1 ≤ k.val) by omega]
      rw [hfun, Finset.sum_add_distrib]; simp [jf]
    rw [hsplit, add_assoc]
  · rename_i hj
    have hzero : (∑ k : Fin m, if j ≤ k.val then price k * rhs k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hnot : ¬(j ≤ k.val) := by omega
      simp [hnot]
    rw [hzero, add_zero]
termination_by m - j

private theorem affineSumPayments_eq {n : ℕ} (payment : Fin n → ℚ) (i : Nat) (acc : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.affineSumPayments n (Array.ofFn payment) i acc =
      acc + ∑ k : Fin n, if i ≤ k.val then payment k else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.affineSumPayments
  split
  · rename_i hi
    let if_ : Fin n := ⟨i, hi⟩
    have hp : (Array.ofFn payment)[i]! = payment if_ := by
      rw [getElem!_pos _ _ (by simp [hi]), Array.getElem_ofFn]
    rw [hp, affineSumPayments_eq payment (i + 1)]
    have hsplit : (∑ k : Fin n, if i ≤ k.val then payment k else 0) =
        payment if_ + ∑ k : Fin n, if i + 1 ≤ k.val then payment k else 0 := by
      have hfun : (fun k : Fin n => if i ≤ k.val then payment k else 0) =
          fun k : Fin n => (if k = if_ then payment k else 0) +
            (if i + 1 ≤ k.val then payment k else 0) := by
        funext k
        by_cases hk : k = if_
        · subst hk; simp [if_]
        · have hne : k.val ≠ i := fun h => hk (Fin.ext h)
          by_cases hle : i ≤ k.val
          · simp [hk, hle, show i + 1 ≤ k.val by omega]
          · simp [hk, hle, show ¬(i + 1 ≤ k.val) by omega]
      rw [hfun, Finset.sum_add_distrib]; simp [if_]
    rw [hsplit]
    change (acc + payment if_) + _ = _
    ring
  · rename_i hi
    have hzero : (∑ k : Fin n, if i ≤ k.val then payment k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hnot : ¬(i ≤ k.val) := by omega
      simp [hnot]
    rw [hzero, add_zero]
termination_by n - i

theorem affineBoundValueCore_eq {n m : ℕ} (S : Exact.Interval.AffineBound.System n m)
    (c : Exact.Interval.AffineBound.Certificate n m) :
    DiskCovering.N27.Lower.NativeKernel.affineBoundValueCore n m (Array.ofFn S.rhs) (Array.ofFn c.price)
      (Array.ofFn c.payment) = Exact.Interval.AffineBound.value S c := by
  unfold DiskCovering.N27.Lower.NativeKernel.affineBoundValueCore Exact.Interval.AffineBound.value
  rw [affineSumPriceRhs_eq S.rhs c.price 0 0, affineSumPayments_eq c.payment 0 0]
  simp only [Nat.zero_le, ↓reduceIte, zero_add]
  rfl

/-! ## Rank-1 outer-product sum bridge (`CorrectedLeaf.correctedMatrix`) -/

private theorem addOuterRow_size (n : ℕ) (w : ℚ) (v : Array ℚ) (base i j : ℕ) (mat : Array ℚ) :
    (DiskCovering.N27.Lower.NativeKernel.addOuterRow n w v base i j mat).size = mat.size := by
  unfold DiskCovering.N27.Lower.NativeKernel.addOuterRow
  split
  · dsimp only
    rw [addOuterRow_size n w v base i (j + 1)]
    split <;> simp [Array.set!_eq_setIfInBounds]
  · rfl
termination_by n - j

private theorem addOuterRow_get {n : ℕ} (w : ℚ) (v : Array ℚ) (base : ℕ) (i : Fin n) (j : ℕ)
    (mat : Array ℚ) (hsz : mat.size = n * n) (a b : Fin n) :
    (DiskCovering.N27.Lower.NativeKernel.addOuterRow n w v base i.val j mat)[a.val * n + b.val]! =
      mat[a.val * n + b.val]! +
        if a = i ∧ j ≤ b.val then w * v[base + b.val]! else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.addOuterRow
  split
  · rename_i hj
    have hidx : i.val * n + j < n * n := by
      calc i.val * n + j < i.val * n + n := Nat.add_lt_add_left hj _
        _ = (i.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
    have hab : a.val * n + b.val < n * n := by
      calc a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt _
        _ = (a.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n a.isLt
    have hsz' : (if v[base + j]! == 0 then mat
        else mat.set! (i.val * n + j) (Rat.add (mat[i.val * n + j]!) (Rat.mul w (v[base + j]!)))).size = n * n := by
      split <;> simp [Array.set!_eq_setIfInBounds, hsz]
    dsimp only
    rw [addOuterRow_get w v base i (j + 1) _ hsz' a b]
    have hstep : (if v[base + j]! == 0 then mat
        else mat.set! (i.val * n + j) (Rat.add (mat[i.val * n + j]!) (Rat.mul w (v[base + j]!))))[a.val * n + b.val]! =
        mat[a.val * n + b.val]! + if a = i ∧ b.val = j then w * v[base + j]! else 0 := by
      by_cases hv0 : v[base + j]! = 0
      · simp [hv0]
      · simp only [beq_iff_eq, hv0, ↓reduceIte]
        have hab' : a.val * n + b.val < mat.size := by omega
        have hget : (mat.setIfInBounds (i.val * n + j)
            (Rat.add (mat[i.val * n + j]!) (Rat.mul w (v[base + j]!))))[a.val * n + b.val]'(by simp [hsz, hab]) =
            if i.val * n + j = a.val * n + b.val then
              Rat.add (mat[i.val * n + j]!) (Rat.mul w (v[base + j]!))
            else mat[a.val * n + b.val]'hab' := by
          rw [Array.getElem_setIfInBounds]
        rw [Array.set!_eq_setIfInBounds, getElem!_pos _ _ (by simp [hsz, hab]), hget]
        by_cases heq : i.val * n + j = a.val * n + b.val
        · have ha : a = i := by
            apply Fin.ext
            have hdiv := congrArg (· / n) heq
            have hd1 : (i.val * n + j) / n = i.val := by
              rw [Nat.mul_comm, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt),
                Nat.div_eq_of_lt hj, add_zero]
            have hd2 : (a.val * n + b.val) / n = a.val := by
              rw [Nat.mul_comm, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt),
                Nat.div_eq_of_lt b.isLt, add_zero]
            omega
          have hb : b.val = j := by
            have h1 : a.val = i.val := congrArg Fin.val ha
            rw [h1] at heq; omega
          simp only [heq, ↓reduceIte, ha, hb, and_self]
          rfl
        · have hne : ¬(a = i ∧ b.val = j) := by
            rintro ⟨rfl, rfl⟩; exact heq rfl
          simp only [heq, ↓reduceIte, hne, add_zero]
          exact (getElem!_pos mat (a.val * n + b.val) hab').symm
    rw [hstep, add_assoc]
    congr 1
    by_cases ha : a = i
    · by_cases hbj : b.val = j
      · simp [ha, hbj]
      · by_cases hle : j ≤ b.val
        · simp [ha, hbj, hle, show j + 1 ≤ b.val by omega]
        · simp [ha, hbj, hle, show ¬(j + 1 ≤ b.val) by omega]
    · simp [ha]
  · rename_i hj
    have hnot : ¬(a = i ∧ j ≤ b.val) := by
      rintro ⟨_, hle⟩; omega
    simp [hnot]
termination_by n - j

private theorem addOuterLoop_size (n : ℕ) (wk : ℚ) (v : Array ℚ) (base i : ℕ) (mat : Array ℚ) :
    (DiskCovering.N27.Lower.NativeKernel.addOuterLoop n wk v base i mat).size = mat.size := by
  unfold DiskCovering.N27.Lower.NativeKernel.addOuterLoop
  split
  · dsimp only
    rw [addOuterLoop_size n wk v base (i + 1)]
    split
    · rfl
    · exact addOuterRow_size n _ v base i 0 mat
  · rfl
termination_by n - i

private theorem addOuterLoop_get {n : ℕ} (wk : ℚ) (v : Array ℚ) (base i : ℕ)
    (mat : Array ℚ) (hsz : mat.size = n * n) (a b : Fin n) :
    (DiskCovering.N27.Lower.NativeKernel.addOuterLoop n wk v base i mat)[a.val * n + b.val]! =
      mat[a.val * n + b.val]! +
        if i ≤ a.val then wk * v[base + a.val]! * v[base + b.val]! else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.addOuterLoop
  split
  · rename_i hi
    let if_ : Fin n := ⟨i, hi⟩
    have hsz' : (if v[base + i]! == 0 then mat
        else DiskCovering.N27.Lower.NativeKernel.addOuterRow n (Rat.mul wk (v[base + i]!)) v base i 0 mat).size = n * n := by
      split
      · exact hsz
      · rw [addOuterRow_size, hsz]
    dsimp only
    rw [addOuterLoop_get wk v base (i + 1) _ hsz' a b]
    have hstep : (if v[base + i]! == 0 then mat
        else DiskCovering.N27.Lower.NativeKernel.addOuterRow n (Rat.mul wk (v[base + i]!)) v base i 0 mat)[a.val * n + b.val]! =
        mat[a.val * n + b.val]! + if a = if_ then wk * v[base + i]! * v[base + b.val]! else 0 := by
      by_cases hv0 : v[base + i]! = 0
      · simp [hv0]
      · simp only [beq_iff_eq, hv0, ↓reduceIte]
        rw [addOuterRow_get (Rat.mul wk (v[base + i]!)) v base if_ 0 mat hsz a b]
        simp only [Nat.zero_le, and_true]; rfl
    rw [hstep, add_assoc]
    congr 1
    by_cases ha : a = if_
    · subst ha; simp [if_]
    · have hne : a.val ≠ i := fun h => ha (Fin.ext h)
      by_cases hle : i ≤ a.val
      · simp [ha, hle, show i + 1 ≤ a.val by omega]
      · simp [ha, hle, show ¬(i + 1 ≤ a.val) by omega]
  · rename_i hi
    have hnot : ¬(i ≤ a.val) := by omega
    simp [hnot]
termination_by n - i

private theorem addOuterSumAux_size (n m : ℕ) (w v : Array ℚ) (k : ℕ) (mat : Array ℚ) :
    (DiskCovering.N27.Lower.NativeKernel.addOuterSumAux n m w v k mat).size = mat.size := by
  unfold DiskCovering.N27.Lower.NativeKernel.addOuterSumAux
  split
  · dsimp only
    rw [addOuterSumAux_size n m w v (k + 1)]
    split
    · rfl
    · exact addOuterLoop_size n _ v (k * n) 0 mat
  · rfl
termination_by m - k

private theorem addOuterSumAux_get {n m : ℕ} (w : Fin m → ℚ) (v : Fin m → Fin n → ℚ) (k : ℕ)
    (mat : Array ℚ) (hsz : mat.size = n * n) (a b : Fin n) :
    (DiskCovering.N27.Lower.NativeKernel.addOuterSumAux n m (Array.ofFn w) (flatMat v) k mat)[a.val * n + b.val]! =
      mat[a.val * n + b.val]! +
        ∑ t : Fin m, if k ≤ t.val then w t * v t a * v t b else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.addOuterSumAux
  split
  · rename_i hk
    let kf : Fin m := ⟨k, hk⟩
    have hwk : (Array.ofFn w)[k]! = w kf := by
      rw [getElem!_pos _ _ (by simp [hk]), Array.getElem_ofFn]
    have hsz' : (if (Array.ofFn w)[k]! == 0 then mat
        else DiskCovering.N27.Lower.NativeKernel.addOuterLoop n ((Array.ofFn w)[k]!) (flatMat v) (k * n) 0 mat).size = n * n := by
      split
      · exact hsz
      · rw [addOuterLoop_size, hsz]
    dsimp only
    rw [addOuterSumAux_get w v (k + 1) _ hsz' a b]
    have hstep : (if (Array.ofFn w)[k]! == 0 then mat
        else DiskCovering.N27.Lower.NativeKernel.addOuterLoop n ((Array.ofFn w)[k]!) (flatMat v) (k * n) 0 mat)[a.val * n + b.val]! =
        mat[a.val * n + b.val]! + w kf * v kf a * v kf b := by
      rw [hwk]
      by_cases hw0 : w kf = 0
      · simp [hw0]
      · simp only [beq_iff_eq, hw0, ↓reduceIte]
        rw [addOuterLoop_get (w kf) (flatMat v) (k * n) 0 mat hsz a b]
        simp only [Nat.zero_le, ↓reduceIte]
        have hk' : k = kf.val := rfl
        rw [hk', flatMat_get v kf a, flatMat_get v kf b]
    rw [hstep, add_assoc]
    congr 1
    have hfun : (fun t : Fin m => if k ≤ t.val then w t * v t a * v t b else 0) =
        fun t : Fin m =>
          (if t = kf then w t * v t a * v t b else 0) +
          (if k + 1 ≤ t.val then w t * v t a * v t b else 0) := by
      funext t
      by_cases ht : t = kf
      · subst ht; simp [kf]
      · have hne : t.val ≠ k := fun h => ht (Fin.ext h)
        by_cases hle : k ≤ t.val
        · simp [ht, hle, show k + 1 ≤ t.val by omega]
        · simp [ht, hle, show ¬(k + 1 ≤ t.val) by omega]
    rw [hfun, Finset.sum_add_distrib]
    simp
  · rename_i hk
    have hzero : (∑ t : Fin m, if k ≤ t.val then w t * v t a * v t b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have hnot : ¬(k ≤ t.val) := by omega
      simp [hnot]
    rw [hzero, add_zero]
termination_by m - k

theorem correctedMatrixCore_eq_flatMat {n e q : ℕ}
    (hWeight : Fin e → ℚ) (freq : Fin e → Fin n → ℚ)
    (beta : Fin q → ℚ) (vec : Fin q → Fin n → ℚ) :
    DiskCovering.N27.Lower.NativeKernel.correctedMatrixCore n e q
      (Array.ofFn hWeight) (flatMat freq) (Array.ofFn beta) (flatMat vec) =
    flatMat (fun i j =>
      (∑ k : Fin e, hWeight k * freq k i * freq k j) +
      (∑ k : Fin q, beta k * vec k i * vec k j)) := by
  unfold DiskCovering.N27.Lower.NativeKernel.correctedMatrixCore
  have hsz0 : (Array.replicate (n * n) (0 : ℚ)).size = n * n := Array.size_replicate
  have hsz1 : (DiskCovering.N27.Lower.NativeKernel.addOuterSumAux n e (Array.ofFn hWeight) (flatMat freq) 0
      (Array.replicate (n * n) 0)).size = n * n := by
    rw [addOuterSumAux_size, hsz0]
  have hsz2 : (DiskCovering.N27.Lower.NativeKernel.addOuterSumAux n q (Array.ofFn beta) (flatMat vec) 0
      (DiskCovering.N27.Lower.NativeKernel.addOuterSumAux n e (Array.ofFn hWeight) (flatMat freq) 0
        (Array.replicate (n * n) 0))).size = n * n := by
    rw [addOuterSumAux_size, hsz1]
  apply Array.ext
  · rw [hsz2]; simp [flatMat]
  · intro idx hlt1 hlt2
    have hidx : idx < n * n := by simpa [hsz2] using hlt1
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp at hidx
      · exact hpos
    let a : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hidx (Nat.mul_comm n n))⟩
    let b : Fin n := ⟨idx % n, Nat.mod_lt _ hn⟩
    have hdecomp : a.val * n + b.val = idx := by
      dsimp [a, b]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
    let lhsArr := DiskCovering.N27.Lower.NativeKernel.addOuterSumAux n q (Array.ofFn beta) (flatMat vec) 0
      (DiskCovering.N27.Lower.NativeKernel.addOuterSumAux n e (Array.ofFn hWeight) (flatMat freq) 0
        (Array.replicate (n * n) 0))
    let rhsArr := flatMat (fun i j =>
      (∑ k : Fin e, hWeight k * freq k i * freq k j) +
      (∑ k : Fin q, beta k * vec k i * vec k j))
    have hL : lhsArr[idx]'hlt1 = lhsArr[a.val * n + b.val]! := by
      rw [hdecomp, getElem!_pos lhsArr idx hlt1]
    have hR : rhsArr[idx]'hlt2 = rhsArr[a.val * n + b.val]! := by
      rw [hdecomp, getElem!_pos rhsArr idx hlt2]
    change lhsArr[idx]'hlt1 = rhsArr[idx]'hlt2
    rw [hL, hR]
    dsimp only [lhsArr, rhsArr]
    rw [flatMat_get, addOuterSumAux_get beta vec 0 _ hsz1 a b,
      addOuterSumAux_get hWeight freq 0 _ hsz0 a b]
    have h0 : (Array.replicate (n * n) (0 : ℚ))[a.val * n + b.val]! = 0 := by
      rw [getElem!_pos _ _ (by omega)]; simp
    simp only [h0, Nat.zero_le, ↓reduceIte, zero_add]

end DiskCovering.N27.Lower.Classification.NativeKernelBridge
