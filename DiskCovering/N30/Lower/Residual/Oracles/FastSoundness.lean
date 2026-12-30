module

public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Exact.CoordinateMVT
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
public import DiskCovering.Exact.Interval.RationalTrigBounds
import Mathlib.Tactic

@[expose] public section

/-!
Kernel-checked real soundness of the fast `Iv48` (`2^48` unboxed `Int64`/`UInt64`)
and `S64` (`2^64` fixed-point `Int`) `VoronoiK2` branch-and-bound engines across all
eight query classes:
- `H_face` (precomputed canonical coarse triangle mesh, 3-corner factored `b`,
  uniform-`ρ` factored signed-MVT, and tied-corner directional MVT);
- `T_pad` (CCW & CW virtual leaf pad triangle oracle with `sinc` and completed-square
  quadratics);
- `BoundaryOracle` (`C_ORD`, `C_CUT`, `C_ADJ`, `C_LEAF`, `C_E2`: exact `r² = 0`
  diagonal check, `enforceLo` diagonal-angle `η` clamp, effective-edge absorption
  and `(3/5, 4/5)` Cauchy-Schwarz linear-shift domination, monotone `z`-trimming,
  flat-face and 2D curved-surface chain-rule collapse on `d_ang`, `d_len`, and
  `|β_i - β_j|`, and 128-bit `(D_max, D_max, 2α)` closed form);
- `Eq8` (midpoint affine minorant for `sin²(d / 2)` using fast table-based trig).

All arithmetic is exact (`Nat`, `Int`, `Int64`, `UInt64`, `ℚ`, `Bool`) with zero
floating-point values, unproven placeholders, custom axioms, unsafe code, or
`native_decide`. Pure search hints
(lookup guesses, Newton steps, anchor choices, split scores, and refutation branches)
require no optimality proofs; soundness relies strictly on verified outward
postconditions and `.ok` branches.
-/

namespace DiskCovering.N30.Lower.Residual.Oracles.FastSoundness

open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Exact.CoordinateMVT
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec sOfX betaOfX alphaMax xMax betaOfS chordSq halfChord
   dxI dxJ dyI dyJ geomEtaI boundaryObj BoundaryDomain
   sOfX_sq_pos sOfX_sq sOfX_pos Q_sub_cos_pos betaOfX_mem_Icc_pi betaOfX_mem
   betaOfX_eq_betaOfS exists_x_of_s hasDerivAt_sOfX hasDerivAt_betaOfX
   chordSq_eq_cos dxI_eq_cos dxJ_eq_cos dxI_sq_add_dyI_sq dxJ_sq_add_dyJ_sq
   geomEtaI_eq_atan_branch1 geomEtaI_eq_atan_branch2 geomEtaI_eq_atan_branch3
   smoothEtaI SmoothBranchCond smoothBranchCond_chordSq_pos smoothEtaI_eq_geom
   hasDerivAt_smoothEtaI_si hasDerivAt_smoothEtaI_sj hasDerivAt_smoothEtaI_d
   smoothBoundaryObj dBoundaryDsi dBoundaryDsj dBoundaryDd
   dSmoothBoundaryDxi dSmoothBoundaryDxj
   hasDerivAt_chordSq_si hasDerivAt_chordSq_sj hasDerivAt_chordSq_d
   hasDerivAt_smoothBoundaryObj_xi hasDerivAt_smoothBoundaryObj_xj
   hasDerivAt_smoothBoundaryObj_d)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec faceLinC faceQuadA faceQuadB faceObj FaceDomain
   two_mul_sin_prod_eq_half_sin_two_sum faceGradComp
   PadSpec padObj PadDomain smoothPadObj dPadDu dPadDv dPadDth)

/-! ## Section 1: Pure Real-Analysis Lemmas & 128-Bit Constant Enclosures -/

/-- Certified 128-bit endpoints for `π * 2^128`, `α * 2^128`, and `√(Q² - 1) * 2^128`
at `Q = 10^9 / 218039432`. -/
def piLo128 : Int := 1069028584064966747859680373161870783300
def piHi128 : Int := 1069028584064966747859680373161870783301
def n30AlphaLo128 : Int := 74795805085205935387084711927243215396
def n30AlphaHi128 : Int := 74795805085205935387084711927243215397
def n30SMaxLo128 : Int := 1523096793155302936696844663478723962668
def n30SMaxHi128 : Int := 1523096793155302936696844663478723962669

noncomputable section RealCore

/-! ### 1.1 Certified 128-Bit Constants (`π`, `α_30`, `s_max,30`) -/

theorem S2_eq_pow128 : (S2 : ℝ) = (2 : ℝ) ^ 128 := by
  have h : S2 = (2 : Int) ^ 128 := by decide
  exact_mod_cast h

theorem S2_pos_real : (0 : ℝ) < (S2 : ℝ) := by
  rw [S2_eq_pow128]; positivity

theorem piLo128_lt_pi : (piLo128 : ℝ) / (S2 : ℝ) < Real.pi := by
  rw [S2_eq_pow128]
  let q : ℚ := (piLo128 : ℚ) / 2 ^ 128
  have hqB : |q| ≤ 315 / 100 := by norm_num [q, piLo128]
  have herr := DiskCovering.Exact.Interval.RationalTrig.sinTaylor_error_bound
    q (315 / 100) (by norm_num) (by norm_num) hqB
  have hvalQ : (2 * (315 / 100 : ℚ) ^ 50 / (Nat.factorial 50 : ℚ)) <
      DiskCovering.Exact.Interval.RationalTrig.sinTaylor q := by
    decide +kernel
  have hval := Rat.cast_lt (K := ℝ).mpr hvalQ
  have hsin_pos : 0 < Real.sin (q : ℝ) := by
    have h1 := (abs_le.mp herr).1
    linarith
  have hq_lt : (q : ℝ) < 2 * Real.pi := by
    have : (q : ℝ) < 6 := by norm_num [q, piLo128]
    linarith [Real.pi_gt_three]
  by_contra h
  have hpi_le : Real.pi ≤ (q : ℝ) := by
    have h1 := le_of_not_gt h
    simpa [q] using h1
  have hsin_nonpos : Real.sin (q : ℝ) ≤ 0 := by
    have h1 : Real.sin (q : ℝ) = -Real.sin ((q : ℝ) - Real.pi) := by
      have := Real.sin_add_pi ((q : ℝ) - Real.pi)
      rw [show (q : ℝ) - Real.pi + Real.pi = (q : ℝ) by ring] at this
      linarith
    rw [h1]
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith : 0 ≤ (q : ℝ) - Real.pi) (by linarith : (q : ℝ) - Real.pi ≤ Real.pi)]
  linarith

theorem pi_lt_piHi128 : Real.pi < (piHi128 : ℝ) / (S2 : ℝ) := by
  rw [S2_eq_pow128]
  let q : ℚ := (piHi128 : ℚ) / 2 ^ 128
  have hqB : |q| ≤ 315 / 100 := by norm_num [q, piHi128]
  have herr := DiskCovering.Exact.Interval.RationalTrig.sinTaylor_error_bound
    q (315 / 100) (by norm_num) (by norm_num) hqB
  have hvalQ : DiskCovering.Exact.Interval.RationalTrig.sinTaylor q <
      -(2 * (315 / 100 : ℚ) ^ 50 / (Nat.factorial 50 : ℚ)) := by
    decide +kernel
  have hval : (DiskCovering.Exact.Interval.RationalTrig.sinTaylor q : ℝ) <
      -(((2 * (315 / 100 : ℚ) ^ 50 / (Nat.factorial 50 : ℚ) : ℚ) : ℝ)) := by
    simpa [Rat.cast_neg] using Rat.cast_lt (K := ℝ).mpr hvalQ
  have hsin_neg : Real.sin (q : ℝ) < 0 := by
    have h2 := (abs_le.mp herr).2
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by norm_num [q, piHi128]
  by_contra h
  have hle_pi : (q : ℝ) ≤ Real.pi := by
    have h1 := le_of_not_gt h
    simpa [q] using h1
  have hsin_nn : 0 ≤ Real.sin (q : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi hq_pos.le hle_pi
  linarith

theorem n30Alpha128_bounds :
    (n30AlphaLo128 : ℝ) / (S2 : ℝ) ≤ alphaMax ((1000000000 : ℝ) / (218039432 : ℝ)) ∧
    alphaMax ((1000000000 : ℝ) / (218039432 : ℝ)) ≤ (n30AlphaHi128 : ℝ) / (S2 : ℝ) := by
  rw [S2_eq_pow128]
  unfold alphaMax
  have harg : (1 : ℝ) / ((1000000000 : ℝ) / (218039432 : ℝ)) = (218039432 : ℝ) / (1000000000 : ℝ) := by
    norm_num
  rw [harg]
  let ql : ℚ := (n30AlphaLo128 : ℚ) / 2 ^ 128
  let qh : ℚ := (n30AlphaHi128 : ℚ) / 2 ^ 128
  have h1 := DiskCovering.Exact.Interval.RationalTrig.sinTaylor_error_bound
    ql (1 / 4) (by norm_num) (by norm_num) (by norm_num [ql, n30AlphaLo128])
  have h2 := DiskCovering.Exact.Interval.RationalTrig.sinTaylor_error_bound
    qh (1 / 4) (by norm_num) (by norm_num) (by norm_num [qh, n30AlphaHi128])
  have h1Q : DiskCovering.Exact.Interval.RationalTrig.sinTaylor ql +
      2 * (1 / 4 : ℚ) ^ 50 / (Nat.factorial 50 : ℚ) ≤ 218039432 / 1000000000 := by
    decide +kernel
  have h2Q : 218039432 / 1000000000 ≤
      DiskCovering.Exact.Interval.RationalTrig.sinTaylor qh -
      2 * (1 / 4 : ℚ) ^ 50 / (Nat.factorial 50 : ℚ) := by
    decide +kernel
  have h1R := Rat.cast_le (K := ℝ).mpr h1Q
  have h2R := Rat.cast_le (K := ℝ).mpr h2Q
  rw [Rat.cast_add] at h1R
  rw [Rat.cast_sub] at h2R
  have hc : ((218039432 / 1000000000 : ℚ) : ℝ) = (218039432 : ℝ) / 1000000000 := by norm_num
  rw [hc] at h1R h2R
  have hsin_l : Real.sin (ql : ℝ) ≤ (218039432 : ℝ) / 1000000000 := by
    linarith [(abs_le.mp h1).2]
  have hsin_h : (218039432 : ℝ) / 1000000000 ≤ Real.sin (qh : ℝ) := by
    linarith [(abs_le.mp h2).1]
  have hdom_l : (ql : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have h0 : (0 : ℝ) ≤ (ql : ℝ) := by norm_num [ql, n30AlphaLo128]
    have hle : (ql : ℝ) ≤ 1 := by norm_num [ql, n30AlphaLo128]
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hdom_h : (qh : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have h0 : (0 : ℝ) ≤ (qh : ℝ) := by norm_num [qh, n30AlphaHi128]
    have hle : (qh : ℝ) ≤ 1 := by norm_num [qh, n30AlphaHi128]
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hmem : ((218039432 : ℝ) / 1000000000) ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> norm_num
  exact ⟨by simpa [ql] using (Real.le_arcsin_iff_sin_le hdom_l hmem).mpr hsin_l,
    by simpa [qh] using (Real.arcsin_le_iff_le_sin hmem hdom_h).mpr hsin_h⟩

theorem n30SMax128_bounds :
    (n30SMaxLo128 : ℝ) / (S2 : ℝ) ≤ Real.sqrt (((1000000000 : ℝ) / (218039432 : ℝ)) ^ 2 - 1) ∧
    Real.sqrt (((1000000000 : ℝ) / (218039432 : ℝ)) ^ 2 - 1) ≤ (n30SMaxHi128 : ℝ) / (S2 : ℝ) := by
  rw [S2_eq_pow128]
  have hrad : 0 ≤ ((1000000000 : ℝ) / (218039432 : ℝ)) ^ 2 - 1 := by norm_num
  have hlo0 : (0 : ℝ) ≤ (n30SMaxLo128 : ℝ) / (2 : ℝ) ^ 128 := by norm_num [n30SMaxLo128]
  have hhi0 : (0 : ℝ) ≤ (n30SMaxHi128 : ℝ) / (2 : ℝ) ^ 128 := by norm_num [n30SMaxHi128]
  constructor
  · rw [Real.le_sqrt hlo0 hrad]
    norm_num [n30SMaxLo128]
  · rw [Real.sqrt_le_left hhi0]
    norm_num [n30SMaxHi128]

/-! ### 1.2 Optimal-Anchor Directed MVT (1D, 2D, 3D) -/

/-- Optimal-anchor directed 1D Mean Value Theorem upper bound for arbitrary
anchor `a ∈ [lo, hi]` and derivative enclosure `f'(ξ) ∈ [gLo, gHi]`.
Yields zero remainder whenever `g` is sign-definite and `a` is the maximizing endpoint. -/
theorem directed_mvt_1d {f f' : ℝ → ℝ} {lo hi a gLo gHi x : ℝ}
    (ha0 : lo ≤ a) (ha1 : a ≤ hi) (hx0 : lo ≤ x) (hx1 : x ≤ hi)
    (hd : ∀ t ∈ Set.Icc lo hi, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Set.Icc lo hi, gLo ≤ f' t ∧ f' t ≤ gHi) :
    f x ≤ f a + max (max 0 gHi * (hi - a)) (max 0 (-gLo) * (a - lo)) := by
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Set.Icc x a) := fun t ht =>
      (hd t ⟨hx0.trans ht.1, ht.2.trans ha1⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x a, HasDerivAt f (f' t) t := fun t ht =>
      hd t ⟨hx0.trans ht.1.le, ht.2.le.trans ha1⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
    have hξIcc : ξ ∈ Set.Icc lo hi := ⟨hx0.trans hξ.1.le, hξ.2.le.trans ha1⟩
    have h1 : f a - f x = f' ξ * (a - x) := by
      have hne : a - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hslope]; field_simp [hne]
    have h2 : f x - f a = (-f' ξ) * (a - x) := by linarith
    have hneg : -f' ξ ≤ max 0 (-gLo) := (neg_le_neg (hg ξ hξIcc).1).trans (le_max_right _ _)
    have hax : a - x ≤ a - lo := by linarith
    have hbound : f x - f a ≤ max 0 (-gLo) * (a - lo) := by
      rw [h2]
      calc (-f' ξ) * (a - x) ≤ max 0 (-gLo) * (a - x) :=
            mul_le_mul_of_nonneg_right hneg (by linarith)
        _ ≤ max 0 (-gLo) * (a - lo) :=
            mul_le_mul_of_nonneg_left hax (le_max_left _ _)
    linarith [le_max_right (max 0 gHi * (hi - a)) (max 0 (-gLo) * (a - lo))]
  · have hnn : 0 ≤ max (max 0 gHi * (hi - x)) (max 0 (-gLo) * (x - lo)) :=
      (mul_nonneg (le_max_left _ _) (by linarith)).trans (le_max_left _ _)
    linarith
  · have hcont : ContinuousOn f (Set.Icc a x) := fun t ht =>
      (hd t ⟨ha0.trans ht.1, ht.2.trans hx1⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo a x, HasDerivAt f (f' t) t := fun t ht =>
      hd t ⟨ha0.trans ht.1.le, ht.2.le.trans hx1⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont hdiff
    have hξIcc : ξ ∈ Set.Icc lo hi := ⟨ha0.trans hξ.1.le, hξ.2.le.trans hx1⟩
    have h1 : f x - f a = f' ξ * (x - a) := by
      have hne : x - a ≠ 0 := sub_ne_zero.mpr hgt.ne'
      rw [hslope]; field_simp [hne]
    have hpos : f' ξ ≤ max 0 gHi := (hg ξ hξIcc).2.trans (le_max_right _ _)
    have hxa : x - a ≤ hi - a := by linarith
    have hbound : f x - f a ≤ max 0 gHi * (hi - a) := by
      rw [h1]
      calc f' ξ * (x - a) ≤ max 0 gHi * (x - a) :=
            mul_le_mul_of_nonneg_right hpos (by linarith)
        _ ≤ max 0 gHi * (hi - a) :=
            mul_le_mul_of_nonneg_left hxa (le_max_left _ _)
    linarith [le_max_left (max 0 gHi * (hi - a)) (max 0 (-gLo) * (a - lo))]

/-- 2D directed MVT upper bound on `[xLo, xHi] × [yLo, yHi]` with arbitrary anchor `(ax, ay)`. -/
theorem directed_mvt_2d {f fx fy : ℝ → ℝ → ℝ}
    {xLo xHi yLo yHi ax ay gxLo gxHi gyLo gyHi x y : ℝ}
    (hax0 : xLo ≤ ax) (hax1 : ax ≤ xHi) (hay0 : yLo ≤ ay) (hay1 : ay ≤ yHi)
    (hx0 : xLo ≤ x) (hx1 : x ≤ xHi) (hy0 : yLo ≤ y) (hy1 : y ≤ yHi)
    (hdx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, HasDerivAt (fun t => f t v) (fx u v) u)
    (hdy : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, HasDerivAt (fun t => f u t) (fy u v) v)
    (hgx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, gxLo ≤ fx u v ∧ fx u v ≤ gxHi)
    (hgy : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, gyLo ≤ fy u v ∧ fy u v ≤ gyHi) :
    f x y ≤ f ax ay +
      max (max 0 gxHi * (xHi - ax)) (max 0 (-gxLo) * (ax - xLo)) +
      max (max 0 gyHi * (yHi - ay)) (max 0 (-gyLo) * (ay - yLo)) := by
  have h1 := directed_mvt_1d (f := fun t => f t y) (f' := fun t => fx t y)
    hax0 hax1 hx0 hx1 (fun t ht => hdx t ht y ⟨hy0, hy1⟩) (fun t ht => hgx t ht y ⟨hy0, hy1⟩)
  have h2 := directed_mvt_1d (f := fun t => f ax t) (f' := fun t => fy ax t)
    hay0 hay1 hy0 hy1 (fun t ht => hdy ax ⟨hax0, hax1⟩ t ht) (fun t ht => hgy ax ⟨hax0, hax1⟩ t ht)
  linarith

/-- 3D directed MVT upper bound on `[xLo, xHi] × [yLo, yHi] × [zLo, zHi]` with anchor `(ax, ay, az)`. -/
theorem directed_mvt_3d {f fx fy fz : ℝ → ℝ → ℝ → ℝ}
    {xLo xHi yLo yHi zLo zHi ax ay az gxLo gxHi gyLo gyHi gzLo gzHi x y z : ℝ}
    (hax0 : xLo ≤ ax) (hax1 : ax ≤ xHi) (hay0 : yLo ≤ ay) (hay1 : ay ≤ yHi)
    (haz0 : zLo ≤ az) (haz1 : az ≤ zHi)
    (hx0 : xLo ≤ x) (hx1 : x ≤ xHi) (hy0 : yLo ≤ y) (hy1 : y ≤ yHi)
    (hz0 : zLo ≤ z) (hz1 : z ≤ zHi)
    (hdx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ w ∈ Set.Icc zLo zHi,
      HasDerivAt (fun t => f t v w) (fx u v w) u)
    (hdy : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ w ∈ Set.Icc zLo zHi,
      HasDerivAt (fun t => f u t w) (fy u v w) v)
    (hdz : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ w ∈ Set.Icc zLo zHi,
      HasDerivAt (fun t => f u v t) (fz u v w) w)
    (hgx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ w ∈ Set.Icc zLo zHi,
      gxLo ≤ fx u v w ∧ fx u v w ≤ gxHi)
    (hgy : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ w ∈ Set.Icc zLo zHi,
      gyLo ≤ fy u v w ∧ fy u v w ≤ gyHi)
    (hgz : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ w ∈ Set.Icc zLo zHi,
      gzLo ≤ fz u v w ∧ fz u v w ≤ gzHi) :
    f x y z ≤ f ax ay az +
      max (max 0 gxHi * (xHi - ax)) (max 0 (-gxLo) * (ax - xLo)) +
      max (max 0 gyHi * (yHi - ay)) (max 0 (-gyLo) * (ay - yLo)) +
      max (max 0 gzHi * (zHi - az)) (max 0 (-gzLo) * (az - zLo)) := by
  have h1 := directed_mvt_1d (f := fun t => f t y z) (f' := fun t => fx t y z)
    hax0 hax1 hx0 hx1
    (fun t ht => hdx t ht y ⟨hy0, hy1⟩ z ⟨hz0, hz1⟩)
    (fun t ht => hgx t ht y ⟨hy0, hy1⟩ z ⟨hz0, hz1⟩)
  have h2 := directed_mvt_1d (f := fun t => f ax t z) (f' := fun t => fy ax t z)
    hay0 hay1 hy0 hy1
    (fun t ht => hdy ax ⟨hax0, hax1⟩ t ht z ⟨hz0, hz1⟩)
    (fun t ht => hgy ax ⟨hax0, hax1⟩ t ht z ⟨hz0, hz1⟩)
  have h3 := directed_mvt_1d (f := fun t => f ax ay t) (f' := fun t => fz ax ay t)
    haz0 haz1 hz0 hz1
    (fun t ht => hdz ax ⟨hax0, hax1⟩ ay ⟨hay0, hay1⟩ t ht)
    (fun t ht => hgz ax ⟨hax0, hax1⟩ ay ⟨hay0, hay1⟩ t ht)
  linarith

/-! ### 1.3 `sinc`, Alternating Taylor Bounds, and Completed-Square Identity -/

/-- Continuous real `sinc` function (`1` at `0`, `sin t / t` otherwise). -/
def sincReal (t : ℝ) : ℝ := if t = 0 then 1 else Real.sin t / t

theorem sin_eq_sincReal_mul (t : ℝ) : Real.sin t = sincReal t * t := by
  unfold sincReal
  by_cases h : t = 0
  · simp [h]
  · simp [h, div_mul_cancel₀ _ h]

theorem sincReal_nonneg {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) : 0 ≤ sincReal t := by
  unfold sincReal
  split_ifs with h
  · norm_num
  · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi) ht0

theorem sincReal_le_one {t : ℝ} (ht0 : 0 ≤ t) : sincReal t ≤ 1 := by
  unfold sincReal
  split_ifs with h
  · norm_num
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    rw [div_le_one htpos]
    exact Real.sin_le ht0

/-- Alternating Taylor bounds for `sin` and `cos` on `t ≥ 0` (used for both `sinc` and
short-step `sinCosPt` Taylor polynomials). -/
theorem cos_ge_one_sub_half_sq (t : ℝ) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hpos : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := by
    intro u hu
    let g : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
    have hdg : ∀ x, HasDerivAt g (x - Real.sin x) x := fun x => by
      have h1 := (Real.hasDerivAt_cos x).sub
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
      exact h1.congr_deriv (by ring)
    have hnn : ∀ x ∈ Set.Icc (0 : ℝ) u, 0 ≤ x - Real.sin x := fun x hx =>
      sub_nonneg.mpr (Real.sin_le hx.1)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdg x).deriv]; exact hnn x (interior_subset hx))
    have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp [g] at h0; simp at h0; linarith
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have := hpos (-t) (by linarith)
    simpa [Real.cos_neg] using this

theorem sin_ge_sub_cube_div_six {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  let g : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  have hdg : ∀ x, HasDerivAt g (Real.cos x - (1 - x ^ 2 / 2)) x := fun x => by
    have h1 := (Real.hasDerivAt_sin x).sub
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
    exact h1.congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun x _ => (hdg x).continuousAt.continuousWithinAt)
    (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hdg x).deriv]; linarith [cos_ge_one_sub_half_sq x])
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at h0; simp at h0; linarith

theorem cos_le_one_sub_half_sq_add_fourth (t : ℝ) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hpos : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    intro u hu
    let g : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
    have hdg : ∀ x, HasDerivAt g (Real.sin x - (x - x ^ 3 / 6)) x := fun x => by
      have h1 := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
      exact h1.congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hdg x).deriv]
        linarith [sin_ge_sub_cube_div_six (interior_subset hx).1])
    have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp [g] at h0; simp at h0; linarith
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have h := hpos (-t) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-t) ^ 2 = t ^ 2 := by ring
    have h4 : (-t) ^ 4 = t ^ 4 := by ring
    linarith

theorem sin_le_sub_cube_add_fifth {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  let g : ℝ → ℝ := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x
  have hdg : ∀ x, HasDerivAt g ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := fun x => by
    have h1 := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
    exact h1.congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun x _ => (hdg x).continuousAt.continuousWithinAt)
    (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hdg x).deriv]; linarith [cos_le_one_sub_half_sq_add_fourth x])
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at h0; simp at h0; linarith

theorem cos_ge_deg6 (t : ℝ) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have hpos : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u := by
    intro u hu
    let g : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
    have hdg : ∀ x, HasDerivAt g ((x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) x := fun x => by
      have h1 := (Real.hasDerivAt_cos x).sub
        ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
      exact h1.congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hdg x).deriv]
        linarith [sin_le_sub_cube_add_fifth (interior_subset hx).1])
    have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp [g] at h0; simp at h0; linarith
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have h := hpos (-t) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-t) ^ 2 = t ^ 2 := by ring
    have h4 : (-t) ^ 4 = t ^ 4 := by ring
    have h6 : (-t) ^ 6 = t ^ 6 := by ring
    linarith

theorem sin_ge_deg7 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  let g : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)
  have hdg : ∀ x, HasDerivAt g (Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) x := fun x => by
    have h1 := (Real.hasDerivAt_sin x).sub
      ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040))
    exact h1.congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun x _ => (hdg x).continuousAt.continuousWithinAt)
    (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hdg x).deriv]; linarith [cos_ge_deg6 x])
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at h0; simp at h0; linarith

theorem cos_le_deg8 (t : ℝ) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have hpos : ∀ u : ℝ, 0 ≤ u →
      Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 := by
    intro u hu
    let g : ℝ → ℝ := fun x =>
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x
    have hdg : ∀ x, HasDerivAt g (Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) x :=
      fun x => by
        have h1 := (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x)
        exact h1.congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hdg x).deriv]
        linarith [sin_ge_deg7 (interior_subset hx).1])
    have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp [g] at h0; simp at h0; linarith
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have h := hpos (-t) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-t) ^ 2 = t ^ 2 := by ring
    have h4 : (-t) ^ 4 = t ^ 4 := by ring
    have h6 : (-t) ^ 6 = t ^ 6 := by ring
    have h8 : (-t) ^ 8 = t ^ 8 := by ring
    linarith

theorem sin_le_deg9 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  let g : ℝ → ℝ := fun x =>
    (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x
  have hdg : ∀ x, HasDerivAt g
      ((1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x) x := fun x => by
    have h1 := (((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
      ((hasDerivAt_pow 9 x).div_const 362880)).sub (Real.hasDerivAt_sin x)
    exact h1.congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun x _ => (hdg x).continuousAt.continuousWithinAt)
    (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hdg x).deriv]; linarith [cos_le_deg8 x])
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at h0; simp at h0; linarith

theorem sincReal_taylor_lo {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 6 ≤ sincReal t := by
  unfold sincReal
  split_ifs with h
  · subst h; norm_num
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h)
    rw [le_div_iff₀ htpos]
    have := sin_ge_sub_cube_div_six ht
    linarith [show (1 - t ^ 2 / 6) * t = t - t ^ 3 / 6 by ring]

theorem sincReal_taylor_hi {t : ℝ} (ht : 0 ≤ t) :
    sincReal t ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 := by
  unfold sincReal
  split_ifs with h
  · subst h; norm_num
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h)
    rw [div_le_iff₀ htpos]
    have := sin_le_sub_cube_add_fifth ht
    linarith [show (1 - t ^ 2 / 6 + t ^ 4 / 120) * t = t - t ^ 3 / 6 + t ^ 5 / 120 by ring]

/-- `sincReal` is antitone on `[0, π]`. -/
theorem sincReal_antitoneOn : AntitoneOn sincReal (Set.Icc 0 Real.pi) := by
  have haux : ∀ x ∈ Set.Icc 0 Real.pi, x * Real.cos x - Real.sin x ≤ 0 := by
    intro x hx
    let g : ℝ → ℝ := fun t => t * Real.cos t - Real.sin t
    have hdg : ∀ t, HasDerivAt g (-t * Real.sin t) t := fun t => by
      have h1 := ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)
      exact h1.congr_deriv (by dsimp only [id_eq]; ring)
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
      (fun t _ => (hdg t).continuousAt.continuousWithinAt)
      (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdg t).deriv]
        have hI := interior_subset ht
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hI.1 hI.2
        nlinarith [hI.1])
    have h0 : g x ≤ g 0 := hanti ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
    dsimp [g] at h0; simp at h0; linarith
  intro u hu v hv huv
  by_cases hu0 : u = 0
  · subst hu0
    have : sincReal 0 = 1 := by simp [sincReal]
    rw [this]; exact sincReal_le_one hv.1
  · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hvpos : 0 < v := lt_of_lt_of_le hupos huv
    have hd : ∀ t ∈ Set.Icc u v,
        HasDerivAt (fun x => Real.sin x / x) ((t * Real.cos t - Real.sin t) / t ^ 2) t := by
      intro t ht
      have htne : t ≠ 0 := (lt_of_lt_of_le hupos ht.1).ne'
      have h1 := (Real.hasDerivAt_sin t).div (hasDerivAt_id t) htne
      exact h1.congr_deriv (by dsimp only [id_eq]; field_simp [htne])
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc u v)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hI := interior_subset ht
        rw [(hd t hI).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (haux t ⟨hu.1.trans hI.1, hI.2.trans hv.2⟩) (sq_nonneg t))
    have hle := hanti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    simpa [sincReal, hupos.ne', hvpos.ne'] using hle

/-- Completing-the-square identity for `QuadCoeff48.eval` and `FixedIv.quadRange`. -/
theorem quad_compSq_eq {a b x : ℝ} (ha : a ≠ 0) :
    a * x ^ 2 + b * x = a * (x + b / (2 * a)) ^ 2 - b ^ 2 / (4 * a) := by
  field_simp [ha]
  ring

/-! ### 1.4 Face Capacity Pure Real Lemmas (`H_face`) -/

/-- All three cyclic `sin(π - t_i - t_j)` factored identities for `faceQuadB`
when `t0 + t1 + t2 = π`. -/
theorem face_b_tri_identity (sp : FaceSpec) {t0 t1 t2 : ℝ} (hsum : t0 + t1 + t2 = Real.pi) :
    faceQuadB sp t0 t1 t2 =
      ((sp.m0 : ℝ) + (sp.m2 : ℝ) * Real.cos t1) * Real.sin t0 +
        ((sp.m1 : ℝ) + (sp.m2 : ℝ) * Real.cos t0) * Real.sin t1 ∧
    faceQuadB sp t0 t1 t2 =
      ((sp.m0 : ℝ) + (sp.m1 : ℝ) * Real.cos t2) * Real.sin t0 +
        ((sp.m2 : ℝ) + (sp.m1 : ℝ) * Real.cos t0) * Real.sin t2 ∧
    faceQuadB sp t0 t1 t2 =
      ((sp.m1 : ℝ) + (sp.m0 : ℝ) * Real.cos t2) * Real.sin t1 +
        ((sp.m2 : ℝ) + (sp.m0 : ℝ) * Real.cos t1) * Real.sin t2 := by
  unfold faceQuadB
  have hs2 : Real.sin t2 = Real.sin t0 * Real.cos t1 + Real.cos t0 * Real.sin t1 := by
    rw [show t2 = Real.pi - (t0 + t1) by linarith, Real.sin_pi_sub, Real.sin_add]
  have hs1 : Real.sin t1 = Real.sin t0 * Real.cos t2 + Real.cos t0 * Real.sin t2 := by
    rw [show t1 = Real.pi - (t0 + t2) by linarith, Real.sin_pi_sub, Real.sin_add]
  have hs0 : Real.sin t0 = Real.sin t1 * Real.cos t2 + Real.cos t1 * Real.sin t2 := by
    rw [show t0 = Real.pi - (t1 + t2) by linarith, Real.sin_pi_sub, Real.sin_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs2]; ring
  · rw [hs1]; ring
  · rw [hs0]; ring

/-- Factored partial derivative of `faceObj sp ρ u v (π - u - v)` wrt `u` for fixed `ρ`. -/
theorem hasDerivAt_faceObj_t0 (sp : FaceSpec) (ρ t0 t1 : ℝ) :
    HasDerivAt (fun u => faceObj sp ρ u t1 (Real.pi - u - t1))
      (((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * t0) + (sp.l0 : ℝ) * Real.sin (2 * t0)) -
          (Real.cos (2 * (Real.pi - t0 - t1)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - t1)))) +
        ρ * ((sp.m0 : ℝ) * Real.cos t0 - (sp.m2 : ℝ) * Real.cos (Real.pi - t0 - t1))) t0 := by
  have ht2 : HasDerivAt (fun u => Real.pi - u - t1) (-1) t0 := by
    have h := ((hasDerivAt_const t0 Real.pi).sub (hasDerivAt_id t0)).sub_const t1
    exact h.congr_deriv (by ring)
  have hc : HasDerivAt (fun u => faceLinC sp u t1 (Real.pi - u - t1))
      ((sp.p0 : ℝ) - (sp.p2 : ℝ)) t0 := by
    unfold faceLinC
    have h := (((hasDerivAt_id t0).const_mul (sp.p0 : ℝ)).add_const ((sp.p1 : ℝ) * t1)).add
      (ht2.const_mul (sp.p2 : ℝ))
    exact h.congr_deriv (by ring)
  have ha : HasDerivAt (fun u => faceQuadA sp u t1 (Real.pi - u - t1))
      ((Real.cos (2 * t0) + (sp.l0 : ℝ) * Real.sin (2 * t0)) -
        (Real.cos (2 * (Real.pi - t0 - t1)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - t1)))) t0 := by
    have heq : (fun u => faceQuadA sp u t1 (Real.pi - u - t1)) =
        (fun u => (Real.sin (2 * u) + Real.sin (2 * t1) +
          Real.sin (2 * (Real.pi - u - t1))) / 2 +
          (sp.l0 : ℝ) * Real.sin u ^ 2 + (sp.l1 : ℝ) * Real.sin t1 ^ 2 +
          (sp.l2 : ℝ) * Real.sin (Real.pi - u - t1) ^ 2) := by
      funext u; unfold faceQuadA; rw [two_mul_sin_prod_eq_half_sin_two_sum (by ring)]
    rw [heq]
    have hu2 : HasDerivAt (fun u => 2 * u) 2 t0 := by simpa using (hasDerivAt_id t0).const_mul 2
    have ht22 : HasDerivAt (fun u => 2 * (Real.pi - u - t1)) (-2) t0 :=
      (ht2.const_mul 2).congr_deriv (by ring)
    have harea : HasDerivAt (fun u => (Real.sin (2 * u) + Real.sin (2 * t1) +
        Real.sin (2 * (Real.pi - u - t1))) / 2)
        (Real.cos (2 * t0) - Real.cos (2 * (Real.pi - t0 - t1))) t0 :=
      (((hu2.sin.add_const (Real.sin (2 * t1))).add ht22.sin).div_const 2).congr_deriv (by ring)
    have hl0 : HasDerivAt (fun u => (sp.l0 : ℝ) * Real.sin u ^ 2)
        ((sp.l0 : ℝ) * Real.sin (2 * t0)) t0 :=
      (((Real.hasDerivAt_sin t0).pow 2).const_mul (sp.l0 : ℝ)).congr_deriv
        (by rw [Real.sin_two_mul]; ring)
    have hl2 : HasDerivAt (fun u => (sp.l2 : ℝ) * Real.sin (Real.pi - u - t1) ^ 2)
        (-((sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - t1)))) t0 :=
      (((ht2.sin).pow 2).const_mul (sp.l2 : ℝ)).congr_deriv
        (by rw [Real.sin_two_mul]; ring)
    exact (((harea.add hl0).add_const ((sp.l1 : ℝ) * Real.sin t1 ^ 2)).add hl2).congr_deriv (by ring)
  have hb : HasDerivAt (fun u => faceQuadB sp u t1 (Real.pi - u - t1))
      ((sp.m0 : ℝ) * Real.cos t0 - (sp.m2 : ℝ) * Real.cos (Real.pi - t0 - t1)) t0 := by
    unfold faceQuadB
    have h := (((Real.hasDerivAt_sin t0).const_mul (sp.m0 : ℝ)).add_const
      ((sp.m1 : ℝ) * Real.sin t1)).add ((ht2.sin).const_mul (sp.m2 : ℝ))
    exact h.congr_deriv (by ring)
  unfold faceObj
  exact ((hc.add (ha.mul_const (ρ ^ 2))).add (hb.mul_const ρ)).congr_deriv (by ring)

/-- Factored partial derivative of `faceObj sp ρ u v (π - u - v)` wrt `v` for fixed `ρ`. -/
theorem hasDerivAt_faceObj_t1 (sp : FaceSpec) (ρ t0 t1 : ℝ) :
    HasDerivAt (fun v => faceObj sp ρ t0 v (Real.pi - t0 - v))
      (((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * t1) + (sp.l1 : ℝ) * Real.sin (2 * t1)) -
          (Real.cos (2 * (Real.pi - t0 - t1)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - t1)))) +
        ρ * ((sp.m1 : ℝ) * Real.cos t1 - (sp.m2 : ℝ) * Real.cos (Real.pi - t0 - t1))) t1 := by
  have ht2 : HasDerivAt (fun v => Real.pi - t0 - v) (-1) t1 := by
    have h := (hasDerivAt_const t1 (Real.pi - t0)).sub (hasDerivAt_id t1)
    exact h.congr_deriv (by ring)
  have hc : HasDerivAt (fun v => faceLinC sp t0 v (Real.pi - t0 - v))
      ((sp.p1 : ℝ) - (sp.p2 : ℝ)) t1 := by
    unfold faceLinC
    have h := ((hasDerivAt_const t1 ((sp.p0 : ℝ) * t0)).add
      ((hasDerivAt_id t1).const_mul (sp.p1 : ℝ))).add (ht2.const_mul (sp.p2 : ℝ))
    exact h.congr_deriv (by ring)
  have ha : HasDerivAt (fun v => faceQuadA sp t0 v (Real.pi - t0 - v))
      ((Real.cos (2 * t1) + (sp.l1 : ℝ) * Real.sin (2 * t1)) -
        (Real.cos (2 * (Real.pi - t0 - t1)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - t1)))) t1 := by
    have heq : (fun v => faceQuadA sp t0 v (Real.pi - t0 - v)) =
        (fun v => (Real.sin (2 * t0) + Real.sin (2 * v) +
          Real.sin (2 * (Real.pi - t0 - v))) / 2 +
          (sp.l0 : ℝ) * Real.sin t0 ^ 2 + (sp.l1 : ℝ) * Real.sin v ^ 2 +
          (sp.l2 : ℝ) * Real.sin (Real.pi - t0 - v) ^ 2) := by
      funext v; unfold faceQuadA; rw [two_mul_sin_prod_eq_half_sin_two_sum (by ring)]
    rw [heq]
    have hv2 : HasDerivAt (fun v => 2 * v) 2 t1 := by simpa using (hasDerivAt_id t1).const_mul 2
    have ht22 : HasDerivAt (fun v => 2 * (Real.pi - t0 - v)) (-2) t1 :=
      (ht2.const_mul 2).congr_deriv (by ring)
    have harea : HasDerivAt (fun v => (Real.sin (2 * t0) + Real.sin (2 * v) +
        Real.sin (2 * (Real.pi - t0 - v))) / 2)
        (Real.cos (2 * t1) - Real.cos (2 * (Real.pi - t0 - t1))) t1 :=
      ((((hasDerivAt_const t1 (Real.sin (2 * t0))).add hv2.sin).add ht22.sin).div_const 2).congr_deriv (by ring)
    have hl1 : HasDerivAt (fun v => (sp.l1 : ℝ) * Real.sin v ^ 2)
        ((sp.l1 : ℝ) * Real.sin (2 * t1)) t1 :=
      (((Real.hasDerivAt_sin t1).pow 2).const_mul (sp.l1 : ℝ)).congr_deriv
        (by rw [Real.sin_two_mul]; ring)
    have hl2 : HasDerivAt (fun v => (sp.l2 : ℝ) * Real.sin (Real.pi - t0 - v) ^ 2)
        (-((sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - t1)))) t1 :=
      (((ht2.sin).pow 2).const_mul (sp.l2 : ℝ)).congr_deriv
        (by rw [Real.sin_two_mul]; ring)
    exact (((harea.add_const ((sp.l0 : ℝ) * Real.sin t0 ^ 2)).add hl1).add hl2).congr_deriv (by ring)
  have hb : HasDerivAt (fun v => faceQuadB sp t0 v (Real.pi - t0 - v))
      ((sp.m1 : ℝ) * Real.cos t1 - (sp.m2 : ℝ) * Real.cos (Real.pi - t0 - t1)) t1 := by
    unfold faceQuadB
    have h := ((hasDerivAt_const t1 ((sp.m0 : ℝ) * Real.sin t0)).add
      ((Real.hasDerivAt_sin t1).const_mul (sp.m1 : ℝ))).add ((ht2.sin).const_mul (sp.m2 : ℝ))
    exact h.congr_deriv (by ring)
  unfold faceObj
  exact ((hc.add (ha.mul_const (ρ ^ 2))).add (hb.mul_const ρ)).congr_deriv (by ring)

/-- Factored uniform-`ρ` signed MVT on a 2D box `[xLo, xHi] × [yLo, yHi]`:
fixes `ρ* ∈ [0, 1]` as a constant, applies 2D directed MVT to `faceObj sp ρ*`,
and bounds `faceObj sp ρ* (ax, ay) ≤ c(ax, ay) + quadMax01(a(ax, ay), b(ax, ay))`,
avoiding any `1/a` singularity. -/
theorem face_uniform_rho_mvt (sp : FaceSpec) {ρ xLo xHi yLo yHi ax ay gxLo gxHi gyLo gyHi t0 t1 : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hax0 : xLo ≤ ax) (hax1 : ax ≤ xHi) (hay0 : yLo ≤ ay) (hay1 : ay ≤ yHi)
    (ht0_lo : xLo ≤ t0) (ht0_hi : t0 ≤ xHi) (ht1_lo : yLo ≤ t1) (ht1_hi : t1 ≤ yHi)
    (hgx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      gxLo ≤ ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v)) ∧
      ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v)) ≤ gxHi)
    (hgy : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      gyLo ≤ ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
          (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v)) ∧
      ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
          (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v)) ≤ gyHi) :
    faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤
      faceLinC sp ax ay (Real.pi - ax - ay) +
        quadMax01 (faceQuadA sp ax ay (Real.pi - ax - ay))
          (faceQuadB sp ax ay (Real.pi - ax - ay)) +
        max (max 0 gxHi * (xHi - ax)) (max 0 (-gxLo) * (ax - xLo)) +
        max (max 0 gyHi * (yHi - ay)) (max 0 (-gyLo) * (ay - yLo)) := by
  have hmvt := directed_mvt_2d
    (f := fun u v => faceObj sp ρ u v (Real.pi - u - v))
    hax0 hax1 hay0 hay1 ht0_lo ht0_hi ht1_lo ht1_hi
    (fun u _ v _ => hasDerivAt_faceObj_t0 sp ρ u v)
    (fun u _ v _ => hasDerivAt_faceObj_t1 sp ρ u v)
    hgx hgy
  have hanc : faceObj sp ρ ax ay (Real.pi - ax - ay) ≤
      faceLinC sp ax ay (Real.pi - ax - ay) +
        quadMax01 (faceQuadA sp ax ay (Real.pi - ax - ay))
          (faceQuadB sp ax ay (Real.pi - ax - ay)) := by
    unfold faceObj
    linarith [quad_le_quadMax01 (a := faceQuadA sp ax ay (Real.pi - ax - ay))
      (b := faceQuadB sp ax ay (Real.pi - ax - ay)) hρ0 hρ1]
  linarith

/-- Directional MVT along the segment `γ(s) = (s t0, (1 - s) π + s t1)` inside `[0, xHi] × [yLo, yHi]`
for tied `p_max` corner `(0, π, 0)` (`p1 = p2`). -/
theorem face_tied_corner_mvt_0Pi (sp : FaceSpec) {ρ xHi yLo yHi t0 t1 : ℝ}
    (ht0_nn : 0 ≤ t0) (ht0_hi : t0 ≤ xHi) (ht1_lo : yLo ≤ t1) (hsum : t0 + t1 ≤ Real.pi)
    (hyHi : Real.pi ≤ yHi) (hp12 : (sp.p1 : ℝ) = (sp.p2 : ℝ))
    (hg01 : ∀ u ∈ Set.Icc 0 xHi, ∀ v ∈ Set.Icc yLo yHi,
      ((sp.p0 : ℝ) - (sp.p1 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v))) +
        ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m1 : ℝ) * Real.cos v) ≤ 0)
    (hgy : ∀ u ∈ Set.Icc 0 xHi, ∀ v ∈ Set.Icc yLo yHi,
      0 ≤ ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
          (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v))) :
    faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤ (sp.p2 : ℝ) * Real.pi := by
  let γx : ℝ → ℝ := fun s => s * t0
  let γy : ℝ → ℝ := fun s => (1 - s) * Real.pi + s * t1
  let h : ℝ → ℝ := fun s => faceObj sp ρ (γx s) (γy s) (Real.pi - γx s - γy s)
  have hderiv : ∀ s : ℝ,
      let u := γx s
      let v := γy s
      let gx := ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v))
      let gy := ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
          (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v))
      HasDerivAt h (t0 * gx + (t1 - Real.pi) * gy) s := by
    intro s
    have hγx : HasDerivAt γx t0 s := by simpa [γx] using (hasDerivAt_id s).mul_const t0
    have hγy : HasDerivAt γy (t1 - Real.pi) s := by
      have h1 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const Real.pi
      have h2 := (hasDerivAt_id s).mul_const t1
      exact (h1.add h2).congr_deriv (by ring)
    have hγz : HasDerivAt (fun r => Real.pi - γx r - γy r) (Real.pi - t0 - t1) s := by
      have h1 := ((hasDerivAt_const s Real.pi).sub hγx).sub hγy
      exact h1.congr_deriv (by ring)
    have hc : HasDerivAt (fun r => faceLinC sp (γx r) (γy r) (Real.pi - γx r - γy r))
        ((sp.p0 : ℝ) * t0 + (sp.p1 : ℝ) * (t1 - Real.pi) + (sp.p2 : ℝ) * (Real.pi - t0 - t1)) s := by
      unfold faceLinC
      exact (((hγx.const_mul (sp.p0 : ℝ)).add (hγy.const_mul (sp.p1 : ℝ))).add
        (hγz.const_mul (sp.p2 : ℝ))).congr_deriv (by ring)
    have ha : HasDerivAt (fun r => faceQuadA sp (γx r) (γy r) (Real.pi - γx r - γy r))
        (t0 * (Real.cos (2 * γx s) + (sp.l0 : ℝ) * Real.sin (2 * γx s)) +
          (t1 - Real.pi) * (Real.cos (2 * γy s) + (sp.l1 : ℝ) * Real.sin (2 * γy s)) +
          (Real.pi - t0 - t1) * (Real.cos (2 * (Real.pi - γx s - γy s)) +
            (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - γx s - γy s)))) s := by
      have heq : (fun r => faceQuadA sp (γx r) (γy r) (Real.pi - γx r - γy r)) =
          (fun r => (Real.sin (2 * γx r) + Real.sin (2 * γy r) +
            Real.sin (2 * (Real.pi - γx r - γy r))) / 2 +
            (sp.l0 : ℝ) * Real.sin (γx r) ^ 2 + (sp.l1 : ℝ) * Real.sin (γy r) ^ 2 +
            (sp.l2 : ℝ) * Real.sin (Real.pi - γx r - γy r) ^ 2) := by
        funext r; unfold faceQuadA; rw [two_mul_sin_prod_eq_half_sin_two_sum (by ring)]
      rw [heq]
      have hs0 := ((hγx.const_mul 2).sin)
      have hs1 := ((hγy.const_mul 2).sin)
      have hs2 := ((hγz.const_mul 2).sin)
      have harea := ((hs0.add hs1).add hs2).div_const 2
      have hl0 : HasDerivAt (fun r => (sp.l0 : ℝ) * Real.sin (γx r) ^ 2)
          (t0 * ((sp.l0 : ℝ) * Real.sin (2 * γx s))) s :=
        (((hγx.sin).pow 2).const_mul (sp.l0 : ℝ)).congr_deriv
          (by rw [Real.sin_two_mul]; ring)
      have hl1 : HasDerivAt (fun r => (sp.l1 : ℝ) * Real.sin (γy r) ^ 2)
          ((t1 - Real.pi) * ((sp.l1 : ℝ) * Real.sin (2 * γy s))) s :=
        (((hγy.sin).pow 2).const_mul (sp.l1 : ℝ)).congr_deriv
          (by rw [Real.sin_two_mul]; ring)
      have hl2 : HasDerivAt (fun r => (sp.l2 : ℝ) * Real.sin (Real.pi - γx r - γy r) ^ 2)
          ((Real.pi - t0 - t1) * ((sp.l2 : ℝ) * Real.sin (2 * (Real.pi - γx s - γy s)))) s :=
        (((hγz.sin).pow 2).const_mul (sp.l2 : ℝ)).congr_deriv
          (by rw [Real.sin_two_mul]; ring)
      exact (((harea.add hl0).add hl1).add hl2).congr_deriv (by ring)
    have hb : HasDerivAt (fun r => faceQuadB sp (γx r) (γy r) (Real.pi - γx r - γy r))
        (t0 * ((sp.m0 : ℝ) * Real.cos (γx s)) +
          (t1 - Real.pi) * ((sp.m1 : ℝ) * Real.cos (γy s)) +
          (Real.pi - t0 - t1) * ((sp.m2 : ℝ) * Real.cos (Real.pi - γx s - γy s))) s := by
      unfold faceQuadB
      exact ((((hγx.sin).const_mul (sp.m0 : ℝ)).add ((hγy.sin).const_mul (sp.m1 : ℝ))).add
        ((hγz.sin).const_mul (sp.m2 : ℝ))).congr_deriv (by ring)
    exact ((hc.add (ha.mul_const (ρ ^ 2))).add (hb.mul_const ρ)).congr_deriv (by ring)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
    (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ => (hderiv s).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hI := interior_subset hs
      rw [(hderiv s).deriv]
      have huI : γx s ∈ Set.Icc 0 xHi :=
        ⟨mul_nonneg hI.1 ht0_nn, (mul_le_of_le_one_left ht0_nn hI.2).trans ht0_hi⟩
      have hvI : γy s ∈ Set.Icc yLo yHi :=
        ⟨by dsimp [γy]; nlinarith [hI.1, hI.2, hsum, ht0_nn, ht1_lo],
         by dsimp [γy]; nlinarith [hI.1, hI.2, hsum, ht0_nn, hyHi]⟩
      have h1 := hg01 (γx s) huI (γy s) hvI
      have h2 := hgy (γx s) huI (γy s) hvI
      have ht2 : 0 ≤ Real.pi - t0 - t1 := by linarith
      set gx := ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * γx s) + (sp.l0 : ℝ) * Real.sin (2 * γx s)) -
          (Real.cos (2 * (Real.pi - γx s - γy s)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - γx s - γy s)))) +
        ρ * ((sp.m0 : ℝ) * Real.cos (γx s) - (sp.m2 : ℝ) * Real.cos (Real.pi - γx s - γy s))
      set gy := ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * γy s) + (sp.l1 : ℝ) * Real.sin (2 * γy s)) -
          (Real.cos (2 * (Real.pi - γx s - γy s)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - γx s - γy s)))) +
        ρ * ((sp.m1 : ℝ) * Real.cos (γy s) - (sp.m2 : ℝ) * Real.cos (Real.pi - γx s - γy s))
      have hdiff : gx - gy ≤ 0 := by
        have : gx - gy = ((sp.p0 : ℝ) - (sp.p1 : ℝ)) +
          ρ ^ 2 * ((Real.cos (2 * γx s) + (sp.l0 : ℝ) * Real.sin (2 * γx s)) -
            (Real.cos (2 * γy s) + (sp.l1 : ℝ) * Real.sin (2 * γy s))) +
          ρ * ((sp.m0 : ℝ) * Real.cos (γx s) - (sp.m1 : ℝ) * Real.cos (γy s)) := by
            dsimp [gx, gy]; ring
        linarith
      have hrew : t0 * gx + (t1 - Real.pi) * gy = t0 * (gx - gy) - (Real.pi - t0 - t1) * gy := by ring
      rw [hrew]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0_nn hdiff, mul_nonneg ht2 h2])
  have hle : h 1 ≤ h 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h1_eq : h 1 = faceObj sp ρ t0 t1 (Real.pi - t0 - t1) := by
    simp [h, γx, γy]
  have h0_eq : h 0 = (sp.p2 : ℝ) * Real.pi := by
    simp [h, γx, γy, faceObj, faceLinC, faceQuadA, faceQuadB, hp12]
  linarith

/-- Symmetric directional MVT for tied `p_max` corner `(π, 0, 0)` (`p0 = p2`). -/
theorem face_tied_corner_mvt_Pi0 (sp : FaceSpec) {ρ xLo xHi yHi t0 t1 : ℝ}
    (ht0_lo : xLo ≤ t0) (ht1_nn : 0 ≤ t1) (ht1_hi : t1 ≤ yHi) (hsum : t0 + t1 ≤ Real.pi)
    (hxHi : Real.pi ≤ xHi) (hp02 : (sp.p0 : ℝ) = (sp.p2 : ℝ))
    (hg01 : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc 0 yHi,
      0 ≤ ((sp.p0 : ℝ) - (sp.p1 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v))) +
        ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m1 : ℝ) * Real.cos v))
    (hgx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc 0 yHi,
      0 ≤ ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
        ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v))) :
    faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤ (sp.p2 : ℝ) * Real.pi := by
  let sp' : FaceSpec :=
    { p0 := sp.p1, p1 := sp.p0, p2 := sp.p2
      l0 := sp.l1, l1 := sp.l0, l2 := sp.l2
      m0 := sp.m1, m1 := sp.m0, m2 := sp.m2, ordered := sp.ordered }
  have heq : faceObj sp ρ t0 t1 (Real.pi - t0 - t1) =
      faceObj sp' ρ t1 t0 (Real.pi - t1 - t0) := by
    have hsub : Real.pi - t0 - t1 = Real.pi - t1 - t0 := by ring
    rw [hsub]
    unfold faceObj faceLinC faceQuadA faceQuadB
    dsimp [sp']
    ring
  rw [heq]
  exact face_tied_corner_mvt_0Pi sp' ht1_nn ht1_hi ht0_lo (by linarith) hxHi hp02
    (fun u hu v hv => by
      dsimp [sp']
      linarith [hg01 v hv u hu])
    (fun u hu v hv => by
      dsimp [sp']
      have hsub : Real.pi - u - v = Real.pi - v - u := by ring
      rw [hsub]
      exact hgx v hv u hu)

/-- Exact `ρ = 0` affine maximum on the unordered simplex `t0, t1, t2 ≥ 0, t0 + t1 + t2 = π`. -/
theorem face_cMax_unordered (sp : FaceSpec) {t0 t1 t2 : ℝ}
    (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (_ht2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = Real.pi)
    (hp0 : (sp.p0 : ℝ) ≤ (sp.p2 : ℝ)) (hp1 : (sp.p1 : ℝ) ≤ (sp.p2 : ℝ)) :
    faceLinC sp t0 t1 t2 ≤ (sp.p2 : ℝ) * Real.pi := by
  unfold faceLinC
  have ht2_eq : t2 = Real.pi - t0 - t1 := by linarith
  rw [ht2_eq]
  nlinarith

/-- Exact `ρ = 0` affine maximum on the ordered simplex `0 ≤ t0 ≤ t1 ≤ t2, t0 + t1 + t2 = π`
(convex combination of vertices `(0, 0, π)`, `(0, π/2, π/2)`, and `(π/3, π/3, π/3)`). -/
theorem face_cMax_ordered (sp : FaceSpec) {t0 t1 t2 : ℝ}
    (ht0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h12 : t1 ≤ t2) (hsum : t0 + t1 + t2 = Real.pi) :
    faceLinC sp t0 t1 t2 ≤
      max ((sp.p2 : ℝ) * Real.pi)
        (max (((sp.p1 : ℝ) + (sp.p2 : ℝ)) / 2 * Real.pi)
          (((sp.p0 : ℝ) + (sp.p1 : ℝ) + (sp.p2 : ℝ)) / 3 * Real.pi)) := by
  set M := max ((sp.p2 : ℝ) * Real.pi)
    (max (((sp.p1 : ℝ) + (sp.p2 : ℝ)) / 2 * Real.pi)
      (((sp.p0 : ℝ) + (sp.p1 : ℝ) + (sp.p2 : ℝ)) / 3 * Real.pi))
  have h1 : (sp.p2 : ℝ) * Real.pi ≤ M := le_max_left _ _
  have h2 : ((sp.p1 : ℝ) + (sp.p2 : ℝ)) / 2 * Real.pi ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : ((sp.p0 : ℝ) + (sp.p1 : ℝ) + (sp.p2 : ℝ)) / 3 * Real.pi ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc1 : 0 ≤ (t2 - t1) / Real.pi := div_nonneg (by linarith) hpi.le
  have hc2 : 0 ≤ 2 * (t1 - t0) / Real.pi := div_nonneg (by linarith) hpi.le
  have hc3 : 0 ≤ 3 * t0 / Real.pi := div_nonneg (by linarith) hpi.le
  have hcomb : ((t2 - t1) / Real.pi) * ((sp.p2 : ℝ) * Real.pi) +
      (2 * (t1 - t0) / Real.pi) * (((sp.p1 : ℝ) + (sp.p2 : ℝ)) / 2 * Real.pi) +
      (3 * t0 / Real.pi) * (((sp.p0 : ℝ) + (sp.p1 : ℝ) + (sp.p2 : ℝ)) / 3 * Real.pi) ≤
      ((t2 - t1) / Real.pi + 2 * (t1 - t0) / Real.pi + 3 * t0 / Real.pi) * M := by
    nlinarith
  have hlhs : ((t2 - t1) / Real.pi) * ((sp.p2 : ℝ) * Real.pi) +
      (2 * (t1 - t0) / Real.pi) * (((sp.p1 : ℝ) + (sp.p2 : ℝ)) / 2 * Real.pi) +
      (3 * t0 / Real.pi) * (((sp.p0 : ℝ) + (sp.p1 : ℝ) + (sp.p2 : ℝ)) / 3 * Real.pi) =
      faceLinC sp t0 t1 t2 := by
    unfold faceLinC; field_simp [hpi.ne']; ring
  have hrhs : (t2 - t1) / Real.pi + 2 * (t1 - t0) / Real.pi + 3 * t0 / Real.pi = 1 := by
    field_simp [hpi.ne']; linarith
  rw [hlhs, hrhs, one_mul] at hcomb
  exact hcomb

/-! ### 1.5 Boundary Oracle Pure Real Lemmas (`C_ORD`, `C_CUT`, `C_ADJ`, `C_LEAF`, `C_E2`) -/

/-- Exact `r² = 0` diagonal characterization on `si, sj > 0, d ∈ [0, π]`. -/
theorem boundary_diag_r2_zero_iff {si sj d : ℝ} (hsi : 0 < si) (hsj : 0 < sj)
    (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) :
    chordSq si sj d = 0 ↔ si = sj ∧ d = 0 := by
  constructor
  · intro h
    unfold chordSq at h
    have h1 : 0 ≤ (si - sj) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 4 * si * sj * Real.sin (d / 2) ^ 2 := by positivity
    have hsq1 : (si - sj) ^ 2 = 0 := by linarith
    have hsq2 : 4 * si * sj * Real.sin (d / 2) ^ 2 = 0 := by linarith
    have heq : si = sj := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1)
    have hsin0 : Real.sin (d / 2) = 0 := by
      have h4pos : 0 < 4 * si * sj := by positivity
      have hprod : Real.sin (d / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (Real.sin (d / 2))]
      exact sq_eq_zero_iff.mp hprod
    have hd_eq : d = 0 := by
      by_contra hne
      have hpos : 0 < d / 2 := by
        have : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hne)
        linarith
      have hlt : d / 2 < Real.pi := by linarith [Real.pi_pos]
      linarith [Real.sin_pos_of_pos_of_lt_pi hpos hlt]
    exact ⟨heq, hd_eq⟩
  · rintro ⟨rfl, rfl⟩
    simp [chordSq]

/-- On the `r² = 0` diagonal (`si = sj = s`, `d = 0`, `etaI ∈ [0, π]`),
`boundaryObj` is bounded above by `-min(p_i, p_j) π + (p1i - p1j) s + (p2i - p2j) s² + (wi + wj)(β - α)`. -/
theorem boundary_diag_upper (sp : BoundarySpec) {s b etaI : ℝ}
    (heta0 : 0 ≤ etaI) (heta1 : etaI ≤ Real.pi) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp s s b b 0 etaI ≤
      -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi +
        ((sp.p1i : ℝ) - (sp.p1j : ℝ)) * s +
        ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * s ^ 2 +
        ((sp.wi : ℝ) + (sp.wj : ℝ)) * (b - alphaMax Q) := by
  unfold boundaryObj
  have hcs : chordSq s s 0 = 0 := by simp [chordSq]
  have hhc : halfChord s s 0 = 0 := by simp [halfChord, hcs]
  rw [hcs, hhc, Real.sin_zero]
  have hang : -((sp.pi : ℝ) * etaI) - (sp.pj : ℝ) * (Real.pi - 0 - etaI) ≤
      -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi := by
    have h1 : min (sp.pi : ℝ) (sp.pj : ℝ) ≤ (sp.pi : ℝ) := min_le_left _ _
    have h2 : min (sp.pi : ℝ) (sp.pj : ℝ) ≤ (sp.pj : ℝ) := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 heta0,
      mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.pi - etaI)]
  linarith

/-- Exact 0-ULP algebraic comparison `dp1 * √r ≤ rhs` for `r ≥ 0`. -/
theorem boundary_diag_alg_sqrt_le {dp1 r rhs : ℝ} (hr : 0 ≤ r)
    (h : if 0 ≤ dp1 then 0 ≤ rhs ∧ dp1 ^ 2 * r ≤ rhs ^ 2
         else 0 ≤ rhs ∨ rhs ^ 2 ≤ dp1 ^ 2 * r) :
    dp1 * Real.sqrt r ≤ rhs := by
  split_ifs at h with hdp
  · rcases h with ⟨hrhs, hsq⟩
    have hprod_nn : 0 ≤ dp1 * Real.sqrt r := mul_nonneg hdp (Real.sqrt_nonneg r)
    have hprod_sq : (dp1 * Real.sqrt r) ^ 2 ≤ rhs ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr]; exact hsq
    nlinarith
  · have hdp_neg : dp1 < 0 := lt_of_not_ge hdp
    rcases h with hrhs | hsq
    · exact (mul_nonpos_of_nonpos_of_nonneg hdp_neg.le (Real.sqrt_nonneg r)).trans hrhs
    · by_cases hrhs0 : 0 ≤ rhs
      · exact (mul_nonpos_of_nonpos_of_nonneg hdp_neg.le (Real.sqrt_nonneg r)).trans hrhs0
      · have hprod_sq : (-rhs) ^ 2 ≤ (-dp1 * Real.sqrt r) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr]; nlinarith
        have hpos1 : 0 ≤ -rhs := by linarith
        have hpos2 : 0 ≤ -dp1 * Real.sqrt r := mul_nonneg (by linarith) (Real.sqrt_nonneg r)
        nlinarith

/-- Concave quadratic global vertex upper bound: for `dp2 < 0`,
`dp1 * s + dp2 * s² ≤ -(dp1²) / (4 dp2)` for all `s: ℝ`. -/
theorem boundary_diag_concave_vertex {dp1 dp2 s : ℝ} (hdp2 : dp2 < 0) :
    dp1 * s + dp2 * s ^ 2 ≤ -(dp1 ^ 2) / (4 * dp2) := by
  have hne : dp2 ≠ 0 := hdp2.ne
  have hid : -(dp1 ^ 2) / (4 * dp2) - (dp1 * s + dp2 * s ^ 2) =
      (-dp2) * (s + dp1 / (2 * dp2)) ^ 2 := by
    field_simp [hne]; ring
  have hnn : 0 ≤ (-dp2) * (s + dp1 / (2 * dp2)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- On `0 < chordSq si sj d` with `0 < si, 0 < sj, 0 ≤ d ≤ π`, at least one of
`dxI si sj d > 0` or `dxJ si sj d > 0` holds, and `η_j = π - d - geomEtaI ≥ 0`. -/
theorem dxI_pos_or_dxJ_pos_of_chordSq_pos {si sj d : ℝ}
    (hsi : 0 < si) (hsj : 0 < sj) (hr2 : 0 < chordSq si sj d) :
    0 < dxI si sj d ∨ 0 < dxJ si sj d := by
  by_contra h
  have h1 : dxI si sj d ≤ 0 := le_of_not_gt (fun hc => h (Or.inl hc))
  have h2 : dxJ si sj d ≤ 0 := le_of_not_gt (fun hc => h (Or.inr hc))
  have hsum : dxI si sj d + dxJ si sj d = 2 * (si + sj) * Real.sin (d / 2) ^ 2 := by
    unfold dxI dxJ; ring
  have hsin_sq : Real.sin (d / 2) ^ 2 = 0 := by
    have hnn : 0 ≤ 2 * (si + sj) * Real.sin (d / 2) ^ 2 := by positivity
    nlinarith
  have hdxi_eq : dxI si sj d = si - sj := by unfold dxI; rw [hsin_sq]; ring
  have hdxj_eq : dxJ si sj d = sj - si := by unfold dxJ; rw [hsin_sq]; ring
  have heq : si = sj := by linarith
  have hzero : chordSq si sj d = 0 := by unfold chordSq; rw [heq, hsin_sq]; ring
  linarith

theorem etaJ_nonneg_of_chordSq_pos {si sj d : ℝ}
    (hsi : 0 < si) (hsj : 0 < sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hr2 : 0 < chordSq si sj d) :
    0 ≤ Real.pi - d - geomEtaI si sj d := by
  rcases dxI_pos_or_dxJ_pos_of_chordSq_pos hsi hsj hr2 with h1 | h2
  · have hdyi : 0 ≤ dyI sj d := mul_nonneg hsj.le (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)
    have hr : 0 < Real.sqrt (chordSq si sj d) := Real.sqrt_pos.mpr hr2
    rw [geomEtaI_eq_atan_branch1 hsj.le hd0 hd1 h1]
    set α := Real.arctan (dyI sj d / dxI si sj d)
    have hα0 : 0 ≤ α := by
      dsimp [α]; simpa [Real.arctan_zero] using Real.arctan_mono (div_nonneg hdyi h1.le)
    have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    by_cases hdpi : d = Real.pi
    · subst hdpi
      have hdy0 : dyI sj Real.pi = 0 := by simp [dyI]
      simp [α, hdy0]
    · by_cases hd0' : d = 0
      · subst hd0'
        have hdy0 : dyI sj 0 = 0 := by simp [dyI]
        simp [α, hdy0]; exact Real.pi_pos.le
      · have hsq : 1 + (dyI sj d / dxI si sj d) ^ 2 =
            (Real.sqrt (chordSq si sj d) / dxI si sj d) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt hr2.le, ← dxI_sq_add_dyI_sq]
          field_simp [h1.ne']
        have hcosα : Real.cos α = dxI si sj d / Real.sqrt (chordSq si sj d) := by
          dsimp [α]; rw [Real.cos_arctan, hsq, Real.sqrt_sq (div_nonneg hr.le h1.le)]
          field_simp [hr.ne', h1.ne']
        have hsinα : Real.sin α = dyI sj d / Real.sqrt (chordSq si sj d) := by
          dsimp [α]; rw [Real.sin_arctan, hsq, Real.sqrt_sq (div_nonneg hr.le h1.le)]
          field_simp [hr.ne', h1.ne']
        have hsin_sum : Real.sin (d + α) = dyJ si d / Real.sqrt (chordSq si sj d) := by
          rw [Real.sin_add, hcosα, hsinα, dxI_eq_cos, dyI, dyJ]
          field_simp [hr.ne']; ring
        have hdyj_pos : 0 < dyJ si d :=
          mul_pos hsi (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hd0 (Ne.symm hd0'))
            (lt_of_le_of_ne hd1 hdpi))
        by_contra hgt
        have hgt' : Real.pi < d + α := by linarith
        have hlt2 : d + α < 2 * Real.pi := by linarith
        have hs_neg : Real.sin (d + α) < 0 := by
          have := Real.sin_add_pi (d + α - Real.pi)
          rw [show d + α - Real.pi + Real.pi = d + α by ring] at this
          have hp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < d + α - Real.pi)
            (by linarith : d + α - Real.pi < Real.pi)
          linarith
        have hs_pos : 0 < Real.sin (d + α) := by
          rw [hsin_sum]; exact div_pos hdyj_pos hr
        linarith
  · rw [geomEtaI_eq_atan_branch2 hsi.le hsj.le hd0 hd1 h2]
    have hdyj : 0 ≤ dyJ si d := mul_nonneg hsi.le (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)
    have hα0 : 0 ≤ Real.arctan (dyJ si d / dxJ si sj d) := by
      simpa [Real.arctan_zero] using Real.arctan_mono (div_nonneg hdyj h2.le)
    linarith

/-- On the entire positive-chord region `{0 < chordSq si sj d, d ∈ [0, π]}`,
`geomEtaI` has exact partial derivatives `(-dyI/r², dyJ/r², -sj dxJ/r²)`
independently of which smooth branch covers the box (via `dxI > 0 ∨ dxJ > 0`). -/
theorem geomEtaI_hasDerivWithin_d {si sj d : ℝ}
    (hsi : 0 < si) (hsj : 0 < sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hr2 : 0 < chordSq si sj d) :
    HasDerivWithinAt (fun t => geomEtaI si sj t)
      (-(sj * dxJ si sj d) / chordSq si sj d) (Set.Icc 0 Real.pi) d := by
  rcases dxI_pos_or_dxJ_pos_of_chordSq_pos hsi hsj hr2 with h1 | h2
  · have hcont : Continuous (fun t => dxI si sj t) := by
      unfold dxI; fun_prop
    have hopen : IsOpen {t : ℝ | 0 < dxI si sj t} := isOpen_lt continuous_const hcont
    have hmem : d ∈ {t : ℝ | 0 < dxI si sj t} := h1
    have hev : (fun t => geomEtaI si sj t) =ᶠ[nhdsWithin d (Set.Icc 0 Real.pi)]
        (fun t => smoothEtaI 1 si sj t) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with t ht hI
      exact (smoothEtaI_eq_geom hsi.le hsj.le hI.1 hI.2 (Or.inl ⟨rfl, ht⟩)).symm
    exact (hasDerivAt_smoothEtaI_d (Or.inl ⟨rfl, h1⟩)).hasDerivWithinAt.congr_of_eventuallyEq
      hev (smoothEtaI_eq_geom hsi.le hsj.le hd0 hd1 (Or.inl ⟨rfl, h1⟩)).symm
  · have hcont : Continuous (fun t => dxJ si sj t) := by
      unfold dxJ; fun_prop
    have hopen : IsOpen {t : ℝ | 0 < dxJ si sj t} := isOpen_lt continuous_const hcont
    have hmem : d ∈ {t : ℝ | 0 < dxJ si sj t} := h2
    have hev : (fun t => geomEtaI si sj t) =ᶠ[nhdsWithin d (Set.Icc 0 Real.pi)]
        (fun t => smoothEtaI 2 si sj t) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with t ht hI
      exact (smoothEtaI_eq_geom hsi.le hsj.le hI.1 hI.2 (Or.inr (Or.inl ⟨rfl, ht⟩))).symm
    exact (hasDerivAt_smoothEtaI_d (Or.inr (Or.inl ⟨rfl, h2⟩))).hasDerivWithinAt.congr_of_eventuallyEq
      hev (smoothEtaI_eq_geom hsi.le hsj.le hd0 hd1 (Or.inr (Or.inl ⟨rfl, h2⟩))).symm

/-- `boundaryObj` evaluated at `geomEtaI` has exact `δ`-derivative `dBoundaryDd`
at every point of `{0 < chordSq, d ∈ [0, π]}` (even when `d` leaves a fixed branch box). -/
theorem hasDerivWithinAt_geomBoundaryObj_d (sp : BoundarySpec) {xi xj d : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hr2 : 0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    HasDerivWithinAt
      (fun t => boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) t
        (geomEtaI (sOfX Q xi) (sOfX Q xj) t))
      (dBoundaryDd sp (sOfX Q xi) (sOfX Q xj) d) (Set.Icc 0 Real.pi) d := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi
  set sj := sOfX Q xj
  have hsi : 0 < si := sOfX_pos hQ
  have hsj : 0 < sj := sOfX_pos hQ
  rcases dxI_pos_or_dxJ_pos_of_chordSq_pos hsi hsj hr2 with h1 | h2
  · have hcont : Continuous (fun t => dxI si sj t) := by unfold dxI; fun_prop
    have hopen : IsOpen {t : ℝ | 0 < dxI si sj t} := isOpen_lt continuous_const hcont
    have hev : (fun t => boundaryObj sp si sj (betaOfX Q xi) (betaOfX Q xj) t (geomEtaI si sj t)) =ᶠ[
        nhdsWithin d (Set.Icc 0 Real.pi)] (fun t => smoothBoundaryObj sp 1 xi xj t) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h1), self_mem_nhdsWithin] with t ht hI
      dsimp only [smoothBoundaryObj]
      rw [smoothEtaI_eq_geom hsi.le hsj.le hI.1 hI.2 (Or.inl ⟨rfl, ht⟩)]
    exact (hasDerivAt_smoothBoundaryObj_d (Or.inl ⟨rfl, h1⟩)).hasDerivWithinAt.congr_of_eventuallyEq
      hev (by dsimp only [smoothBoundaryObj]; rw [smoothEtaI_eq_geom hsi.le hsj.le hd0 hd1 (Or.inl ⟨rfl, h1⟩)])
  · have hcont : Continuous (fun t => dxJ si sj t) := by unfold dxJ; fun_prop
    have hopen : IsOpen {t : ℝ | 0 < dxJ si sj t} := isOpen_lt continuous_const hcont
    have hev : (fun t => boundaryObj sp si sj (betaOfX Q xi) (betaOfX Q xj) t (geomEtaI si sj t)) =ᶠ[
        nhdsWithin d (Set.Icc 0 Real.pi)] (fun t => smoothBoundaryObj sp 2 xi xj t) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h2), self_mem_nhdsWithin] with t ht hI
      dsimp only [smoothBoundaryObj]
      rw [smoothEtaI_eq_geom hsi.le hsj.le hI.1 hI.2 (Or.inr (Or.inl ⟨rfl, ht⟩))]
    exact (hasDerivAt_smoothBoundaryObj_d (Or.inr (Or.inl ⟨rfl, h2⟩))).hasDerivWithinAt.congr_of_eventuallyEq
      hev (by dsimp only [smoothBoundaryObj]; rw [smoothEtaI_eq_geom hsi.le hsj.le hd0 hd1 (Or.inr (Or.inl ⟨rfl, h2⟩))])

/-- `boundaryObj` evaluated at `geomEtaI` has exact `x_i`-derivative `dSmoothBoundaryDxi`
whenever `0 < chordSq` and `d ∈ [0, π]`. -/
theorem hasDerivAt_geomBoundaryObj_xi (sp : BoundarySpec) {xi xj d : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hr2 : 0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    HasDerivAt
      (fun t => boundaryObj sp (sOfX Q t) (sOfX Q xj) (betaOfX Q t) (betaOfX Q xj) d
        (geomEtaI (sOfX Q t) (sOfX Q xj) d))
      (dSmoothBoundaryDxi sp xi xj d) xi := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hsi : 0 < sOfX Q xi := sOfX_pos hQ
  have hsj : 0 < sOfX Q xj := sOfX_pos hQ
  have hscont : Continuous (fun t => sOfX Q t) := by unfold sOfX; fun_prop
  rcases dxI_pos_or_dxJ_pos_of_chordSq_pos hsi hsj hr2 with h1 | h2
  · have hopen : IsOpen {t : ℝ | 0 < dxI (sOfX Q t) (sOfX Q xj) d} := by
      apply isOpen_lt continuous_const; unfold dxI; fun_prop
    have hev : (fun t => boundaryObj sp (sOfX Q t) (sOfX Q xj) (betaOfX Q t) (betaOfX Q xj) d
        (geomEtaI (sOfX Q t) (sOfX Q xj) d)) =ᶠ[nhds xi] (fun t => smoothBoundaryObj sp 1 t xj d) := by
      filter_upwards [hopen.mem_nhds h1] with t ht
      dsimp only [smoothBoundaryObj]
      rw [smoothEtaI_eq_geom (sOfX_pos hQ).le hsj.le hd0 hd1 (Or.inl ⟨rfl, ht⟩)]
    exact (hasDerivAt_smoothBoundaryObj_xi hQ (Or.inl ⟨rfl, h1⟩)).congr_of_eventuallyEq hev
  · have hopen : IsOpen {t : ℝ | 0 < dxJ (sOfX Q t) (sOfX Q xj) d} := by
      apply isOpen_lt continuous_const; unfold dxJ; fun_prop
    have hev : (fun t => boundaryObj sp (sOfX Q t) (sOfX Q xj) (betaOfX Q t) (betaOfX Q xj) d
        (geomEtaI (sOfX Q t) (sOfX Q xj) d)) =ᶠ[nhds xi] (fun t => smoothBoundaryObj sp 2 t xj d) := by
      filter_upwards [hopen.mem_nhds h2] with t ht
      dsimp only [smoothBoundaryObj]
      rw [smoothEtaI_eq_geom (sOfX_pos hQ).le hsj.le hd0 hd1 (Or.inr (Or.inl ⟨rfl, ht⟩))]
    exact (hasDerivAt_smoothBoundaryObj_xi hQ (Or.inr (Or.inl ⟨rfl, h2⟩))).congr_of_eventuallyEq hev

/-- `boundaryObj` evaluated at `geomEtaI` has exact `x_j`-derivative `dSmoothBoundaryDxj`
whenever `0 < chordSq` and `d ∈ [0, π]`. -/
theorem hasDerivAt_geomBoundaryObj_xj (sp : BoundarySpec) {xi xj d : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hr2 : 0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    HasDerivAt
      (fun t => boundaryObj sp (sOfX Q xi) (sOfX Q t) (betaOfX Q xi) (betaOfX Q t) d
        (geomEtaI (sOfX Q xi) (sOfX Q t) d))
      (dSmoothBoundaryDxj sp xi xj d) xj := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hsi : 0 < sOfX Q xi := sOfX_pos hQ
  have hsj : 0 < sOfX Q xj := sOfX_pos hQ
  have hscont : Continuous (fun t => sOfX Q t) := by unfold sOfX; fun_prop
  rcases dxI_pos_or_dxJ_pos_of_chordSq_pos hsi hsj hr2 with h1 | h2
  · have hopen : IsOpen {t : ℝ | 0 < dxI (sOfX Q xi) (sOfX Q t) d} := by
      apply isOpen_lt continuous_const; unfold dxI; fun_prop
    have hev : (fun t => boundaryObj sp (sOfX Q xi) (sOfX Q t) (betaOfX Q xi) (betaOfX Q t) d
        (geomEtaI (sOfX Q xi) (sOfX Q t) d)) =ᶠ[nhds xj] (fun t => smoothBoundaryObj sp 1 xi t d) := by
      filter_upwards [hopen.mem_nhds h1] with t ht
      dsimp only [smoothBoundaryObj]
      rw [smoothEtaI_eq_geom hsi.le (sOfX_pos hQ).le hd0 hd1 (Or.inl ⟨rfl, ht⟩)]
    exact (hasDerivAt_smoothBoundaryObj_xj hQ (Or.inl ⟨rfl, h1⟩)).congr_of_eventuallyEq hev
  · have hopen : IsOpen {t : ℝ | 0 < dxJ (sOfX Q xi) (sOfX Q t) d} := by
      apply isOpen_lt continuous_const; unfold dxJ; fun_prop
    have hev : (fun t => boundaryObj sp (sOfX Q xi) (sOfX Q t) (betaOfX Q xi) (betaOfX Q t) d
        (geomEtaI (sOfX Q xi) (sOfX Q t) d)) =ᶠ[nhds xj] (fun t => smoothBoundaryObj sp 2 xi t d) := by
      filter_upwards [hopen.mem_nhds h2] with t ht
      dsimp only [smoothBoundaryObj]
      rw [smoothEtaI_eq_geom hsi.le (sOfX_pos hQ).le hd0 hd1 (Or.inr (Or.inl ⟨rfl, ht⟩))]
    exact (hasDerivAt_smoothBoundaryObj_xj hQ (Or.inr (Or.inl ⟨rfl, h2⟩))).congr_of_eventuallyEq hev

/-- Diagonal-angle `η` clamp near `r² = 0` when `enforceLo = true`:
if `β'(t) ≥ b'_lo > 0` and `0 ≤ s'(t) ≤ s'_hi` on the convex hull `[hLo, hHi]`,
then `0 < r²` forces `0 < d` and `|dxI / dyI| ≤ s'_hi / (b'_lo * sj * sincReal d) + tan(d / 2)`. -/
theorem diag_eta_clamp_sound {Q hLo hHi xi xj d s'Hi b'Lo : ℝ}
    (hQ : 1 < Q) (hhLo : 0 ≤ hLo) (hhHi : hHi ≤ Real.pi)
    (hxi : xi ∈ Set.Icc hLo hHi) (hxj : xj ∈ Set.Icc hLo hHi)
    (hd0 : 0 ≤ d) (hdlt : d < Real.pi)
    (henf : |betaOfX Q xi - betaOfX Q xj| ≤ d)
    (hr2 : 0 < chordSq (sOfX Q xi) (sOfX Q xj) d)
    (hbpos : 0 < b'Lo)
    (hs' : ∀ t ∈ Set.Icc hLo hHi, Q * Real.sin t / sOfX Q t ≤ s'Hi)
    (hb' : ∀ t ∈ Set.Icc hLo hHi, b'Lo ≤ (Q * Real.cos t - 1) / sOfX Q t ^ 2) :
    0 < d ∧
    geomEtaI (sOfX Q xi) (sOfX Q xj) d =
      Real.pi / 2 - Real.arctan (dxI (sOfX Q xi) (sOfX Q xj) d / dyI (sOfX Q xj) d) ∧
    |dxI (sOfX Q xi) (sOfX Q xj) d / dyI (sOfX Q xj) d| ≤
      s'Hi / (b'Lo * sOfX Q xj * sincReal d) + Real.sin (d / 2) / Real.cos (d / 2) := by
  have hsi_pos : 0 < sOfX Q xi := sOfX_pos hQ
  have hsj_pos : 0 < sOfX Q xj := sOfX_pos hQ
  -- Step 1: `b'Lo * |xi - xj| ≤ |betaOfX Q xi - betaOfX Q xj| ≤ d`
  have hbeta_lb : b'Lo * |xi - xj| ≤ |betaOfX Q xi - betaOfX Q xj| := by
    rcases lt_trichotomy xi xj with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (betaOfX Q)
        (fun t => (Q * Real.cos t - 1) / sOfX Q t ^ 2) hlt
        (fun t _ => (hasDerivAt_betaOfX hQ).continuousAt.continuousWithinAt)
        (fun t _ => hasDerivAt_betaOfX hQ)
      have hξI : ξ ∈ Set.Icc hLo hHi := ⟨hxi.1.trans hξ.1.le, hξ.2.le.trans hxj.2⟩
      have hdiff : betaOfX Q xj - betaOfX Q xi =
          (Q * Real.cos ξ - 1) / sOfX Q ξ ^ 2 * (xj - xi) := by
        rw [hslope]; field_simp [(sub_ne_zero.mpr hlt.ne')]
      have hpos : 0 < xj - xi := sub_pos.mpr hlt
      have hle : b'Lo * (xj - xi) ≤ betaOfX Q xj - betaOfX Q xi := by
        rw [hdiff]; exact mul_le_mul_of_nonneg_right (hb' ξ hξI) hpos.le
      have hbn : betaOfX Q xi - betaOfX Q xj < 0 := by
        have : 0 < b'Lo * (xj - xi) := mul_pos hbpos hpos
        linarith
      rw [abs_of_neg (sub_neg.mpr hlt), abs_of_neg hbn]
      linarith
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (betaOfX Q)
        (fun t => (Q * Real.cos t - 1) / sOfX Q t ^ 2) hgt
        (fun t _ => (hasDerivAt_betaOfX hQ).continuousAt.continuousWithinAt)
        (fun t _ => hasDerivAt_betaOfX hQ)
      have hξI : ξ ∈ Set.Icc hLo hHi := ⟨hxj.1.trans hξ.1.le, hξ.2.le.trans hxi.2⟩
      have hdiff : betaOfX Q xi - betaOfX Q xj =
          (Q * Real.cos ξ - 1) / sOfX Q ξ ^ 2 * (xi - xj) := by
        rw [hslope]; field_simp [(sub_ne_zero.mpr hgt.ne')]
      have hpos : 0 < xi - xj := sub_pos.mpr hgt
      have hle : b'Lo * (xi - xj) ≤ betaOfX Q xi - betaOfX Q xj := by
        rw [hdiff]; exact mul_le_mul_of_nonneg_right (hb' ξ hξI) hpos.le
      rw [abs_of_pos hpos, abs_of_pos (by nlinarith : 0 < betaOfX Q xi - betaOfX Q xj)]
      exact hle
  -- Step 2: `0 < d` (since `d = 0` forces `xi = xj` hence `chordSq = 0`)
  have hd_pos : 0 < d := by
    by_contra h0
    have hdeq : d = 0 := le_antisymm (le_of_not_gt h0) hd0
    have habs0 : |xi - xj| = 0 := by nlinarith [abs_nonneg (xi - xj)]
    have hxij : xi = xj := sub_eq_zero.mp (abs_eq_zero.mp habs0)
    have hr0 : chordSq (sOfX Q xi) (sOfX Q xj) d = 0 := by
      rw [hxij, hdeq]; simp [chordSq]
    linarith
  -- Step 3: `|s(xi) - s(xj)| ≤ s'Hi * |xi - xj|`
  have hs_ub : |sOfX Q xi - sOfX Q xj| ≤ s'Hi * |xi - xj| := by
    have hs'_nn : ∀ t ∈ Set.Icc hLo hHi, 0 ≤ Q * Real.sin t / sOfX Q t := fun t ht =>
      div_nonneg (mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi (hhLo.trans ht.1) (ht.2.trans hhHi)))
        (sOfX_pos hQ).le
    have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := sOfX Q) (f' := fun t => Q * Real.sin t / sOfX Q t) (C := s'Hi)
      (fun t _ => (hasDerivAt_sOfX hQ).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hs'_nn t ht)]
        exact hs' t ht)
      (convex_Icc hLo hHi) hxj hxi
    simpa [Real.norm_eq_abs] using hbound
  -- Step 4: `dyI > 0` and exact ratio bound
  have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd_pos hdlt
  have hdyi_pos : 0 < dyI (sOfX Q xj) d := mul_pos hsj_pos hsin_pos
  have hcos_half_pos : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_half_nn : 0 ≤ Real.sin (d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsinc_pos : 0 < sincReal d := by
    unfold sincReal; simp [hd_pos.ne']; exact div_pos hsin_pos hd_pos
  have hratio_eq : dxI (sOfX Q xi) (sOfX Q xj) d / dyI (sOfX Q xj) d =
      (sOfX Q xi - sOfX Q xj) / (sOfX Q xj * Real.sin d) + Real.sin (d / 2) / Real.cos (d / 2) := by
    unfold dxI dyI
    have h2 : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
      simpa [show 2 * (d / 2) = d by ring] using Real.sin_two_mul (d / 2)
    rw [add_div]
    congr 1
    rw [h2]
    have hsin_half_ne : Real.sin (d / 2) ≠ 0 := by
      intro hz; rw [hz] at h2; simp at h2; linarith
    field_simp [hsj_pos.ne', hcos_half_pos.ne', hsin_half_ne]
  have hterm1 : |(sOfX Q xi - sOfX Q xj) / (sOfX Q xj * Real.sin d)| ≤
      s'Hi / (b'Lo * sOfX Q xj * sincReal d) := by
    rw [abs_div, abs_of_pos (mul_pos hsj_pos hsin_pos)]
    have hs_d : |sOfX Q xi - sOfX Q xj| ≤ s'Hi * (d / b'Lo) := by
      have h1 : |xi - xj| ≤ d / b'Lo := (le_div_iff₀ hbpos).mpr (by linarith)
      have hs'Hi_nn : 0 ≤ s'Hi := by
        have h0 := div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Q)
          (Real.sin_nonneg_of_nonneg_of_le_pi (hhLo.trans hxi.1) (hxi.2.trans hhHi))) hsi_pos.le
        exact h0.trans (hs' xi hxi)
      exact hs_ub.trans (mul_le_mul_of_nonneg_left h1 hs'Hi_nn)
    rw [sin_eq_sincReal_mul d]
    calc |sOfX Q xi - sOfX Q xj| / (sOfX Q xj * (sincReal d * d))
        ≤ (s'Hi * (d / b'Lo)) / (sOfX Q xj * (sincReal d * d)) :=
          div_le_div_of_nonneg_right hs_d (by positivity)
      _ = s'Hi / (b'Lo * sOfX Q xj * sincReal d) := by
          field_simp [hbpos.ne', hsj_pos.ne', hsinc_pos.ne', hd_pos.ne']
  refine ⟨hd_pos, geomEtaI_eq_atan_branch3 hdyi_pos, ?_⟩
  rw [hratio_eq]
  calc |(sOfX Q xi - sOfX Q xj) / (sOfX Q xj * Real.sin d) + Real.sin (d / 2) / Real.cos (d / 2)|
      ≤ |(sOfX Q xi - sOfX Q xj) / (sOfX Q xj * Real.sin d)| +
          |Real.sin (d / 2) / Real.cos (d / 2)| := abs_add_le _ _
    _ = |(sOfX Q xi - sOfX Q xj) / (sOfX Q xj * Real.sin d)| +
          Real.sin (d / 2) / Real.cos (d / 2) := by
          rw [abs_of_nonneg (div_nonneg hsin_half_nn hcos_half_pos.le)]
    _ ≤ s'Hi / (b'Lo * sOfX Q xj * sincReal d) + Real.sin (d / 2) / Real.cos (d / 2) := by
          linarith

/-- Effective edge absorption and `(3/5, 4/5)` Cauchy-Schwarz chord minorant:
1. `-lx * ℓ² - le * ℓ ≤ edgeLx - c_eff * ℓ` whenever `c_eff ≤ le` (if `0 ≤ lx`) or
   `c_eff ≤ le + lx * ℓ` (if `edgeLx = 0`);
2. `√(si * sj) * sin(d / 2) ≤ ℓ`;
3. `(3 / 10) * |si - sj| + (4 / 5) * √(si * sj) * sin(d / 2) ≤ ℓ`. -/
theorem edge_le_eff_cauchy_schwarz {si sj d : ℝ}
    (hsi : 0 ≤ si) (hsj : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) :
    Real.sqrt (si * sj) * Real.sin (d / 2) ≤ halfChord si sj d ∧
    (3 / 10 : ℝ) * |si - sj| + (4 / 5 : ℝ) * (Real.sqrt (si * sj) * Real.sin (d / 2)) ≤
      halfChord si sj d := by
  have hsin_nn : 0 ≤ Real.sin (d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hb_nn : 0 ≤ Real.sqrt (si * sj) * Real.sin (d / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) hsin_nn
  have ha_nn : 0 ≤ |si - sj| / 2 := by positivity
  have hcs_sq : (|si - sj| / 2) ^ 2 + (Real.sqrt (si * sj) * Real.sin (d / 2)) ^ 2 =
      chordSq si sj d / 4 := by
    rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hsi hsj)]
    unfold chordSq; ring
  have hhc_nn : 0 ≤ halfChord si sj d := Real.sqrt_nonneg _
  have hhc_sq : halfChord si sj d ^ 2 = chordSq si sj d / 4 :=
    Real.sq_sqrt (by rw [← hcs_sq]; positivity)
  constructor
  · nlinarith [sq_nonneg (|si - sj| / 2)]
  · have hcs_id : ((3 / 5 : ℝ) * (|si - sj| / 2) +
        (4 / 5 : ℝ) * (Real.sqrt (si * sj) * Real.sin (d / 2))) ^ 2 +
        ((4 / 5 : ℝ) * (|si - sj| / 2) -
        (3 / 5 : ℝ) * (Real.sqrt (si * sj) * Real.sin (d / 2))) ^ 2 =
        (|si - sj| / 2) ^ 2 + (Real.sqrt (si * sj) * Real.sin (d / 2)) ^ 2 := by ring
    have hnn : 0 ≤ (3 / 5 : ℝ) * (|si - sj| / 2) +
        (4 / 5 : ℝ) * (Real.sqrt (si * sj) * Real.sin (d / 2)) := by positivity
    have hle : (3 / 5 : ℝ) * (|si - sj| / 2) +
        (4 / 5 : ℝ) * (Real.sqrt (si * sj) * Real.sin (d / 2)) ≤ halfChord si sj d := by
      nlinarith [sq_nonneg ((4 / 5 : ℝ) * (|si - sj| / 2) -
        (3 / 5 : ℝ) * (Real.sqrt (si * sj) * Real.sin (d / 2)))]
    linarith

/-- Edge absorption inequality for negative `lx`: if `lxLo ≤ lx`, `lxLo ≤ 0`,
and `cEff ≤ le + lxLo * ellHi`, then `-(lx * ℓ² + le * ℓ) ≤ -cEff * ℓ` on `[0, ellHi]`. -/
theorem edge_absorption_neg_lx {lx le lxLo cEff ell ellHi : ℝ}
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ ellHi) (hlx : lxLo ≤ lx) (hlx0 : lxLo ≤ 0)
    (hc : cEff ≤ le + lxLo * ellHi) :
    -(lx * ell ^ 2 + le * ell) ≤ -cEff * ell := by
  have h1 : lxLo * ellHi ≤ lxLo * ell := mul_le_mul_of_nonpos_left hell1 hlx0
  have h2 : lxLo * ell ≤ lx * ell := mul_le_mul_of_nonneg_right hlx hell0
  nlinarith

/-- Symmetric-`φ` diagonal cancellation: when `φ(s) = p1 * s + p2 * s²` has
`|φ'(s)| ≤ cap` on `[min si sj, max si sj]`, `φ(si) - φ(sj) ≤ cap * |si - sj|`. -/
theorem symPhi_diff_le {p1 p2 si sj cap : ℝ}
    (hcap : ∀ s ∈ Set.Icc (min si sj) (max si sj), |p1 + 2 * p2 * s| ≤ cap) :
    (p1 * si + p2 * si ^ 2) - (p1 * sj + p2 * sj ^ 2) ≤ cap * |si - sj| := by
  have hdiff : (p1 * si + p2 * si ^ 2) - (p1 * sj + p2 * sj ^ 2) =
      (p1 + 2 * p2 * ((si + sj) / 2)) * (si - sj) := by ring
  have hmid : (si + sj) / 2 ∈ Set.Icc (min si sj) (max si sj) := by
    constructor
    · rcases le_total si sj with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith
    · rcases le_total si sj with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
  have h1 : |p1 + 2 * p2 * ((si + sj) / 2)| ≤ cap := hcap _ hmid
  have h2 : (p1 + 2 * p2 * ((si + sj) / 2)) * (si - sj) ≤
      |p1 + 2 * p2 * ((si + sj) / 2)| * |si - sj| := by
    rw [← abs_mul]; exact le_abs_self _
  rw [hdiff]
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))

/-- Linear-shift `(3/5, 4/5)` `D_max` corner domination lemma:
if `φ_i'(s) + t ≥ 0` on `[si, sMax]` and `-φ_j'(s) - t ≥ 0` on `[sj, sMax]`
for some `t` with `|t| ≤ cap`, then
`(φ_i(si) - φ_j(sj)) - cap * |si - sj| ≤ φ_i(sMax) - φ_j(sMax)`. -/
theorem dMax_linear_shift_dom {p1i p2i p1j p2j si sj sMax phiILo negPhiJLo cap : ℝ}
    (hsi : si ≤ sMax) (hsj : sj ≤ sMax) (hcap0 : 0 ≤ cap)
    (hi' : ∀ s ∈ Set.Icc si sMax, phiILo ≤ p1i + 2 * p2i * s)
    (hj' : ∀ s ∈ Set.Icc sj sMax, negPhiJLo ≤ -(p1j + 2 * p2j * s))
    (hsum : 0 ≤ phiILo + negPhiJLo) (hcapI : -cap ≤ phiILo) (hcapJ : -cap ≤ negPhiJLo) :
    ((p1i * si + p2i * si ^ 2) - (p1j * sj + p2j * sj ^ 2)) - cap * |si - sj| ≤
      (p1i * sMax + p2i * sMax ^ 2) - (p1j * sMax + p2j * sMax ^ 2) := by
  let t : ℝ := max (-cap) (-phiILo)
  have ht_lo : -cap ≤ t := le_max_left _ _
  have ht_hi : t ≤ cap := max_le (by linarith) (by linarith)
  have ht_abs : |t| ≤ cap := abs_le.mpr ⟨ht_lo, ht_hi⟩
  have hti : 0 ≤ phiILo + t := by linarith [le_max_right (-cap) (-phiILo)]
  have htj : 0 ≤ negPhiJLo - t := by
    have : t ≤ negPhiJLo := max_le (by linarith) (by linarith)
    linarith
  have hmidI : (si + sMax) / 2 ∈ Set.Icc si sMax := ⟨by linarith, by linarith⟩
  have hmidJ : (sj + sMax) / 2 ∈ Set.Icc sj sMax := ⟨by linarith, by linarith⟩
  have hmonoI : (p1i * si + p2i * si ^ 2 + t * si) ≤
      (p1i * sMax + p2i * sMax ^ 2 + t * sMax) := by
    have hid : (p1i * sMax + p2i * sMax ^ 2 + t * sMax) -
        (p1i * si + p2i * si ^ 2 + t * si) =
        (p1i + 2 * p2i * ((si + sMax) / 2) + t) * (sMax - si) := by ring
    have hge : 0 ≤ p1i + 2 * p2i * ((si + sMax) / 2) + t := by linarith [hi' _ hmidI]
    nlinarith [mul_nonneg hge (by linarith : 0 ≤ sMax - si)]
  have hmonoJ : -(p1j * sj + p2j * sj ^ 2) - t * sj ≤
      -(p1j * sMax + p2j * sMax ^ 2) - t * sMax := by
    have hid : (-(p1j * sMax + p2j * sMax ^ 2) - t * sMax) -
        (-(p1j * sj + p2j * sj ^ 2) - t * sj) =
        (-(p1j + 2 * p2j * ((sj + sMax) / 2)) - t) * (sMax - sj) := by ring
    have hge : 0 ≤ -(p1j + 2 * p2j * ((sj + sMax) / 2)) - t := by linarith [hj' _ hmidJ]
    nlinarith [mul_nonneg hge (by linarith : 0 ≤ sMax - sj)]
  have ht_diff : -t * (si - sj) ≤ cap * |si - sj| := by
    have h1 : -t * (si - sj) ≤ |-t * (si - sj)| := le_abs_self _
    rw [abs_mul, abs_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ht_abs (abs_nonneg _))
  linarith

/-- Union-interval 1D monotonicity lemma (`uLo ≤ zHi → [zLo, uHi] ⊆ zIv ∪ zSurf`):
if `f` is differentiable on `[a, b]` with `f' ≥ 0` on both `I1 = [zLo, zHi]` and `I2 = [uLo, uHi]`
where `uLo ≤ zHi`, then `f d ≤ f dTop` for any `d ∈ I1`, `dTop ∈ I2` with `d ≤ dTop`. -/
theorem union_interval_mono_up {f f' : ℝ → ℝ} {zLo zHi uLo uHi d dTop : ℝ}
    (hov : uLo ≤ zHi) (hd : d ∈ Set.Icc zLo zHi) (htop : dTop ∈ Set.Icc uLo uHi)
    (hle : d ≤ dTop)
    (hderiv : ∀ t ∈ Set.Icc d dTop, HasDerivWithinAt f (f' t) (Set.Icc d dTop) t)
    (hpos1 : ∀ t ∈ Set.Icc zLo zHi, 0 ≤ f' t)
    (hpos2 : ∀ t ∈ Set.Icc uLo uHi, 0 ≤ f' t) :
    f d ≤ f dTop := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc d dTop)
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
    (fun t ht => by
      have hI := interior_subset ht
      have hdw := (hderiv t hI).hasDerivAt (Icc_mem_nhds (by
        rw [interior_Icc] at ht; exact ht.1) (by rw [interior_Icc] at ht; exact ht.2))
      rw [hdw.deriv]
      by_cases hle1 : t ≤ zHi
      · exact hpos1 t ⟨hd.1.trans hI.1, hle1⟩
      · exact hpos2 t ⟨by linarith, hI.2.trans htop.2⟩)
  exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- Symmetric union-interval 1D antitone lemma (`zLo ≤ uHi → [uLo, zHi] ⊆ zSurf ∪ zIv`). -/
theorem union_interval_mono_down {f f' : ℝ → ℝ} {zLo zHi uLo uHi dBot d : ℝ}
    (hov : zLo ≤ uHi) (hbot : dBot ∈ Set.Icc uLo uHi) (hd : d ∈ Set.Icc zLo zHi)
    (hle : dBot ≤ d)
    (hderiv : ∀ t ∈ Set.Icc dBot d, HasDerivWithinAt f (f' t) (Set.Icc dBot d) t)
    (hneg1 : ∀ t ∈ Set.Icc zLo zHi, f' t ≤ 0)
    (hneg2 : ∀ t ∈ Set.Icc uLo uHi, f' t ≤ 0) :
    f d ≤ f dBot := by
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc dBot d)
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
    (fun t ht => by
      have hI := interior_subset ht
      have hdw := (hderiv t hI).hasDerivAt (Icc_mem_nhds (by
        rw [interior_Icc] at ht; exact ht.1) (by rw [interior_Icc] at ht; exact ht.2))
      rw [hdw.deriv]
      by_cases hge1 : zLo ≤ t
      · exact hneg1 t ⟨hge1, hI.2.trans hd.2⟩
      · exact hneg2 t ⟨hbot.1.trans hI.1, by linarith⟩)
  exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- Chain rule for the 2D collapsed surface `(u, v) ↦ F(u, v, δ(u, v))` in variable `u`:
holds at every point with `0 < chordSq` and `δ(u, v) ∈ [0, π]` (using `dxI > 0 ∨ dxJ > 0`!). -/
theorem hasDerivAt_surface_xi (sp : BoundarySpec) {δ : ℝ → ℝ} {δ' xi xj : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ))
    (hr2 : 0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) (δ xi))
    (hδ : HasDerivAt δ δ' xi)
    (hδ_mem : ∀ᶠ t in nhds xi, 0 ≤ δ t ∧ δ t ≤ Real.pi) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    HasDerivAt
      (fun t => boundaryObj sp (sOfX Q t) (sOfX Q xj) (betaOfX Q t) (betaOfX Q xj) (δ t)
        (geomEtaI (sOfX Q t) (sOfX Q xj) (δ t)))
      (dSmoothBoundaryDxi sp xi xj (δ xi) +
        dBoundaryDd sp (sOfX Q xi) (sOfX Q xj) (δ xi) * δ') xi := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi
  set sj := sOfX Q xj
  have hsi : 0 < si := sOfX_pos hQ
  have hsj : 0 < sj := sOfX_pos hQ
  have hδ_cont : ContinuousAt δ xi := hδ.continuousAt
  have hcore : ∀ branch : Nat, SmoothBranchCond branch si sj (δ xi) →
      (∀ᶠ t in nhds xi, SmoothBranchCond branch (sOfX Q t) sj (δ t)) →
      HasDerivAt
        (fun t => boundaryObj sp (sOfX Q t) sj (betaOfX Q t) (betaOfX Q xj) (δ t)
          (geomEtaI (sOfX Q t) sj (δ t)))
        (dSmoothBoundaryDxi sp xi xj (δ xi) + dBoundaryDd sp si sj (δ xi) * δ') xi := by
    intro branch hcond hev_cond
    -- Express `smoothBoundaryObj sp branch t xj (δ t)` directly via 1D calculus rules.
    have hs_d := hasDerivAt_sOfX (Q := Q) (x := xi) hQ
    have hb_d := hasDerivAt_betaOfX (Q := Q) (x := xi) hQ
    have hr2_d : HasDerivAt (fun t => chordSq (sOfX Q t) sj (δ t))
        (2 * dxI si sj (δ xi) * (Q * Real.sin xi / si) + 2 * si * sj * Real.sin (δ xi) * δ') xi := by
      have heq : (fun t => chordSq (sOfX Q t) sj (δ t)) =
          (fun t => sOfX Q t ^ 2 + sj ^ 2 - 2 * sOfX Q t * sj * Real.cos (δ t)) :=
        funext fun t => chordSq_eq_cos (sOfX Q t) sj (δ t)
      rw [heq, dxI_eq_cos]
      have h1 := ((hs_d.pow 2).add_const (sj ^ 2)).sub
        (((hs_d.const_mul 2).mul_const sj).mul (hδ.cos))
      exact h1.congr_deriv (by ring)
    have hhc_d : HasDerivAt (fun t => halfChord (sOfX Q t) sj (δ t))
        ((dxI si sj (δ xi) * (Q * Real.sin xi / si) + si * sj * Real.sin (δ xi) * δ') /
          (2 * Real.sqrt (chordSq si sj (δ xi)))) xi := by
      unfold halfChord
      have hsq := (hr2_d.div_const 4).sqrt (by positivity : chordSq si sj (δ xi) / 4 ≠ 0)
      apply hsq.congr_deriv
      rw [Real.sqrt_div hr2.le,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hr_ne : Real.sqrt (chordSq si sj (δ xi)) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
      field_simp [hr_ne]; ring
    have heta_d : HasDerivAt (fun t => smoothEtaI branch (sOfX Q t) sj (δ t))
        ((-dyI sj (δ xi) / chordSq si sj (δ xi)) * (Q * Real.sin xi / si) +
          (-(sj * dxJ si sj (δ xi)) / chordSq si sj (δ xi)) * δ') xi := by
      have hdxi_d : HasDerivAt (fun t => dxI (sOfX Q t) sj (δ t))
          (Q * Real.sin xi / si + sj * Real.sin (δ xi) * δ') xi := by
        have heq : (fun t => dxI (sOfX Q t) sj (δ t)) = fun t => sOfX Q t - sj * Real.cos (δ t) :=
          funext fun t => dxI_eq_cos _ _ _
        rw [heq]; exact (hs_d.sub ((hδ.cos).const_mul sj)).congr_deriv (by ring)
      have hdyi_d : HasDerivAt (fun t => dyI sj (δ t)) (sj * Real.cos (δ xi) * δ') xi := by
        unfold dyI; exact ((hδ.sin).const_mul sj).congr_deriv (by ring)
      have hdxj_d : HasDerivAt (fun t => dxJ (sOfX Q t) sj (δ t))
          (-Real.cos (δ xi) * (Q * Real.sin xi / si) + si * Real.sin (δ xi) * δ') xi := by
        have heq : (fun t => dxJ (sOfX Q t) sj (δ t)) = fun t => sj - sOfX Q t * Real.cos (δ t) :=
          funext fun t => dxJ_eq_cos _ _ _
        rw [heq]; exact ((hasDerivAt_const xi sj).sub (hs_d.mul hδ.cos)).congr_deriv (by ring)
      have hdyj_d : HasDerivAt (fun t => dyJ (sOfX Q t) (δ t))
          (Real.sin (δ xi) * (Q * Real.sin xi / si) + si * Real.cos (δ xi) * δ') xi := by
        unfold dyJ; exact (hs_d.mul hδ.sin).congr_deriv (by ring)
      rcases hcond with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · simp only [smoothEtaI, ↓reduceIte]
        have hq := (hdyi_d.div hdxi_d h1.ne').arctan
        apply hq.congr_deriv
        dsimp only [Pi.div_apply]
        change 1 / (1 + (dyI sj (δ xi) / dxI si sj (δ xi)) ^ 2) *
          ((sj * Real.cos (δ xi) * δ' * dxI si sj (δ xi) -
            dyI sj (δ xi) * (Q * Real.sin xi / si + sj * Real.sin (δ xi) * δ')) /
          dxI si sj (δ xi) ^ 2) = _
        have hden : 1 + (dyI sj (δ xi) / dxI si sj (δ xi)) ^ 2 =
            chordSq si sj (δ xi) / dxI si sj (δ xi) ^ 2 := by
          field_simp [h1.ne']; linarith [dxI_sq_add_dyI_sq si sj (δ xi)]
        rw [hden]; field_simp [h1.ne', hr2.ne', hsi.ne']
        rw [dxI_eq_cos, dxJ_eq_cos]; dsimp only [dyI]
        linear_combination -δ' * si * sj ^ 2 * Real.sin_sq_add_cos_sq (δ xi)
      · simp only [smoothEtaI, OfNat.ofNat_ne_one, ↓reduceIte]
        have hq := ((hasDerivAt_const xi Real.pi).sub hδ).sub ((hdyj_d.div hdxj_d h2.ne').arctan)
        apply hq.congr_deriv
        dsimp only [Pi.div_apply]
        change 0 - δ' - 1 / (1 + (dyJ si (δ xi) / dxJ si sj (δ xi)) ^ 2) *
          (((Real.sin (δ xi) * (Q * Real.sin xi / si) + si * Real.cos (δ xi) * δ') * dxJ si sj (δ xi) -
            dyJ si (δ xi) * (-Real.cos (δ xi) * (Q * Real.sin xi / si) + si * Real.sin (δ xi) * δ')) /
          dxJ si sj (δ xi) ^ 2) = _
        have hden : 1 + (dyJ si (δ xi) / dxJ si sj (δ xi)) ^ 2 =
            chordSq si sj (δ xi) / dxJ si sj (δ xi) ^ 2 := by
          field_simp [h2.ne']; linarith [dxJ_sq_add_dyJ_sq si sj (δ xi)]
        rw [hden]; field_simp [h2.ne', hr2.ne', hsi.ne']
        have hcs := chordSq_eq_cos si sj (δ xi)
        rw [dxJ_eq_cos]; dsimp only [dyJ, dyI]
        linear_combination -δ' * si * hcs + δ' * si ^ 3 * Real.sin_sq_add_cos_sq (δ xi)
      · simp only [smoothEtaI, OfNat.ofNat_ne_one, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        have hq := (hasDerivAt_const xi (Real.pi / 2)).sub ((hdxi_d.div hdyi_d h3.ne').arctan)
        apply hq.congr_deriv
        dsimp only [Pi.div_apply]
        change 0 - 1 / (1 + (dxI si sj (δ xi) / dyI sj (δ xi)) ^ 2) *
          (((Q * Real.sin xi / si + sj * Real.sin (δ xi) * δ') * dyI sj (δ xi) -
            dxI si sj (δ xi) * (sj * Real.cos (δ xi) * δ')) /
          dyI sj (δ xi) ^ 2) = _
        have hden : 1 + (dxI si sj (δ xi) / dyI sj (δ xi)) ^ 2 =
            chordSq si sj (δ xi) / dyI sj (δ xi) ^ 2 := by
          field_simp [h3.ne']; linarith [dxI_sq_add_dyI_sq si sj (δ xi)]
        rw [hden]; field_simp [h3.ne', hr2.ne', hsi.ne']
        rw [dxI_eq_cos, dxJ_eq_cos]; dsimp only [dyI]
        linear_combination -δ' * si * sj ^ 2 * Real.sin_sq_add_cos_sq (δ xi)
    have hang := ((hδ.const_mul (sp.L : ℝ)).sub (heta_d.const_mul (sp.pi : ℝ))).sub
      ((((hasDerivAt_const xi Real.pi).sub hδ).sub heta_d).const_mul (sp.pj : ℝ))
    have harea := ((hs_d.mul_const sj).mul hδ.sin).div_const 2
    have hedge := ((hr2_d.div_const 4).const_mul (sp.lx : ℝ)).add (hhc_d.const_mul (sp.le : ℝ))
    have hphi := ((hs_d.const_mul (sp.p1i : ℝ)).add ((hs_d.pow 2).const_mul (sp.p2i : ℝ))).sub_const
      ((sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2)
    have hpsi := ((hb_d.sub_const (alphaMax Q)).const_mul (sp.wi : ℝ)).add_const
      ((sp.wj : ℝ) * (betaOfX Q xj - alphaMax Q))
    have htot := (((hang.sub harea).sub hedge).add hphi).add hpsi
    have hev_obj : (fun t => boundaryObj sp (sOfX Q t) sj (betaOfX Q t) (betaOfX Q xj) (δ t)
        (geomEtaI (sOfX Q t) sj (δ t))) =ᶠ[nhds xi]
        (fun t => boundaryObj sp (sOfX Q t) sj (betaOfX Q t) (betaOfX Q xj) (δ t)
          (smoothEtaI branch (sOfX Q t) sj (δ t))) := by
      filter_upwards [hev_cond, hδ_mem] with t ht hI
      rw [smoothEtaI_eq_geom (sOfX_pos hQ).le hsj.le hI.1 hI.2 ht]
    refine (htot.congr_of_eventuallyEq (hev_obj.trans (Filter.Eventually.of_forall fun t => by
      dsimp only [boundaryObj, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]))).congr_deriv ?_
    unfold dSmoothBoundaryDxi dBoundaryDsi dBoundaryDd
    have hr2_ne : chordSq si sj (δ xi) ≠ 0 := hr2.ne'
    have hr_ne : Real.sqrt (chordSq si sj (δ xi)) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
    have hsi_ne : si ≠ 0 := hsi.ne'
    dsimp only [si, sj, Q] at hr2_ne hr_ne hsi_ne ⊢
    field_simp [hr2_ne, hr_ne, hsi_ne]
    ring
  rcases dxI_pos_or_dxJ_pos_of_chordSq_pos hsi hsj hr2 with h1 | h2
  · refine hcore 1 (Or.inl ⟨rfl, h1⟩) ?_
    have hc : ContinuousAt (fun t => dxI (sOfX Q t) sj (δ t)) xi := by
      unfold dxI; exact (((hasDerivAt_sOfX hQ).continuousAt.sub continuousAt_const).add
        (continuousAt_const.mul ((Real.continuous_sin.continuousAt.comp
          (hδ_cont.div_const 2)).pow 2)))
    filter_upwards [hc.eventually (Ioi_mem_nhds h1)] with t ht
    exact Or.inl ⟨rfl, ht⟩
  · refine hcore 2 (Or.inr (Or.inl ⟨rfl, h2⟩)) ?_
    have hc : ContinuousAt (fun t => dxJ (sOfX Q t) sj (δ t)) xi := by
      unfold dxJ; exact ((continuousAt_const.sub (hasDerivAt_sOfX hQ).continuousAt).add
        ((continuousAt_const.mul (hasDerivAt_sOfX hQ).continuousAt).mul
          ((Real.continuous_sin.continuousAt.comp (hδ_cont.div_const 2)).pow 2)))
    filter_upwards [hc.eventually (Ioi_mem_nhds h2)] with t ht
    exact Or.inr (Or.inl ⟨rfl, ht⟩)

/-- Symmetric chain rule for `(u, v) ↦ F(u, v, δ(u, v))` in variable `v`. -/
theorem hasDerivAt_surface_xj (sp : BoundarySpec) {δ : ℝ → ℝ} {δ' xi xj : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ))
    (hr2 : 0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) (δ xj))
    (hδ : HasDerivAt δ δ' xj)
    (hδ_mem : ∀ᶠ t in nhds xj, 0 ≤ δ t ∧ δ t ≤ Real.pi) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    HasDerivAt
      (fun t => boundaryObj sp (sOfX Q xi) (sOfX Q t) (betaOfX Q xi) (betaOfX Q t) (δ t)
        (geomEtaI (sOfX Q xi) (sOfX Q t) (δ t)))
      (dSmoothBoundaryDxj sp xi xj (δ xj) +
        dBoundaryDd sp (sOfX Q xi) (sOfX Q xj) (δ xj) * δ') xj := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi
  set sj := sOfX Q xj
  have hsi : 0 < si := sOfX_pos hQ
  have hsj : 0 < sj := sOfX_pos hQ
  have hδ_cont : ContinuousAt δ xj := hδ.continuousAt
  have hcore : ∀ branch : Nat, SmoothBranchCond branch si sj (δ xj) →
      (∀ᶠ t in nhds xj, SmoothBranchCond branch si (sOfX Q t) (δ t)) →
      HasDerivAt
        (fun t => boundaryObj sp si (sOfX Q t) (betaOfX Q xi) (betaOfX Q t) (δ t)
          (geomEtaI si (sOfX Q t) (δ t)))
        (dSmoothBoundaryDxj sp xi xj (δ xj) + dBoundaryDd sp si sj (δ xj) * δ') xj := by
    intro branch hcond hev_cond
    have hs_d := hasDerivAt_sOfX (Q := Q) (x := xj) hQ
    have hb_d := hasDerivAt_betaOfX (Q := Q) (x := xj) hQ
    have hr2_d : HasDerivAt (fun t => chordSq si (sOfX Q t) (δ t))
        (2 * dxJ si sj (δ xj) * (Q * Real.sin xj / sj) + 2 * si * sj * Real.sin (δ xj) * δ') xj := by
      have heq : (fun t => chordSq si (sOfX Q t) (δ t)) =
          (fun t => si ^ 2 + sOfX Q t ^ 2 - 2 * si * sOfX Q t * Real.cos (δ t)) :=
        funext fun t => chordSq_eq_cos si (sOfX Q t) (δ t)
      rw [heq, dxJ_eq_cos]
      have h1 := ((hasDerivAt_const xj (si ^ 2)).add (hs_d.pow 2)).sub
        ((hs_d.const_mul (2 * si)).mul hδ.cos)
      exact h1.congr_deriv (by ring)
    have hhc_d : HasDerivAt (fun t => halfChord si (sOfX Q t) (δ t))
        ((dxJ si sj (δ xj) * (Q * Real.sin xj / sj) + si * sj * Real.sin (δ xj) * δ') /
          (2 * Real.sqrt (chordSq si sj (δ xj)))) xj := by
      unfold halfChord
      have hsq := (hr2_d.div_const 4).sqrt (by positivity : chordSq si sj (δ xj) / 4 ≠ 0)
      apply hsq.congr_deriv
      rw [Real.sqrt_div hr2.le,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hr_ne : Real.sqrt (chordSq si sj (δ xj)) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
      field_simp [hr_ne]; ring
    have heta_d : HasDerivAt (fun t => smoothEtaI branch si (sOfX Q t) (δ t))
        ((dyJ si (δ xj) / chordSq si sj (δ xj)) * (Q * Real.sin xj / sj) +
          (-(sj * dxJ si sj (δ xj)) / chordSq si sj (δ xj)) * δ') xj := by
      have hdxi_d : HasDerivAt (fun t => dxI si (sOfX Q t) (δ t))
          (-Real.cos (δ xj) * (Q * Real.sin xj / sj) + sj * Real.sin (δ xj) * δ') xj := by
        have heq : (fun t => dxI si (sOfX Q t) (δ t)) = fun t => si - sOfX Q t * Real.cos (δ t) :=
          funext fun t => dxI_eq_cos _ _ _
        rw [heq]; exact ((hasDerivAt_const xj si).sub (hs_d.mul hδ.cos)).congr_deriv (by ring)
      have hdyi_d : HasDerivAt (fun t => dyI (sOfX Q t) (δ t))
          (Real.sin (δ xj) * (Q * Real.sin xj / sj) + sj * Real.cos (δ xj) * δ') xj := by
        unfold dyI; exact (hs_d.mul hδ.sin).congr_deriv (by ring)
      have hdxj_d : HasDerivAt (fun t => dxJ si (sOfX Q t) (δ t))
          (Q * Real.sin xj / sj + si * Real.sin (δ xj) * δ') xj := by
        have heq : (fun t => dxJ si (sOfX Q t) (δ t)) = fun t => sOfX Q t - si * Real.cos (δ t) :=
          funext fun t => dxJ_eq_cos _ _ _
        rw [heq]; exact (hs_d.sub ((hδ.cos).const_mul si)).congr_deriv (by ring)
      have hdyj_d : HasDerivAt (fun t => dyJ si (δ t)) (si * Real.cos (δ xj) * δ') xj := by
        unfold dyJ; exact ((hδ.sin).const_mul si).congr_deriv (by ring)
      rcases hcond with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · simp only [smoothEtaI, ↓reduceIte]
        have hq := (hdyi_d.div hdxi_d h1.ne').arctan
        apply hq.congr_deriv
        dsimp only [Pi.div_apply]
        change 1 / (1 + (dyI sj (δ xj) / dxI si sj (δ xj)) ^ 2) *
          (((Real.sin (δ xj) * (Q * Real.sin xj / sj) + sj * Real.cos (δ xj) * δ') * dxI si sj (δ xj) -
            dyI sj (δ xj) * (-Real.cos (δ xj) * (Q * Real.sin xj / sj) + sj * Real.sin (δ xj) * δ')) /
          dxI si sj (δ xj) ^ 2) = _
        have hden : 1 + (dyI sj (δ xj) / dxI si sj (δ xj)) ^ 2 =
            chordSq si sj (δ xj) / dxI si sj (δ xj) ^ 2 := by
          field_simp [h1.ne']; linarith [dxI_sq_add_dyI_sq si sj (δ xj)]
        rw [hden]; field_simp [h1.ne', hr2.ne', hsj.ne']
        rw [dxI_eq_cos, dxJ_eq_cos]; dsimp only [dyI, dyJ]
        linear_combination -δ' * sj ^ 3 * Real.sin_sq_add_cos_sq (δ xj)
      · simp only [smoothEtaI, OfNat.ofNat_ne_one, ↓reduceIte]
        have hq := ((hasDerivAt_const xj Real.pi).sub hδ).sub ((hdyj_d.div hdxj_d h2.ne').arctan)
        apply hq.congr_deriv
        dsimp only [Pi.div_apply]
        change 0 - δ' - 1 / (1 + (dyJ si (δ xj) / dxJ si sj (δ xj)) ^ 2) *
          ((si * Real.cos (δ xj) * δ' * dxJ si sj (δ xj) -
            dyJ si (δ xj) * (Q * Real.sin xj / sj + si * Real.sin (δ xj) * δ')) /
          dxJ si sj (δ xj) ^ 2) = _
        have hden : 1 + (dyJ si (δ xj) / dxJ si sj (δ xj)) ^ 2 =
            chordSq si sj (δ xj) / dxJ si sj (δ xj) ^ 2 := by
          field_simp [h2.ne']; linarith [dxJ_sq_add_dyJ_sq si sj (δ xj)]
        rw [hden]; field_simp [h2.ne', hr2.ne', hsj.ne']
        have hcs := chordSq_eq_cos si sj (δ xj)
        rw [dxJ_eq_cos]; dsimp only [dyJ]
        linear_combination -δ' * sj * hcs + δ' * sj * si ^ 2 * Real.sin_sq_add_cos_sq (δ xj)
      · simp only [smoothEtaI, OfNat.ofNat_ne_one, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        have hq := (hasDerivAt_const xj (Real.pi / 2)).sub ((hdxi_d.div hdyi_d h3.ne').arctan)
        apply hq.congr_deriv
        dsimp only [Pi.div_apply]
        change 0 - 1 / (1 + (dxI si sj (δ xj) / dyI sj (δ xj)) ^ 2) *
          (((-Real.cos (δ xj) * (Q * Real.sin xj / sj) + sj * Real.sin (δ xj) * δ') * dyI sj (δ xj) -
            dxI si sj (δ xj) * (Real.sin (δ xj) * (Q * Real.sin xj / sj) + sj * Real.cos (δ xj) * δ')) /
          dyI sj (δ xj) ^ 2) = _
        have hden : 1 + (dxI si sj (δ xj) / dyI sj (δ xj)) ^ 2 =
            chordSq si sj (δ xj) / dyI sj (δ xj) ^ 2 := by
          field_simp [h3.ne']; linarith [dxI_sq_add_dyI_sq si sj (δ xj)]
        rw [hden]; field_simp [h3.ne', hr2.ne', hsj.ne']
        rw [dxI_eq_cos, dxJ_eq_cos]; dsimp only [dyI, dyJ]
        linear_combination -δ' * sj ^ 3 * Real.sin_sq_add_cos_sq (δ xj)
    have hang := ((hδ.const_mul (sp.L : ℝ)).sub (heta_d.const_mul (sp.pi : ℝ))).sub
      ((((hasDerivAt_const xj Real.pi).sub hδ).sub heta_d).const_mul (sp.pj : ℝ))
    have harea := ((hs_d.const_mul si).mul hδ.sin).div_const 2
    have hedge := ((hr2_d.div_const 4).const_mul (sp.lx : ℝ)).add (hhc_d.const_mul (sp.le : ℝ))
    have hphi := (hasDerivAt_const xj ((sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2)).sub
      ((hs_d.const_mul (sp.p1j : ℝ)).add ((hs_d.pow 2).const_mul (sp.p2j : ℝ)))
    have hpsi := (hasDerivAt_const xj ((sp.wi : ℝ) * (betaOfX Q xi - alphaMax Q))).add
      ((hb_d.sub_const (alphaMax Q)).const_mul (sp.wj : ℝ))
    have htot := (((hang.sub harea).sub hedge).add hphi).add hpsi
    have hev_obj : (fun t => boundaryObj sp si (sOfX Q t) (betaOfX Q xi) (betaOfX Q t) (δ t)
        (geomEtaI si (sOfX Q t) (δ t))) =ᶠ[nhds xj]
        (fun t => boundaryObj sp si (sOfX Q t) (betaOfX Q xi) (betaOfX Q t) (δ t)
          (smoothEtaI branch si (sOfX Q t) (δ t))) := by
      filter_upwards [hev_cond, hδ_mem] with t ht hI
      rw [smoothEtaI_eq_geom hsi.le (sOfX_pos hQ).le hI.1 hI.2 ht]
    refine (htot.congr_of_eventuallyEq (hev_obj.trans (Filter.Eventually.of_forall fun t => by
      dsimp only [boundaryObj, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]))).congr_deriv ?_
    unfold dSmoothBoundaryDxj dBoundaryDsj dBoundaryDd
    have hr2_ne : chordSq si sj (δ xj) ≠ 0 := hr2.ne'
    have hr_ne : Real.sqrt (chordSq si sj (δ xj)) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
    have hsj_ne : sj ≠ 0 := hsj.ne'
    dsimp only [si, sj, Q] at hr2_ne hr_ne hsj_ne ⊢
    field_simp [hr2_ne, hr_ne, hsj_ne]; ring
  rcases dxI_pos_or_dxJ_pos_of_chordSq_pos hsi hsj hr2 with h1 | h2
  · refine hcore 1 (Or.inl ⟨rfl, h1⟩) ?_
    have hc : ContinuousAt (fun t => dxI si (sOfX Q t) (δ t)) xj := by
      unfold dxI; exact ((continuousAt_const.sub (hasDerivAt_sOfX hQ).continuousAt).add
        ((continuousAt_const.mul (hasDerivAt_sOfX hQ).continuousAt).mul
          ((Real.continuous_sin.continuousAt.comp (hδ_cont.div_const 2)).pow 2)))
    filter_upwards [hc.eventually (Ioi_mem_nhds h1)] with t ht
    exact Or.inl ⟨rfl, ht⟩
  · refine hcore 2 (Or.inr (Or.inl ⟨rfl, h2⟩)) ?_
    have hc : ContinuousAt (fun t => dxJ si (sOfX Q t) (δ t)) xj := by
      unfold dxJ; exact (((hasDerivAt_sOfX hQ).continuousAt.sub continuousAt_const).add
        (continuousAt_const.mul ((Real.continuous_sin.continuousAt.comp
          (hδ_cont.div_const 2)).pow 2)))
    filter_upwards [hc.eventually (Ioi_mem_nhds h2)] with t ht
    exact Or.inr (Or.inl ⟨rfl, ht⟩)

/-- Exact derivative of the chord-length surface `d_len(u, v) = arccos((s(u)² + s(v)² - lMaxSq)/(2 s(u) s(v)))`
with respect to `u` (and symmetrically `v`) when `-1 < cos(d_len) < 1`. -/
theorem hasDerivAt_dLen_xi {Q lMaxSq xi xj : ℝ} (hQ : 1 < Q)
    (hc1 : -1 < (sOfX Q xi ^ 2 + sOfX Q xj ^ 2 - lMaxSq) / (2 * sOfX Q xi * sOfX Q xj))
    (hc2 : (sOfX Q xi ^ 2 + sOfX Q xj ^ 2 - lMaxSq) / (2 * sOfX Q xi * sOfX Q xj) < 1) :
    let si := sOfX Q xi
    let sj := sOfX Q xj
    let dLen := Real.arccos ((si ^ 2 + sj ^ 2 - lMaxSq) / (2 * si * sj))
    HasDerivAt (fun t => Real.arccos ((sOfX Q t ^ 2 + sj ^ 2 - lMaxSq) / (2 * sOfX Q t * sj)))
      ((-(si ^ 2 - sj ^ 2 + lMaxSq) / (2 * si ^ 2 * sj * Real.sin dLen)) * (Q * Real.sin xi / si)) xi := by
  set si := sOfX Q xi
  set sj := sOfX Q xj
  set c := (si ^ 2 + sj ^ 2 - lMaxSq) / (2 * si * sj)
  have hsi : 0 < si := sOfX_pos hQ
  have hsj : 0 < sj := sOfX_pos hQ
  have hden_ne : 2 * si * sj ≠ 0 := by positivity
  have hs_d := hasDerivAt_sOfX (Q := Q) (x := xi) hQ
  have hc_d : HasDerivAt (fun t => (sOfX Q t ^ 2 + sj ^ 2 - lMaxSq) / (2 * sOfX Q t * sj))
      (((si ^ 2 - sj ^ 2 + lMaxSq) / (2 * si ^ 2 * sj)) * (Q * Real.sin xi / si)) xi := by
    have hnum := ((hs_d.pow 2).add_const (sj ^ 2)).sub_const lMaxSq
    have hden := (hs_d.const_mul 2).mul_const sj
    apply (hnum.div hden hden_ne).congr_deriv
    dsimp only [Pi.pow_apply, si]
    field_simp [hsi.ne', hsj.ne']; ring
  have hsin_eq : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  have hrad_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hsin_ne : Real.sin (Real.arccos c) ≠ 0 := by
    rw [hsin_eq]; exact (Real.sqrt_pos.mpr hrad_pos).ne'
  have hacos := (Real.hasDerivAt_arccos hc1.ne' hc2.ne).comp xi hc_d
  apply hacos.congr_deriv
  dsimp only [c] at hsin_eq hsin_ne ⊢
  rw [← hsin_eq]
  field_simp [hsi.ne', hsj.ne', hsin_ne]

theorem hasDerivAt_dLen_xj {Q lMaxSq xi xj : ℝ} (hQ : 1 < Q)
    (hc1 : -1 < (sOfX Q xi ^ 2 + sOfX Q xj ^ 2 - lMaxSq) / (2 * sOfX Q xi * sOfX Q xj))
    (hc2 : (sOfX Q xi ^ 2 + sOfX Q xj ^ 2 - lMaxSq) / (2 * sOfX Q xi * sOfX Q xj) < 1) :
    let si := sOfX Q xi
    let sj := sOfX Q xj
    let dLen := Real.arccos ((si ^ 2 + sj ^ 2 - lMaxSq) / (2 * si * sj))
    HasDerivAt (fun t => Real.arccos ((si ^ 2 + sOfX Q t ^ 2 - lMaxSq) / (2 * si * sOfX Q t)))
      ((-(sj ^ 2 - si ^ 2 + lMaxSq) / (2 * sj ^ 2 * si * Real.sin dLen)) * (Q * Real.sin xj / sj)) xj := by
  have h := hasDerivAt_dLen_xi (Q := Q) (lMaxSq := lMaxSq) (xi := xj) (xj := xi) hQ
    (by convert hc1 using 1; ring) (by convert hc2 using 1; ring)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · congr 1; ring
  · have harg : (sOfX Q xj ^ 2 + sOfX Q xi ^ 2 - lMaxSq) / (2 * sOfX Q xj * sOfX Q xi) =
        (sOfX Q xi ^ 2 + sOfX Q xj ^ 2 - lMaxSq) / (2 * sOfX Q xi * sOfX Q xj) := by ring
    rw [harg]

/-- Exact algebraic closed form for `F(D_max, D_max, 2α)` when `cutMult = 0` and `Q > 1`:
at `(xMax Q, xMax Q, 2 * alphaMax Q)`, `s = √(Q² - 1)`, `r² = 4(Q² - 1)/Q²`,
`ℓ = √(Q² - 1) / Q`, `η_i = η_j = π/2 - α`, `ψ_i = ψ_j = 0`. -/
theorem n30_corner_2alpha_eq (sp : BoundarySpec)
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let s := sOfX Q (xMax Q)
    let α := alphaMax Q
    s = Real.sqrt (Q ^ 2 - 1) ∧
    betaOfX Q (xMax Q) = α ∧
    0 < chordSq s s (2 * α) ∧
    boundaryObj sp s s α α (2 * α) (geomEtaI s s (2 * α)) =
      (((sp.p2i : ℝ) - (sp.p2j : ℝ)) * (Q ^ 2 - 1) - (sp.lx : ℝ) * ((Q ^ 2 - 1) / Q ^ 2)) +
      (2 * (sp.L : ℝ) + ((sp.pi : ℝ) + (sp.pj : ℝ))) * α +
      (-((sp.pi : ℝ) + (sp.pj : ℝ)) / 2) * Real.pi +
      ((((sp.p1i : ℝ) - (sp.p1j : ℝ)) - (sp.le : ℝ) / Q) - (Q ^ 2 - 1) / Q ^ 2) *
        Real.sqrt (Q ^ 2 - 1) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set α := alphaMax Q
  have hQpos : 0 < Q := by linarith
  have h1Q0 : 0 < 1 / Q := div_pos one_pos hQpos
  have h1Q1 : 1 / Q < 1 := (div_lt_one hQpos).mpr hQ
  have hcos_x : Real.cos (xMax Q) = 1 / Q := Real.cos_arccos (by linarith) h1Q1.le
  have hsin_x : Real.sin (xMax Q) = Real.sqrt (1 - (1 / Q) ^ 2) := Real.sin_arccos (1 / Q)
  have hsin_a : Real.sin α = 1 / Q := Real.sin_arcsin (by linarith) h1Q1.le
  have hcos_a : Real.cos α = Real.sqrt (1 - (1 / Q) ^ 2) := Real.cos_arcsin (1 / Q)
  have hrad : 0 < Q ^ 2 - 1 := by nlinarith
  have hs_eq : sOfX Q (xMax Q) = Real.sqrt (Q ^ 2 - 1) := by
    unfold sOfX; rw [hcos_x]
    congr 1; field_simp [hQpos.ne']; ring
  have hsq_rel : Real.sqrt (1 - (1 / Q) ^ 2) = Real.sqrt (Q ^ 2 - 1) / Q := by
    have h1 : 1 - (1 / Q) ^ 2 = (Q ^ 2 - 1) / Q ^ 2 := by field_simp [hQpos.ne']
    rw [h1, Real.sqrt_div hrad.le, Real.sqrt_sq hQpos.le]
  have hbeta_eq : betaOfX Q (xMax Q) = α := by
    have hα0 : 0 ≤ α := by
      unfold α alphaMax
      simpa [Real.arcsin_zero] using Real.arcsin_le_arcsin h1Q0.le
    have hαlt : α < Real.pi / 2 := by
      unfold α alphaMax
      have : Real.arcsin (1 / Q) < Real.arcsin 1 :=
        Real.arcsin_lt_arcsin (by linarith) h1Q1 le_rfl
      simpa [Real.arcsin_one] using this
    unfold betaOfX
    have htan : Real.sin (xMax Q) / (Q - Real.cos (xMax Q)) = Real.tan α := by
      rw [Real.tan_eq_sin_div_cos, hsin_x, hcos_x, hsin_a, hcos_a, hsq_rel]
      have hsne : Real.sqrt (Q ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
      have hsq : Real.sqrt (Q ^ 2 - 1) ^ 2 = Q ^ 2 - 1 := Real.sq_sqrt hrad.le
      field_simp [hQpos.ne', hsne]
      nlinarith
    rw [htan, Real.arctan_tan (by linarith [Real.pi_pos]) hαlt]
  have hs_pos : 0 < Real.sqrt (Q ^ 2 - 1) := Real.sqrt_pos.mpr hrad
  have hchord : chordSq (Real.sqrt (Q ^ 2 - 1)) (Real.sqrt (Q ^ 2 - 1)) (2 * α) =
      4 * (Q ^ 2 - 1) / Q ^ 2 := by
    unfold chordSq
    rw [show 2 * α / 2 = α by ring, hsin_a]
    have hsq := Real.mul_self_sqrt hrad.le
    calc (Real.sqrt (Q ^ 2 - 1) - Real.sqrt (Q ^ 2 - 1)) ^ 2 +
          4 * Real.sqrt (Q ^ 2 - 1) * Real.sqrt (Q ^ 2 - 1) * (1 / Q) ^ 2
        = 4 * (Real.sqrt (Q ^ 2 - 1) * Real.sqrt (Q ^ 2 - 1)) * (1 / Q) ^ 2 := by ring
      _ = 4 * (Q ^ 2 - 1) * (1 / Q) ^ 2 := by rw [hsq]
      _ = 4 * (Q ^ 2 - 1) / Q ^ 2 := by field_simp [hQpos.ne']
  have hr2_pos : 0 < chordSq (Real.sqrt (Q ^ 2 - 1)) (Real.sqrt (Q ^ 2 - 1)) (2 * α) := by
    rw [hchord]; positivity
  have hhc : halfChord (Real.sqrt (Q ^ 2 - 1)) (Real.sqrt (Q ^ 2 - 1)) (2 * α) =
      Real.sqrt (Q ^ 2 - 1) / Q := by
    unfold halfChord; rw [hchord]
    rw [show 4 * (Q ^ 2 - 1) / Q ^ 2 / 4 = (Q ^ 2 - 1) / Q ^ 2 by ring,
      Real.sqrt_div hrad.le, Real.sqrt_sq hQpos.le]
  have heta : geomEtaI (Real.sqrt (Q ^ 2 - 1)) (Real.sqrt (Q ^ 2 - 1)) (2 * α) =
      Real.pi / 2 - α := by
    have hα0 : 0 ≤ α := by
      unfold α alphaMax; simpa [Real.arcsin_zero] using Real.arcsin_le_arcsin h1Q0.le
    have hαlt : α < Real.pi / 2 := by
      unfold α alphaMax
      have : Real.arcsin (1 / Q) < Real.arcsin 1 :=
        Real.arcsin_lt_arcsin (by linarith) h1Q1 le_rfl
      simpa [Real.arcsin_one] using this
    unfold geomEtaI dxI
    rw [hchord, show 2 * α / 2 = α by ring, hsin_a]
    have hsqrt_r2 : Real.sqrt (4 * (Q ^ 2 - 1) / Q ^ 2) = 2 * Real.sqrt (Q ^ 2 - 1) / Q := by
      have hsqeq : 4 * (Q ^ 2 - 1) / Q ^ 2 = (2 * Real.sqrt (Q ^ 2 - 1) / Q) ^ 2 := by
        rw [div_pow (2 * Real.sqrt (Q ^ 2 - 1)), mul_pow, Real.sq_sqrt hrad.le]; ring
      rw [hsqeq, Real.sqrt_sq (by positivity)]
    rw [hsqrt_r2]
    have harg : (Real.sqrt (Q ^ 2 - 1) - Real.sqrt (Q ^ 2 - 1) +
        2 * Real.sqrt (Q ^ 2 - 1) * (1 / Q) ^ 2) / (2 * Real.sqrt (Q ^ 2 - 1) / Q) =
        Real.cos (Real.pi / 2 - α) := by
      rw [Real.cos_pi_div_two_sub, hsin_a]
      field_simp [hQpos.ne', hs_pos.ne']; ring
    rw [harg, Real.arccos_cos (by linarith) (by linarith)]
  have hsin2a : Real.sin (2 * α) = 2 * Real.sqrt (Q ^ 2 - 1) / Q ^ 2 := by
    rw [Real.sin_two_mul, hsin_a, hcos_a, hsq_rel]; ring
  refine ⟨hs_eq, hbeta_eq, by rwa [hs_eq], ?_⟩
  rw [hs_eq]
  unfold boundaryObj
  rw [hchord, hhc, heta, hsin2a]
  have hsq : Real.sqrt (Q ^ 2 - 1) ^ 2 = Q ^ 2 - 1 := Real.sq_sqrt hrad.le
  have hcube : Real.sqrt (Q ^ 2 - 1) * Real.sqrt (Q ^ 2 - 1) * (2 * Real.sqrt (Q ^ 2 - 1) / Q ^ 2) / 2 =
      ((Q ^ 2 - 1) / Q ^ 2) * Real.sqrt (Q ^ 2 - 1) := by
    have hm : Real.sqrt (Q ^ 2 - 1) * Real.sqrt (Q ^ 2 - 1) = Q ^ 2 - 1 := Real.mul_self_sqrt hrad.le
    rw [hm]; ring
  change (((((sp.L : ℝ) * (2 * α) - (sp.pi : ℝ) * (Real.pi / 2 - α) -
      (sp.pj : ℝ) * (Real.pi - 2 * α - (Real.pi / 2 - α))) -
      Real.sqrt (Q ^ 2 - 1) * Real.sqrt (Q ^ 2 - 1) * (2 * Real.sqrt (Q ^ 2 - 1) / Q ^ 2) / 2 -
      ((sp.lx : ℝ) * (4 * (Q ^ 2 - 1) / Q ^ 2 / 4) + (sp.le : ℝ) * (Real.sqrt (Q ^ 2 - 1) / Q))) +
      (((sp.p1i : ℝ) * Real.sqrt (Q ^ 2 - 1) + (sp.p2i : ℝ) * Real.sqrt (Q ^ 2 - 1) ^ 2) -
        ((sp.p1j : ℝ) * Real.sqrt (Q ^ 2 - 1) + (sp.p2j : ℝ) * Real.sqrt (Q ^ 2 - 1) ^ 2))) +
      ((sp.wi : ℝ) * (α - α) + (sp.wj : ℝ) * (α - α))) = _
  rw [hcube, hsq]
  ring

/-- Geometric clamp inequalities for `evalGrad3` and `evalPadGrad3`:
for `u, v ≥ 0`, `th ∈ [0, π]`, `w = √(chordSq u v th) > 0`,
`|dxI| ≤ w`, `|dxJ| ≤ w`, `0 ≤ dyI ≤ w`, `0 ≤ dyJ ≤ w`. -/
theorem chord_geom_clamps {u v th : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hth0 : 0 ≤ th) (hth1 : th ≤ Real.pi) (hw2 : 0 < chordSq u v th) :
    let w := Real.sqrt (chordSq u v th);
    (-w) ≤ dxI u v th ∧ dxI u v th ≤ w ∧
    (-w) ≤ dxJ u v th ∧ dxJ u v th ≤ w ∧
    0 ≤ dyI v th ∧ dyI v th ≤ w ∧
    0 ≤ dyJ u th ∧ dyJ u th ≤ w ∧
    (-(w⁻¹)) ≤ -(dyI v th) * (chordSq u v th)⁻¹ ∧ -(dyI v th) * (chordSq u v th)⁻¹ ≤ 0 ∧
    0 ≤ dyJ u th * (chordSq u v th)⁻¹ ∧ dyJ u th * (chordSq u v th)⁻¹ ≤ w⁻¹ ∧
    (-(v * w⁻¹)) ≤ -(v * dxJ u v th) * (chordSq u v th)⁻¹ ∧
    -(v * dxJ u v th) * (chordSq u v th)⁻¹ ≤ v * w⁻¹ ∧
    (-1) ≤ dxI u v th * w⁻¹ ∧ dxI u v th * w⁻¹ ≤ 1 ∧
    (-1) ≤ dxJ u v th * w⁻¹ ∧ dxJ u v th * w⁻¹ ≤ 1 := by
  set w := Real.sqrt (chordSq u v th)
  have hw : 0 < w := Real.sqrt_pos.mpr hw2
  have hwsq : w ^ 2 = chordSq u v th := Real.sq_sqrt hw2.le
  have h1 := dxI_sq_add_dyI_sq u v th
  have h2 := dxJ_sq_add_dyJ_sq u v th
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hth0 hth1
  have hdyi0 : 0 ≤ dyI v th := mul_nonneg hv hsin
  have hdyj0 : 0 ≤ dyJ u th := mul_nonneg hu hsin
  have hdxi_abs : |dxI u v th| ≤ w := by
    have : dxI u v th ^ 2 ≤ w ^ 2 := by nlinarith [sq_nonneg (dyI v th)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hdxj_abs : |dxJ u v th| ≤ w := by
    have : dxJ u v th ^ 2 ≤ w ^ 2 := by nlinarith [sq_nonneg (dyJ u th)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hdyi_le : dyI v th ≤ w := by nlinarith [sq_nonneg (dxI u v th)]
  have hdyj_le : dyJ u th ≤ w := by nlinarith [sq_nonneg (dxJ u v th)]
  have hwi : 0 < w⁻¹ := inv_pos.mpr hw
  have hw2i : (chordSq u v th)⁻¹ = w⁻¹ * w⁻¹ := by
    rw [← hwsq, _root_.sq, mul_inv]
  refine ⟨(abs_le.mp hdxi_abs).1, (abs_le.mp hdxi_abs).2,
    (abs_le.mp hdxj_abs).1, (abs_le.mp hdxj_abs).2,
    hdyi0, hdyi_le, hdyj0, hdyj_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw2i]
    have hmul : dyI v th * (w⁻¹ * w⁻¹) ≤ w * (w⁻¹ * w⁻¹) :=
      mul_le_mul_of_nonneg_right hdyi_le (by positivity)
    have hsimp : w * (w⁻¹ * w⁻¹) = w⁻¹ := by field_simp [hw.ne']
    linarith
  · rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hdyi0 (inv_nonneg.mpr hw2.le))
  · exact mul_nonneg hdyj0 (inv_nonneg.mpr hw2.le)
  · rw [hw2i]
    have hmul : dyJ u th * (w⁻¹ * w⁻¹) ≤ w * (w⁻¹ * w⁻¹) :=
      mul_le_mul_of_nonneg_right hdyj_le (by positivity)
    have hsimp : w * (w⁻¹ * w⁻¹) = w⁻¹ := by field_simp [hw.ne']
    linarith
  · rw [hw2i]
    have hmul : v * dxJ u v th * (w⁻¹ * w⁻¹) ≤ v * w * (w⁻¹ * w⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mp hdxj_abs).2 hv) (by positivity)
    have hsimp : v * w * (w⁻¹ * w⁻¹) = v * w⁻¹ := by field_simp [hw.ne']
    linarith
  · rw [hw2i]
    have hmul : v * (-w) * (w⁻¹ * w⁻¹) ≤ v * dxJ u v th * (w⁻¹ * w⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mp hdxj_abs).1 hv) (by positivity)
    have hsimp : v * (-w) * (w⁻¹ * w⁻¹) = -(v * w⁻¹) := by field_simp [hw.ne']
    linarith
  · have h := mul_le_mul_of_nonneg_right (abs_le.mp hdxi_abs).1 hwi.le
    simpa [neg_mul, mul_inv_cancel₀ hw.ne'] using h
  · have h := mul_le_mul_of_nonneg_right (abs_le.mp hdxi_abs).2 hwi.le
    simpa [mul_inv_cancel₀ hw.ne'] using h
  · have h := mul_le_mul_of_nonneg_right (abs_le.mp hdxj_abs).1 hwi.le
    simpa [neg_mul, mul_inv_cancel₀ hw.ne'] using h
  · have h := mul_le_mul_of_nonneg_right (abs_le.mp hdxj_abs).2 hwi.le
    simpa [mul_inv_cancel₀ hw.ne'] using h

/-- Smooth partial derivatives of `smoothPadObj` (exported for both `S64` and `Iv48` proofs). -/
theorem hasDerivAt_smoothPadObj_u (sp : PadSpec) {branch : Nat} {u v th : ℝ}
    (hcond : SmoothBranchCond branch u v th) :
    HasDerivAt (fun t => smoothPadObj sp branch t v th) (dPadDu sp u v th) u := by
  have hw2 : 0 < chordSq u v th := smoothBranchCond_chordSq_pos hcond
  have hw_ne : Real.sqrt (chordSq u v th) ≠ 0 := (Real.sqrt_pos.mpr hw2).ne'
  let sgn : ℝ := if sp.ccw then 2 else -2
  let cConst : ℝ := if sp.ccw then (sp.pD : ℝ) * Real.pi else (2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi
  let cTh : ℝ := if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)
  let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
  have harea : HasDerivAt (fun t => sgn * (t * v * Real.sin th)) (sgn * (v * Real.sin th)) u :=
    ((((hasDerivAt_id u).mul_const v).mul_const (Real.sin th)).const_mul sgn).congr_deriv (by ring)
  have hang : HasDerivAt (fun t => cConst + cTh * th + cThA * smoothEtaI branch t v th)
      (cThA * (-dyI v th / chordSq u v th)) u :=
    ((hasDerivAt_const u (cConst + cTh * th)).add
      ((hasDerivAt_smoothEtaI_si hcond).const_mul cThA)).congr_deriv (by ring)
  have hw2_d := hasDerivAt_chordSq_si u v th
  have hw_d : HasDerivAt (fun t => Real.sqrt (chordSq t v th))
      (dxI u v th / Real.sqrt (chordSq u v th)) u :=
    (hw2_d.sqrt hw2.ne').congr_deriv (by field_simp [hw_ne])
  have heAD := (hw2_d.const_mul (sp.lxAD : ℝ)).add (hw_d.const_mul (sp.leAD : ℝ))
  have heD : HasDerivAt (fun _ => (sp.lxD : ℝ) * v ^ 2 + (sp.leD : ℝ) * v) 0 u := hasDerivAt_const u _
  have heA : HasDerivAt (fun t => (sp.lxA : ℝ) * t ^ 2 + (sp.leA : ℝ) * t)
      (2 * (sp.lxA : ℝ) * u + (sp.leA : ℝ)) u :=
    (((hasDerivAt_pow 2 u).const_mul (sp.lxA : ℝ)).add
      ((hasDerivAt_id u).const_mul (sp.leA : ℝ))).congr_deriv (by ring)
  refine (((harea.add hang).add ((heAD.add heD).add heA)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => by
      dsimp only [smoothPadObj, padObj, Pi.add_apply, sgn, cConst, cTh, cThA])).congr_deriv ?_
  unfold dPadDu; dsimp only [sgn, cThA]; field_simp [hw2.ne', hw_ne]; ring

theorem hasDerivAt_smoothPadObj_v (sp : PadSpec) {branch : Nat} {u v th : ℝ}
    (hcond : SmoothBranchCond branch u v th) :
    HasDerivAt (fun t => smoothPadObj sp branch u t th) (dPadDv sp u v th) v := by
  have hw2 : 0 < chordSq u v th := smoothBranchCond_chordSq_pos hcond
  have hw_ne : Real.sqrt (chordSq u v th) ≠ 0 := (Real.sqrt_pos.mpr hw2).ne'
  let sgn : ℝ := if sp.ccw then 2 else -2
  let cConst : ℝ := if sp.ccw then (sp.pD : ℝ) * Real.pi else (2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi
  let cTh : ℝ := if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)
  let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
  have harea : HasDerivAt (fun t => sgn * (u * t * Real.sin th)) (sgn * (u * Real.sin th)) v :=
    ((((hasDerivAt_id v).const_mul u).mul_const (Real.sin th)).const_mul sgn).congr_deriv (by ring)
  have hang : HasDerivAt (fun t => cConst + cTh * th + cThA * smoothEtaI branch u t th)
      (cThA * (dyJ u th / chordSq u v th)) v :=
    ((hasDerivAt_const v (cConst + cTh * th)).add
      ((hasDerivAt_smoothEtaI_sj hcond).const_mul cThA)).congr_deriv (by ring)
  have hw2_d := hasDerivAt_chordSq_sj u v th
  have hw_d : HasDerivAt (fun t => Real.sqrt (chordSq u t th))
      (dxJ u v th / Real.sqrt (chordSq u v th)) v :=
    (hw2_d.sqrt hw2.ne').congr_deriv (by field_simp [hw_ne])
  have heAD := (hw2_d.const_mul (sp.lxAD : ℝ)).add (hw_d.const_mul (sp.leAD : ℝ))
  have heD : HasDerivAt (fun t => (sp.lxD : ℝ) * t ^ 2 + (sp.leD : ℝ) * t)
      (2 * (sp.lxD : ℝ) * v + (sp.leD : ℝ)) v :=
    (((hasDerivAt_pow 2 v).const_mul (sp.lxD : ℝ)).add
      ((hasDerivAt_id v).const_mul (sp.leD : ℝ))).congr_deriv (by ring)
  have heA : HasDerivAt (fun _ => (sp.lxA : ℝ) * u ^ 2 + (sp.leA : ℝ) * u) 0 v := hasDerivAt_const v _
  refine (((harea.add hang).add ((heAD.add heD).add heA)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => by
      dsimp only [smoothPadObj, padObj, Pi.add_apply, sgn, cConst, cTh, cThA])).congr_deriv ?_
  unfold dPadDv; dsimp only [sgn, cThA]; field_simp [hw2.ne', hw_ne]; ring

theorem hasDerivAt_smoothPadObj_th (sp : PadSpec) {branch : Nat} {u v th : ℝ}
    (hcond : SmoothBranchCond branch u v th) :
    HasDerivAt (fun t => smoothPadObj sp branch u v t) (dPadDth sp u v th) th := by
  have hw2 : 0 < chordSq u v th := smoothBranchCond_chordSq_pos hcond
  have hw_ne : Real.sqrt (chordSq u v th) ≠ 0 := (Real.sqrt_pos.mpr hw2).ne'
  let sgn : ℝ := if sp.ccw then 2 else -2
  let cConst : ℝ := if sp.ccw then (sp.pD : ℝ) * Real.pi else (2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi
  let cTh : ℝ := if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)
  let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
  have harea : HasDerivAt (fun t => sgn * (u * v * Real.sin t)) (sgn * (u * v * Real.cos th)) th :=
    (((Real.hasDerivAt_sin th).const_mul (u * v)).const_mul sgn).congr_deriv (by ring)
  have hang : HasDerivAt (fun t => cConst + cTh * t + cThA * smoothEtaI branch u v t)
      (cTh + cThA * (-(v * dxJ u v th) / chordSq u v th)) th :=
    (((hasDerivAt_const th cConst).add ((hasDerivAt_id th).const_mul cTh)).add
      ((hasDerivAt_smoothEtaI_d hcond).const_mul cThA)).congr_deriv (by ring)
  have hw2_d := hasDerivAt_chordSq_d u v th
  have hw_d : HasDerivAt (fun t => Real.sqrt (chordSq u v t))
      (u * v * Real.sin th / Real.sqrt (chordSq u v th)) th :=
    (hw2_d.sqrt hw2.ne').congr_deriv (by field_simp [hw_ne])
  have heAD := (hw2_d.const_mul (sp.lxAD : ℝ)).add (hw_d.const_mul (sp.leAD : ℝ))
  have heD : HasDerivAt (fun _ => (sp.lxD : ℝ) * v ^ 2 + (sp.leD : ℝ) * v) 0 th := hasDerivAt_const th _
  have heA : HasDerivAt (fun _ => (sp.lxA : ℝ) * u ^ 2 + (sp.leA : ℝ) * u) 0 th := hasDerivAt_const th _
  refine (((harea.add hang).add ((heAD.add heD).add heA)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => by
      dsimp only [smoothPadObj, padObj, Pi.add_apply, sgn, cConst, cTh, cThA])).congr_deriv ?_
  unfold dPadDth; dsimp only [sgn, cTh, cThA]; field_simp [hw2.ne', hw_ne]; ring

end RealCore

/-! ## Section 2: Fast `S64` (`S = 2^64`) Engine & Kernel Soundness -/

section S64Engine

private theorem max_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  simp only [div_eq_mul_inv]; exact max_mul_of_nonneg a b (inv_nonneg.mpr hc)

private theorem min_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  simp only [div_eq_mul_inv]; exact min_mul_of_nonneg a b (inv_nonneg.mpr hc)

/-! ### 2A. Bit-Shift Division, Exact Rational Helpers, 128-Bit `π` Scaling, and Fast Trig -/

/-- Exact 128-bit `q * c` interval at scale `2^128` (summed before rounding to `2^64`). -/
@[inline] def mulRat128 (q : Rat) (lo128 hi128 : Int) : Int × Int :=
  let d := Int.ofNat q.den
  if 0 ≤ q.num then (fdivPos (q.num * lo128) d, cdivPos (q.num * hi128) d)
  else (fdivPos (q.num * hi128) d, cdivPos (q.num * lo128) d)

/-- Fast exact floor division `⌊a / 2^64⌋` via bit-shift (equal to `fdivPos a S`). -/
@[inline] def fdivS (a : Int) : Int :=
  if 0 ≤ a then Int.ofNat (a.toNat >>> 64)
  else -Int.ofNat ((((-a).toNat - 1) >>> 64) + 1)

/-- Fast exact ceiling division `⌈a / 2^64⌉` via bit-shift (equal to `cdivPos a S`). -/
@[inline] def cdivS (a : Int) : Int :=
  -fdivS (-a)

/-- Exact rational comparison `a ≤ b` without `Ord` overhead. -/
@[inline] def ratLe (a b : Rat) : Bool :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

@[inline] def ratNeg (a : Rat) : Rat :=
  mkRat (-a.num) a.den

@[inline] def ratMin (a b : Rat) : Rat :=
  if ratLe a b then a else b

@[inline] def ratMax (a b : Rat) : Rat :=
  if ratLe a b then b else a

@[inline] def ratAdd (a b : Rat) : Rat :=
  mkRat (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den)

@[inline] def ratSub (a b : Rat) : Rat :=
  mkRat (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) (a.den * b.den)

@[inline] def ratMul (a b : Rat) : Rat :=
  mkRat (a.num * b.num) (a.den * b.den)

@[inline] def ratDiv (a b : Rat) : Rat :=
  if 0 < b.num then mkRat (a.num * Int.ofNat b.den) (a.den * b.num.toNat)
  else if b.num < 0 then mkRat (-(a.num * Int.ofNat b.den)) (a.den * (-b.num).toNat)
  else mkRat 0 1

theorem fdivS_eq_fdivPos (a : Int) : fdivS a = fdivPos a S := by
  unfold fdivS fdivPos
  have hS : S = ((2 ^ 64 : Nat) : Int) := by decide
  split_ifs with h0
  · rw [Nat.shiftRight_eq_div_pow, hS]
    have ha : (a.toNat : Int) = a := Int.toNat_of_nonneg h0
    rw [Int.ofNat_eq_natCast, Int.natCast_ediv, ha]
  · have hneg : 0 < -a := by omega
    set m : Nat := (-a).toNat
    have hm_pos : 0 < m := by omega
    have ha : a = -(m : Int) := by omega
    rw [Nat.shiftRight_eq_div_pow, hS, ha]
    have hdiv : (-(m : Int)) / ((2 ^ 64 : Nat) : Int) = -(((m - 1) / 2 ^ 64 + 1 : Nat) : Int) := by
      have hdm : 2 ^ 64 * ((m - 1) / 2 ^ 64) + (m - 1) % 2 ^ 64 = m - 1 :=
        Nat.div_add_mod (m - 1) (2 ^ 64)
      have hlt : (m - 1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
      omega
    simpa [Int.ofNat_eq_natCast] using hdiv.symm

theorem cdivS_eq_cdivPos (a : Int) : cdivS a = cdivPos a S := by
  unfold cdivS cdivPos
  rw [fdivS_eq_fdivPos]; rfl

theorem fdivS_mul_le (a : Int) : fdivS a * S ≤ a := by
  rw [fdivS_eq_fdivPos]; exact fdivPos_mul_le a S S_pos

theorem le_cdivS_mul (a : Int) : a ≤ cdivS a * S := by
  rw [cdivS_eq_cdivPos]; exact le_cdivPos_mul a S S_pos

theorem fdivS_le_real (a : Int) : (fdivS a : ℝ) ≤ (a : ℝ) / (S : ℝ) := by
  rw [fdivS_eq_fdivPos]; exact fdivPos_le_real a S S_pos

theorem real_le_cdivS (a : Int) : (a : ℝ) / (S : ℝ) ≤ (cdivS a : ℝ) := by
  rw [cdivS_eq_cdivPos]; exact real_le_cdivPos a S S_pos

theorem ratLe_iff (a b : Rat) : ratLe a b = true ↔ (a : ℝ) ≤ (b : ℝ) := by
  unfold ratLe
  simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]
  have hda : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hdb : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
  rw [Rat.cast_def a, Rat.cast_def b, div_le_div_iff₀ hda hdb]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem ratNeg_cast (a : Rat) : ((ratNeg a : Rat) : ℝ) = -(a : ℝ) := by
  unfold ratNeg
  rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_def]
  push_cast; ring

theorem ratMin_cast (a b : Rat) : ((ratMin a b : Rat) : ℝ) = min (a : ℝ) (b : ℝ) := by
  unfold ratMin
  by_cases h : ratLe a b = true
  · simp only [h, ↓reduceIte]
    exact (min_eq_left ((ratLe_iff a b).mp h)).symm
  · have hle : (b : ℝ) ≤ (a : ℝ) := le_of_not_ge (fun hab => h ((ratLe_iff a b).mpr hab))
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact (min_eq_right hle).symm

theorem ratMax_cast (a b : Rat) : ((ratMax a b : Rat) : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold ratMax
  by_cases h : ratLe a b = true
  · simp only [h, ↓reduceIte]
    exact (max_eq_right ((ratLe_iff a b).mp h)).symm
  · have hle : (b : ℝ) ≤ (a : ℝ) := le_of_not_ge (fun hab => h ((ratLe_iff a b).mpr hab))
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact (max_eq_left hle).symm

theorem ratAdd_cast (a b : Rat) : ((ratAdd a b : Rat) : ℝ) = (a : ℝ) + (b : ℝ) := by
  unfold ratAdd
  have hda : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
  have hdb : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_def a, Rat.cast_def b]
  simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hda, hdb]

theorem ratSub_cast (a b : Rat) : ((ratSub a b : Rat) : ℝ) = (a : ℝ) - (b : ℝ) := by
  unfold ratSub
  have hda : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
  have hdb : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_def a, Rat.cast_def b]
  simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hda, hdb]

theorem ratMul_cast (a b : Rat) : ((ratMul a b : Rat) : ℝ) = (a : ℝ) * (b : ℝ) := by
  unfold ratMul
  have hda : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
  have hdb : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_def a, Rat.cast_def b]
  push_cast; field_simp [hda, hdb]

theorem ratDiv_cast (a b : Rat) (hb : b.num ≠ 0) : ((ratDiv a b : Rat) : ℝ) = (a : ℝ) / (b : ℝ) := by
  unfold ratDiv
  have hda : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
  have hdb : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  have hbn : (b.num : ℝ) ≠ 0 := by exact_mod_cast hb
  split_ifs with hp hn
  · have hto : ((b.num.toNat : Nat) : ℝ) = (b.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hp)
    rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_def a, Rat.cast_def b]
    simp only [Int.ofNat_eq_natCast]; push_cast; rw [hto]; field_simp [hda, hdb, hbn]
  · have hto : (((-b.num).toNat : Nat) : ℝ) = -(b.num : ℝ) := by
      have h1 : ((-b.num).toNat : Int) = -b.num := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_def a, Rat.cast_def b]
    simp only [Int.ofNat_eq_natCast]; push_cast; rw [hto]; field_simp [hda, hdb, hbn]
  · omega

theorem mulRat128_sound {q : Rat} {lo128 hi128 : Int} {c : ℝ}
    (hc : (lo128 : ℝ) ≤ c * (S2 : ℝ) ∧ c * (S2 : ℝ) ≤ (hi128 : ℝ)) :
    ((mulRat128 q lo128 hi128).1 : ℝ) ≤ (q : ℝ) * c * (S2 : ℝ) ∧
    (q : ℝ) * c * (S2 : ℝ) ≤ ((mulRat128 q lo128 hi128).2 : ℝ) := by
  unfold mulRat128
  have hd_pos : (0 : Int) < Int.ofNat q.den := by
    rw [Int.ofNat_eq_natCast]; exact_mod_cast q.den_pos
  have hdR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hq : (q : ℝ) * c * (S2 : ℝ) = ((q.num : ℝ) * (c * (S2 : ℝ))) / (q.den : ℝ) := by
    rw [Rat.cast_def]; ring
  rw [hq]
  split_ifs with h0
  · have h0R : (0 : ℝ) ≤ (q.num : ℝ) := by exact_mod_cast h0
    refine ⟨(fdivPos_le_real _ _ hd_pos).trans ?_, ?_⟩
    · simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 h0R) hdR.le
    · refine le_trans ?_ (real_le_cdivPos _ _ hd_pos)
      simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc.2 h0R) hdR.le
  · have h0R : (q.num : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h0)
    refine ⟨(fdivPos_le_real _ _ hd_pos).trans ?_, ?_⟩
    · simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hc.2 h0R) hdR.le
    · refine le_trans ?_ (real_le_cdivPos _ _ hd_pos)
      simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hc.1 h0R) hdR.le

/-- High-precision enclosure of `q * π` at scale `S = 2^64`. -/
@[inline] def mulRatPi (q : Rat) : FixedIv :=
  let denS := Int.ofNat q.den * S
  if 0 ≤ q.num then
    ⟨fdivPos (q.num * piLo128) denS, cdivPos (q.num * piHi128) denS⟩
  else
    ⟨fdivPos (q.num * piHi128) denS, cdivPos (q.num * piLo128) denS⟩

theorem mulRatPi_contains (q : Rat) : (mulRatPi q).Contains ((q : ℝ) * Real.pi) := by
  unfold mulRatPi
  have hS2_pos : (0 : ℝ) < (S2 : ℝ) := by norm_num [S2, S]
  have hpi : (piLo128 : ℝ) ≤ Real.pi * (S2 : ℝ) ∧ Real.pi * (S2 : ℝ) ≤ (piHi128 : ℝ) :=
    ⟨le_of_lt ((div_lt_iff₀ hS2_pos).mp piLo128_lt_pi),
     le_of_lt ((lt_div_iff₀ hS2_pos).mp pi_lt_piHi128)⟩
  have hden_pos : (0 : Int) < Int.ofNat q.den * S :=
    mul_pos (by rw [Int.ofNat_eq_natCast]; exact_mod_cast q.den_pos) S_pos
  have hdenR : (0 : ℝ) < (q.den : ℝ) * (S : ℝ) := mul_pos (by exact_mod_cast q.den_pos) S_pos_real
  have hS2eq : (S2 : ℝ) = (S : ℝ) * (S : ℝ) := by norm_num [S2, S]
  rw [contains_iff_mul]
  have hq : (S : ℝ) * ((q : ℝ) * Real.pi) =
      ((q.num : ℝ) * (Real.pi * (S2 : ℝ))) / ((q.den : ℝ) * (S : ℝ)) := by
    rw [Rat.cast_def, hS2eq]
    have hqd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp [hqd, S_ne_zero_real]
  rw [hq]
  split_ifs with h0
  · have h0R : (0 : ℝ) ≤ (q.num : ℝ) := by exact_mod_cast h0
    refine ⟨(fdivPos_le_real _ _ hden_pos).trans ?_, ?_⟩
    · simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi.1 h0R) hdenR.le
    · refine le_trans ?_ (real_le_cdivPos _ _ hden_pos)
      simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi.2 h0R) hdenR.le
  · have h0R : (q.num : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h0)
    refine ⟨(fdivPos_le_real _ _ hden_pos).trans ?_, ?_⟩
    · simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hpi.2 h0R) hdenR.le
    · refine le_trans ?_ (real_le_cdivPos _ _ hden_pos)
      simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hpi.1 h0R) hdenR.le

/-- Sign-specialized outward multiplication using bit-shift `fdivS`/`cdivS`. -/
@[inline] def mulFast (a b : FixedIv) : FixedIv :=
  if 0 ≤ a.lo then
    let mn := if 0 ≤ b.lo then a.lo * b.lo else a.hi * b.lo
    let mx := if 0 ≤ b.hi then a.hi * b.hi else a.lo * b.hi
    ⟨fdivS mn, cdivS mx⟩
  else if a.hi ≤ 0 then
    let mn := if 0 ≤ b.hi then a.lo * b.hi else a.hi * b.hi
    let mx := if 0 ≤ b.lo then a.hi * b.lo else a.lo * b.lo
    ⟨fdivS mn, cdivS mx⟩
  else if 0 ≤ b.lo then
    ⟨fdivS (a.lo * b.hi), cdivS (a.hi * b.hi)⟩
  else if b.hi ≤ 0 then
    ⟨fdivS (a.hi * b.lo), cdivS (a.lo * b.lo)⟩
  else
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    ⟨fdivS (min p2 p3), cdivS (max p1 p4)⟩

@[inline] def sqFast (a : FixedIv) : FixedIv :=
  if 0 ≤ a.lo then
    ⟨fdivS (a.lo * a.lo), cdivS (a.hi * a.hi)⟩
  else if a.hi ≤ 0 then
    ⟨fdivS (a.hi * a.hi), cdivS (a.lo * a.lo)⟩
  else
    let l2 := a.lo * a.lo
    let h2 := a.hi * a.hi
    ⟨0, cdivS (max l2 h2)⟩

@[inline] def interFast (a b : FixedIv) : FixedIv :=
  let nl := max a.lo b.lo
  let nh := min a.hi b.hi
  if nl ≤ nh then ⟨nl, nh⟩ else a

@[inline] def clampUnitFast (a : FixedIv) : FixedIv :=
  ⟨max (-S) a.lo, min S a.hi⟩

theorem mulFast_contains {a b : FixedIv} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) :
    (mulFast a b).Contains (x * y) := by
  have hx' := (contains_iff_mul a x).mp hx
  have hy' := (contains_iff_mul b y).mp hy
  set X : ℝ := (S : ℝ) * x
  set Y : ℝ := (S : ℝ) * y
  have hxy : (S : ℝ) * (x * y) = X * Y / (S : ℝ) := by
    dsimp only [X, Y]; field_simp [S_ne_zero_real]
  have hXY_bounds : ∀ {lo hi : Int}, (lo : ℝ) ≤ X * Y → X * Y ≤ (hi : ℝ) →
      (FixedIv.mk (fdivS lo) (cdivS hi)).Contains (x * y) := by
    intro lo hi hlo hhi
    rw [contains_iff_mul, hxy]
    exact ⟨(fdivS_le_real lo).trans (div_le_div_of_nonneg_right hlo S_pos_real.le),
      (div_le_div_of_nonneg_right hhi S_pos_real.le).trans (real_le_cdivS hi)⟩
  unfold mulFast
  by_cases ha0 : 0 ≤ a.lo
  · have ha0R : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha0
    simp only [ha0, ↓reduceIte]
    apply hXY_bounds
    · by_cases hb0 : 0 ≤ b.lo
      · have hb0R : (0 : ℝ) ≤ b.lo := by exact_mod_cast hb0
        simp only [hb0, ↓reduceIte, Int.cast_mul]; nlinarith [hx'.1, hy'.1]
      · have hb0R : (b.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb0)
        simp only [hb0, ↓reduceIte, Int.cast_mul]; nlinarith [hx'.1, hx'.2, hy'.1]
    · by_cases hb1 : 0 ≤ b.hi
      · have hb1R : (0 : ℝ) ≤ b.hi := by exact_mod_cast hb1
        simp only [hb1, ↓reduceIte, Int.cast_mul]; nlinarith [hx'.1, hx'.2, hy'.2]
      · have hb1R : (b.hi : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb1)
        simp only [hb1, ↓reduceIte, Int.cast_mul]; nlinarith [hx'.1, hy'.2]
  · simp only [ha0, ↓reduceIte]
    by_cases ha1 : a.hi ≤ 0
    · have ha1R : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha1
      simp only [ha1, ↓reduceIte]
      apply hXY_bounds
      · by_cases hb1 : 0 ≤ b.hi
        · have hb1R : (0 : ℝ) ≤ b.hi := by exact_mod_cast hb1
          simp only [hb1, ↓reduceIte, Int.cast_mul]; nlinarith [hx'.1, hx'.2, hy'.2]
        · have hb1R : (b.hi : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb1)
          simp only [hb1, ↓reduceIte, Int.cast_mul]; nlinarith [hx'.2, hy'.2]
      · by_cases hb0 : 0 ≤ b.lo
        · have hb0R : (0 : ℝ) ≤ b.lo := by exact_mod_cast hb0
          simp only [hb0, ↓reduceIte, Int.cast_mul]; nlinarith [hx'.2, hy'.1]
        · have hb0R : (b.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb0)
          simp only [hb0, ↓reduceIte, Int.cast_mul]; nlinarith [hx'.1, hx'.2, hy'.1]
    · simp only [ha1, ↓reduceIte]
      have ha_lo : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha0)
      have ha_hi : (0 : ℝ) ≤ a.hi := by exact_mod_cast (le_of_not_ge ha1)
      by_cases hb0 : 0 ≤ b.lo
      · have hb0R : (0 : ℝ) ≤ b.lo := by exact_mod_cast hb0
        simp only [hb0, ↓reduceIte]
        apply hXY_bounds
        · push_cast; nlinarith [hx'.1, hy'.1, hy'.2]
        · push_cast; nlinarith [hx'.2, hy'.1, hy'.2]
      · simp only [hb0, ↓reduceIte]
        by_cases hb1 : b.hi ≤ 0
        · have hb1R : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hb1
          simp only [hb1, ↓reduceIte]
          apply hXY_bounds
          · push_cast; nlinarith [hx'.2, hy'.1, hy'.2]
          · push_cast; nlinarith [hx'.1, hy'.1, hy'.2]
        · simp only [hb1, ↓reduceIte]
          have hb_lo : (b.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb0)
          have hb_hi : (0 : ℝ) ≤ b.hi := by exact_mod_cast (le_of_not_ge hb1)
          apply hXY_bounds
          · rw [Int.cast_min, Int.cast_mul, Int.cast_mul]
            by_cases hX0 : 0 ≤ X
            · exact le_trans (min_le_right _ _) (by nlinarith [hx'.2, hy'.1, hb_lo])
            · exact le_trans (min_le_left _ _) (by nlinarith [hx'.1, hy'.2, hb_hi])
          · rw [Int.cast_max, Int.cast_mul, Int.cast_mul]
            by_cases hX0 : 0 ≤ X
            · exact le_trans (by nlinarith [hx'.2, hy'.2, hb_hi]) (le_max_right _ _)
            · exact le_trans (by nlinarith [hx'.1, hy'.1, hb_lo]) (le_max_left _ _)

theorem sqFast_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (sqFast a).Contains (x ^ 2) := by
  have hx' := (contains_iff_mul a x).mp hx
  set X : ℝ := (S : ℝ) * x
  have hx2 : (S : ℝ) * x ^ 2 = X ^ 2 / (S : ℝ) := by
    dsimp only [X]; field_simp [S_ne_zero_real]
  unfold sqFast
  split_ifs with h0 h1
  · rw [contains_iff_mul, hx2]
    refine ⟨(fdivS_le_real _).trans (div_le_div_of_nonneg_right ?_ S_pos_real.le),
      (div_le_div_of_nonneg_right ?_ S_pos_real.le).trans (real_le_cdivS _)⟩
    · push_cast; nlinarith [hx'.1, show (0 : ℝ) ≤ (a.lo : ℝ) by exact_mod_cast h0]
    · push_cast; nlinarith [hx'.1, hx'.2, show (0 : ℝ) ≤ (a.lo : ℝ) by exact_mod_cast h0]
  · rw [contains_iff_mul, hx2]
    refine ⟨(fdivS_le_real _).trans (div_le_div_of_nonneg_right ?_ S_pos_real.le),
      (div_le_div_of_nonneg_right ?_ S_pos_real.le).trans (real_le_cdivS _)⟩
    · push_cast; nlinarith [hx'.2, show (a.hi : ℝ) ≤ 0 by exact_mod_cast h1]
    · push_cast; nlinarith [hx'.1, hx'.2, show (a.hi : ℝ) ≤ 0 by exact_mod_cast h1]
  · rw [contains_iff_mul, hx2]
    refine ⟨by simp [div_nonneg (sq_nonneg X) S_pos_real.le],
      (div_le_div_of_nonneg_right ?_ S_pos_real.le).trans (real_le_cdivS _)⟩
    rw [Int.cast_max, Int.cast_mul, Int.cast_mul]
    by_cases hX0 : 0 ≤ X
    · exact le_trans (by nlinarith [hx'.2]) (le_max_right _ _)
    · exact le_trans (by nlinarith [hx'.1]) (le_max_left _ _)

theorem interFast_contains {a b : FixedIv} {x : ℝ}
    (ha : a.Contains x) (hb : b.Contains x) :
    (interFast a b).Contains x := by
  unfold interFast
  dsimp only
  split_ifs with h
  · constructor
    · rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
      exact max_le ha.1 hb.1
    · rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
      exact le_min ha.2 hb.2
  · exact ha

theorem clampUnitFast_contains {a : FixedIv} {x : ℝ}
    (ha : a.Contains x) (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    (clampUnitFast a).Contains x := by
  have h0 : ((-S : Int) : ℝ) / (S : ℝ) ≤ x := by
    simp [neg_div, div_self S_ne_zero_real, hx0]
  have h1 : x ≤ (S : ℝ) / (S : ℝ) := by
    simp [div_self S_ne_zero_real, hx1]
  exact clamp_contains ha h0 h1

/-- Dependency-free quadratic enclosure of `a x² + b x` via completing the square
intersected with naive evaluation. -/
def quadRangeFast (aIv bIv xIv : FixedIv) : FixedIv :=
  let naive := FixedIv.add (mulFast aIv (sqFast xIv)) (mulFast bIv xIv)
  if 0 < aIv.lo || aIv.hi < 0 then
    match FixedIv.div bIv (FixedIv.scaleInt 2 aIv),
          FixedIv.div (sqFast bIv) (FixedIv.scaleInt 4 aIv) with
    | some shift, some vert =>
      let compSq := FixedIv.sub (mulFast aIv (sqFast (FixedIv.add xIv shift))) vert
      interFast naive compSq
    | _, _ => naive
  else
    naive

theorem quadRangeFast_contains {aIv bIv xIv : FixedIv} {a b x : ℝ}
    (ha : aIv.Contains a) (hb : bIv.Contains b) (hx : xIv.Contains x) :
    (quadRangeFast aIv bIv xIv).Contains (a * x ^ 2 + b * x) := by
  unfold quadRangeFast
  have hnaive : (FixedIv.add (mulFast aIv (sqFast xIv)) (mulFast bIv xIv)).Contains
      (a * x ^ 2 + b * x) :=
    add_contains (mulFast_contains ha (sqFast_contains hx)) (mulFast_contains hb hx)
  dsimp only
  split_ifs with hsign
  · have ha_ne : a ≠ 0 := by
      rcases Bool.or_eq_true_iff.mp hsign with hpos | hneg
      · have hpos' : (0 : ℝ) < (aIv.lo : ℝ) / (S : ℝ) :=
          div_pos (by exact_mod_cast of_decide_eq_true hpos) S_pos_real
        linarith [ha.1]
      · have hneg' : (aIv.hi : ℝ) / (S : ℝ) < 0 :=
          div_neg_of_neg_of_pos (by exact_mod_cast of_decide_eq_true hneg) S_pos_real
        linarith [ha.2]
    cases hsh : FixedIv.div bIv (FixedIv.scaleInt 2 aIv) with
    | none => exact hnaive
    | some shift =>
      cases hvt : FixedIv.div (sqFast bIv) (FixedIv.scaleInt 4 aIv) with
      | none => exact hnaive
      | some vert =>
        have hsh_c : shift.Contains (b / (2 * a)) := by
          have h2a : (FixedIv.scaleInt 2 aIv).Contains (2 * a) := by
            simpa using scaleInt_contains 2 ha
          exact (div_contains hsh hb h2a).1
        have hvt_c : vert.Contains (b ^ 2 / (4 * a)) := by
          have h4a : (FixedIv.scaleInt 4 aIv).Contains (4 * a) := by
            simpa using scaleInt_contains 4 ha
          exact (div_contains hvt (sqFast_contains hb) h4a).1
        have hcomp : (FixedIv.sub (mulFast aIv (sqFast (FixedIv.add xIv shift))) vert).Contains
            (a * x ^ 2 + b * x) := by
          rw [quad_compSq_eq ha_ne]
          exact sub_contains (mulFast_contains ha (sqFast_contains (add_contains hx hsh_c))) hvt_c
        exact interFast_contains hnaive hcomp
  · exact hnaive

/-- Precomputed 514-point `sin/cos` table covering `[0, 2π]`. -/
def trigStep : Int := fdivPos (2 * piHi) 512

def buildTrigTabAux : Nat → Nat → Array (FixedIv × FixedIv) → Array (FixedIv × FixedIv)
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let r : Int := Int.ofNat k * trigStep
    buildTrigTabAux rem (k + 1) (acc.push (FixedIv.sinPtRaw r, FixedIv.cosPtRaw r))

def trigTab : Array (FixedIv × FixedIv) :=
  buildTrigTabAux 514 0 (Array.emptyWithCapacity 514)

private theorem buildTrigTabAux_sound (rem k : Nat) (acc : Array (FixedIv × FixedIv))
    (hacc_sz : acc.size = k)
    (hacc : ∀ (i : Nat) (hi : i < acc.size),
      (acc[i]).1.Contains (Real.sin (((Int.ofNat i * trigStep : Int) : ℝ) / (S : ℝ))) ∧
      (acc[i]).2.Contains (Real.cos (((Int.ofNat i * trigStep : Int) : ℝ) / (S : ℝ)))) :
    ∀ (i : Nat) (hi : i < (buildTrigTabAux rem k acc).size),
      ((buildTrigTabAux rem k acc)[i]).1.Contains
        (Real.sin (((Int.ofNat i * trigStep : Int) : ℝ) / (S : ℝ))) ∧
      ((buildTrigTabAux rem k acc)[i]).2.Contains
        (Real.cos (((Int.ofNat i * trigStep : Int) : ℝ) / (S : ℝ))) := by
  induction rem generalizing k acc with
  | zero => exact hacc
  | succ rem ih =>
    unfold buildTrigTabAux
    apply ih (k + 1) _ (by simp [hacc_sz])
    intro i hi
    simp only [Array.size_push] at hi
    by_cases hlt : i < acc.size
    · rw [Array.getElem_push_lt hlt]; exact hacc i hlt
    · have heq : i = acc.size := by omega
      subst heq
      rw [Array.getElem_push_eq, hacc_sz]
      exact ⟨FixedIv.sinPtRaw_contains _, FixedIv.cosPtRaw_contains _⟩

theorem trigTab_sound (k : Nat) (hk : k < trigTab.size) :
    (trigTab[k]).1.Contains (Real.sin (((Int.ofNat k * trigStep : Int) : ℝ) / (S : ℝ))) ∧
    (trigTab[k]).2.Contains (Real.cos (((Int.ofNat k * trigStep : Int) : ℝ) / (S : ℝ))) := by
  unfold trigTab
  exact buildTrigTabAux_sound 514 0 _ (by simp) (fun _ h => by simp at h) k hk

/-- Fast certified `(sin r, cos r)` for `0 ≤ r ≤ 2 * piHi` via table + angle-addition. -/
def sinCosPtFastPos (r : Int) : FixedIv × FixedIv :=
  let halfStep := fdivPos trigStep 2
  let k := (fdivPos (r + halfStep) trigStep).toNat
  if hk : k < trigTab.size then
    let (sk, ck) := trigTab[k]
    let h := r - Int.ofNat k * trigStep
    if h == 0 then
      (sk, ck)
    else if -trigStep ≤ h && h ≤ trigStep then
      let hIv := FixedIv.point h
      let h2 := sqFast hIv
      let t3s := FixedIv.sub FixedIv.one (FixedIv.divPosInt h2 42)
      let t2s := FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast t3s h2) 20)
      let t1s := FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast t2s h2) 6)
      let sh0 := mulFast hIv t1s
      let sh : FixedIv := ⟨max (-S) (sh0.lo - 1), min S (sh0.hi + 1)⟩
      let t3c := FixedIv.sub FixedIv.one (FixedIv.divPosInt h2 30)
      let t2c := FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast t3c h2) 12)
      let ch0 := FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast t2c h2) 2)
      let ch : FixedIv := ⟨max (-S) (ch0.lo - 1), min S (ch0.hi + 1)⟩
      let sRes := FixedIv.add (mulFast sk ch) (mulFast ck sh)
      let cRes := FixedIv.sub (mulFast ck ch) (mulFast sk sh)
      (⟨max (-S) sRes.lo, min S sRes.hi⟩, ⟨max (-S) cRes.lo, min S cRes.hi⟩)
    else
      (FixedIv.sinPtRaw r, FixedIv.cosPtRaw r)
  else
    (FixedIv.sinPtRaw r, FixedIv.cosPtRaw r)

/-- Fast certified `(sin r, cos r)` for any `r ∈ Int`. -/
@[inline] def sinCosPtFast (r : Int) : FixedIv × FixedIv :=
  if 0 ≤ r && r ≤ 2 * piHi then sinCosPtFastPos r
  else if -2 * piHi ≤ r && r < 0 then
    let (sp, cp) := sinCosPtFastPos (-r)
    (FixedIv.neg sp, cp)
  else
    (FixedIv.sinPtRaw r, FixedIv.cosPtRaw r)

theorem sinCosPtFastPos_contains (r : Int) :
    (sinCosPtFastPos r).1.Contains (Real.sin ((r : ℝ) / (S : ℝ))) ∧
    (sinCosPtFastPos r).2.Contains (Real.cos ((r : ℝ) / (S : ℝ))) := by
  dsimp only [sinCosPtFastPos]
  set k := (fdivPos (r + fdivPos trigStep 2) trigStep).toNat
  by_cases hk : k < trigTab.size
  · simp only [hk, ↓reduceDIte]
    have htab := trigTab_sound k hk
    rcases htk : trigTab[k] with ⟨sk, ck⟩
    rw [htk] at htab
    set h : Int := r - Int.ofNat k * trigStep
    by_cases h0 : (h == 0) = true
    · simp only [h0, ↓reduceIte]
      have hr : r = Int.ofNat k * trigStep := by
        have : r - Int.ofNat k * trigStep = 0 := beq_iff_eq.mp h0
        omega
      have harg : (r : ℝ) / (S : ℝ) = ((Int.ofNat k * trigStep : Int) : ℝ) / (S : ℝ) := by rw [hr]
      rw [harg]; exact htab
    · rw [Bool.eq_false_iff.mpr h0]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hstep : (-trigStep ≤ h && h ≤ trigStep) = true
      · simp only [hstep, ↓reduceIte]
        set t : ℝ := (h : ℝ) / (S : ℝ)
        set xk : ℝ := ((Int.ofNat k * trigStep : Int) : ℝ) / (S : ℝ)
        have hsplit : (r : ℝ) / (S : ℝ) = xk + t := by
          dsimp only [xk, t, h]; push_cast; ring
        have hstep' : -trigStep ≤ h ∧ h ≤ trigStep := by
          rcases Bool.and_eq_true_iff.mp hstep with ⟨h1, h2⟩
          exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
        have ht_abs : |t| ≤ (13 : ℝ) / 1000 := by
          have hts : (trigStep : ℝ) / (S : ℝ) ≤ (13 : ℝ) / 1000 := by
            norm_num [trigStep, fdivPos, piHi, S]
          rw [abs_le]
          have h1 : (-(trigStep : ℝ)) / (S : ℝ) ≤ t := by
            dsimp only [t]
            have h1' : -(trigStep : ℝ) ≤ (h : ℝ) := by exact_mod_cast hstep'.1
            exact div_le_div_of_nonneg_right h1' S_pos_real.le
          have h2 : t ≤ (trigStep : ℝ) / (S : ℝ) := by
            dsimp only [t]
            have h2' : (h : ℝ) ≤ (trigStep : ℝ) := by exact_mod_cast hstep'.2
            exact div_le_div_of_nonneg_right h2' S_pos_real.le
          rw [neg_div] at h1
          exact ⟨by linarith, by linarith⟩
        have hIv_c : (FixedIv.point h).Contains t := point_contains h
        have h2_c : (sqFast (FixedIv.point h)).Contains (t ^ 2) := sqFast_contains hIv_c
        have hs_poly_c : (mulFast (FixedIv.point h)
            (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
              (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
                (FixedIv.sub FixedIv.one (FixedIv.divPosInt (sqFast (FixedIv.point h)) 42))
                (sqFast (FixedIv.point h))) 20))
              (sqFast (FixedIv.point h))) 6))).Contains
            (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by
          have hpoly : t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 =
              t * (1 - ((1 - ((1 - t ^ 2 / 42) * t ^ 2) / 20) * t ^ 2) / 6) := by ring
          rw [hpoly]
          exact mulFast_contains hIv_c (sub_contains one_contains (divPosInt_contains (by norm_num)
            (mulFast_contains (sub_contains one_contains (divPosInt_contains (by norm_num)
              (mulFast_contains (sub_contains one_contains (divPosInt_contains (by norm_num) h2_c)) h2_c))) h2_c)))
        have hc_poly_c : (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
            (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
              (FixedIv.sub FixedIv.one (FixedIv.divPosInt (sqFast (FixedIv.point h)) 30))
              (sqFast (FixedIv.point h))) 12))
            (sqFast (FixedIv.point h))) 2)).Contains
            (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
          have hpoly : 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 =
              1 - ((1 - ((1 - t ^ 2 / 30) * t ^ 2) / 12) * t ^ 2) / 2 := by ring
          rw [hpoly]
          exact sub_contains one_contains (divPosInt_contains (by norm_num)
            (mulFast_contains (sub_contains one_contains (divPosInt_contains (by norm_num)
              (mulFast_contains (sub_contains one_contains (divPosInt_contains (by norm_num) h2_c)) h2_c))) h2_c))
        have hsh_err : |Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)| ≤ 1 / (S : ℝ) := by
          have h9 : |t| ^ 9 / 362880 ≤ 1 / (S : ℝ) := by
            have hpow : |t| ^ 9 ≤ ((13 : ℝ) / 1000) ^ 9 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 9
            have hnum : ((13 : ℝ) / 1000) ^ 9 / 362880 ≤ 1 / (S : ℝ) := by norm_num [S]
            linarith
          by_cases ht0 : 0 ≤ t
          · rw [abs_of_nonneg ht0] at h9
            have hlo := sin_ge_deg7 ht0
            have hhi := sin_le_deg9 ht0
            rw [abs_le]; constructor <;> linarith
          · have hnt : 0 ≤ -t := by linarith
            rw [abs_of_nonpos (le_of_not_ge ht0)] at h9
            have hlo := sin_ge_deg7 hnt
            have hhi := sin_le_deg9 hnt
            rw [Real.sin_neg] at hlo hhi
            have hodd : (-t) - (-t) ^ 3 / 6 + (-t) ^ 5 / 120 - (-t) ^ 7 / 5040 =
                -(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by ring
            rw [hodd] at hlo hhi
            rw [abs_le]; constructor <;> linarith
        have hch_err : |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)| ≤ 1 / (S : ℝ) := by
          have h8 : t ^ 8 / 40320 ≤ 1 / (S : ℝ) := by
            have hpow : |t| ^ 8 ≤ ((13 : ℝ) / 1000) ^ 8 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 8
            have heq : |t| ^ 8 = t ^ 8 := by
              have : |t| ^ 2 = t ^ 2 := sq_abs t
              calc |t| ^ 8 = (|t| ^ 2) ^ 4 := by ring
                _ = (t ^ 2) ^ 4 := by rw [this]
                _ = t ^ 8 := by ring
            rw [heq] at hpow
            have hnum : ((13 : ℝ) / 1000) ^ 8 / 40320 ≤ 1 / (S : ℝ) := by norm_num [S]
            linarith
          have hlo := cos_ge_deg6 t
          have hhi := cos_le_deg8 t
          rw [abs_le]; constructor <;> linarith
        generalize hsh0_eq : mulFast (FixedIv.point h)
          (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
            (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
              (FixedIv.sub FixedIv.one (FixedIv.divPosInt (sqFast (FixedIv.point h)) 42))
              (sqFast (FixedIv.point h))) 20))
            (sqFast (FixedIv.point h))) 6)) = sh0 at hs_poly_c ⊢
        generalize hch0_eq : FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
          (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
            (FixedIv.sub FixedIv.one (FixedIv.divPosInt (sqFast (FixedIv.point h)) 30))
            (sqFast (FixedIv.point h))) 12))
          (sqFast (FixedIv.point h))) 2) = ch0 at hc_poly_c ⊢
        have hsh_c : (FixedIv.mk (max (-S) (sh0.lo - 1)) (min S (sh0.hi + 1))).Contains (Real.sin t) := by
          have hpad : (FixedIv.mk (sh0.lo - 1) (sh0.hi + 1)).Contains (Real.sin t) := by
            constructor
            · push_cast; rw [sub_div]; linarith [hs_poly_c.1, (abs_le.mp hsh_err).1]
            · push_cast; rw [add_div]; linarith [hs_poly_c.2, (abs_le.mp hsh_err).2]
          exact clampUnitFast_contains hpad (Real.neg_one_le_sin t) (Real.sin_le_one t)
        have hch_c : (FixedIv.mk (max (-S) (ch0.lo - 1)) (min S (ch0.hi + 1))).Contains (Real.cos t) := by
          have hpad : (FixedIv.mk (ch0.lo - 1) (ch0.hi + 1)).Contains (Real.cos t) := by
            constructor
            · push_cast; rw [sub_div]; linarith [hc_poly_c.1, (abs_le.mp hch_err).1]
            · push_cast; rw [add_div]; linarith [hc_poly_c.2, (abs_le.mp hch_err).2]
          exact clampUnitFast_contains hpad (Real.neg_one_le_cos t) (Real.cos_le_one t)
        generalize hsh_eq : (FixedIv.mk (max (-S) (sh0.lo - 1)) (min S (sh0.hi + 1))) = sh at hsh_c ⊢
        generalize hch_eq : (FixedIv.mk (max (-S) (ch0.lo - 1)) (min S (ch0.hi + 1))) = ch at hch_c ⊢
        rw [hsplit, Real.sin_add, Real.cos_add]
        exact ⟨clampUnitFast_contains (add_contains (mulFast_contains htab.1 hch_c) (mulFast_contains htab.2 hsh_c))
                (Real.neg_one_le_sin (xk + t) |>.trans_eq (Real.sin_add xk t))
                ((Real.sin_add xk t).symm ▸ Real.sin_le_one (xk + t)),
          clampUnitFast_contains (sub_contains (mulFast_contains htab.2 hch_c) (mulFast_contains htab.1 hsh_c))
                (Real.neg_one_le_cos (xk + t) |>.trans_eq (Real.cos_add xk t))
                ((Real.cos_add xk t).symm ▸ Real.cos_le_one (xk + t))⟩
      · rw [Bool.eq_false_iff.mpr hstep]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨FixedIv.sinPtRaw_contains r, FixedIv.cosPtRaw_contains r⟩
  · simp only [hk, ↓reduceDIte]
    exact ⟨FixedIv.sinPtRaw_contains r, FixedIv.cosPtRaw_contains r⟩

theorem sinCosPtFast_contains (r : Int) :
    (sinCosPtFast r).1.Contains (Real.sin ((r : ℝ) / (S : ℝ))) ∧
    (sinCosPtFast r).2.Contains (Real.cos ((r : ℝ) / (S : ℝ))) := by
  unfold sinCosPtFast
  split_ifs with hpos hneg
  · exact sinCosPtFastPos_contains r
  · have h := sinCosPtFastPos_contains (-r)
    rcases hpt : sinCosPtFastPos (-r) with ⟨sp, cp⟩
    rw [hpt] at h
    have hdiv : ((-r : Int) : ℝ) / (S : ℝ) = -((r : ℝ) / (S : ℝ)) := by push_cast; ring
    rw [hdiv, Real.sin_neg, Real.cos_neg] at h
    have h1 := neg_contains h.1
    rw [neg_neg] at h1
    exact ⟨h1, h.2⟩
  · exact ⟨FixedIv.sinPtRaw_contains r, FixedIv.cosPtRaw_contains r⟩

/-- Reusable real-analysis trig interval enclosure on `[-7, 7]` (shared by `S64` and `Iv48`). -/
theorem sin_mem_of_endpoints {a b x : ℝ}
    (ha7 : -7 ≤ a) (hb7 : b ≤ 7) (hax : a ≤ x) (hxb : x ≤ b) :
    (min (Real.sin a) (Real.sin b) ≤ Real.sin x ∨
      (a ≤ -(Real.pi / 2) ∧ -(Real.pi / 2) ≤ b) ∨
      (a ≤ 3 * (Real.pi / 2) ∧ 3 * (Real.pi / 2) ≤ b)) ∧
    (Real.sin x ≤ max (Real.sin a) (Real.sin b) ∨
      (a ≤ -3 * (Real.pi / 2) ∧ -3 * (Real.pi / 2) ≤ b) ∨
      (a ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ b)) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d2]
  have hab : a ≤ b := hax.trans hxb
  constructor
  · by_cases hle : min (Real.sin a) (Real.sin b) ≤ Real.sin x
    · exact Or.inl hle
    · right
      obtain ⟨c, hcI, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hax, hxb⟩
        Real.continuous_sin.continuousOn
      have hcx : Real.sin c ≤ Real.sin x := hmin ⟨hax, hxb⟩
      have hca : a < c := lt_of_le_of_ne hcI.1 (fun h => by
        subst h; exact hle (le_trans (min_le_left _ _) hcx))
      have hcb : c < b := lt_of_le_of_ne hcI.2 (fun h => by
        subst h; exact hle (le_trans (min_le_right _ _) hcx))
      have hloc : IsLocalMin Real.sin c :=
        hmin.isLocalMin (Icc_mem_nhds hca hcb)
      have hcos0 : Real.cos c = 0 := by
        have hd := hloc.deriv_eq_zero
        rwa [Real.deriv_sin] at hd
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
      have hc7_lo : -7 < c := by linarith
      have hc7_hi : c < 7 := by linarith
      have hk_lo : -3 < k := by
        by_contra h; have hk' : (k : ℝ) ≤ -3 := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_hi : k < 2 := by
        by_contra h; have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · exfalso
        have hsin1 : Real.sin c = 1 := by
          rw [hk, show (2 * ((-2 : ℤ) : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 - 2 * Real.pi by push_cast; ring]
          rw [Real.sin_sub_two_pi, Real.sin_pi_div_two]
        linarith [Real.sin_le_one a, Real.sin_le_one b, min_le_left (Real.sin a) (Real.sin b)]
      · left; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have hsin1 : Real.sin c = 1 := by rw [hk]; simp
        linarith [Real.sin_le_one a, Real.sin_le_one b, min_le_left (Real.sin a) (Real.sin b)]
      · right; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
  · by_cases hle : Real.sin x ≤ max (Real.sin a) (Real.sin b)
    · exact Or.inl hle
    · right
      obtain ⟨c, hcI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hax, hxb⟩
        Real.continuous_sin.continuousOn
      have hcx : Real.sin x ≤ Real.sin c := hmax ⟨hax, hxb⟩
      have hca : a < c := lt_of_le_of_ne hcI.1 (fun h => by
        subst h; exact hle (le_trans hcx (le_max_left _ _)))
      have hcb : c < b := lt_of_le_of_ne hcI.2 (fun h => by
        subst h; exact hle (le_trans hcx (le_max_right _ _)))
      have hloc : IsLocalMax Real.sin c :=
        hmax.isLocalMax (Icc_mem_nhds hca hcb)
      have hcos0 : Real.cos c = 0 := by
        have hd := hloc.deriv_eq_zero
        rwa [Real.deriv_sin] at hd
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
      have hc7_lo : -7 < c := by linarith
      have hc7_hi : c < 7 := by linarith
      have hk_lo : -3 < k := by
        by_contra h; have hk' : (k : ℝ) ≤ -3 := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_hi : k < 2 := by
        by_contra h; have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · left; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have hsinm1 : Real.sin c = -1 := by
          rw [hk, show (2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi / 2 = -(Real.pi / 2) by push_cast; ring,
              Real.sin_neg, Real.sin_pi_div_two]
        linarith [Real.neg_one_le_sin a, le_max_left (Real.sin a) (Real.sin b)]
      · right; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have hsinm1 : Real.sin c = -1 := by
          rw [hk, show (2 * ((1 : ℤ) : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + Real.pi by push_cast; ring,
              Real.sin_add_pi, Real.sin_pi_div_two]
        linarith [Real.neg_one_le_sin a, le_max_left (Real.sin a) (Real.sin b)]

theorem cos_mem_of_endpoints {a b x : ℝ}
    (ha7 : -7 ≤ a) (hb7 : b ≤ 7) (hax : a ≤ x) (hxb : x ≤ b) :
    (min (Real.cos a) (Real.cos b) ≤ Real.cos x ∨
      (a ≤ -Real.pi ∧ -Real.pi ≤ b) ∨
      (a ≤ Real.pi ∧ Real.pi ≤ b)) ∧
    (Real.cos x ≤ max (Real.cos a) (Real.cos b) ∨
      (a ≤ -2 * Real.pi ∧ -2 * Real.pi ≤ b) ∨
      (a ≤ 0 ∧ 0 ≤ b) ∨
      (a ≤ 2 * Real.pi ∧ 2 * Real.pi ≤ b)) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d2]
  constructor
  · by_cases hle : min (Real.cos a) (Real.cos b) ≤ Real.cos x
    · exact Or.inl hle
    · right
      obtain ⟨c, hcI, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hax, hxb⟩
        Real.continuous_cos.continuousOn
      have hcx : Real.cos c ≤ Real.cos x := hmin ⟨hax, hxb⟩
      have hca : a < c := lt_of_le_of_ne hcI.1 (fun h => by
        subst h; exact hle (le_trans (min_le_left _ _) hcx))
      have hcb : c < b := lt_of_le_of_ne hcI.2 (fun h => by
        subst h; exact hle (le_trans (min_le_right _ _) hcx))
      have hsin0 : Real.sin c = 0 := by
        have hd := (hmin.isLocalMin (Icc_mem_nhds hca hcb)).deriv_eq_zero
        rw [Real.deriv_cos] at hd; linarith
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hc7_lo : -7 < c := by linarith
      have hc7_hi : c < 7 := by linarith
      have hk_lo : -3 < k := by
        by_contra h; have hk' : (k : ℝ) ≤ -3 := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_hi : k < 3 := by
        by_contra h; have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · exfalso
        have h1 : Real.cos c = 1 := by
          rw [← hk]; simp [Real.cos_neg, Real.cos_two_pi]
        linarith [Real.cos_le_one a, min_le_left (Real.cos a) (Real.cos b)]
      · left; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have h1 : Real.cos c = 1 := by rw [← hk]; simp
        linarith [Real.cos_le_one a, min_le_left (Real.cos a) (Real.cos b)]
      · right; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have h1 : Real.cos c = 1 := by rw [← hk]; simp [Real.cos_two_pi]
        linarith [Real.cos_le_one a, min_le_left (Real.cos a) (Real.cos b)]
  · by_cases hle : Real.cos x ≤ max (Real.cos a) (Real.cos b)
    · exact Or.inl hle
    · right
      obtain ⟨c, hcI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hax, hxb⟩
        Real.continuous_cos.continuousOn
      have hcx : Real.cos x ≤ Real.cos c := hmax ⟨hax, hxb⟩
      have hca : a < c := lt_of_le_of_ne hcI.1 (fun h => by
        subst h; exact hle (le_trans hcx (le_max_left _ _)))
      have hcb : c < b := lt_of_le_of_ne hcI.2 (fun h => by
        subst h; exact hle (le_trans hcx (le_max_right _ _)))
      have hsin0 : Real.sin c = 0 := by
        have hd := (hmax.isLocalMax (Icc_mem_nhds hca hcb)).deriv_eq_zero
        rw [Real.deriv_cos] at hd; linarith
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hc7_lo : -7 < c := by linarith
      have hc7_hi : c < 7 := by linarith
      have hk_lo : -3 < k := by
        by_contra h; have hk' : (k : ℝ) ≤ -3 := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_hi : k < 3 := by
        by_contra h; have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · left; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have hm1 : Real.cos c = -1 := by rw [← hk]; simp
        linarith [Real.neg_one_le_cos a, le_max_left (Real.cos a) (Real.cos b)]
      · right; left; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have hm1 : Real.cos c = -1 := by rw [← hk]; simp
        linarith [Real.neg_one_le_cos a, le_max_left (Real.cos a) (Real.cos b)]
      · right; right; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩

/-- Fast certified `(sin a, cos a)` on an interval `a`, sharing endpoint trig evaluations. -/
def sinCosIvFast (a : FixedIv) : FixedIv × FixedIv :=
  if a.lo < -7 * S || 7 * S < a.hi || a.hi < a.lo then
    (⟨-S, S⟩, ⟨-S, S⟩)
  else if a.lo == a.hi then
    sinCosPtFast a.lo
  else
    let (sa, ca) := sinCosPtFast a.lo
    let (sb, cb) := sinCosPtFast a.hi
    let sLo0 := min sa.lo sb.lo
    let sHi0 := max sa.hi sb.hi
    let sHitMax :=
      (a.lo ≤ -3 * halfPiLo && -3 * halfPiHi ≤ a.hi) ||
      (a.lo ≤ halfPiHi && halfPiLo ≤ a.hi)
    let sHitMin :=
      (a.lo ≤ -halfPiLo && -halfPiHi ≤ a.hi) ||
      (a.lo ≤ 3 * halfPiHi && 3 * halfPiLo ≤ a.hi)
    let sIv : FixedIv := ⟨max (-S) (if sHitMin then -S else sLo0), min S (if sHitMax then S else sHi0)⟩
    let cLo0 := min ca.lo cb.lo
    let cHi0 := max ca.hi cb.hi
    let cHitMax :=
      (a.lo ≤ -2 * piLo && -2 * piHi ≤ a.hi) ||
      (a.lo ≤ 0 && 0 ≤ a.hi) ||
      (a.lo ≤ 2 * piHi && 2 * piLo ≤ a.hi)
    let cHitMin :=
      (a.lo ≤ -piLo && -piHi ≤ a.hi) ||
      (a.lo ≤ piHi && piLo ≤ a.hi)
    let cIv : FixedIv := ⟨max (-S) (if cHitMin then -S else cLo0), min S (if cHitMax then S else cHi0)⟩
    (sIv, cIv)

@[inline] def sinFast (a : FixedIv) : FixedIv := (sinCosIvFast a).1
@[inline] def cosFast (a : FixedIv) : FixedIv := (sinCosIvFast a).2

theorem sinCosIvFast_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (sinCosIvFast a).1.Contains (Real.sin x) ∧ (sinCosIvFast a).2.Contains (Real.cos x) := by
  unfold sinCosIvFast
  have hunit : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → (FixedIv.mk (-S) S).Contains y := fun y h0 h1 => by
    constructor <;> simp [neg_div, div_self S_ne_zero_real, h0, h1]
  by_cases hout : (a.lo < -7 * S || 7 * S < a.hi || a.hi < a.lo) = true
  · simp only [hout, ↓reduceIte]
    exact ⟨hunit _ (Real.neg_one_le_sin x) (Real.sin_le_one x),
           hunit _ (Real.neg_one_le_cos x) (Real.cos_le_one x)⟩
  · rw [Bool.eq_false_iff.mpr hout]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases heq : (a.lo == a.hi) = true
    · simp only [heq, ↓reduceIte]
      have hEq : a.lo = a.hi := beq_iff_eq.mp heq
      have hx2 := hx.2; rw [← hEq] at hx2
      have hx_eq : x = (a.lo : ℝ) / (S : ℝ) := le_antisymm hx2 hx.1
      rw [hx_eq]; exact sinCosPtFast_contains a.lo
    · rw [Bool.eq_false_iff.mpr heq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hlo7 : -7 * S ≤ a.lo := by
        by_contra h
        have hlt : a.lo < -(7 * S) := by omega
        exact hout (by simp [hlt])
      have hhi7 : a.hi ≤ 7 * S := by
        by_contra h
        have hlt : 7 * S < a.hi := lt_of_not_ge h
        exact hout (by simp [hlt])
      have ha7 : -7 ≤ (a.lo : ℝ) / (S : ℝ) := by
        rw [le_div_iff₀ S_pos_real]; exact_mod_cast hlo7
      have hb7 : (a.hi : ℝ) / (S : ℝ) ≤ 7 := by
        rw [div_le_iff₀ S_pos_real]; exact_mod_cast hhi7
      have hptA := sinCosPtFast_contains a.lo
      have hptB := sinCosPtFast_contains a.hi
      rcases hptA_eq : sinCosPtFast a.lo with ⟨sa, ca⟩
      rcases hptB_eq : sinCosPtFast a.hi with ⟨sb, cb⟩
      rw [hptA_eq] at hptA; rw [hptB_eq] at hptB
      dsimp only
      have hsin := sin_mem_of_endpoints ha7 hb7 hx.1 hx.2
      have hcos := cos_mem_of_endpoints ha7 hb7 hx.1 hx.2
      have hpi' : (piLo : ℝ) ≤ (S : ℝ) * Real.pi ∧ (S : ℝ) * Real.pi ≤ (piHi : ℝ) :=
        (contains_iff_mul FixedIv.pi Real.pi).mp FixedIv.pi_contains
      have hhp' : (halfPiLo : ℝ) ≤ (S : ℝ) * (Real.pi / 2) ∧ (S : ℝ) * (Real.pi / 2) ≤ (halfPiHi : ℝ) :=
        (contains_iff_mul FixedIv.halfPi (Real.pi / 2)).mp FixedIv.halfPi_contains
      set sHitMin := (a.lo ≤ -halfPiLo && -halfPiHi ≤ a.hi) || (a.lo ≤ 3 * halfPiHi && 3 * halfPiLo ≤ a.hi)
      set sHitMax := (a.lo ≤ -3 * halfPiLo && -3 * halfPiHi ≤ a.hi) || (a.lo ≤ halfPiHi && halfPiLo ≤ a.hi)
      set cHitMin := (a.lo ≤ -piLo && -piHi ≤ a.hi) || (a.lo ≤ piHi && piLo ≤ a.hi)
      set cHitMax := (a.lo ≤ -2 * piLo && -2 * piHi ≤ a.hi) || (a.lo ≤ 0 && 0 ≤ a.hi) || (a.lo ≤ 2 * piHi && 2 * piLo ≤ a.hi)
      constructor
      · refine clampUnitFast_contains (a := ⟨if sHitMin then -S else min sa.lo sb.lo, if sHitMax then S else max sa.hi sb.hi⟩)
          ⟨?_, ?_⟩ (Real.neg_one_le_sin x) (Real.sin_le_one x)
        · rcases hsin.1 with hmin | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hm : sHitMin = true
            · simp [hm, neg_div, div_self S_ne_zero_real, Real.neg_one_le_sin x]
            · rw [Bool.eq_false_iff.mpr hm]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
              exact le_trans (min_le_min hptA.1.1 hptB.1.1) hmin
          · have hhit : sHitMin = true := by
              have h1' : a.lo ≤ -halfPiLo := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ -(halfPiLo : ℝ) := by nlinarith [hhp'.1]
                exact_mod_cast this
              have h2' : -halfPiHi ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : -(halfPiHi : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hhp'.2]
                exact_mod_cast this
              simp only [sHitMin, h1', h2', decide_true, Bool.true_and, Bool.true_or]
            simp [hhit, neg_div, div_self S_ne_zero_real, Real.neg_one_le_sin x]
          · have hhit : sHitMin = true := by
              have h1' : a.lo ≤ 3 * halfPiHi := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ 3 * (halfPiHi : ℝ) := by nlinarith [hhp'.2]
                exact_mod_cast this
              have h2' : 3 * halfPiLo ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : 3 * (halfPiLo : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hhp'.1]
                exact_mod_cast this
              simp only [sHitMin, h1', h2', decide_true, Bool.true_and, Bool.or_true]
            simp [hhit, neg_div, div_self S_ne_zero_real, Real.neg_one_le_sin x]
        · rcases hsin.2 with hmax | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hm : sHitMax = true
            · simp [hm, div_self S_ne_zero_real, Real.sin_le_one x]
            · rw [Bool.eq_false_iff.mpr hm]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
              exact hmax.trans (max_le_max hptA.1.2 hptB.1.2)
          · have hhit : sHitMax = true := by
              have h1' : a.lo ≤ -3 * halfPiLo := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ -3 * (halfPiLo : ℝ) := by nlinarith [hhp'.1]
                exact_mod_cast this
              have h2' : -3 * halfPiHi ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : -3 * (halfPiHi : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hhp'.2]
                exact_mod_cast this
              simp only [sHitMax, h1', h2', decide_true, Bool.true_and, Bool.true_or]
            simp [hhit, div_self S_ne_zero_real, Real.sin_le_one x]
          · have hhit : sHitMax = true := by
              have h1' : a.lo ≤ halfPiHi := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ (halfPiHi : ℝ) := by nlinarith [hhp'.2]
                exact_mod_cast this
              have h2' : halfPiLo ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : (halfPiLo : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hhp'.1]
                exact_mod_cast this
              simp only [sHitMax, h1', h2', decide_true, Bool.true_and, Bool.or_true]
            simp [hhit, div_self S_ne_zero_real, Real.sin_le_one x]
      · refine clampUnitFast_contains (a := ⟨if cHitMin then -S else min ca.lo cb.lo, if cHitMax then S else max ca.hi cb.hi⟩)
          ⟨?_, ?_⟩ (Real.neg_one_le_cos x) (Real.cos_le_one x)
        · rcases hcos.1 with hmin | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hm : cHitMin = true
            · simp [hm, neg_div, div_self S_ne_zero_real, Real.neg_one_le_cos x]
            · rw [Bool.eq_false_iff.mpr hm]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
              exact le_trans (min_le_min hptA.2.1 hptB.2.1) hmin
          · have hhit : cHitMin = true := by
              have h1' : a.lo ≤ -piLo := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ -(piLo : ℝ) := by nlinarith [hpi'.1]
                exact_mod_cast this
              have h2' : -piHi ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : -(piHi : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hpi'.2]
                exact_mod_cast this
              simp only [cHitMin, h1', h2', decide_true, Bool.true_and, Bool.true_or]
            simp [hhit, neg_div, div_self S_ne_zero_real, Real.neg_one_le_cos x]
          · have hhit : cHitMin = true := by
              have h1' : a.lo ≤ piHi := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ (piHi : ℝ) := by nlinarith [hpi'.2]
                exact_mod_cast this
              have h2' : piLo ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : (piLo : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hpi'.1]
                exact_mod_cast this
              simp only [cHitMin, h1', h2', decide_true, Bool.true_and, Bool.or_true]
            simp [hhit, neg_div, div_self S_ne_zero_real, Real.neg_one_le_cos x]
        · rcases hcos.2 with hmax | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hm : cHitMax = true
            · simp [hm, div_self S_ne_zero_real, Real.cos_le_one x]
            · rw [Bool.eq_false_iff.mpr hm]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
              exact hmax.trans (max_le_max hptA.2.2 hptB.2.2)
          · have hhit : cHitMax = true := by
              have h1' : a.lo ≤ -2 * piLo := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ -2 * (piLo : ℝ) := by nlinarith [hpi'.1]
                exact_mod_cast this
              have h2' : -2 * piHi ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : -2 * (piHi : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hpi'.2]
                exact_mod_cast this
              simp only [cHitMax, h1', h2', decide_true, Bool.true_and, Bool.true_or]
            simp [hhit, div_self S_ne_zero_real, Real.cos_le_one x]
          · have hhit : cHitMax = true := by
              have h1' : a.lo ≤ 0 := by
                have : (a.lo : ℝ) ≤ 0 := by simpa using (div_le_iff₀ S_pos_real).mp h1
                exact_mod_cast this
              have h2' : 0 ≤ a.hi := by
                have : (0 : ℝ) ≤ (a.hi : ℝ) := by simpa using (le_div_iff₀ S_pos_real).mp h2
                exact_mod_cast this
              simp only [cHitMax, h1', h2', decide_true, Bool.true_and, Bool.or_true, Bool.true_or]
            simp [hhit, div_self S_ne_zero_real, Real.cos_le_one x]
          · have hhit : cHitMax = true := by
              have h1' : a.lo ≤ 2 * piHi := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ 2 * (piHi : ℝ) := by nlinarith [hpi'.2]
                exact_mod_cast this
              have h2' : 2 * piLo ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : 2 * (piLo : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hpi'.1]
                exact_mod_cast this
              simp only [cHitMax, h1', h2', decide_true, Bool.true_and, Bool.or_true]
            simp [hhit, div_self S_ne_zero_real, Real.cos_le_one x]

theorem sinFast_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (sinFast a).Contains (Real.sin x) := (sinCosIvFast_contains hx).1

theorem cosFast_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (cosFast a).Contains (Real.cos x) := (sinCosIvFast_contains hx).2

/-- Reusable real inverse-trig monotonicity helpers (shared by `S64` and `Iv48`). -/
theorem le_arcsin_of_sin_le {t y : ℝ}
    (ht0 : -(Real.pi / 2) ≤ t) (ht1 : t ≤ Real.pi / 2) (hs : Real.sin t ≤ y) :
    t ≤ Real.arcsin y := by
  rw [← Real.arcsin_sin ht0 ht1]
  exact Real.arcsin_le_arcsin hs

theorem arcsin_le_of_le_sin {t y : ℝ}
    (ht0 : -(Real.pi / 2) ≤ t) (ht1 : t ≤ Real.pi / 2) (hs : y ≤ Real.sin t) :
    Real.arcsin y ≤ t := by
  rw [← Real.arcsin_sin ht0 ht1]
  exact Real.arcsin_le_arcsin hs

theorem le_arccos_of_le_cos {t y : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi) (hc : y ≤ Real.cos t) :
    t ≤ Real.arccos y := by
  rw [← Real.arccos_cos ht0 ht1]
  exact Real.arccos_le_arccos hc

theorem arccos_le_of_cos_le {t y : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi) (hc : Real.cos t ≤ y) :
    Real.arccos y ≤ t := by
  rw [← Real.arccos_cos ht0 ht1]
  exact Real.arccos_le_arccos hc

private theorem arctan_le_arctan {x y : ℝ} (h : x ≤ y) : Real.arctan x ≤ Real.arctan y :=
  Real.arctan_strictMono.monotone h

theorem le_arctan_of_sin_le_mul_cos {t y : ℝ}
    (ht0 : -(Real.pi / 2) < t) (ht1 : t < Real.pi / 2)
    (hc : 0 < Real.cos t) (hs : Real.sin t ≤ y * Real.cos t) :
    t ≤ Real.arctan y := by
  rw [← Real.arctan_tan ht0 ht1]
  apply arctan_le_arctan
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hc]
  exact hs

theorem arctan_le_of_mul_cos_le_sin {t y : ℝ}
    (ht0 : -(Real.pi / 2) < t) (ht1 : t < Real.pi / 2)
    (hc : 0 < Real.cos t) (hs : y * Real.cos t ≤ Real.sin t) :
    Real.arctan y ≤ t := by
  rw [← Real.arctan_tan ht0 ht1]
  apply arctan_le_arctan
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc]
  exact hs

def certAsinLoFast (y lo : Int) : Bool :=
  lo == -halfPiHi || (-halfPiLo ≤ lo && lo ≤ halfPiLo && (sinCosPtFast lo).1.hi ≤ y)

def certAsinHiFast (y hi : Int) : Bool :=
  hi == halfPiHi || (-halfPiLo ≤ hi && hi ≤ halfPiLo && y ≤ (sinCosPtFast hi).1.lo)

def certAcosLoFast (y lo : Int) : Bool :=
  lo == 0 || (0 ≤ lo && lo ≤ piLo && y ≤ (sinCosPtFast lo).2.lo)

def certAcosHiFast (y hi : Int) : Bool :=
  hi == piHi || (0 ≤ hi && hi ≤ piLo && (sinCosPtFast hi).2.hi ≤ y)

def certAtanLoFast (y lo : Int) : Bool :=
  lo == -halfPiHi ||
    (-halfPiLo ≤ lo && lo ≤ halfPiLo &&
      let (s, c) := sinCosPtFast lo
      0 < c.lo && s.hi * S ≤ y * c.lo && s.hi * S ≤ y * c.hi)

def certAtanHiFast (y hi : Int) : Bool :=
  hi == halfPiHi ||
    (-halfPiLo ≤ hi && hi ≤ halfPiLo &&
      let (s, c) := sinCosPtFast hi
      0 < c.lo && y * c.lo ≤ s.lo * S && y * c.hi ≤ s.lo * S)

def newtonAsinFast (y : Int) : Nat → Int → Int
  | 0, t => t
  | n + 1, t =>
    let tc := max (-halfPiLo) (min halfPiLo t)
    let (sv, cv) := sinCosPtFast tc
    let sm := fdivPos (sv.lo + sv.hi) 2
    let cm := fdivPos (cv.lo + cv.hi) 2
    if cm ≤ 1024 then tc
    else
      let dt := fdivPos ((y - sm) * S) cm
      newtonAsinFast y n (max (-halfPiLo) (min halfPiLo (tc + dt)))

def findAsinBracketFast (y : Int) : Int × Int :=
  if y ≤ -S then (-halfPiHi, -halfPiLo)
  else if S ≤ y then (halfPiLo, halfPiHi)
  else if y == 0 then (0, 0)
  else
    let init :=
      if y > 0 && S - y < S / 10 then
        let d := Int.ofNat (Nat.sqrt ((2 * (S - y).toNat) <<< 64))
        max 0 (halfPiLo - d)
      else if y < 0 && S + y < S / 10 then
        let d := Int.ofNat (Nat.sqrt ((2 * (S + y).toNat) <<< 64))
        min 0 (-halfPiLo + d)
      else
        y
    let est := newtonAsinFast y 5 init
    match FixedIv.tryMargins (certAsinLoFast y) (certAsinHiFast y) est (-halfPiHi) halfPiHi
            [16, 256, 4096, 65536] with
    | some p => p
    | none => FixedIv.bisectBracket (certAsinLoFast y) (certAsinHiFast y) 68 (-halfPiHi) halfPiHi

def asinPtRawFast (y : Int) : FixedIv :=
  let (lo, hi) := findAsinBracketFast y
  if certAsinLoFast y lo && certAsinHiFast y hi then ⟨lo, hi⟩
  else ⟨-halfPiHi, halfPiHi⟩

def asinFast (a : FixedIv) : Option FixedIv :=
  if a.lo < -S || S < a.hi || a.hi < a.lo then
    none
  else if a.lo == a.hi then
    some (asinPtRawFast a.lo)
  else
    some ⟨(asinPtRawFast a.lo).lo, (asinPtRawFast a.hi).hi⟩

def newtonAcosFast (y : Int) : Nat → Int → Int
  | 0, t => t
  | n + 1, t =>
    let tc := max 0 (min piLo t)
    let (sv, cv) := sinCosPtFast tc
    let sm := fdivPos (sv.lo + sv.hi) 2
    let cm := fdivPos (cv.lo + cv.hi) 2
    if sm ≤ 1024 then tc
    else
      let dt := fdivPos ((cm - y) * S) sm
      newtonAcosFast y n (max 0 (min piLo (tc + dt)))

def findAcosBracketFast (y : Int) : Int × Int :=
  if S ≤ y then (0, 0)
  else if y ≤ -S then (piLo, piHi)
  else if y == 0 then (halfPiLo, halfPiHi)
  else
    let init :=
      if y > 0 && S - y < S / 10 then
        Int.ofNat (Nat.sqrt ((2 * (S - y).toNat) <<< 64))
      else if y < 0 && S + y < S / 10 then
        piLo - Int.ofNat (Nat.sqrt ((2 * (S + y).toNat) <<< 64))
      else
        halfPiLo - y
    let est := newtonAcosFast y 5 init
    match FixedIv.tryMargins (certAcosLoFast y) (certAcosHiFast y) est 0 piHi
            [16, 256, 4096, 65536] with
    | some p => p
    | none => FixedIv.bisectBracket (certAcosLoFast y) (certAcosHiFast y) 68 0 piHi

def acosPtRawFast (y : Int) : FixedIv :=
  let (lo, hi) := findAcosBracketFast y
  if certAcosLoFast y lo && certAcosHiFast y hi then ⟨lo, hi⟩
  else ⟨0, piHi⟩

def acosFast (a : FixedIv) : Option FixedIv :=
  if a.lo < -S || S < a.hi || a.hi < a.lo then
    none
  else if a.lo == a.hi then
    some (acosPtRawFast a.lo)
  else
    some ⟨(acosPtRawFast a.hi).lo, (acosPtRawFast a.lo).hi⟩

def newtonAtanPosFast (u : Int) : Nat → Int → Int
  | 0, t => t
  | n + 1, t =>
    let tc := max 0 (min halfPiLo t)
    let (sv, cv) := sinCosPtFast tc
    let sm := fdivPos (sv.lo + sv.hi) 2
    let cm := fdivPos (cv.lo + cv.hi) 2
    let num := fdivS ((u * cm - S * sm) * cm)
    let dt := fdivS num
    newtonAtanPosFast u n (max 0 (min halfPiLo (tc + dt)))

def guessAtanNonnegFast (y : Int) : Int :=
  if y ≤ S then
    let den := S + fdivPos (fdivS (y * y)) 3
    let init := fdivPos (y * S) den
    newtonAtanPosFast y 4 init
  else
    let u := fdivPos S2 y
    let den := S + fdivPos (fdivS (u * u)) 3
    let init := fdivPos (u * S) den
    halfPiLo - newtonAtanPosFast u 4 init

def findAtanBracketFast (y : Int) : Int × Int :=
  if y == 0 then (0, 0)
  else
    let est := if 0 ≤ y then guessAtanNonnegFast y else -guessAtanNonnegFast (-y)
    match FixedIv.tryMargins (certAtanLoFast y) (certAtanHiFast y) est (-halfPiHi) halfPiHi
            [16, 256, 4096, 65536] with
    | some p => p
    | none => FixedIv.bisectBracket (certAtanLoFast y) (certAtanHiFast y) 68 (-halfPiHi) halfPiHi

def atanPtRawFast (y : Int) : FixedIv :=
  let (lo, hi) := findAtanBracketFast y
  if certAtanLoFast y lo && certAtanHiFast y hi then ⟨lo, hi⟩
  else ⟨-halfPiHi, halfPiHi⟩

def atanFast (a : FixedIv) : FixedIv :=
  if a.hi < a.lo then
    ⟨-halfPiHi, halfPiHi⟩
  else if a.lo == a.hi then
    atanPtRawFast a.lo
  else
    ⟨(atanPtRawFast a.lo).lo, (atanPtRawFast a.hi).hi⟩

theorem certAsinLoFast_sound {y lo : Int} {x : ℝ}
    (h : certAsinLoFast y lo = true) (hxy : (y : ℝ) / (S : ℝ) ≤ x) :
    (lo : ℝ) / (S : ℝ) ≤ Real.arcsin x := by
  unfold certAsinLoFast at h
  rcases Bool.or_eq_true_iff.mp h with heq | hcond
  · have hlo : lo = -halfPiHi := beq_iff_eq.mp heq
    subst hlo
    have hhp : Real.pi / 2 ≤ (halfPiHi : ℝ) / (S : ℝ) := FixedIv.halfPi_contains.2
    have hcast : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by push_cast; ring
    linarith [Real.neg_pi_div_two_le_arcsin x]
  · rcases Bool.and_eq_true_iff.mp hcond with ⟨hrng, hs⟩
    rcases Bool.and_eq_true_iff.mp hrng with ⟨h0, h1⟩
    have hlo0 : -(Real.pi / 2) ≤ (lo : ℝ) / (S : ℝ) := by
      have h0' : -((halfPiLo : ℝ) / (S : ℝ)) ≤ (lo : ℝ) / (S : ℝ) := by
        rw [← neg_div]
        have h0R : -(halfPiLo : ℝ) ≤ (lo : ℝ) := by exact_mod_cast of_decide_eq_true h0
        exact div_le_div_of_nonneg_right h0R S_pos_real.le
      have hhp : (halfPiLo : ℝ) / (S : ℝ) ≤ Real.pi / 2 := FixedIv.halfPi_contains.1
      linarith
    have hlo1 : (lo : ℝ) / (S : ℝ) ≤ Real.pi / 2 :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true h1) S_pos_real.le)
        FixedIv.halfPi_contains.1
    have hsin : Real.sin ((lo : ℝ) / (S : ℝ)) ≤ x := by
      have hs' : ((sinCosPtFast lo).1.hi : ℝ) / (S : ℝ) ≤ (y : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hs) S_pos_real.le
      exact le_trans (sinCosPtFast_contains lo).1.2 (hs'.trans hxy)
    exact le_arcsin_of_sin_le hlo0 hlo1 hsin

theorem certAsinHiFast_sound {y hi : Int} {x : ℝ}
    (h : certAsinHiFast y hi = true) (hxy : x ≤ (y : ℝ) / (S : ℝ)) :
    Real.arcsin x ≤ (hi : ℝ) / (S : ℝ) := by
  unfold certAsinHiFast at h
  rcases Bool.or_eq_true_iff.mp h with heq | hcond
  · have hhi : hi = halfPiHi := beq_iff_eq.mp heq
    subst hhi
    exact (Real.arcsin_le_pi_div_two x).trans FixedIv.halfPi_contains.2
  · rcases Bool.and_eq_true_iff.mp hcond with ⟨hrng, hs⟩
    rcases Bool.and_eq_true_iff.mp hrng with ⟨h0, h1⟩
    have hhi0 : -(Real.pi / 2) ≤ (hi : ℝ) / (S : ℝ) := by
      have h0' : -((halfPiLo : ℝ) / (S : ℝ)) ≤ (hi : ℝ) / (S : ℝ) := by
        rw [← neg_div]
        have h0R : -(halfPiLo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast of_decide_eq_true h0
        exact div_le_div_of_nonneg_right h0R S_pos_real.le
      have hhp : (halfPiLo : ℝ) / (S : ℝ) ≤ Real.pi / 2 := FixedIv.halfPi_contains.1
      linarith
    have hhi1 : (hi : ℝ) / (S : ℝ) ≤ Real.pi / 2 :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true h1) S_pos_real.le)
        FixedIv.halfPi_contains.1
    have hsin : x ≤ Real.sin ((hi : ℝ) / (S : ℝ)) := by
      have hs' : (y : ℝ) / (S : ℝ) ≤ ((sinCosPtFast hi).1.lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hs) S_pos_real.le
      exact (hxy.trans hs').trans (sinCosPtFast_contains hi).1.1
    exact arcsin_le_of_le_sin hhi0 hhi1 hsin

theorem asinPtRawFast_contains (y : Int) :
    (asinPtRawFast y).Contains (Real.arcsin ((y : ℝ) / (S : ℝ))) := by
  unfold asinPtRawFast
  dsimp only
  split_ifs with h
  · rcases Bool.and_eq_true_iff.mp h with ⟨hlo, hhi⟩
    exact ⟨certAsinLoFast_sound hlo le_rfl, certAsinHiFast_sound hhi le_rfl⟩
  · constructor
    · dsimp only
      have hhp : Real.pi / 2 ≤ (halfPiHi : ℝ) / (S : ℝ) := FixedIv.halfPi_contains.2
      have hcast : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by push_cast; ring
      linarith [Real.neg_pi_div_two_le_arcsin ((y : ℝ) / (S : ℝ))]
    · exact (Real.arcsin_le_pi_div_two _).trans FixedIv.halfPi_contains.2

theorem asinFast_contains {a r : FixedIv} {x : ℝ}
    (hx : a.Contains x) (h : asinFast a = some r) :
    r.Contains (Real.arcsin x) := by
  unfold asinFast at h
  by_cases hbad : (a.lo < -S || S < a.hi || a.hi < a.lo) = true
  · simp [hbad] at h
  · rw [Bool.eq_false_iff.mpr hbad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : (a.lo == a.hi) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hEq : a.lo = a.hi := beq_iff_eq.mp heq
      have hx2 := hx.2; rw [← hEq] at hx2
      have hx_eq : x = (a.lo : ℝ) / (S : ℝ) := le_antisymm hx2 hx.1
      rw [hx_eq]; exact asinPtRawFast_contains a.lo
    · rw [Bool.eq_false_iff.mpr heq] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨(asinPtRawFast_contains a.lo).1.trans (Real.arcsin_le_arcsin hx.1),
        (Real.arcsin_le_arcsin hx.2).trans (asinPtRawFast_contains a.hi).2⟩

theorem certAcosLoFast_sound {y lo : Int} {x : ℝ}
    (h : certAcosLoFast y lo = true) (hxy : x ≤ (y : ℝ) / (S : ℝ)) :
    (lo : ℝ) / (S : ℝ) ≤ Real.arccos x := by
  unfold certAcosLoFast at h
  rcases Bool.or_eq_true_iff.mp h with heq | hcond
  · have hlo : lo = 0 := beq_iff_eq.mp heq
    subst hlo; simpa using Real.arccos_nonneg x
  · rcases Bool.and_eq_true_iff.mp hcond with ⟨hrng, hc⟩
    rcases Bool.and_eq_true_iff.mp hrng with ⟨h0, h1⟩
    have hlo0 : 0 ≤ (lo : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast of_decide_eq_true h0) S_pos_real.le
    have hlo1 : (lo : ℝ) / (S : ℝ) ≤ Real.pi :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true h1) S_pos_real.le)
        FixedIv.pi_contains.1
    have hcos : x ≤ Real.cos ((lo : ℝ) / (S : ℝ)) := by
      have hc' : (y : ℝ) / (S : ℝ) ≤ ((sinCosPtFast lo).2.lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hc) S_pos_real.le
      exact (hxy.trans hc').trans (sinCosPtFast_contains lo).2.1
    exact le_arccos_of_le_cos hlo0 hlo1 hcos

theorem certAcosHiFast_sound {y hi : Int} {x : ℝ}
    (h : certAcosHiFast y hi = true) (hxy : (y : ℝ) / (S : ℝ) ≤ x) :
    Real.arccos x ≤ (hi : ℝ) / (S : ℝ) := by
  unfold certAcosHiFast at h
  rcases Bool.or_eq_true_iff.mp h with heq | hcond
  · have hhi : hi = piHi := beq_iff_eq.mp heq
    subst hhi; exact (Real.arccos_le_pi x).trans FixedIv.pi_contains.2
  · rcases Bool.and_eq_true_iff.mp hcond with ⟨hrng, hc⟩
    rcases Bool.and_eq_true_iff.mp hrng with ⟨h0, h1⟩
    have hhi0 : 0 ≤ (hi : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast of_decide_eq_true h0) S_pos_real.le
    have hhi1 : (hi : ℝ) / (S : ℝ) ≤ Real.pi :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true h1) S_pos_real.le)
        FixedIv.pi_contains.1
    have hcos : Real.cos ((hi : ℝ) / (S : ℝ)) ≤ x := by
      have hc' : ((sinCosPtFast hi).2.hi : ℝ) / (S : ℝ) ≤ (y : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hc) S_pos_real.le
      exact (sinCosPtFast_contains hi).2.2.trans (hc'.trans hxy)
    exact arccos_le_of_cos_le hhi0 hhi1 hcos

theorem acosPtRawFast_contains (y : Int) :
    (acosPtRawFast y).Contains (Real.arccos ((y : ℝ) / (S : ℝ))) := by
  unfold acosPtRawFast
  dsimp only
  split_ifs with h
  · rcases Bool.and_eq_true_iff.mp h with ⟨hlo, hhi⟩
    exact ⟨certAcosLoFast_sound hlo le_rfl, certAcosHiFast_sound hhi le_rfl⟩
  · exact ⟨by simpa using Real.arccos_nonneg _, (Real.arccos_le_pi _).trans FixedIv.pi_contains.2⟩

theorem acosFast_contains {a r : FixedIv} {x : ℝ}
    (hx : a.Contains x) (h : acosFast a = some r) :
    r.Contains (Real.arccos x) := by
  unfold acosFast at h
  by_cases hbad : (a.lo < -S || S < a.hi || a.hi < a.lo) = true
  · simp [hbad] at h
  · rw [Bool.eq_false_iff.mpr hbad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : (a.lo == a.hi) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hEq : a.lo = a.hi := beq_iff_eq.mp heq
      have hx2 := hx.2; rw [← hEq] at hx2
      have hx_eq : x = (a.lo : ℝ) / (S : ℝ) := le_antisymm hx2 hx.1
      rw [hx_eq]; exact acosPtRawFast_contains a.lo
    · rw [Bool.eq_false_iff.mpr heq] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨(acosPtRawFast_contains a.hi).1.trans (Real.arccos_le_arccos hx.2),
        (Real.arccos_le_arccos hx.1).trans (acosPtRawFast_contains a.lo).2⟩

theorem certAtanLoFast_sound {y lo : Int} {x : ℝ}
    (h : certAtanLoFast y lo = true) (hxy : (y : ℝ) / (S : ℝ) ≤ x) :
    (lo : ℝ) / (S : ℝ) ≤ Real.arctan x := by
  unfold certAtanLoFast at h
  rcases Bool.or_eq_true_iff.mp h with heq | hcond
  · have hlo : lo = -halfPiHi := beq_iff_eq.mp heq
    subst hlo
    have hhp : Real.pi / 2 ≤ (halfPiHi : ℝ) / (S : ℝ) := FixedIv.halfPi_contains.2
    have hcast : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by push_cast; ring
    linarith [Real.neg_pi_div_two_lt_arctan x]
  · rcases hpt_eq : sinCosPtFast lo with ⟨s, c⟩
    rw [hpt_eq] at hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨h0, h1⟩, ⟨⟨hcpos, hmul1⟩, hmul2⟩⟩
    have hhp_lt : (halfPiLo : ℝ) / (S : ℝ) < Real.pi / 2 := by
      have h128 := piLo128_lt_pi
      have hnum : (halfPiLo : ℝ) / (S : ℝ) < (piLo128 : ℝ) / (S2 : ℝ) / 2 := by
        norm_num [halfPiLo, S, S2, piLo128]
      linarith
    have hlo0 : -(Real.pi / 2) < (lo : ℝ) / (S : ℝ) := by
      have h0' : -((halfPiLo : ℝ) / (S : ℝ)) ≤ (lo : ℝ) / (S : ℝ) := by
        rw [← neg_div]
        have h0R : -(halfPiLo : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h0
        exact div_le_div_of_nonneg_right h0R S_pos_real.le
      linarith
    have hlo1 : (lo : ℝ) / (S : ℝ) < Real.pi / 2 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast h1) S_pos_real.le) hhp_lt
    have hpt := sinCosPtFast_contains lo
    rw [hpt_eq] at hpt
    have hcos_pos : 0 < Real.cos ((lo : ℝ) / (S : ℝ)) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hcpos) S_pos_real) hpt.2.1
    have hsc : Real.sin ((lo : ℝ) / (S : ℝ)) ≤ ((y : ℝ) / (S : ℝ)) * Real.cos ((lo : ℝ) / (S : ℝ)) := by
      have h1R : (s.hi : ℝ) * (S : ℝ) ≤ (y : ℝ) * (c.lo : ℝ) := by exact_mod_cast hmul1
      have h2R : (s.hi : ℝ) * (S : ℝ) ≤ (y : ℝ) * (c.hi : ℝ) := by exact_mod_cast hmul2
      have hcos_m := (contains_iff_mul c _).mp hpt.2
      have hsin_m := (contains_iff_mul s _).mp hpt.1
      have hyc : (s.hi : ℝ) * (S : ℝ) ≤ (y : ℝ) * ((S : ℝ) * Real.cos ((lo : ℝ) / (S : ℝ))) := by
        by_cases hy0 : (0 : ℝ) ≤ (y : ℝ)
        · exact h1R.trans (mul_le_mul_of_nonneg_left hcos_m.1 hy0)
        · exact h2R.trans (mul_le_mul_of_nonpos_left hcos_m.2 (le_of_not_ge hy0))
      have hS2 : (0 : ℝ) < (S : ℝ) * (S : ℝ) := mul_pos S_pos_real S_pos_real
      have hstep : Real.sin ((lo : ℝ) / (S : ℝ)) * ((S : ℝ) * (S : ℝ)) ≤
          (y : ℝ) * Real.cos ((lo : ℝ) / (S : ℝ)) * (S : ℝ) := by
        nlinarith [hsin_m.2, hyc, S_pos_real]
      have hdiv := div_le_div_of_nonneg_right hstep hS2.le
      have hL : Real.sin ((lo : ℝ) / (S : ℝ)) * ((S : ℝ) * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) =
          Real.sin ((lo : ℝ) / (S : ℝ)) := mul_div_cancel_right₀ _ hS2.ne'
      have hR : (y : ℝ) * Real.cos ((lo : ℝ) / (S : ℝ)) * (S : ℝ) / ((S : ℝ) * (S : ℝ)) =
          ((y : ℝ) / (S : ℝ)) * Real.cos ((lo : ℝ) / (S : ℝ)) := by field_simp [S_ne_zero_real]
      linarith
    exact (le_arctan_of_sin_le_mul_cos hlo0 hlo1 hcos_pos hsc).trans (arctan_le_arctan hxy)

theorem certAtanHiFast_sound {y hi : Int} {x : ℝ}
    (h : certAtanHiFast y hi = true) (hxy : x ≤ (y : ℝ) / (S : ℝ)) :
    Real.arctan x ≤ (hi : ℝ) / (S : ℝ) := by
  unfold certAtanHiFast at h
  rcases Bool.or_eq_true_iff.mp h with heq | hcond
  · have hhi : hi = halfPiHi := beq_iff_eq.mp heq
    subst hhi
    exact le_of_lt ((Real.arctan_lt_pi_div_two x).trans_le FixedIv.halfPi_contains.2)
  · rcases hpt_eq : sinCosPtFast hi with ⟨s, c⟩
    rw [hpt_eq] at hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨h0, h1⟩, ⟨⟨hcpos, hmul1⟩, hmul2⟩⟩
    have hhp_lt : (halfPiLo : ℝ) / (S : ℝ) < Real.pi / 2 := by
      have h128 := piLo128_lt_pi
      have hnum : (halfPiLo : ℝ) / (S : ℝ) < (piLo128 : ℝ) / (S2 : ℝ) / 2 := by
        norm_num [halfPiLo, S, S2, piLo128]
      linarith
    have hhi0 : -(Real.pi / 2) < (hi : ℝ) / (S : ℝ) := by
      have h0' : -((halfPiLo : ℝ) / (S : ℝ)) ≤ (hi : ℝ) / (S : ℝ) := by
        rw [← neg_div]
        have h0R : -(halfPiLo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h0
        exact div_le_div_of_nonneg_right h0R S_pos_real.le
      linarith
    have hhi1 : (hi : ℝ) / (S : ℝ) < Real.pi / 2 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast h1) S_pos_real.le) hhp_lt
    have hpt := sinCosPtFast_contains hi
    rw [hpt_eq] at hpt
    have hcos_pos : 0 < Real.cos ((hi : ℝ) / (S : ℝ)) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hcpos) S_pos_real) hpt.2.1
    have hsc : ((y : ℝ) / (S : ℝ)) * Real.cos ((hi : ℝ) / (S : ℝ)) ≤ Real.sin ((hi : ℝ) / (S : ℝ)) := by
      have h1R : (y : ℝ) * (c.lo : ℝ) ≤ (s.lo : ℝ) * (S : ℝ) := by exact_mod_cast hmul1
      have h2R : (y : ℝ) * (c.hi : ℝ) ≤ (s.lo : ℝ) * (S : ℝ) := by exact_mod_cast hmul2
      have hcos_m := (contains_iff_mul c _).mp hpt.2
      have hsin_m := (contains_iff_mul s _).mp hpt.1
      have hyc : (y : ℝ) * ((S : ℝ) * Real.cos ((hi : ℝ) / (S : ℝ))) ≤ (s.lo : ℝ) * (S : ℝ) := by
        by_cases hy0 : (0 : ℝ) ≤ (y : ℝ)
        · exact (mul_le_mul_of_nonneg_left hcos_m.2 hy0).trans h2R
        · exact (mul_le_mul_of_nonpos_left hcos_m.1 (le_of_not_ge hy0)).trans h1R
      have hS2 : (0 : ℝ) < (S : ℝ) * (S : ℝ) := mul_pos S_pos_real S_pos_real
      have hstep : (y : ℝ) * Real.cos ((hi : ℝ) / (S : ℝ)) * (S : ℝ) ≤
          Real.sin ((hi : ℝ) / (S : ℝ)) * ((S : ℝ) * (S : ℝ)) := by
        nlinarith [hsin_m.1, hyc, S_pos_real]
      have hdiv := div_le_div_of_nonneg_right hstep hS2.le
      have hL : (y : ℝ) * Real.cos ((hi : ℝ) / (S : ℝ)) * (S : ℝ) / ((S : ℝ) * (S : ℝ)) =
          ((y : ℝ) / (S : ℝ)) * Real.cos ((hi : ℝ) / (S : ℝ)) := by field_simp [S_ne_zero_real]
      have hR : Real.sin ((hi : ℝ) / (S : ℝ)) * ((S : ℝ) * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) =
          Real.sin ((hi : ℝ) / (S : ℝ)) := mul_div_cancel_right₀ _ hS2.ne'
      linarith
    exact (arctan_le_arctan hxy).trans (arctan_le_of_mul_cos_le_sin hhi0 hhi1 hcos_pos hsc)

theorem atanPtRawFast_contains (y : Int) :
    (atanPtRawFast y).Contains (Real.arctan ((y : ℝ) / (S : ℝ))) := by
  unfold atanPtRawFast
  dsimp only
  split_ifs with h
  · rcases Bool.and_eq_true_iff.mp h with ⟨hlo, hhi⟩
    exact ⟨certAtanLoFast_sound hlo le_rfl, certAtanHiFast_sound hhi le_rfl⟩
  · constructor
    · dsimp only
      have hhp : Real.pi / 2 ≤ (halfPiHi : ℝ) / (S : ℝ) := FixedIv.halfPi_contains.2
      have hcast : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by push_cast; ring
      linarith [Real.neg_pi_div_two_lt_arctan ((y : ℝ) / (S : ℝ))]
    · exact le_of_lt ((Real.arctan_lt_pi_div_two _).trans_le FixedIv.halfPi_contains.2)

theorem atanFast_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (atanFast a).Contains (Real.arctan x) := by
  unfold atanFast
  have hord : ¬ (a.hi < a.lo) := by
    have h1 := (contains_iff_mul a x).mp hx
    have : (a.lo : ℝ) ≤ (a.hi : ℝ) := h1.1.trans h1.2
    exact not_lt.mpr (by exact_mod_cast this)
  simp only [hord, ↓reduceIte]
  by_cases heq : (a.lo == a.hi) = true
  · simp only [heq, ↓reduceIte]
    have hEq : a.lo = a.hi := beq_iff_eq.mp heq
    have hx2 := hx.2; rw [← hEq] at hx2
    have hx_eq : x = (a.lo : ℝ) / (S : ℝ) := le_antisymm hx2 hx.1
    rw [hx_eq]; exact atanPtRawFast_contains a.lo
  · rw [Bool.eq_false_iff.mpr heq]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨(atanPtRawFast_contains a.lo).1.trans (arctan_le_arctan hx.1),
      (arctan_le_arctan hx.2).trans (atanPtRawFast_contains a.hi).2⟩

/-- Certified lower bound on `sinc(δ) = sin(δ) / δ` for all `δ ∈ [0, hi / S]`. -/
@[inline] def sincLo (hi : Int) : Int :=
  if hi ≤ 0 then S
  else if hi ≤ piLo then
    match FixedIv.div (sinCosPtFast hi).1 (FixedIv.point hi) with
    | some q => max 0 (min S q.lo)
    | none => 0
  else 0

/-- Certified upper bound on `sinc(δ) = sin(δ) / δ` for all `δ ∈ [lo / S, π]`. -/
@[inline] def sincHi (lo : Int) : Int :=
  if lo ≤ 0 then S
  else if lo ≤ piLo then
    match FixedIv.div (sinCosPtFast lo).1 (FixedIv.point lo) with
    | some q => max 0 (min S q.hi)
    | none => S
  else S

@[inline] def sincIv (dIv : FixedIv) : FixedIv :=
  let lo := sincLo dIv.hi
  let hi := sincHi dIv.lo
  ⟨min lo hi, max lo hi⟩

theorem sincLo_sound {hi : Int} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hhi : d ≤ (hi : ℝ) / (S : ℝ)) :
    (sincLo hi : ℝ) / (S : ℝ) ≤ sincReal d := by
  unfold sincLo
  split_ifs with h0 hpi
  · have hd_eq : d = 0 := le_antisymm
      (hhi.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h0) S_pos_real.le)) hd0
    rw [hd_eq, sincReal]; simp [div_self S_ne_zero_real]
  · cases hdiv : FixedIv.div (sinCosPtFast hi).1 (FixedIv.point hi) with
    | none => simp [sincReal_nonneg hd0 hd1]
    | some q =>
      have hhi_pos : (0 : ℝ) < (hi : ℝ) / (S : ℝ) :=
        div_pos (by exact_mod_cast (lt_of_not_ge h0)) S_pos_real
      have hhi_pi : (hi : ℝ) / (S : ℝ) ≤ Real.pi :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hpi) S_pos_real.le).trans FixedIv.pi_contains.1
      have hq := (FixedIv.div_contains hdiv (sinCosPtFast_contains hi).1 (point_contains hi)).1
      have hq_sinc : (q.lo : ℝ) / (S : ℝ) ≤ sincReal ((hi : ℝ) / (S : ℝ)) := by
        simpa [sincReal, hhi_pos.ne'] using hq.1
      have hmono := sincReal_antitoneOn ⟨hd0, hd1⟩ ⟨hhi_pos.le, hhi_pi⟩ hhi
      have hmax : ((max 0 (min S q.lo) : Int) : ℝ) / (S : ℝ) ≤ sincReal d := by
        rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
        apply max_le
        · simp [sincReal_nonneg hd0 hd1]
        · rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
          exact le_trans (min_le_right _ _) (hq_sinc.trans hmono)
      exact hmax
  · simp [sincReal_nonneg hd0 hd1]

theorem sincHi_sound {lo : Int} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hlo : (lo : ℝ) / (S : ℝ) ≤ d) :
    sincReal d ≤ (sincHi lo : ℝ) / (S : ℝ) := by
  unfold sincHi
  split_ifs with h0 hpi
  · simp [div_self S_ne_zero_real, sincReal_le_one hd0]
  · cases hdiv : FixedIv.div (sinCosPtFast lo).1 (FixedIv.point lo) with
    | none => simp [div_self S_ne_zero_real, sincReal_le_one hd0]
    | some q =>
      have hlo_pos : (0 : ℝ) < (lo : ℝ) / (S : ℝ) :=
        div_pos (by exact_mod_cast (lt_of_not_ge h0)) S_pos_real
      have hlo_pi : (lo : ℝ) / (S : ℝ) ≤ Real.pi :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hpi) S_pos_real.le).trans FixedIv.pi_contains.1
      have hq := (FixedIv.div_contains hdiv (sinCosPtFast_contains lo).1 (point_contains lo)).1
      have hq_sinc : sincReal ((lo : ℝ) / (S : ℝ)) ≤ (q.hi : ℝ) / (S : ℝ) := by
        simpa [sincReal, hlo_pos.ne'] using hq.2
      have hmono := sincReal_antitoneOn ⟨hlo_pos.le, hlo_pi⟩ ⟨hd0, hd1⟩ hlo
      rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
      apply le_max_of_le_right
      rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
      exact le_min (by simp [div_self S_ne_zero_real, sincReal_le_one hd0]) (hmono.trans hq_sinc)
  · simp [div_self S_ne_zero_real, sincReal_le_one hd0]

theorem sincIv_contains {dIv : FixedIv} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hd : dIv.Contains d) :
    (sincIv dIv).Contains (sincReal d) := by
  unfold sincIv
  dsimp only
  have hlo := sincLo_sound hd0 hd1 hd.2
  have hhi := sincHi_sound hd0 hd1 hd.1
  constructor
  · rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
    exact le_trans (min_le_left _ _) hlo
  · rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
    exact hhi.trans (le_max_right _ _)

/-! ### 2B. Guided Worklists, Directed MVT (`mvtAnchor`/`mvtRem`), and Fast `Eq8` -/

/-- Guided B&B leaf step result: certified (`ok`), counterexample (`refute`), or split `b'` on `axis`. -/
inductive StepRes (β : Type) where
  | ok : StepRes β
  | refute : StepRes β
  | split (axis : Nat) (b' : β) : StepRes β

/-- Tail-recursive fuel-bounded worklist checker for 1D guided B&B. -/
def worklist1Aux (step : Box1 → StepRes Box1) : Nat → List (Nat × Box1) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (d, b) :: rest =>
    match step b with
    | .ok => worklist1Aux step fuel rest
    | .refute => false
    | .split _ b' =>
      if d == 0 || b'.x.hi - b'.x.lo ≤ 1 then false
      else
        let (b1, b2) := b'.split
        worklist1Aux step fuel ((d - 1, b1) :: (d - 1, b2) :: rest)

/-- Tail-recursive fuel-bounded worklist checker for 2D guided B&B. -/
def worklist2Aux (step : Box2 → StepRes Box2) : Nat → List (Nat × Box2) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (d, b) :: rest =>
    match step b with
    | .ok => worklist2Aux step fuel rest
    | .refute => false
    | .split ax b' =>
      if d == 0 then false
      else
        let wx := b'.x.hi - b'.x.lo
        let wy := b'.y.hi - b'.y.lo
        if wx ≤ 1 && wy ≤ 1 then false
        else
          let useX := if ax == 0 then wx > 1 else wy ≤ 1
          let (b1, b2) := if useX then
            let (x1, x2) := b'.x.split; (⟨x1, b'.y⟩, ⟨x2, b'.y⟩)
          else
            let (y1, y2) := b'.y.split; (⟨b'.x, y1⟩, ⟨b'.x, y2⟩)
          worklist2Aux step fuel ((d - 1, b1) :: (d - 1, b2) :: rest)

/-- Tail-recursive fuel-bounded worklist checker for 3D guided B&B. -/
def worklist3Aux (step : Box3 → StepRes Box3) : Nat → List (Nat × Box3) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (d, b) :: rest =>
    match step b with
    | .ok => worklist3Aux step fuel rest
    | .refute => false
    | .split ax b' =>
      if d == 0 then false
      else
        let wx := b'.x.hi - b'.x.lo
        let wy := b'.y.hi - b'.y.lo
        let wz := b'.z.hi - b'.z.lo
        if wx ≤ 1 && wy ≤ 1 && wz ≤ 1 then false
        else
          let chosen :=
            if ax == 0 && wx > 1 then 0
            else if ax == 1 && wy > 1 then 1
            else if ax == 2 && wz > 1 then 2
            else if wx ≥ wy && wx ≥ wz then 0
            else if wy ≥ wz then 1
            else 2
          let (b1, b2) :=
            if chosen == 0 then
              let (x1, x2) := b'.x.split; (⟨x1, b'.y, b'.z⟩, ⟨x2, b'.y, b'.z⟩)
            else if chosen == 1 then
              let (y1, y2) := b'.y.split; (⟨b'.x, y1, b'.z⟩, ⟨b'.x, y2, b'.z⟩)
            else
              let (z1, z2) := b'.z.split; (⟨b'.x, b'.y, z1⟩, ⟨b'.x, b'.y, z2⟩)
          worklist3Aux step fuel ((d - 1, b1) :: (d - 1, b2) :: rest)

theorem worklist1Aux_sound {step : Box1 → StepRes Box1} {BoxOk : Box1 → Prop}
    (hok : ∀ b, step b = .ok → BoxOk b)
    (hred : ∀ b ax b', step b = .split ax b' → BoxOk b' → BoxOk b)
    (hsplit : ∀ b, BoxOk b.split.1 → BoxOk b.split.2 → BoxOk b) :
    ∀ fuel items, worklist1Aux step fuel items = true →
      ∀ pair ∈ items, BoxOk pair.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro items h
    cases items with
    | nil => intro p hp; simp at hp
    | cons _ _ => simp [worklist1Aux] at h
  | succ fuel ih =>
    intro items h
    cases items with
    | nil => intro p hp; simp at hp
    | cons head rest =>
      rcases head with ⟨d, b⟩
      unfold worklist1Aux at h
      cases hs : step b with
      | ok =>
        simp only [hs] at h
        intro pair hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hok b hs
        · exact ih rest h pair hmem
      | refute => simp [hs] at h
      | split ax b' =>
        simp only [hs] at h
        by_cases hstop : (d == 0 || b'.x.hi - b'.x.lo ≤ 1) = true
        · rw [hstop] at h; simp at h
        · rw [Bool.eq_false_iff.mpr hstop] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases hsp : b'.split with ⟨b1, b2⟩
          rw [hsp] at h; dsimp only at h
          have hall := ih _ h
          have hb1 : BoxOk b'.split.1 := by rw [hsp]; exact hall (d - 1, b1) (by simp)
          have hb2 : BoxOk b'.split.2 := by rw [hsp]; exact hall (d - 1, b2) (by simp)
          intro pair hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact hred b ax b' hs (hsplit b' hb1 hb2)
          · exact hall pair (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))

theorem worklist2Aux_sound {step : Box2 → StepRes Box2} {BoxOk : Box2 → Prop}
    (hok : ∀ b, step b = .ok → BoxOk b)
    (hred : ∀ b ax b', step b = .split ax b' → BoxOk b' → BoxOk b)
    (hsplitX : ∀ b : Box2, BoxOk ⟨b.x.split.1, b.y⟩ → BoxOk ⟨b.x.split.2, b.y⟩ → BoxOk b)
    (hsplitY : ∀ b : Box2, BoxOk ⟨b.x, b.y.split.1⟩ → BoxOk ⟨b.x, b.y.split.2⟩ → BoxOk b) :
    ∀ fuel items, worklist2Aux step fuel items = true →
      ∀ pair ∈ items, BoxOk pair.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro items h
    cases items with
    | nil => intro p hp; simp at hp
    | cons _ _ => simp [worklist2Aux] at h
  | succ fuel ih =>
    intro items h
    cases items with
    | nil => intro p hp; simp at hp
    | cons head rest =>
      rcases head with ⟨d, b⟩
      unfold worklist2Aux at h
      cases hs : step b with
      | ok =>
        simp only [hs] at h
        intro pair hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hok b hs
        · exact ih rest h pair hmem
      | refute => simp [hs] at h
      | split ax b' =>
        simp only [hs] at h
        by_cases hd0 : (d == 0) = true
        · rw [hd0] at h; simp at h
        · rw [Bool.eq_false_iff.mpr hd0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          by_cases hw : (b'.x.hi - b'.x.lo ≤ 1 && b'.y.hi - b'.y.lo ≤ 1) = true
          · rw [hw] at h; simp at h
          · rw [Bool.eq_false_iff.mpr hw] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            by_cases huse : (if (ax == 0) = true then b'.x.hi - b'.x.lo > 1 else b'.y.hi - b'.y.lo ≤ 1)
            · simp only [huse, ↓reduceIte] at h
              rcases hsp : b'.x.split with ⟨x1, x2⟩
              rw [hsp] at h; dsimp only at h
              have hall := ih _ h
              intro pair hp
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact hred b ax b' hs (hsplitX b'
                  (by rw [hsp]; exact hall (d - 1, ⟨x1, b'.y⟩) (by simp))
                  (by rw [hsp]; exact hall (d - 1, ⟨x2, b'.y⟩) (by simp)))
              · exact hall pair (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
            · simp only [huse, ↓reduceIte] at h
              rcases hsp : b'.y.split with ⟨y1, y2⟩
              rw [hsp] at h; dsimp only at h
              have hall := ih _ h
              intro pair hp
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact hred b ax b' hs (hsplitY b'
                  (by rw [hsp]; exact hall (d - 1, ⟨b'.x, y1⟩) (by simp))
                  (by rw [hsp]; exact hall (d - 1, ⟨b'.x, y2⟩) (by simp)))
              · exact hall pair (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))

theorem worklist3Aux_sound {step : Box3 → StepRes Box3} {BoxOk : Box3 → Prop}
    (hok : ∀ b, step b = .ok → BoxOk b)
    (hred : ∀ b ax b', step b = .split ax b' → BoxOk b' → BoxOk b)
    (hsplitX : ∀ b : Box3, BoxOk ⟨b.x.split.1, b.y, b.z⟩ → BoxOk ⟨b.x.split.2, b.y, b.z⟩ → BoxOk b)
    (hsplitY : ∀ b : Box3, BoxOk ⟨b.x, b.y.split.1, b.z⟩ → BoxOk ⟨b.x, b.y.split.2, b.z⟩ → BoxOk b)
    (hsplitZ : ∀ b : Box3, BoxOk ⟨b.x, b.y, b.z.split.1⟩ → BoxOk ⟨b.x, b.y, b.z.split.2⟩ → BoxOk b) :
    ∀ fuel items, worklist3Aux step fuel items = true →
      ∀ pair ∈ items, BoxOk pair.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro items h
    cases items with
    | nil => intro p hp; simp at hp
    | cons _ _ => simp [worklist3Aux] at h
  | succ fuel ih =>
    intro items h
    cases items with
    | nil => intro p hp; simp at hp
    | cons head rest =>
      rcases head with ⟨d, b⟩
      unfold worklist3Aux at h
      cases hs : step b with
      | ok =>
        simp only [hs] at h
        intro pair hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hok b hs
        · exact ih rest h pair hmem
      | refute => simp [hs] at h
      | split ax b' =>
        simp only [hs] at h
        by_cases hd0 : (d == 0) = true
        · rw [hd0] at h; simp at h
        · rw [Bool.eq_false_iff.mpr hd0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          by_cases hw : (b'.x.hi - b'.x.lo ≤ 1 && b'.y.hi - b'.y.lo ≤ 1 && b'.z.hi - b'.z.lo ≤ 1) = true
          · rw [hw] at h; simp at h
          · rw [Bool.eq_false_iff.mpr hw] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            set chosen : Nat :=
              if ax == 0 && b'.x.hi - b'.x.lo > 1 then 0
              else if ax == 1 && b'.y.hi - b'.y.lo > 1 then 1
              else if ax == 2 && b'.z.hi - b'.z.lo > 1 then 2
              else if b'.x.hi - b'.x.lo ≥ b'.y.hi - b'.y.lo && b'.x.hi - b'.x.lo ≥ b'.z.hi - b'.z.lo then 0
              else if b'.y.hi - b'.y.lo ≥ b'.z.hi - b'.z.lo then 1
              else 2
            by_cases hc0 : (chosen == 0) = true
            · simp only [hc0, ↓reduceIte] at h
              rcases hsp : b'.x.split with ⟨x1, x2⟩
              rw [hsp] at h; dsimp only at h
              have hall := ih _ h
              intro pair hp
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact hred b ax b' hs (hsplitX b'
                  (by rw [hsp]; exact hall (d - 1, ⟨x1, b'.y, b'.z⟩) (by simp))
                  (by rw [hsp]; exact hall (d - 1, ⟨x2, b'.y, b'.z⟩) (by simp)))
              · exact hall pair (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
            · rw [Bool.eq_false_iff.mpr hc0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              by_cases hc1 : (chosen == 1) = true
              · simp only [hc1, ↓reduceIte] at h
                rcases hsp : b'.y.split with ⟨y1, y2⟩
                rw [hsp] at h; dsimp only at h
                have hall := ih _ h
                intro pair hp
                rcases List.mem_cons.mp hp with rfl | hmem
                · exact hred b ax b' hs (hsplitY b'
                    (by rw [hsp]; exact hall (d - 1, ⟨b'.x, y1, b'.z⟩) (by simp))
                    (by rw [hsp]; exact hall (d - 1, ⟨b'.x, y2, b'.z⟩) (by simp)))
                · exact hall pair (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
              · rw [Bool.eq_false_iff.mpr hc1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                rcases hsp : b'.z.split with ⟨z1, z2⟩
                rw [hsp] at h; dsimp only at h
                have hall := ih _ h
                intro pair hp
                rcases List.mem_cons.mp hp with rfl | hmem
                · exact hred b ax b' hs (hsplitZ b'
                    (by rw [hsp]; exact hall (d - 1, ⟨b'.x, b'.y, z1⟩) (by simp))
                    (by rw [hsp]; exact hall (d - 1, ⟨b'.x, b'.y, z2⟩) (by simp)))
                · exact hall pair (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))

/-- Optimal directed-MVT anchor `a ∈ [iv.lo, iv.hi]` given derivative enclosure `g`. -/
@[inline] def mvtAnchor (iv g : FixedIv) : Int :=
  if 0 ≤ g.lo then iv.hi
  else if g.hi ≤ 0 then iv.lo
  else
    let span := g.hi - g.lo
    let a := fdivPos (g.hi * iv.hi - g.lo * iv.lo) span
    max iv.lo (min iv.hi a)

/-- Certified upper bound (scaled by `S`) on `f(x) - f(a/S)` for all `x ∈ iv` with `f' ∈ g`. -/
@[inline] def mvtRem (iv g : FixedIv) (a : Int) : Int :=
  let rHi := if 0 < g.hi && a < iv.hi then cdivS (g.hi * (iv.hi - a)) else 0
  let rLo := if g.lo < 0 && iv.lo < a then cdivS ((-g.lo) * (a - iv.lo)) else 0
  max rHi rLo

theorem mvtAnchor_mem {iv g : FixedIv} (hord : iv.lo ≤ iv.hi) :
    iv.lo ≤ mvtAnchor iv g ∧ mvtAnchor iv g ≤ iv.hi := by
  unfold mvtAnchor
  split_ifs
  · exact ⟨hord, le_rfl⟩
  · exact ⟨le_rfl, hord⟩
  · exact ⟨le_max_left _ _, max_le hord (min_le_left _ _)⟩

theorem mvtRem_nonneg (iv g : FixedIv) (a : Int) : 0 ≤ mvtRem iv g a := by
  unfold mvtRem
  dsimp only
  apply le_max_of_le_left
  split_ifs with h
  · rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
    have h1' : 0 < g.hi := of_decide_eq_true h1
    have h2' : 0 < iv.hi - a := by have := of_decide_eq_true h2; omega
    have hmul : 0 < g.hi * (iv.hi - a) := mul_pos h1' h2'
    have hle := le_cdivS_mul (g.hi * (iv.hi - a))
    nlinarith [S_pos]
  · exact le_rfl

theorem mvtRem_bounds {iv g : FixedIv} {a : Int} (ha : iv.lo ≤ a ∧ a ≤ iv.hi) :
    max 0 ((g.hi : ℝ) / (S : ℝ) * ((iv.hi : ℝ) / (S : ℝ) - (a : ℝ) / (S : ℝ))) ≤
      (mvtRem iv g a : ℝ) / (S : ℝ) ∧
    max 0 (-((g.lo : ℝ) / (S : ℝ)) * ((a : ℝ) / (S : ℝ) - (iv.lo : ℝ) / (S : ℝ))) ≤
      (mvtRem iv g a : ℝ) / (S : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ (mvtRem iv g a : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast mvtRem_nonneg iv g a) S_pos_real.le
  constructor
  · apply max_le hnonneg
    by_cases h : 0 < g.hi ∧ a < iv.hi
    · have hc : (0 < g.hi && a < iv.hi) = true := by simp [h.1, h.2]
      have hle_m : cdivS (g.hi * (iv.hi - a)) ≤ mvtRem iv g a := by
        unfold mvtRem; dsimp only; rw [hc]; exact le_max_left _ _
      have hstep : (g.hi : ℝ) / (S : ℝ) * ((iv.hi : ℝ) / (S : ℝ) - (a : ℝ) / (S : ℝ)) ≤
          (cdivS (g.hi * (iv.hi - a)) : ℝ) / (S : ℝ) := by
        have h1 := real_le_cdivS (g.hi * (iv.hi - a))
        have h2 := div_le_div_of_nonneg_right h1 S_pos_real.le
        have heq : ((g.hi * (iv.hi - a) : Int) : ℝ) / (S : ℝ) / (S : ℝ) =
            (g.hi : ℝ) / (S : ℝ) * ((iv.hi : ℝ) / (S : ℝ) - (a : ℝ) / (S : ℝ)) := by
          push_cast; ring
        linarith
      exact hstep.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle_m) S_pos_real.le)
    · have hnp : (g.hi : ℝ) / (S : ℝ) * ((iv.hi : ℝ) / (S : ℝ) - (a : ℝ) / (S : ℝ)) ≤ 0 := by
        by_cases h1 : 0 < g.hi
        · have h2 : a = iv.hi := by omega
          subst h2; simp
        · have h1R : (g.hi : ℝ) / (S : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_gt h1)) S_pos_real.le
          have h2R : 0 ≤ (iv.hi : ℝ) / (S : ℝ) - (a : ℝ) / (S : ℝ) :=
            sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast ha.2) S_pos_real.le)
          exact mul_nonpos_of_nonpos_of_nonneg h1R h2R
      exact hnp.trans hnonneg
  · apply max_le hnonneg
    by_cases h : g.lo < 0 ∧ iv.lo < a
    · have hc : (g.lo < 0 && iv.lo < a) = true := by simp [h.1, h.2]
      have hle_m : cdivS ((-g.lo) * (a - iv.lo)) ≤ mvtRem iv g a := by
        unfold mvtRem; dsimp only; rw [hc]; exact le_max_right _ _
      have hstep : -((g.lo : ℝ) / (S : ℝ)) * ((a : ℝ) / (S : ℝ) - (iv.lo : ℝ) / (S : ℝ)) ≤
          (cdivS ((-g.lo) * (a - iv.lo)) : ℝ) / (S : ℝ) := by
        have h1 := real_le_cdivS ((-g.lo) * (a - iv.lo))
        have h2 := div_le_div_of_nonneg_right h1 S_pos_real.le
        have heq : (((-g.lo) * (a - iv.lo) : Int) : ℝ) / (S : ℝ) / (S : ℝ) =
            -((g.lo : ℝ) / (S : ℝ)) * ((a : ℝ) / (S : ℝ) - (iv.lo : ℝ) / (S : ℝ)) := by
          push_cast; ring
        linarith
      exact hstep.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle_m) S_pos_real.le)
    · have hnp : -((g.lo : ℝ) / (S : ℝ)) * ((a : ℝ) / (S : ℝ) - (iv.lo : ℝ) / (S : ℝ)) ≤ 0 := by
        by_cases h1 : g.lo < 0
        · have h2 : a = iv.lo := by omega
          subst h2; simp
        · have h1R : -((g.lo : ℝ) / (S : ℝ)) ≤ 0 := by
            have : (0 : ℝ) ≤ (g.lo : ℝ) / (S : ℝ) :=
              div_nonneg (by exact_mod_cast (le_of_not_gt h1)) S_pos_real.le
            linarith
          have h2R : 0 ≤ (a : ℝ) / (S : ℝ) - (iv.lo : ℝ) / (S : ℝ) :=
            sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast ha.1) S_pos_real.le)
          exact mul_nonpos_of_nonpos_of_nonneg h1R h2R
      exact hnp.trans hnonneg

theorem mvtRem_bounds_mul {iv g : FixedIv} {a : Int} (ha : iv.lo ≤ a ∧ a ≤ iv.hi) :
    max (max 0 ((g.hi : ℝ) / (S : ℝ)) * ((iv.hi : ℝ) / (S : ℝ) - (a : ℝ) / (S : ℝ)))
        (max 0 (-((g.lo : ℝ) / (S : ℝ))) * ((a : ℝ) / (S : ℝ) - (iv.lo : ℝ) / (S : ℝ))) ≤
      (mvtRem iv g a : ℝ) / (S : ℝ) := by
  have hb := mvtRem_bounds (g := g) ha
  have h1 : 0 ≤ (iv.hi : ℝ) / (S : ℝ) - (a : ℝ) / (S : ℝ) :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast ha.2) S_pos_real.le)
  have h2 : 0 ≤ (a : ℝ) / (S : ℝ) - (iv.lo : ℝ) / (S : ℝ) :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast ha.1) S_pos_real.le)
  rw [max_mul_of_nonneg _ _ h1, zero_mul, max_mul_of_nonneg _ _ h2, zero_mul]
  exact max_le hb.1 hb.2

theorem mvtRem_zero_hi_le_zero {iv g : FixedIv} {a : Int}
    (hrem : mvtRem iv g a = 0) (ha : a < iv.hi) : g.hi ≤ 0 := by
  by_contra h
  have hg : 0 < g.hi := lt_of_not_ge h
  have hc : (0 < g.hi && a < iv.hi) = true := by simp [hg, ha]
  have hle : cdivS (g.hi * (iv.hi - a)) ≤ mvtRem iv g a := by
    unfold mvtRem; dsimp only; rw [hc]; exact le_max_left _ _
  have hpos : 0 < g.hi * (iv.hi - a) := mul_pos hg (by omega)
  have hcm := le_cdivS_mul (g.hi * (iv.hi - a))
  rw [hrem] at hle
  nlinarith [S_pos]

theorem mvtRem_zero_lo_ge_zero {iv g : FixedIv} {a : Int}
    (hrem : mvtRem iv g a = 0) (ha : iv.lo < a) : 0 ≤ g.lo := by
  by_contra h
  have hg : g.lo < 0 := lt_of_not_ge h
  have hc : (g.lo < 0 && iv.lo < a) = true := by simp [hg, ha]
  have hle : cdivS ((-g.lo) * (a - iv.lo)) ≤ mvtRem iv g a := by
    unfold mvtRem; dsimp only; rw [hc]; exact le_max_right _ _
  have hpos : 0 < (-g.lo) * (a - iv.lo) := mul_pos (by omega) (by omega)
  have hcm := le_cdivS_mul ((-g.lo) * (a - iv.lo))
  rw [hrem] at hle
  nlinarith [S_pos]

/-- Fast Eq. (8) single-slice checker using `sinCosPtFast` / `sinFast` / `mulFast` / `sqFast`. -/
def checkEq8SliceFast (aIv b0Iv cIv : FixedIv) (seg : Box1) : Bool :=
  if seg.x.hi < seg.x.lo then true
  else
    let halfSeg := FixedIv.divPosInt seg.x 2
    let sHalf := sinFast halfSeg
    let s2Lo := (sqFast sHalf).lo
    if s2Lo < cIv.hi then false
    else
      let xm := seg.x.midpoint
      let hw := seg.x.halfWidth
      let (sm, cm) := sinCosPtFast xm
      let fm := FixedIv.divPosInt (FixedIv.sub FixedIv.one cm) 2
      let slope := FixedIv.divPosInt sm 2
      let h2over4 := FixedIv.divPosInt (sqFast (FixedIv.point hw)) 4
      let dx0 := FixedIv.point (seg.x.lo - xm)
      let dx1 := FixedIv.point (seg.x.hi - xm)
      let lhs0 := FixedIv.add (mulFast aIv (FixedIv.point seg.x.lo)) b0Iv
      let lhs1 := FixedIv.add (mulFast aIv (FixedIv.point seg.x.hi)) b0Iv
      let rhs0 := FixedIv.sub (FixedIv.add fm (mulFast slope dx0)) h2over4
      let rhs1 := FixedIv.sub (FixedIv.add fm (mulFast slope dx1)) h2over4
      lhs0.hi ≤ rhs0.lo && lhs1.hi ≤ rhs1.lo

@[noinline] def checkEq8IntervalFast (aIv b0Iv cIv : FixedIv) (depth : Nat) (seg : Box1) : Bool :=
  autoCheck1 (checkEq8SliceFast aIv b0Iv cIv) depth seg

theorem checkEq8SliceFast_sound {aIv b0Iv cIv : FixedIv} {A B0 c : ℝ}
    (hA : aIv.Contains A) (hB0 : b0Iv.Contains B0) (hc : cIv.Contains c)
    (seg : Box1) (h : checkEq8SliceFast aIv b0Iv cIv seg = true)
    {d : ℝ} (hd : seg.Contains d) :
    A * d + B0 ≤ sinHalfSq d ∧ c ≤ sinHalfSq d := by
  unfold checkEq8SliceFast at h
  have hord : seg.x.lo ≤ seg.x.hi := by
    have h1 := (contains_iff_mul seg.x d).mp hd
    exact_mod_cast (h1.1.trans h1.2)
  have hnot_bad : ¬ (seg.x.hi < seg.x.lo) := not_lt.mpr hord
  simp only [hnot_bad, ↓reduceIte] at h
  by_cases hs2 : (sqFast (sinFast (FixedIv.divPosInt seg.x 2))).lo < cIv.hi
  · simp [hs2] at h
  · simp only [hs2, ↓reduceIte] at h
    have hs2_ge : cIv.hi ≤ (sqFast (sinFast (FixedIv.divPosInt seg.x 2))).lo := le_of_not_gt hs2
    have hsin2_c : (sqFast (sinFast (FixedIv.divPosInt seg.x 2))).Contains (sinHalfSq d) := by
      unfold sinHalfSq
      exact sqFast_contains (sinFast_contains (divPosInt_contains (by norm_num) hd))
    have hc_le : c ≤ sinHalfSq d :=
      hc.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hs2_ge) S_pos_real.le).trans hsin2_c.1)
    rcases Bool.and_eq_true_iff.mp h with ⟨he0, he1⟩
    set xm := seg.x.midpoint
    set hw := seg.x.halfWidth
    set x0 : ℝ := (seg.x.lo : ℝ) / (S : ℝ)
    set x1 : ℝ := (seg.x.hi : ℝ) / (S : ℝ)
    set xmR : ℝ := (xm : ℝ) / (S : ℝ)
    set hwR : ℝ := (hw : ℝ) / (S : ℝ)
    have hpt := sinCosPtFast_contains xm
    have hfm_c := divPosInt_contains (by norm_num : (0 : Int) < 2) (sub_contains one_contains hpt.2)
    have hsl_c := divPosInt_contains (by norm_num : (0 : Int) < 2) hpt.1
    have hhw_c := divPosInt_contains (by norm_num : (0 : Int) < 4) (sqFast_contains (point_contains hw))
    have hdx0_c : (FixedIv.point (seg.x.lo - xm)).Contains (x0 - xmR) := by
      have : ((seg.x.lo - xm : Int) : ℝ) / (S : ℝ) = x0 - xmR := by push_cast; ring
      rw [← this]; exact point_contains _
    have hdx1_c : (FixedIv.point (seg.x.hi - xm)).Contains (x1 - xmR) := by
      have : ((seg.x.hi - xm : Int) : ℝ) / (S : ℝ) = x1 - xmR := by push_cast; ring
      rw [← this]; exact point_contains _
    have hlhs0 := add_contains (mulFast_contains hA (point_contains seg.x.lo)) hB0
    have hlhs1 := add_contains (mulFast_contains hA (point_contains seg.x.hi)) hB0
    have hrhs0 := sub_contains (add_contains hfm_c (mulFast_contains hsl_c hdx0_c)) hhw_c
    have hrhs1 := sub_contains (add_contains hfm_c (mulFast_contains hsl_c hdx1_c)) hhw_c
    have he0R : A * x0 + B0 ≤ (1 - Real.cos xmR) / 2 + (Real.sin xmR / 2) * (x0 - xmR) - hwR ^ 2 / 4 := by
      have hle : ((FixedIv.add (mulFast aIv (FixedIv.point seg.x.lo)) b0Iv).hi : ℝ) / (S : ℝ) ≤
          ((FixedIv.sub (FixedIv.add (FixedIv.divPosInt (FixedIv.sub FixedIv.one (sinCosPtFast xm).2) 2)
            (mulFast (FixedIv.divPosInt (sinCosPtFast xm).1 2) (FixedIv.point (seg.x.lo - xm))))
            (FixedIv.divPosInt (sqFast (FixedIv.point hw)) 4)).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true he0) S_pos_real.le
      exact hlhs0.2.trans (hle.trans hrhs0.1)
    have he1R : A * x1 + B0 ≤ (1 - Real.cos xmR) / 2 + (Real.sin xmR / 2) * (x1 - xmR) - hwR ^ 2 / 4 := by
      have hle : ((FixedIv.add (mulFast aIv (FixedIv.point seg.x.hi)) b0Iv).hi : ℝ) / (S : ℝ) ≤
          ((FixedIv.sub (FixedIv.add (FixedIv.divPosInt (FixedIv.sub FixedIv.one (sinCosPtFast xm).2) 2)
            (mulFast (FixedIv.divPosInt (sinCosPtFast xm).1 2) (FixedIv.point (seg.x.hi - xm))))
            (FixedIv.divPosInt (sqFast (FixedIv.point hw)) 4)).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true he1) S_pos_real.le
      exact hlhs1.2.trans (hle.trans hrhs1.1)
    have hxm_x0 : |x0 - xmR| ≤ hwR := by
      simpa [x0, xmR, hwR, xm, hw] using abs_sub_midpoint_le (a := seg.x) ⟨le_rfl,
        div_le_div_of_nonneg_right (by exact_mod_cast hord) S_pos_real.le⟩
    have hxm_x1 : |x1 - xmR| ≤ hwR := by
      simpa [x1, xmR, hwR, xm, hw] using abs_sub_midpoint_le (a := seg.x)
        ⟨div_le_div_of_nonneg_right (by exact_mod_cast hord) S_pos_real.le, le_rfl⟩
    have hx01 : x0 ≤ x1 := div_le_div_of_nonneg_right (by exact_mod_cast hord) S_pos_real.le
    have hxm_mem : x0 ≤ xmR ∧ xmR ≤ x1 := midpoint_contains hord
    exact ⟨sinHalfSq_affine_minorant hx01 hxm_mem ⟨hxm_x0, hxm_x1⟩ he0R he1R hd.1 hd.2, hc_le⟩

/-- **Master Fast `Eq8` Soundness Theorem** (query class `Eq8`). -/
theorem fastCheckEq8_sound {aIv b0Iv cIv : FixedIv} {A B0 c : ℝ}
    (hA : aIv.Contains A) (hB0 : b0Iv.Contains B0) (hc : cIv.Contains c)
    {depth : Nat} {seg : Box1}
    (h : checkEq8IntervalFast aIv b0Iv cIv depth seg = true)
    {d : ℝ} (hd : seg.Contains d) :
    A * d + B0 ≤ sinHalfSq d ∧ c ≤ sinHalfSq d :=
  autoCheck1_sound (P := fun x => A * x + B0 ≤ sinHalfSq x ∧ c ≤ sinHalfSq x)
    (fun _b hleaf _x hx => checkEq8SliceFast_sound hA hB0 hc _ hleaf hx)
    depth seg h d hd

/-- Fast quadratic maximum upper bound on `ρ ∈ [0, 1]` using `mulFast`/`sqFast`. -/
def quadMax01UpperIvFast (aIv bIv : FixedIv) : Int :=
  let v0 : Int := 0
  let v1 : Int := (FixedIv.add aIv bIv).hi
  let base := max v0 v1
  let needInt := aIv.lo < 0 && 0 < bIv.hi && (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0
  if !needInt then
    base
  else
    let algCap := min (-aIv.lo) (cdivPos bIv.hi 2)
    let intHi :=
      if aIv.hi < 0 then
        match FixedIv.div (sqFast bIv) (FixedIv.scaleInt (-4) aIv) with
        | some q => min algCap q.hi
        | none => algCap
      else
        algCap
    max base intHi

theorem quadMax01UpperIvFast_sound {aIv bIv : FixedIv} {a b ρ : ℝ}
    (ha : aIv.Contains a) (hb : bIv.Contains b) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    a * ρ ^ 2 + b * ρ ≤ (quadMax01UpperIvFast aIv bIv : ℝ) / (S : ℝ) := by
  have hle_max := quad_le_quadMax01 (a := a) (b := b) hρ0 hρ1
  unfold quadMax01UpperIvFast
  dsimp only
  have hv0 : (0 : ℝ) ≤ ((max (0 : Int) (FixedIv.add aIv bIv).hi : Int) : ℝ) / (S : ℝ) := by
    rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]; simp
  have hv1 : a + b ≤ ((max (0 : Int) (FixedIv.add aIv bIv).hi : Int) : ℝ) / (S : ℝ) := by
    rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
    exact (add_contains ha hb).2.trans (le_max_right _ _)
  have hbase : max 0 (a + b) ≤ ((max (0 : Int) (FixedIv.add aIv bIv).hi : Int) : ℝ) / (S : ℝ) :=
    max_le hv0 hv1
  unfold quadMax01 at hle_max
  by_cases hstrict : a < 0 ∧ 0 < b ∧ b + 2 * a < 0
  · rcases hstrict with ⟨ha_lt, hb_pos, hba_lt⟩
    have hcond : a < 0 ∧ 0 ≤ b ∧ b + 2 * a ≤ 0 := ⟨ha_lt, hb_pos.le, hba_lt.le⟩
    simp only [hcond, and_self, ↓reduceIte] at hle_max
    have ha_lo : aIv.lo < 0 := by
      have : (aIv.lo : ℝ) < 0 := by linarith [(div_lt_iff₀ S_pos_real).mp (lt_of_le_of_lt ha.1 ha_lt)]
      exact_mod_cast this
    have hb_hi : 0 < bIv.hi := by
      have : (0 : ℝ) < (bIv.hi : ℝ) := by linarith [(lt_div_iff₀ S_pos_real).mp (lt_of_lt_of_le hb_pos hb.2)]
      exact_mod_cast this
    have hba_lo : (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0 := by
      have hba_c := add_contains hb (by simpa using scaleInt_contains 2 ha)
      have : ((FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo : ℝ) < 0 := by
        linarith [(div_lt_iff₀ S_pos_real).mp (lt_of_le_of_lt hba_c.1 hba_lt)]
      exact_mod_cast this
    have hneed : (aIv.lo < 0 && 0 < bIv.hi && (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0) = true := by
      simp [ha_lo, hb_hi, hba_lo]
    simp only [hneed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hv_bnds := quad_vertex_le_bounds ha_lt hb_pos.le hba_lt.le
    have halg1 : -a ≤ ((-(aIv.lo) : Int) : ℝ) / (S : ℝ) := by
      rw [Int.cast_neg, neg_div]; linarith [ha.1]
    have halg2 : b / 2 ≤ (cdivPos bIv.hi 2 : ℝ) / (S : ℝ) := by
      have hc2 : (bIv.hi : ℝ) / 2 ≤ (cdivPos bIv.hi 2 : ℝ) := by
        simpa using real_le_cdivPos bIv.hi 2 (by norm_num)
      have hc2' := div_le_div_of_nonneg_right hc2 S_pos_real.le
      have hb2 := div_le_div_of_nonneg_right hb.2 (by norm_num : (0 : ℝ) ≤ 2)
      have hcomm : (bIv.hi : ℝ) / (S : ℝ) / 2 = (bIv.hi : ℝ) / 2 / (S : ℝ) := by ring
      linarith
    have halg_le : -(b ^ 2) / (4 * a) ≤ ((min (-aIv.lo) (cdivPos bIv.hi 2) : Int) : ℝ) / (S : ℝ) := by
      rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
      exact le_min (hv_bnds.1.trans halg1) (hv_bnds.2.trans halg2)
    have hint_le : -(b ^ 2) / (4 * a) ≤
        ((if aIv.hi < 0 then
            match FixedIv.div (sqFast bIv) (FixedIv.scaleInt (-4) aIv) with
            | some q => min (min (-aIv.lo) (cdivPos bIv.hi 2)) q.hi
            | none => min (-aIv.lo) (cdivPos bIv.hi 2)
          else min (-aIv.lo) (cdivPos bIv.hi 2) : Int) : ℝ) / (S : ℝ) := by
      split_ifs with hahi
      · cases hdiv : FixedIv.div (sqFast bIv) (FixedIv.scaleInt (-4) aIv) with
        | none => exact halg_le
        | some q =>
          have hq := (div_contains hdiv (sqFast_contains hb) (by simpa using scaleInt_contains (-4) ha)).1
          have hq' : -(b ^ 2) / (4 * a) ≤ (q.hi : ℝ) / (S : ℝ) := by
            convert hq.2 using 1; ring
          rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
          exact le_min halg_le hq'
      · exact halg_le
    rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
    exact hle_max.trans (max_le (hv0.trans (le_max_left _ _))
      (max_le (hv1.trans (le_max_left _ _)) (hint_le.trans (le_max_right _ _))))
  · have hmax01 : a * ρ ^ 2 + b * ρ ≤ max 0 (a + b) := by
      by_cases hcond : a < 0 ∧ 0 ≤ b ∧ b + 2 * a ≤ 0
      · rcases hcond with ⟨ha_lt, hb_nn, hba_le⟩
        simp only [ha_lt, hb_nn, hba_le, and_self, ↓reduceIte] at hle_max
        have hbe : b = 0 ∨ b + 2 * a = 0 := by
          by_contra hne
          rcases not_or.mp hne with ⟨h1, h2⟩
          exact hstrict ⟨ha_lt, lt_of_le_of_ne hb_nn (Ne.symm h1), lt_of_le_of_ne hba_le h2⟩
        rcases hbe with rfl | hba0
        · simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div] at hle_max
          exact hle_max.trans (max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_left _ _)))
        · have hveq : -(b ^ 2) / (4 * a) = a + b := by
            have : b = -2 * a := by linarith
            rw [this]; field_simp [ha_lt.ne]; ring
          rw [hveq] at hle_max
          exact hle_max.trans (max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_right _ _)))
      · simp only [hcond, ↓reduceIte] at hle_max
        exact hle_max.trans (max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_left _ _)))
    by_cases hneed : (aIv.lo < 0 && 0 < bIv.hi && (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0) = true
    · simp only [hneed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hmax01.trans (hbase.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) S_pos_real.le))
    · simp only [hneed, Bool.not_false, ↓reduceIte]
      exact hmax01.trans hbase

/-! ### 2C. Fast `S64` Face Engine (`H_face`) & Soundness -/

structure FastFaceIv where
  p0 : FixedIv
  p1 : FixedIv
  p2 : FixedIv
  dp0 : FixedIv
  dp1 : FixedIv
  p2Pi : FixedIv
  l0 : FixedIv
  l1 : FixedIv
  l2 : FixedIv
  m0 : FixedIv
  m1 : FixedIv
  m2 : FixedIv
  ordered : Bool
  noInt : Bool
  cMaxHi : Int

/-- Rotate `(0, 1, 2)` when `!ordered` so `p2 = max(p0, p1, p2)`, putting `p_max` at `(0, 0, π)`. -/
def canonicalizeFaceSpec (sp : FaceSpec) : FaceSpec :=
  if sp.ordered then sp
  else if ratLe sp.p0 sp.p2 && ratLe sp.p1 sp.p2 then sp
  else if ratLe sp.p1 sp.p0 then
    { p0 := sp.p1, p1 := sp.p2, p2 := sp.p0
      l0 := sp.l1, l1 := sp.l2, l2 := sp.l0
      m0 := sp.m1, m1 := sp.m2, m2 := sp.m0, ordered := false }
  else
    { p0 := sp.p2, p1 := sp.p0, p2 := sp.p1
      l0 := sp.l2, l1 := sp.l0, l2 := sp.l1
      m0 := sp.m2, m1 := sp.m0, m2 := sp.m1, ordered := false }

def toFastFaceIv (sp0 : FaceSpec) : FastFaceIv :=
  let sp := canonicalizeFaceSpec sp0
  let p0Iv := FixedIv.ofRat sp.p0
  let p1Iv := FixedIv.ofRat sp.p1
  let p2Iv := FixedIv.ofRat sp.p2
  let p2Pi := mulRatPi sp.p2
  let cMaxHi :=
    if sp.ordered then
      let p12 := mkRat (sp.p1.num * Int.ofNat sp.p2.den + sp.p2.num * Int.ofNat sp.p1.den)
        (2 * sp.p1.den * sp.p2.den)
      let p012 := mkRat
        (sp.p0.num * Int.ofNat (sp.p1.den * sp.p2.den) +
         sp.p1.num * Int.ofNat (sp.p0.den * sp.p2.den) +
         sp.p2.num * Int.ofNat (sp.p0.den * sp.p1.den))
        (3 * sp.p0.den * sp.p1.den * sp.p2.den)
      max p2Pi.hi (max (mulRatPi p12).hi (mulRatPi p012).hi)
    else
      p2Pi.hi
  { p0 := p0Iv, p1 := p1Iv, p2 := p2Iv
    dp0 := FixedIv.ofRat (sp.p0 - sp.p2)
    dp1 := FixedIv.ofRat (sp.p1 - sp.p2)
    p2Pi := p2Pi
    l0 := FixedIv.ofRat sp.l0, l1 := FixedIv.ofRat sp.l1, l2 := FixedIv.ofRat sp.l2
    m0 := FixedIv.ofRat sp.m0, m1 := FixedIv.ofRat sp.m1, m2 := FixedIv.ofRat sp.m2
    ordered := sp.ordered
    noInt := sp.m0.num ≤ 0 && sp.m1.num ≤ 0 && sp.m2.num ≤ 0
    cMaxHi := cMaxHi }

theorem canonicalizeFaceSpec_sound (sp : FaceSpec) {ρ t0 t1 t2 : ℝ}
    (hdom : FaceDomain sp.ordered ρ t0 t1 t2) :
    ∃ t0' t1' t2' : ℝ,
      FaceDomain (canonicalizeFaceSpec sp).ordered ρ t0' t1' t2' ∧
      faceObj (canonicalizeFaceSpec sp) ρ t0' t1' t2' = faceObj sp ρ t0 t1 t2 ∧
      ((canonicalizeFaceSpec sp).ordered = false →
        ((canonicalizeFaceSpec sp).p0 : ℝ) ≤ ((canonicalizeFaceSpec sp).p2 : ℝ) ∧
        ((canonicalizeFaceSpec sp).p1 : ℝ) ≤ ((canonicalizeFaceSpec sp).p2 : ℝ)) := by
  unfold canonicalizeFaceSpec
  split_ifs with hord h2 h0
  · exact ⟨t0, t1, t2, hdom, rfl, fun h => by simp [hord] at h⟩
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨h02, h12⟩
    exact ⟨t0, t1, t2, hdom, rfl, fun _ => ⟨(ratLe_iff _ _).mp h02, (ratLe_iff _ _).mp h12⟩⟩
  · have h10 : (sp.p1 : ℝ) ≤ (sp.p0 : ℝ) := (ratLe_iff _ _).mp h0
    have h20 : (sp.p2 : ℝ) ≤ (sp.p0 : ℝ) := by
      by_contra hlt
      have h02 : (sp.p0 : ℝ) ≤ (sp.p2 : ℝ) := le_of_lt (lt_of_not_ge hlt)
      have h12 : (sp.p1 : ℝ) ≤ (sp.p2 : ℝ) := h10.trans h02
      have : (ratLe sp.p0 sp.p2 && ratLe sp.p1 sp.p2) = true := by
        simp [(ratLe_iff _ _).mpr h02, (ratLe_iff _ _).mpr h12]
      exact h2 this
    rcases hdom with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, _⟩
    refine ⟨t1, t2, t0, ⟨hρ0, hρ1, ht1, ht2, ht0, by linarith, fun h => by simp at h⟩, ?_,
      fun _ => ⟨h10, h20⟩⟩
    unfold faceObj faceLinC faceQuadA faceQuadB; ring
  · have h01 : (sp.p0 : ℝ) ≤ (sp.p1 : ℝ) :=
      le_of_not_ge (fun h => h0 ((ratLe_iff _ _).mpr h))
    have h21 : (sp.p2 : ℝ) ≤ (sp.p1 : ℝ) := by
      by_contra hlt
      have h12 : (sp.p1 : ℝ) ≤ (sp.p2 : ℝ) := le_of_lt (lt_of_not_ge hlt)
      have h02 : (sp.p0 : ℝ) ≤ (sp.p2 : ℝ) := h01.trans h12
      have : (ratLe sp.p0 sp.p2 && ratLe sp.p1 sp.p2) = true := by
        simp [(ratLe_iff _ _).mpr h02, (ratLe_iff _ _).mpr h12]
      exact h2 this
    rcases hdom with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, _⟩
    refine ⟨t2, t0, t1, ⟨hρ0, hρ1, ht2, ht0, ht1, by linarith, fun h => by simp at h⟩, ?_,
      fun _ => ⟨h21, h01⟩⟩
    unfold faceObj faceLinC faceQuadA faceQuadB; ring

theorem face_p2Pi_le_cMaxHi (sp0 : FaceSpec) :
    ((canonicalizeFaceSpec sp0).p2 : ℝ) * Real.pi ≤ ((toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) := by
  unfold toFastFaceIv
  set sp := canonicalizeFaceSpec sp0
  have hp2 := (mulRatPi_contains sp.p2).2
  dsimp only
  split_ifs
  · exact hp2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) S_pos_real.le)
  · exact hp2

theorem face_c_le_cMaxHi (sp0 : FaceSpec) {ρ t0 t1 t2 : ℝ}
    (hdom : FaceDomain (canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hcan : (canonicalizeFaceSpec sp0).ordered = false →
      ((canonicalizeFaceSpec sp0).p0 : ℝ) ≤ ((canonicalizeFaceSpec sp0).p2 : ℝ) ∧
      ((canonicalizeFaceSpec sp0).p1 : ℝ) ≤ ((canonicalizeFaceSpec sp0).p2 : ℝ)) :
    faceLinC (canonicalizeFaceSpec sp0) t0 t1 t2 ≤ ((toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) := by
  set sp := canonicalizeFaceSpec sp0
  rcases hdom with ⟨_, _, ht0, ht1, ht2, hsum, hord⟩
  unfold toFastFaceIv
  dsimp only
  by_cases ho : sp.ordered = true
  · have ho' : (canonicalizeFaceSpec sp0).ordered = true := ho
    simp only [ho', ↓reduceIte]
    have hord' := hord ho
    have hcm := face_cMax_ordered sp ht0 hord'.1 hord'.2 hsum
    have h2 : (sp.p2 : ℝ) * Real.pi ≤ ((mulRatPi sp.p2).hi : ℝ) / (S : ℝ) := (mulRatPi_contains sp.p2).2
    set p12 : Rat := mkRat (sp.p1.num * Int.ofNat sp.p2.den + sp.p2.num * Int.ofNat sp.p1.den)
      (2 * sp.p1.den * sp.p2.den)
    set p012 : Rat := mkRat
      (sp.p0.num * Int.ofNat (sp.p1.den * sp.p2.den) +
       sp.p1.num * Int.ofNat (sp.p0.den * sp.p2.den) +
       sp.p2.num * Int.ofNat (sp.p0.den * sp.p1.den))
      (3 * sp.p0.den * sp.p1.den * sp.p2.den)
    have hp12_eq : (p12 : ℝ) = ((sp.p1 : ℝ) + (sp.p2 : ℝ)) / 2 := by
      have hd1 : (sp.p1.den : ℝ) ≠ 0 := by exact_mod_cast sp.p1.den_pos.ne'
      have hd2 : (sp.p2.den : ℝ) ≠ 0 := by exact_mod_cast sp.p2.den_pos.ne'
      dsimp only [p12]
      rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
          Rat.cast_def sp.p1, Rat.cast_def sp.p2]
      simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hd1, hd2]
    have hp012_eq : (p012 : ℝ) = ((sp.p0 : ℝ) + (sp.p1 : ℝ) + (sp.p2 : ℝ)) / 3 := by
      have hd0 : (sp.p0.den : ℝ) ≠ 0 := by exact_mod_cast sp.p0.den_pos.ne'
      have hd1 : (sp.p1.den : ℝ) ≠ 0 := by exact_mod_cast sp.p1.den_pos.ne'
      have hd2 : (sp.p2.den : ℝ) ≠ 0 := by exact_mod_cast sp.p2.den_pos.ne'
      dsimp only [p012]
      rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
          Rat.cast_def sp.p0, Rat.cast_def sp.p1, Rat.cast_def sp.p2]
      simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hd0, hd1, hd2]
    have h12 : ((sp.p1 : ℝ) + (sp.p2 : ℝ)) / 2 * Real.pi ≤ ((mulRatPi p12).hi : ℝ) / (S : ℝ) := by
      rw [← hp12_eq]; exact (mulRatPi_contains p12).2
    have h012 : ((sp.p0 : ℝ) + (sp.p1 : ℝ) + (sp.p2 : ℝ)) / 3 * Real.pi ≤
        ((mulRatPi p012).hi : ℝ) / (S : ℝ) := by
      rw [← hp012_eq]; exact (mulRatPi_contains p012).2
    have hfin : max ((sp.p2 : ℝ) * Real.pi)
        (max (((sp.p1 : ℝ) + (sp.p2 : ℝ)) / 2 * Real.pi)
             (((sp.p0 : ℝ) + (sp.p1 : ℝ) + (sp.p2 : ℝ)) / 3 * Real.pi)) ≤
        ((max (mulRatPi sp.p2).hi (max (mulRatPi p12).hi (mulRatPi p012).hi) : Int) : ℝ) / (S : ℝ) := by
      rw [Int.cast_max, Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le,
          max_div_of_nonneg _ _ S_pos_real.le]
      exact max_le_max h2 (max_le_max h12 h012)
    simpa only [faceLinC] using hcm.trans hfin
  · have hof : sp.ordered = false := Bool.eq_false_iff.mpr ho
    have hof' : (canonicalizeFaceSpec sp0).ordered = false := hof
    simp only [hof', Bool.false_eq_true, ↓reduceIte]
    rcases hcan hof with ⟨h02, h12⟩
    have hcm := face_cMax_unordered sp ht0 ht1 ht2 hsum h02 h12
    simpa only [faceLinC] using hcm.trans (mulRatPi_contains sp.p2).2

/-- Precomputed trig data for a single 2D coarse triangle-mesh cell (`S64`). -/
structure FaceCell where
  box : Box2
  s0 : FixedIv
  s1 : FixedIv
  s2 : FixedIv
  s0sq : FixedIv
  s1sq : FixedIv
  s2sq : FixedIv
  area2 : FixedIv
  s2f : FixedIv
  s2fsq : FixedIv
  area2f : FixedIv
  c2_0 : FixedIv
  s2_0 : FixedIv
  c1_0 : FixedIv
  c2_1 : FixedIv
  s2_1 : FixedIv
  c1_1 : FixedIv
  c2_2 : FixedIv
  s2_2 : FixedIv
  c1_2 : FixedIv

def mkFaceCell (b : Box2) : FaceCell :=
  let t2Full := FixedIv.sub FixedIv.pi (FixedIv.add b.x b.y)
  let t2Iv := FixedIv.clamp t2Full 0 piHi
  let (s0Raw, c1_0) := sinCosIvFast b.x
  let (s1Raw, c1_1) := sinCosIvFast b.y
  let s0 := FixedIv.clampNonneg s0Raw
  let s1 := FixedIv.clampNonneg s1Raw
  let s2 := FixedIv.clampNonneg (sinFast t2Iv)
  let (s2f, c1_2) := sinCosIvFast t2Full
  let (s2_0, c2_0) := sinCosIvFast (FixedIv.scaleInt 2 b.x)
  let (s2_1, c2_1) := sinCosIvFast (FixedIv.scaleInt 2 b.y)
  let (s2_2, c2_2) := sinCosIvFast (FixedIv.scaleInt 2 t2Full)
  let s0sq := sqFast s0
  let s1sq := sqFast s1
  let s2sq := sqFast s2
  let s2fsq := sqFast s2f
  let area2 := FixedIv.scaleInt 2 (mulFast (mulFast s0 s1) s2)
  let area2f := FixedIv.scaleInt 2 (mulFast (mulFast s0 s1) s2f)
  { box := b, s0, s1, s2, s0sq, s1sq, s2sq, area2, s2f, s2fsq, area2f
    c2_0, s2_0, c1_0, c2_1, s2_1, c1_1, c2_2, s2_2, c1_2 }

theorem mkFaceCell_box (b : Box2) : (mkFaceCell b).box = b := rfl

def piGrid8 : Int := piHi + (8 - piHi % 8)

def buildFaceGridRow (n i : Nat) : Nat → Array FaceCell → Array FaceCell
  | 0, acc => acc
  | rem + 1, acc =>
    let j := n - rem - 1
    if i + j < n then
      let step := fdivPos piGrid8 (Int.ofNat n)
      let x0 := Int.ofNat i * step
      let x1 := min piHi (Int.ofNat (i + 1) * step)
      let y0 := Int.ofNat j * step
      let y1 := min piHi (Int.ofNat (j + 1) * step)
      let x1' := min x1 (piHi - y0)
      let y1' := min y1 (piHi - x0)
      let acc' := if x0 ≤ x1' && y0 ≤ y1' then acc.push (mkFaceCell ⟨⟨x0, x1'⟩, ⟨y0, y1'⟩⟩) else acc
      buildFaceGridRow n i rem acc'
    else
      buildFaceGridRow n i rem acc

def buildFaceGridCols (n : Nat) : Nat → Array FaceCell → Array FaceCell
  | 0, acc => acc
  | rem + 1, acc =>
    let i := n - rem - 1
    let acc' := buildFaceGridRow n i n acc
    buildFaceGridCols n rem acc'

/-- Precomputed 8×8 canonical triangle mesh covering `t0, t1 ≥ 0, t0 + t1 ≤ π`. -/
def faceCoarseGrid : Array FaceCell :=
  buildFaceGridCols 8 8 (Array.emptyWithCapacity 36)

/-- Trig soundness invariant for a `S64` face box `b`. -/
structure FaceTrigValid (b : Box2)
    (s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : FixedIv) : Prop where
  feas : ∀ t0 t1 : ℝ, b.Contains t0 t1 → 0 ≤ t0 → 0 ≤ t1 → t0 + t1 ≤ Real.pi →
    let t2 := Real.pi - t0 - t1
    s0.Contains (Real.sin t0) ∧ s1.Contains (Real.sin t1) ∧ s2.Contains (Real.sin t2) ∧
    s0sq.Contains (Real.sin t0 ^ 2) ∧ s1sq.Contains (Real.sin t1 ^ 2) ∧ s2sq.Contains (Real.sin t2 ^ 2) ∧
    area2.Contains (2 * Real.sin t0 * Real.sin t1 * Real.sin t2) ∧
    s2f.Contains (Real.sin t2) ∧ s2fsq.Contains (Real.sin t2 ^ 2) ∧
    area2f.Contains (2 * Real.sin t0 * Real.sin t1 * Real.sin t2)
  full : ∀ t0 t1 : ℝ, b.Contains t0 t1 →
    let t2 := Real.pi - t0 - t1
    c2_0.Contains (Real.cos (2 * t0)) ∧ s2_0.Contains (Real.sin (2 * t0)) ∧ c1_0.Contains (Real.cos t0) ∧
    c2_1.Contains (Real.cos (2 * t1)) ∧ s2_1.Contains (Real.sin (2 * t1)) ∧ c1_1.Contains (Real.cos t1) ∧
    c2_2.Contains (Real.cos (2 * t2)) ∧ s2_2.Contains (Real.sin (2 * t2)) ∧ c1_2.Contains (Real.cos t2)

theorem mkFaceCell_valid (b : Box2) :
    let c := mkFaceCell b
    FaceTrigValid c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
      c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 := by
  dsimp only [mkFaceCell]
  constructor
  · intro t0 t1 hb ht0 ht1 hsum
    have ht2_0 : 0 ≤ Real.pi - t0 - t1 := by linarith
    have ht2_pi : Real.pi - t0 - t1 ≤ Real.pi := by linarith
    have ht2_full : (FixedIv.sub FixedIv.pi (FixedIv.add b.x b.y)).Contains (Real.pi - t0 - t1) := by
      have : Real.pi - t0 - t1 = Real.pi - (t0 + t1) := by ring
      rw [this]; exact sub_contains FixedIv.pi_contains (add_contains hb.1 hb.2)
    have ht2_cl : (FixedIv.clamp (FixedIv.sub FixedIv.pi (FixedIv.add b.x b.y)) 0 piHi).Contains
        (Real.pi - t0 - t1) :=
      clamp_contains ht2_full (by simpa using ht2_0) (ht2_pi.trans FixedIv.pi_contains.2)
    have hs0 := clampNonneg_contains (sinCosIvFast_contains hb.1).1 (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith))
    have hs1 := clampNonneg_contains (sinCosIvFast_contains hb.2).1 (Real.sin_nonneg_of_nonneg_of_le_pi ht1 (by linarith))
    have hs2 := clampNonneg_contains (sinFast_contains ht2_cl) (Real.sin_nonneg_of_nonneg_of_le_pi ht2_0 ht2_pi)
    have hs2f := (sinCosIvFast_contains ht2_full).1
    refine ⟨hs0, hs1, hs2, sqFast_contains hs0, sqFast_contains hs1, sqFast_contains hs2, ?_,
      hs2f, sqFast_contains hs2f, ?_⟩
    · have h := scaleInt_contains 2 (mulFast_contains (mulFast_contains hs0 hs1) hs2)
      simpa [mul_assoc] using h
    · have h := scaleInt_contains 2 (mulFast_contains (mulFast_contains hs0 hs1) hs2f)
      simpa [mul_assoc] using h
  · intro t0 t1 hb
    have ht2_full : (FixedIv.sub FixedIv.pi (FixedIv.add b.x b.y)).Contains (Real.pi - t0 - t1) := by
      have : Real.pi - t0 - t1 = Real.pi - (t0 + t1) := by ring
      rw [this]; exact sub_contains FixedIv.pi_contains (add_contains hb.1 hb.2)
    have h0 := sinCosIvFast_contains hb.1
    have h1 := sinCosIvFast_contains hb.2
    have h2 := sinCosIvFast_contains ht2_full
    have h20 := sinCosIvFast_contains (by simpa using scaleInt_contains 2 hb.1)
    have h21 := sinCosIvFast_contains (by simpa using scaleInt_contains 2 hb.2)
    have h22 := sinCosIvFast_contains (by simpa using scaleInt_contains 2 ht2_full)
    exact ⟨h20.2, h20.1, h0.2, h21.2, h21.1, h1.2, h22.2, h22.1, h2.2⟩

/-- Symbolic cell-grid coverage proof for `faceCoarseGrid` (zero kernel evaluation!). -/
private theorem buildFaceGridRow_mem (n i rem : Nat) (acc : Array FaceCell) :
    (∀ c ∈ acc.toList,
      FaceTrigValid c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
        c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2) →
    (∀ c ∈ (buildFaceGridRow n i rem acc).toList,
      FaceTrigValid c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
        c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2) := by
  induction rem generalizing acc with
  | zero => exact id
  | succ rem ih =>
    intro hacc
    unfold buildFaceGridRow
    dsimp only
    split_ifs with hlt hok
    · apply ih
      intro c hc
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hacc c hc
      · exact mkFaceCell_valid _
    · exact ih acc hacc
    · exact ih acc hacc

private theorem buildFaceGridCols_valid (n rem : Nat) (acc : Array FaceCell) :
    (∀ c ∈ acc.toList,
      FaceTrigValid c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
        c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2) →
    (∀ c ∈ (buildFaceGridCols n rem acc).toList,
      FaceTrigValid c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
        c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2) := by
  induction rem generalizing acc with
  | zero => exact id
  | succ rem ih =>
    intro hacc
    unfold buildFaceGridCols
    exact ih _ (buildFaceGridRow_mem n _ n acc hacc)

theorem faceCoarseGrid_valid (i : Nat) (hi : i < faceCoarseGrid.size) :
    let c := faceCoarseGrid[i]
    FaceTrigValid c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
      c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 := by
  have hall := buildFaceGridCols_valid 8 8 (Array.emptyWithCapacity 36) (by simp)
  exact hall faceCoarseGrid[i] (Array.getElem_mem_toList hi)

private theorem buildFaceGridRow_push_mem (n i rem : Nat) (acc : Array FaceCell) (c : FaceCell)
    (hc : c ∈ acc.toList) : c ∈ (buildFaceGridRow n i rem acc).toList := by
  induction rem generalizing acc with
  | zero => exact hc
  | succ rem ih =>
    unfold buildFaceGridRow
    dsimp only
    split_ifs
    · exact ih _ (by rw [Array.toList_push]; exact List.mem_append_left _ hc)
    · exact ih acc hc
    · exact ih acc hc

private theorem buildFaceGridRow_has (n i rem j : Nat) (acc : Array FaceCell)
    (hj_lo : n - rem ≤ j) (hj_hi : j < n) (hij : i + j < n)
    (hx : Int.ofNat i * fdivPos piGrid8 (Int.ofNat n) ≤
      min (min piHi (Int.ofNat (i + 1) * fdivPos piGrid8 (Int.ofNat n)))
          (piHi - Int.ofNat j * fdivPos piGrid8 (Int.ofNat n)))
    (hy : Int.ofNat j * fdivPos piGrid8 (Int.ofNat n) ≤
      min (min piHi (Int.ofNat (j + 1) * fdivPos piGrid8 (Int.ofNat n)))
          (piHi - Int.ofNat i * fdivPos piGrid8 (Int.ofNat n))) :
    mkFaceCell ⟨⟨Int.ofNat i * fdivPos piGrid8 (Int.ofNat n),
      min (min piHi (Int.ofNat (i + 1) * fdivPos piGrid8 (Int.ofNat n)))
          (piHi - Int.ofNat j * fdivPos piGrid8 (Int.ofNat n))⟩,
      ⟨Int.ofNat j * fdivPos piGrid8 (Int.ofNat n),
       min (min piHi (Int.ofNat (j + 1) * fdivPos piGrid8 (Int.ofNat n)))
           (piHi - Int.ofNat i * fdivPos piGrid8 (Int.ofNat n))⟩⟩ ∈
      (buildFaceGridRow n i rem acc).toList := by
  induction rem generalizing acc with
  | zero => omega
  | succ rem ih =>
    unfold buildFaceGridRow
    dsimp only
    by_cases hjeq : j = n - (rem + 1)
    · have hsub : n - rem - 1 = j := by omega
      rw [hsub]
      simp only [hij, ↓reduceIte, hx, hy, decide_true, Bool.and_self]
      apply buildFaceGridRow_push_mem
      rw [Array.toList_push]; simp
    · split_ifs
      · exact ih _ (by omega)
      · exact ih _ (by omega)
      · exact ih _ (by omega)

private theorem buildFaceGridCols_push_mem (n rem : Nat) (acc : Array FaceCell) (c : FaceCell)
    (hc : c ∈ acc.toList) : c ∈ (buildFaceGridCols n rem acc).toList := by
  induction rem generalizing acc with
  | zero => exact hc
  | succ rem ih =>
    unfold buildFaceGridCols
    exact ih _ (buildFaceGridRow_push_mem n _ n acc c hc)

private theorem buildFaceGridCols_has (n rem i j : Nat) (acc : Array FaceCell)
    (hi_lo : n - rem ≤ i) (hi_hi : i < n) (hij : i + j < n)
    (hx : Int.ofNat i * fdivPos piGrid8 (Int.ofNat n) ≤
      min (min piHi (Int.ofNat (i + 1) * fdivPos piGrid8 (Int.ofNat n)))
          (piHi - Int.ofNat j * fdivPos piGrid8 (Int.ofNat n)))
    (hy : Int.ofNat j * fdivPos piGrid8 (Int.ofNat n) ≤
      min (min piHi (Int.ofNat (j + 1) * fdivPos piGrid8 (Int.ofNat n)))
          (piHi - Int.ofNat i * fdivPos piGrid8 (Int.ofNat n))) :
    mkFaceCell ⟨⟨Int.ofNat i * fdivPos piGrid8 (Int.ofNat n),
      min (min piHi (Int.ofNat (i + 1) * fdivPos piGrid8 (Int.ofNat n)))
          (piHi - Int.ofNat j * fdivPos piGrid8 (Int.ofNat n))⟩,
      ⟨Int.ofNat j * fdivPos piGrid8 (Int.ofNat n),
       min (min piHi (Int.ofNat (j + 1) * fdivPos piGrid8 (Int.ofNat n)))
           (piHi - Int.ofNat i * fdivPos piGrid8 (Int.ofNat n))⟩⟩ ∈
      (buildFaceGridCols n rem acc).toList := by
  induction rem generalizing acc with
  | zero => omega
  | succ rem ih =>
    unfold buildFaceGridCols
    dsimp only
    by_cases hieq : i = n - (rem + 1)
    · have hsub : n - rem - 1 = i := by omega
      rw [hsub]
      apply buildFaceGridCols_push_mem
      exact buildFaceGridRow_has n i n j acc (by omega) (by omega) hij hx hy
    · exact ih _ (by omega)

/-- **8×8 Coarse Triangle-Mesh Coverage Lemma (`S64`)**:
Every `(t0, t1)` with `t0 ≥ 0, t1 ≥ 0, t0 + t1 ≤ π` lies in some cell of `faceCoarseGrid`. -/
theorem faceCoarseGrid_cover {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (hsum : t0 + t1 ≤ Real.pi) :
    ∃ idx : Nat, ∃ hidx : idx < faceCoarseGrid.size, (faceCoarseGrid[idx]).box.Contains t0 t1 := by
  set step : Int := fdivPos piGrid8 8
  have hstep_pos : (0 : Int) < step := by decide
  have h8step : (8 : Int) * step = piGrid8 := by decide
  have hpi_le_grid : piHi < piGrid8 := by decide
  have hstepR_pos : (0 : ℝ) < (step : ℝ) / (S : ℝ) :=
    div_pos (by exact_mod_cast hstep_pos) S_pos_real
  have h8stepR : Real.pi < 8 * ((step : ℝ) / (S : ℝ)) := by
    have h1 : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
    have h2 : (piHi : ℝ) / (S : ℝ) < (piGrid8 : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hpi_le_grid) S_pos_real
    have h3 : (piGrid8 : ℝ) / (S : ℝ) = 8 * ((step : ℝ) / (S : ℝ)) := by
      rw [← h8step]; push_cast; ring
    linarith
  set i : Nat := Nat.floor (t0 / ((step : ℝ) / (S : ℝ)))
  set j : Nat := Nat.floor (t1 / ((step : ℝ) / (S : ℝ)))
  have hi_le : (i : ℝ) ≤ t0 / ((step : ℝ) / (S : ℝ)) :=
    Nat.floor_le (div_nonneg ht0 hstepR_pos.le)
  have hj_le : (j : ℝ) ≤ t1 / ((step : ℝ) / (S : ℝ)) :=
    Nat.floor_le (div_nonneg ht1 hstepR_pos.le)
  have hi_lt : t0 / ((step : ℝ) / (S : ℝ)) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lt : t1 / ((step : ℝ) / (S : ℝ)) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hij : i + j < 8 := by
    have h1 : ((i + j : Nat) : ℝ) < 8 := by
      push_cast
      have hdiv : (t0 + t1) / ((step : ℝ) / (S : ℝ)) < 8 := by
        rw [div_lt_iff₀ hstepR_pos]; linarith
      linarith [add_div t0 t1 ((step : ℝ) / (S : ℝ))]
    exact_mod_cast h1
  have ht0_lo : ((Int.ofNat i * step : Int) : ℝ) / (S : ℝ) ≤ t0 := by
    have := (le_div_iff₀ hstepR_pos).mp hi_le
    rw [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
    linarith [mul_div_assoc (i : ℝ) (step : ℝ) (S : ℝ)]
  have ht1_lo : ((Int.ofNat j * step : Int) : ℝ) / (S : ℝ) ≤ t1 := by
    have := (le_div_iff₀ hstepR_pos).mp hj_le
    rw [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
    linarith [mul_div_assoc (j : ℝ) (step : ℝ) (S : ℝ)]
  have ht0_hi1 : t0 ≤ ((Int.ofNat (i + 1) * step : Int) : ℝ) / (S : ℝ) := by
    have := (div_lt_iff₀ hstepR_pos).mp hi_lt
    rw [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    linarith [mul_div_assoc ((i : ℝ) + 1) (step : ℝ) (S : ℝ)]
  have ht1_hi1 : t1 ≤ ((Int.ofNat (j + 1) * step : Int) : ℝ) / (S : ℝ) := by
    have := (div_lt_iff₀ hstepR_pos).mp hj_lt
    rw [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    linarith [mul_div_assoc ((j : ℝ) + 1) (step : ℝ) (S : ℝ)]
  have ht0_pi : t0 ≤ (piHi : ℝ) / (S : ℝ) := le_trans (by linarith) FixedIv.pi_contains.2
  have ht1_pi : t1 ≤ (piHi : ℝ) / (S : ℝ) := le_trans (by linarith) FixedIv.pi_contains.2
  have ht0_sub : t0 ≤ ((piHi - Int.ofNat j * step : Int) : ℝ) / (S : ℝ) := by
    have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
    have hsub : ((piHi - Int.ofNat j * step : Int) : ℝ) / (S : ℝ) =
        (piHi : ℝ) / (S : ℝ) - ((Int.ofNat j * step : Int) : ℝ) / (S : ℝ) := by
      rw [Int.cast_sub, sub_div]
    linarith
  have ht1_sub : t1 ≤ ((piHi - Int.ofNat i * step : Int) : ℝ) / (S : ℝ) := by
    have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
    have hsub : ((piHi - Int.ofNat i * step : Int) : ℝ) / (S : ℝ) =
        (piHi : ℝ) / (S : ℝ) - ((Int.ofNat i * step : Int) : ℝ) / (S : ℝ) := by
      rw [Int.cast_sub, sub_div]
    linarith
  set x0 := Int.ofNat i * step
  set x1' := min (min piHi (Int.ofNat (i + 1) * step)) (piHi - Int.ofNat j * step)
  set y0 := Int.ofNat j * step
  set y1' := min (min piHi (Int.ofNat (j + 1) * step)) (piHi - Int.ofNat i * step)
  have hx_mem : (FixedIv.mk x0 x1').Contains t0 := by
    refine ⟨ht0_lo, ?_⟩
    simp only [x1', Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
    exact le_min (le_min ht0_pi ht0_hi1) ht0_sub
  have hy_mem : (FixedIv.mk y0 y1').Contains t1 := by
    refine ⟨ht1_lo, ?_⟩
    simp only [y1', Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
    exact le_min (le_min ht1_pi ht1_hi1) ht1_sub
  have hx_le : x0 ≤ x1' := by
    have h1 : (x0 : ℝ) / (S : ℝ) ≤ (x1' : ℝ) / (S : ℝ) := hx_mem.1.trans hx_mem.2
    have h2 : (x0 : ℝ) ≤ (x1' : ℝ) := (div_le_div_iff_of_pos_right S_pos_real).mp h1
    exact_mod_cast h2
  have hy_le : y0 ≤ y1' := by
    have h1 : (y0 : ℝ) / (S : ℝ) ≤ (y1' : ℝ) / (S : ℝ) := hy_mem.1.trans hy_mem.2
    have h2 : (y0 : ℝ) ≤ (y1' : ℝ) := (div_le_div_iff_of_pos_right S_pos_real).mp h1
    exact_mod_cast h2
  have hmem : mkFaceCell ⟨⟨x0, x1'⟩, ⟨y0, y1'⟩⟩ ∈ faceCoarseGrid.toList := by
    unfold faceCoarseGrid
    exact buildFaceGridCols_has 8 8 i j _ (by omega) (by omega) hij hx_le hy_le
  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
  have hidx' : idx < faceCoarseGrid.size := by simpa using hidx
  refine ⟨idx, hidx', ?_⟩
  have hcell : faceCoarseGrid[idx] = mkFaceCell ⟨⟨x0, x1'⟩, ⟨y0, y1'⟩⟩ := by
    simpa using heq
  rw [hcell, mkFaceCell_box]
  exact ⟨hx_mem, hy_mem⟩

/-- Dependency-free point evaluation of `(c, a, b)` at exact `(ax, ay)`. -/
def evalFacePtCAB (p : FastFaceIv) (ax ay : Int) : FixedIv × FixedIv × FixedIv :=
  let cIv := FixedIv.add p.p2Pi
    (FixedIv.add (mulFast p.dp0 (FixedIv.point ax)) (mulFast p.dp1 (FixedIv.point ay)))
  let t2 := FixedIv.sub FixedIv.pi (FixedIv.point (ax + ay))
  let s0 := (sinCosPtFast ax).1
  let s1 := (sinCosPtFast ay).1
  let s2 := sinFast t2
  let areaIv := FixedIv.scaleInt 2 (mulFast (mulFast s0 s1) s2)
  let aIv := FixedIv.add
    (FixedIv.add (FixedIv.add areaIv (mulFast p.l0 (sqFast s0)))
      (mulFast p.l1 (sqFast s1)))
    (mulFast p.l2 (sqFast s2))
  let bIv := FixedIv.add
    (FixedIv.add (mulFast p.m0 s0) (mulFast p.m1 s1))
    (mulFast p.m2 s2)
  (cIv, aIv, bIv)

theorem evalFacePtCAB_contains (sp0 : FaceSpec) (ax ay : Int) :
    let sp := canonicalizeFaceSpec sp0
    let (cIv, aIv, bIv) := evalFacePtCAB (toFastFaceIv sp0) ax ay
    let u := (ax : ℝ) / (S : ℝ)
    let v := (ay : ℝ) / (S : ℝ)
    cIv.Contains (faceLinC sp u v (Real.pi - u - v)) ∧
    aIv.Contains (faceQuadA sp u v (Real.pi - u - v)) ∧
    bIv.Contains (faceQuadB sp u v (Real.pi - u - v)) := by
  set sp := canonicalizeFaceSpec sp0
  set u : ℝ := (ax : ℝ) / (S : ℝ)
  set v : ℝ := (ay : ℝ) / (S : ℝ)
  unfold evalFacePtCAB toFastFaceIv
  dsimp only
  have hc_eq : faceLinC sp u v (Real.pi - u - v) =
      (sp.p2 : ℝ) * Real.pi + (((sp.p0 - sp.p2 : Rat) : ℝ) * u + ((sp.p1 - sp.p2 : Rat) : ℝ) * v) := by
    unfold faceLinC; push_cast; ring
  have ht2 : (FixedIv.sub FixedIv.pi (FixedIv.point (ax + ay))).Contains (Real.pi - u - v) := by
    have : Real.pi - u - v = Real.pi - (((ax + ay : Int) : ℝ) / (S : ℝ)) := by
      dsimp only [u, v]; push_cast; ring
    rw [this]; exact sub_contains FixedIv.pi_contains (point_contains (ax + ay))
  have hs0 := (sinCosPtFast_contains ax).1
  have hs1 := (sinCosPtFast_contains ay).1
  have hs2 := sinFast_contains ht2
  refine ⟨?_, ?_, ?_⟩
  · rw [hc_eq]
    exact add_contains (mulRatPi_contains sp.p2)
      (add_contains (mulFast_contains (ofRat_contains _) (point_contains ax))
        (mulFast_contains (ofRat_contains _) (point_contains ay)))
  · unfold faceQuadA
    have harea : (FixedIv.scaleInt 2 (mulFast (mulFast (sinCosPtFast ax).1 (sinCosPtFast ay).1)
        (sinFast (FixedIv.sub FixedIv.pi (FixedIv.point (ax + ay)))))).Contains
        (2 * Real.sin u * Real.sin v * Real.sin (Real.pi - u - v)) := by
      simpa [mul_assoc] using scaleInt_contains 2 (mulFast_contains (mulFast_contains hs0 hs1) hs2)
    exact add_contains (add_contains (add_contains harea
      (mulFast_contains (ofRat_contains _) (sqFast_contains hs0)))
      (mulFast_contains (ofRat_contains _) (sqFast_contains hs1)))
      (mulFast_contains (ofRat_contains _) (sqFast_contains hs2))
  · unfold faceQuadB
    exact add_contains (add_contains (mulFast_contains (ofRat_contains _) hs0)
      (mulFast_contains (ofRat_contains _) hs1)) (mulFast_contains (ofRat_contains _) hs2)

/-- Core `S64` face step given trig enclosures on `b` (assumes `p.cMaxHi ≤ boundRaw`). -/
def faceStepWithTrig (p : FastFaceIv) (boundRaw : Int) (b : Box2)
    (s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : FixedIv) : StepRes Box2 :=
  let cIv := FixedIv.add p.p2Pi (FixedIv.add (mulFast p.dp0 b.x) (mulFast p.dp1 b.y))
  let aIv := FixedIv.add
    (FixedIv.add (FixedIv.add area2 (mulFast p.l0 s0sq)) (mulFast p.l1 s1sq))
    (mulFast p.l2 s2sq)
  let bIv0 := FixedIv.add (FixedIv.add (mulFast p.m0 s0) (mulFast p.m1 s1)) (mulFast p.m2 s2)
  let bF2 := FixedIv.add (mulFast (FixedIv.add p.m0 (mulFast p.m2 c1_1)) s0)
    (mulFast (FixedIv.add p.m1 (mulFast p.m2 c1_0)) s1)
  let bF1 := FixedIv.add (mulFast (FixedIv.add p.m0 (mulFast p.m1 c1_2)) s0)
    (mulFast (FixedIv.add p.m2 (mulFast p.m1 c1_0)) s2)
  let bF0 := FixedIv.add (mulFast (FixedIv.add p.m1 (mulFast p.m0 c1_2)) s1)
    (mulFast (FixedIv.add p.m2 (mulFast p.m0 c1_1)) s2)
  let bIv := interFast (interFast bIv0 bF2) (interFast bF1 bF0)
  let natHi := cIv.hi + quadMax01UpperIvFast aIv bIv
  if natHi ≤ boundRaw then .ok
  else
    let da0 := FixedIv.add c2_0 (mulFast p.l0 s2_0)
    let da1 := FixedIv.add c2_1 (mulFast p.l1 s2_1)
    let da2 := FixedIv.add c2_2 (mulFast p.l2 s2_2)
    let daX := FixedIv.sub da0 da2
    let daY := FixedIv.sub da1 da2
    let db0 := mulFast p.m0 c1_0
    let db1 := mulFast p.m1 c1_1
    let db2 := mulFast p.m2 c1_2
    let dbX := FixedIv.sub db0 db2
    let dbY := FixedIv.sub db1 db2
    let atCorner0Pi := b.x.lo == 0 && piHi ≤ b.y.hi && p.dp1.lo == 0 && p.dp1.hi == 0
    let atCornerPi0 := piHi ≤ b.x.hi && b.y.lo == 0 && p.dp0.lo == 0 && p.dp0.hi == 0
    let gx1 := FixedIv.add p.dp0 (FixedIv.add daX dbX)
    let gy1 := FixedIv.add p.dp1 (FixedIv.add daY dbY)
    let g101 := FixedIv.add (FixedIv.sub p.dp0 p.dp1) (FixedIv.add (FixedIv.sub da0 da1) (FixedIv.sub db0 db1))
    let corner1Ok :=
      (atCorner0Pi && g101.hi ≤ 0 && 0 ≤ gy1.lo) ||
      (atCornerPi0 && 0 ≤ g101.lo && 0 ≤ gx1.lo)
    let ax1 := mvtAnchor b.x gx1
    let ay1 := mvtAnchor b.y gy1
    let rx1 := mvtRem b.x gx1 ax1
    let ry1 := mvtRem b.y gy1 ay1
    let atExactCorner (ax ay rx ry : Int) : Bool :=
      rx == 0 && ry == 0 &&
      ((ax == 0 && ay == 0) ||
       (ax == 0 && piHi ≤ ay && p.dp1.lo == 0 && p.dp1.hi == 0) ||
       (piHi ≤ ax && ay == 0 && p.dp0.lo == 0 && p.dp0.hi == 0))
    let rho1Res : UInt8 :=
      if corner1Ok || atExactCorner ax1 ay1 rx1 ry1 then 0
      else
        let (ca1, aa1, ba1) := evalFacePtCAB p ax1 ay1
        let v1a := FixedIv.add (FixedIv.add ca1 aa1) ba1
        if v1a.hi + rx1 + ry1 ≤ boundRaw then 0
        else
          let feas1 := 0 ≤ ax1 && 0 ≤ ay1 && ax1 + ay1 ≤ piLo &&
                       (!p.ordered || (ax1 ≤ ay1 && ax1 + 2 * ay1 ≤ piLo))
          if feas1 && boundRaw < v1a.lo then 1 else 2
    if rho1Res == 1 then .refute
    else if rho1Res == 2 then
      let scX := (b.x.hi - b.x.lo) * (gx1.absMax + S)
      let scY := (b.y.hi - b.y.lo) * (gy1.absMax + S)
      let ax := if scX ≥ scY then 0 else 1
      .split ax b
    else
      let needInt := !p.noInt && aIv.lo < 0 && 0 < bIv.hi &&
                     (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0
      if !needInt then .ok
      else
        let algCap := min (-aIv.lo) (cdivPos bIv.hi 2)
        if cIv.hi + algCap ≤ boundRaw then .ok
        else
          let aFull := FixedIv.add
            (FixedIv.add (FixedIv.add area2f (mulFast p.l0 s0sq)) (mulFast p.l1 s1sq))
            (mulFast p.l2 s2fsq)
          let bFull := FixedIv.add (FixedIv.add (mulFast p.m0 s0) (mulFast p.m1 s1))
            (mulFast p.m2 s2f)
          let rhoBox : FixedIv :=
            if aFull.hi < 0 then
              match FixedIv.div (FixedIv.neg bFull) (FixedIv.scaleInt 2 aFull) with
              | some r => FixedIv.clamp r 0 S
              | none => ⟨0, S⟩
            else ⟨0, S⟩
          let rho2Box := sqFast rhoBox
          let gxi := FixedIv.add p.dp0 (FixedIv.add (mulFast rho2Box daX) (mulFast rhoBox dbX))
          let gyi := FixedIv.add p.dp1 (FixedIv.add (mulFast rho2Box daY) (mulFast rhoBox dbY))
          let gi01 := FixedIv.add (FixedIv.sub p.dp0 p.dp1)
            (FixedIv.add (mulFast rho2Box (FixedIv.sub da0 da1)) (mulFast rhoBox (FixedIv.sub db0 db1)))
          let cornerIOk :=
            (atCorner0Pi && gi01.hi ≤ 0 && 0 ≤ gyi.lo) ||
            (atCornerPi0 && 0 ≤ gi01.lo && 0 ≤ gxi.lo)
          let axi := mvtAnchor b.x gxi
          let ayi := mvtAnchor b.y gyi
          let rxi := mvtRem b.x gxi axi
          let ryi := mvtRem b.y gyi ayi
          if cornerIOk || atExactCorner axi ayi rxi ryi then .ok
          else
            let (cai, aai, bai) := evalFacePtCAB p axi ayi
            if cai.hi + quadMax01UpperIvFast aai bai + rxi + ryi ≤ boundRaw then .ok
            else
              let feasInt := 0 ≤ axi && 0 ≤ ayi && axi + ayi ≤ piLo &&
                             (!p.ordered || (axi ≤ ayi && axi + 2 * ayi ≤ piLo)) &&
                             aai.hi < 0 && 0 ≤ bai.lo &&
                             (FixedIv.add bai (FixedIv.scaleInt 2 aai)).hi ≤ 0
              let refuted :=
                if feasInt then
                  match FixedIv.div (sqFast bai) (FixedIv.scaleInt 4 aai) with
                  | some qt => boundRaw < (FixedIv.sub cai qt).lo
                  | none => false
                else false
              if refuted then .refute
              else
                let scX := (b.x.hi - b.x.lo) * (gxi.absMax + S)
                let scY := (b.y.hi - b.y.lo) * (gyi.absMax + S)
                let ax := if scX ≥ scY then 0 else 1
                .split ax b

/-- Adaptive 2D box step for `H_f` (`S64`). -/
def faceStepBox (p : FastFaceIv) (boundRaw : Int) (b : Box2) : StepRes Box2 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo then .ok
  else
    let x0 := max 0 b.x.lo
    let y0 := max 0 b.y.lo
    let x1 := min b.x.hi (piHi - y0)
    let y1 := min b.y.hi (piHi - x0)
    if x1 < x0 || y1 < y0 then .ok
    else if p.ordered && (y1 < x0 || piHi < x0 + 2 * y0) then .ok
    else
      let (x0', x1', y0', y1') :=
        if p.ordered then
          let y0a := max y0 x0
          let x1a := min x1 (min y1 (piHi - 2 * y0a))
          let y1a := min y1 (cdivPos (piHi - x0) 2)
          (x0, x1a, y0a, y1a)
        else (x0, x1, y0, y1)
      if x1' < x0' || y1' < y0' then .ok
      else
        let b' : Box2 := ⟨⟨x0', x1'⟩, ⟨y0', y1'⟩⟩
        let t2Full := FixedIv.sub FixedIv.pi (FixedIv.add b'.x b'.y)
        let t2Iv := FixedIv.clamp t2Full 0 piHi
        let (s0Raw, c1_0) := sinCosIvFast b'.x
        let (s1Raw, c1_1) := sinCosIvFast b'.y
        let s0 := FixedIv.clampNonneg s0Raw
        let s1 := FixedIv.clampNonneg s1Raw
        let s2 := FixedIv.clampNonneg (sinFast t2Iv)
        let s0sq := sqFast s0
        let s1sq := sqFast s1
        let s2sq := sqFast s2
        let area2 := FixedIv.scaleInt 2 (mulFast (mulFast s0 s1) s2)
        let cIv := FixedIv.add p.p2Pi (FixedIv.add (mulFast p.dp0 b'.x) (mulFast p.dp1 b'.y))
        let aIv := FixedIv.add
          (FixedIv.add (FixedIv.add area2 (mulFast p.l0 s0sq)) (mulFast p.l1 s1sq))
          (mulFast p.l2 s2sq)
        let bIv0 := FixedIv.add (FixedIv.add (mulFast p.m0 s0) (mulFast p.m1 s1)) (mulFast p.m2 s2)
        let bF2 := FixedIv.add (mulFast (FixedIv.add p.m0 (mulFast p.m2 c1_1)) s0)
          (mulFast (FixedIv.add p.m1 (mulFast p.m2 c1_0)) s1)
        let bIv := interFast bIv0 bF2
        if cIv.hi + quadMax01UpperIvFast aIv bIv ≤ boundRaw then .ok
        else
          let (s2f, c1_2) := sinCosIvFast t2Full
          let (s2_0, c2_0) := sinCosIvFast (FixedIv.scaleInt 2 b'.x)
          let (s2_1, c2_1) := sinCosIvFast (FixedIv.scaleInt 2 b'.y)
          let (s2_2, c2_2) := sinCosIvFast (FixedIv.scaleInt 2 t2Full)
          let s2fsq := sqFast s2f
          let area2f := FixedIv.scaleInt 2 (mulFast (mulFast s0 s1) s2f)
          faceStepWithTrig p boundRaw b' s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
            c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2

def faceCoarseSweepAux (p : FastFaceIv) (boundRaw : Int) (maxDepth maxBoxes : Nat)
    (i : Nat) : Bool :=
  if h : i < faceCoarseGrid.size then
    let c := faceCoarseGrid[i]
    let skip := p.ordered && (c.box.y.hi < c.box.x.lo || piHi < c.box.x.lo + 2 * c.box.y.lo)
    if skip then
      faceCoarseSweepAux p boundRaw maxDepth maxBoxes (i + 1)
    else
      let cIv := FixedIv.add p.p2Pi (FixedIv.add (mulFast p.dp0 c.box.x) (mulFast p.dp1 c.box.y))
      let aIv := FixedIv.add
        (FixedIv.add (FixedIv.add c.area2 (mulFast p.l0 c.s0sq)) (mulFast p.l1 c.s1sq))
        (mulFast p.l2 c.s2sq)
      let bIv := FixedIv.add (FixedIv.add (mulFast p.m0 c.s0) (mulFast p.m1 c.s1)) (mulFast p.m2 c.s2)
      if cIv.hi + quadMax01UpperIvFast aIv bIv ≤ boundRaw then
        faceCoarseSweepAux p boundRaw maxDepth maxBoxes (i + 1)
      else
        match faceStepWithTrig p boundRaw c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2
                c.s2f c.s2fsq c.area2f c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 with
        | .ok => faceCoarseSweepAux p boundRaw maxDepth maxBoxes (i + 1)
        | .refute => false
        | .split ax b' =>
          let (b1, b2) := if ax == 0 then
            let (x1, x2) := b'.x.split; (⟨x1, b'.y⟩, ⟨x2, b'.y⟩)
          else
            let (y1, y2) := b'.y.split; (⟨b'.x, y1⟩, ⟨b'.x, y2⟩)
          if worklist2Aux (faceStepBox p boundRaw) maxBoxes [(maxDepth, b1), (maxDepth, b2)] then
            faceCoarseSweepAux p boundRaw maxDepth maxBoxes (i + 1)
          else false
  else true
termination_by faceCoarseGrid.size - i

def faceLeafCheckFast (p : FastFaceIv) (boundRaw : Int) (b : Box2) : Bool :=
  if boundRaw < p.cMaxHi then false
  else
    match faceStepBox p boundRaw b with
    | .ok => true
    | _ => false

def faceRootBoxFast (ordered : Bool) : Box2 :=
  if ordered then ⟨⟨0, cdivPos piHi 3⟩, ⟨0, cdivPos piHi 2⟩⟩ else ⟨⟨0, piHi⟩, ⟨0, piHi⟩⟩

@[noinline] def checkFaceTreeFast (sp : FaceSpec) (boundRaw : Int) (t : BoxTree 2) : Bool :=
  checkTree2 (faceLeafCheckFast (toFastFaceIv sp) boundRaw) t (faceRootBoxFast sp.ordered)

@[noinline] def autoCheckFaceBudget64 (p : FastFaceIv) (boundRaw : Int) (maxDepth maxBoxes : Nat) : Bool :=
  faceCoarseSweepAux p boundRaw maxDepth maxBoxes 0

private theorem ite_split_eq {α : Type} {p : Prop} [Decidable p] {a c : StepRes α} {ax : Nat} {b b' : α}
    (ha : a = .split ax b' → b' = b) (hc : c = .split ax b' → b' = b)
    (h : (if p then a else c) = .split ax b') : b' = b := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact ha h
  · simp only [hp, ↓reduceIte] at h; exact hc h

private theorem opt_split_eq {α β : Type} {o : Option β} {f : β → StepRes α} {g : StepRes α}
    {ax : Nat} {b b' : α}
    (h : (match o with | none => g | some v => f v) = .split ax b')
    (hnone : g = .split ax b' → b' = b) (hsome : ∀ v, f v = .split ax b' → b' = b) : b' = b := by
  cases o with
  | none => exact hnone h
  | some v => exact hsome v h

private theorem contains_of_eq {iv : FixedIv} {a b : ℝ} (h : iv.Contains a) (hab : a = b) :
    iv.Contains b := hab ▸ h

private theorem ite_ok_of_else_ne {α : Type} {p : Prop} [Decidable p] {c : StepRes α}
    (hc : c ≠ .ok) (h : (if p then StepRes.ok else c) = .ok) : p := by
  by_contra hp
  simp only [hp, ↓reduceIte] at h
  exact hc h

private theorem faceStepWithTrig_split_box (p : FastFaceIv) (boundRaw : Int) (b : Box2)
    (s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : FixedIv)
    {ax : Nat} {b' : Box2}
    (h : faceStepWithTrig p boundRaw b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 = .split ax b') :
    b' = b := by
  unfold faceStepWithTrig at h
  dsimp only at h
  refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
  refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
  refine ite_split_eq (fun h => (StepRes.split.inj h).2.symm) (fun h => ?_) h
  refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
  refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
  refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
  refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
  refine ite_split_eq (fun h => by cases h) (fun h => (StepRes.split.inj h).2.symm) h

/-- Helper: fixed-`ρ` directed-MVT or tied-corner closure in `faceStepWithTrig`. -/
private theorem face_fixed_rho_mvt_S64 (sp0 : FaceSpec) {boundRaw : Int} {b : Box2}
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : FixedIv}
    (htrig : FaceTrigValid b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2)
    (hcmax : (toFastFaceIv sp0).cMaxHi ≤ boundRaw)
    {ρBox : FixedIv} {ρ t0 t1 : ℝ}
    (hρ : ρBox.Contains ρ)
    (hb : b.Contains t0 t1) (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (hsum : t0 + t1 ≤ Real.pi) :
    let p := toFastFaceIv sp0
    let sp := canonicalizeFaceSpec sp0
    let da0 := FixedIv.add c2_0 (mulFast p.l0 s2_0)
    let da1 := FixedIv.add c2_1 (mulFast p.l1 s2_1)
    let da2 := FixedIv.add c2_2 (mulFast p.l2 s2_2)
    let daX := FixedIv.sub da0 da2
    let daY := FixedIv.sub da1 da2
    let db0 := mulFast p.m0 c1_0
    let db1 := mulFast p.m1 c1_1
    let db2 := mulFast p.m2 c1_2
    let dbX := FixedIv.sub db0 db2
    let dbY := FixedIv.sub db1 db2
    let rho2Box := sqFast ρBox
    let gx := FixedIv.add p.dp0 (FixedIv.add (mulFast rho2Box daX) (mulFast ρBox dbX))
    let gy := FixedIv.add p.dp1 (FixedIv.add (mulFast rho2Box daY) (mulFast ρBox dbY))
    let g01 := FixedIv.add (FixedIv.sub p.dp0 p.dp1)
      (FixedIv.add (mulFast rho2Box (FixedIv.sub da0 da1)) (mulFast ρBox (FixedIv.sub db0 db1)))
    (∀ u v, b.Contains u v →
      gx.Contains (faceGradComp (sp.p0 : ℝ) (sp.l0 : ℝ) (sp.m0 : ℝ) ρ u -
                   faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) ρ (Real.pi - u - v)) ∧
      gy.Contains (faceGradComp (sp.p1 : ℝ) (sp.l1 : ℝ) (sp.m1 : ℝ) ρ v -
                   faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) ρ (Real.pi - u - v)) ∧
      g01.Contains (faceGradComp (sp.p0 : ℝ) (sp.l0 : ℝ) (sp.m0 : ℝ) ρ u -
                    faceGradComp (sp.p1 : ℝ) (sp.l1 : ℝ) (sp.m1 : ℝ) ρ v)) ∧
    (((b.x.lo == 0 && piHi ≤ b.y.hi && p.dp1.lo == 0 && p.dp1.hi == 0) && g01.hi ≤ 0 && 0 ≤ gy.lo) ||
     ((piHi ≤ b.x.hi && b.y.lo == 0 && p.dp0.lo == 0 && p.dp0.hi == 0) && 0 ≤ g01.lo && 0 ≤ gx.lo) = true →
      faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤ (boundRaw : ℝ) / (S : ℝ)) ∧
    (∀ ax ay : Int, b.x.lo ≤ ax ∧ ax ≤ b.x.hi → b.y.lo ≤ ay ∧ ay ≤ b.y.hi →
      mvtRem b.x gx ax == 0 && mvtRem b.y gy ay == 0 &&
      ((ax == 0 && ay == 0) ||
       (ax == 0 && piHi ≤ ay && p.dp1.lo == 0 && p.dp1.hi == 0) ||
       (piHi ≤ ax && ay == 0 && p.dp0.lo == 0 && p.dp0.hi == 0)) = true →
      faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤ (boundRaw : ℝ) / (S : ℝ)) := by
  set p := toFastFaceIv sp0
  set sp := canonicalizeFaceSpec sp0
  set da0 := FixedIv.add c2_0 (mulFast p.l0 s2_0)
  set da1 := FixedIv.add c2_1 (mulFast p.l1 s2_1)
  set da2 := FixedIv.add c2_2 (mulFast p.l2 s2_2)
  set daX := FixedIv.sub da0 da2
  set daY := FixedIv.sub da1 da2
  set db0 := mulFast p.m0 c1_0
  set db1 := mulFast p.m1 c1_1
  set db2 := mulFast p.m2 c1_2
  set dbX := FixedIv.sub db0 db2
  set dbY := FixedIv.sub db1 db2
  set rho2Box := sqFast ρBox
  set gx := FixedIv.add p.dp0 (FixedIv.add (mulFast rho2Box daX) (mulFast ρBox dbX))
  set gy := FixedIv.add p.dp1 (FixedIv.add (mulFast rho2Box daY) (mulFast ρBox dbY))
  set g01 := FixedIv.add (FixedIv.sub p.dp0 p.dp1)
    (FixedIv.add (mulFast rho2Box (FixedIv.sub da0 da1)) (mulFast ρBox (FixedIv.sub db0 db1)))
  have hgrad : ∀ u v, b.Contains u v →
      gx.Contains (faceGradComp (sp.p0 : ℝ) (sp.l0 : ℝ) (sp.m0 : ℝ) ρ u -
                   faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) ρ (Real.pi - u - v)) ∧
      gy.Contains (faceGradComp (sp.p1 : ℝ) (sp.l1 : ℝ) (sp.m1 : ℝ) ρ v -
                   faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) ρ (Real.pi - u - v)) ∧
      g01.Contains (faceGradComp (sp.p0 : ℝ) (sp.l0 : ℝ) (sp.m0 : ℝ) ρ u -
                    faceGradComp (sp.p1 : ℝ) (sp.l1 : ℝ) (sp.m1 : ℝ) ρ v) := by
    intro u v huv
    rcases htrig.full u v huv with ⟨hc20, hs20, hc10, hc21, hs21, hc11, hc22, hs22, hc12⟩
    have hda0 := add_contains hc20 (mulFast_contains (ofRat_contains sp.l0) hs20)
    have hda1 := add_contains hc21 (mulFast_contains (ofRat_contains sp.l1) hs21)
    have hda2 := add_contains hc22 (mulFast_contains (ofRat_contains sp.l2) hs22)
    have hdb0 := mulFast_contains (ofRat_contains sp.m0) hc10
    have hdb1 := mulFast_contains (ofRat_contains sp.m1) hc11
    have hdb2 := mulFast_contains (ofRat_contains sp.m2) hc12
    have hρ2 := sqFast_contains hρ
    have hdp0 : p.dp0.Contains ((sp.p0 : ℝ) - (sp.p2 : ℝ)) := by
      have h := ofRat_contains (sp.p0 - sp.p2); push_cast at h; exact h
    have hdp1 : p.dp1.Contains ((sp.p1 : ℝ) - (sp.p2 : ℝ)) := by
      have h := ofRat_contains (sp.p1 - sp.p2); push_cast at h; exact h
    refine ⟨?_, ?_, ?_⟩
    · have heq : faceGradComp (sp.p0 : ℝ) (sp.l0 : ℝ) (sp.m0 : ℝ) ρ u -
          faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) ρ (Real.pi - u - v) =
          ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
          (ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
                    (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
           ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v))) := by
        unfold faceGradComp; ring
      rw [heq]
      exact add_contains hdp0 (add_contains (mulFast_contains hρ2 (sub_contains hda0 hda2))
        (mulFast_contains hρ (sub_contains hdb0 hdb2)))
    · have heq : faceGradComp (sp.p1 : ℝ) (sp.l1 : ℝ) (sp.m1 : ℝ) ρ v -
          faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) ρ (Real.pi - u - v) =
          ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
          (ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
                    (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
           ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v))) := by
        unfold faceGradComp; ring
      rw [heq]
      exact add_contains hdp1 (add_contains (mulFast_contains hρ2 (sub_contains hda1 hda2))
        (mulFast_contains hρ (sub_contains hdb1 hdb2)))
    · have heq : faceGradComp (sp.p0 : ℝ) (sp.l0 : ℝ) (sp.m0 : ℝ) ρ u -
          faceGradComp (sp.p1 : ℝ) (sp.l1 : ℝ) (sp.m1 : ℝ) ρ v =
          (((sp.p0 : ℝ) - (sp.p2 : ℝ)) - ((sp.p1 : ℝ) - (sp.p2 : ℝ))) +
          (ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
                    (Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v))) +
           ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m1 : ℝ) * Real.cos v)) := by
        unfold faceGradComp; ring
      rw [heq]
      exact add_contains (sub_contains hdp0 hdp1)
        (add_contains (mulFast_contains hρ2 (sub_contains hda0 hda1))
          (mulFast_contains hρ (sub_contains hdb0 hdb1)))
  have hp2_le : (sp.p2 : ℝ) * Real.pi ≤ (boundRaw : ℝ) / (S : ℝ) :=
    (face_p2Pi_le_cMaxHi sp0).trans (div_le_div_of_nonneg_right (by exact_mod_cast hcmax) S_pos_real.le)
  have hdp1_eq : p.dp1.lo = 0 → p.dp1.hi = 0 → (sp.p1 : ℝ) = (sp.p2 : ℝ) := by
    intro h0 h1
    have hc : p.dp1.Contains ((sp.p1 : ℝ) - (sp.p2 : ℝ)) := by
      have h := ofRat_contains (sp.p1 - sp.p2); push_cast at h; exact h
    rcases hc with ⟨hc1, hc2⟩
    rw [h0] at hc1; rw [h1] at hc2; simp only [Int.cast_zero, zero_div] at hc1 hc2; linarith
  have hdp0_eq : p.dp0.lo = 0 → p.dp0.hi = 0 → (sp.p0 : ℝ) = (sp.p2 : ℝ) := by
    intro h0 h1
    have hc : p.dp0.Contains ((sp.p0 : ℝ) - (sp.p2 : ℝ)) := by
      have h := ofRat_contains (sp.p0 - sp.p2); push_cast at h; exact h
    rcases hc with ⟨hc1, hc2⟩
    rw [h0] at hc1; rw [h1] at hc2; simp only [Int.cast_zero, zero_div] at hc1 hc2; linarith
  refine ⟨hgrad, ?_, ?_⟩
  · intro hcor
    rcases Bool.or_eq_true_iff.mp hcor with hc0 | hc1
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc0
      rcases hc0 with ⟨⟨⟨⟨⟨hx0, hyhi⟩, hdp1l⟩, hdp1h⟩, hg01⟩, hgy⟩
      have hp12 : (sp.p1 : ℝ) = (sp.p2 : ℝ) := hdp1_eq hdp1l hdp1h
      have hpi_le : Real.pi ≤ (b.y.hi : ℝ) / (S : ℝ) :=
        FixedIv.pi_contains.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hyhi) S_pos_real.le)
      have hle := face_tied_corner_mvt_0Pi sp (ρ := ρ)
        (xHi := (b.x.hi : ℝ) / (S : ℝ)) (yLo := (b.y.lo : ℝ) / (S : ℝ)) (yHi := (b.y.hi : ℝ) / (S : ℝ))
        ht0 hb.1.2 hb.2.1 hsum hpi_le hp12
        (fun u hu v hv => by
          have huv : b.Contains u v := ⟨⟨by simp [hx0, hu.1], hu.2⟩, ⟨hv.1, hv.2⟩⟩
          have hg := (hgrad u v huv).2.2.2
          have hle0 : (g01.hi : ℝ) / (S : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hg01) S_pos_real.le
          unfold faceGradComp at hg; linarith)
        (fun u hu v hv => by
          have huv : b.Contains u v := ⟨⟨by simp [hx0, hu.1], hu.2⟩, ⟨hv.1, hv.2⟩⟩
          have hg := (hgrad u v huv).2.1.1
          have hge0 : 0 ≤ (gy.lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hgy) S_pos_real.le
          unfold faceGradComp at hg; linarith)
      exact hle.trans hp2_le
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
      rcases hc1 with ⟨⟨⟨⟨⟨hxhi, hy0⟩, hdp0l⟩, hdp0h⟩, hg01⟩, hgx⟩
      have hp02 : (sp.p0 : ℝ) = (sp.p2 : ℝ) := hdp0_eq hdp0l hdp0h
      have hpi_le : Real.pi ≤ (b.x.hi : ℝ) / (S : ℝ) :=
        FixedIv.pi_contains.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hxhi) S_pos_real.le)
      have hle := face_tied_corner_mvt_Pi0 sp (ρ := ρ)
        (xLo := (b.x.lo : ℝ) / (S : ℝ)) (xHi := (b.x.hi : ℝ) / (S : ℝ)) (yHi := (b.y.hi : ℝ) / (S : ℝ))
        hb.1.1 ht1 hb.2.2 hsum hpi_le hp02
        (fun u hu v hv => by
          have huv : b.Contains u v := ⟨⟨hu.1, hu.2⟩, ⟨by simp [hy0, hv.1], hv.2⟩⟩
          have hg := (hgrad u v huv).2.2.1
          have hge0 : 0 ≤ (g01.lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hg01) S_pos_real.le
          unfold faceGradComp at hg; linarith)
        (fun u hu v hv => by
          have huv : b.Contains u v := ⟨⟨hu.1, hu.2⟩, ⟨by simp [hy0, hv.1], hv.2⟩⟩
          have hg := (hgrad u v huv).1.1
          have hge0 : 0 ≤ (gx.lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hgx) S_pos_real.le
          unfold faceGradComp at hg; linarith)
      exact hle.trans hp2_le
  · intro ax ay hax hay hex
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hex
    rcases hex with ⟨⟨hrx0, hry0⟩, (⟨rfl, rfl⟩ | ⟨⟨⟨rfl, hyhi⟩, hdp1l⟩, hdp1h⟩) | ⟨⟨⟨hxhi, rfl⟩, hdp0l⟩, hdp0h⟩⟩
    · have hrb_x := mvtRem_bounds_mul (g := gx) hax
      have hrb_y := mvtRem_bounds_mul (g := gy) hay
      rw [hrx0] at hrb_x; rw [hry0] at hrb_y; simp only [Int.cast_zero, zero_div] at hrb_x hrb_y
      have hmvt := directed_mvt_2d
        (f := fun u v => faceObj sp ρ u v (Real.pi - u - v))
        (xLo := (b.x.lo : ℝ) / (S : ℝ)) (xHi := (b.x.hi : ℝ) / (S : ℝ))
        (yLo := (b.y.lo : ℝ) / (S : ℝ)) (yHi := (b.y.hi : ℝ) / (S : ℝ))
        (ax := 0) (ay := 0) (x := t0) (y := t1)
        (gxLo := (gx.lo : ℝ) / (S : ℝ)) (gxHi := (gx.hi : ℝ) / (S : ℝ))
        (gyLo := (gy.lo : ℝ) / (S : ℝ)) (gyHi := (gy.hi : ℝ) / (S : ℝ))
        (by simpa using div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hax.1) S_pos_real.le)
        (by simpa using div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hax.2) S_pos_real.le)
        (by simpa using div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hay.1) S_pos_real.le)
        (by simpa using div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hay.2) S_pos_real.le)
        hb.1.1 hb.1.2 hb.2.1 hb.2.2
        (fun u _ v _ => hasDerivAt_faceObj_t0 sp ρ u v)
        (fun u _ v _ => hasDerivAt_faceObj_t1 sp ρ u v)
        (fun u hu v hv => by
          have hg := (hgrad u v ⟨hu, hv⟩).1; unfold faceGradComp at hg
          exact ⟨by linarith [hg.1], by linarith [hg.2]⟩)
        (fun u hu v hv => by
          have hg := (hgrad u v ⟨hu, hv⟩).2.1; unfold faceGradComp at hg
          exact ⟨by linarith [hg.1], by linarith [hg.2]⟩)
      have hf00 : faceObj sp ρ 0 0 (Real.pi - 0 - 0) = (sp.p2 : ℝ) * Real.pi := by
        unfold faceObj faceLinC faceQuadA faceQuadB; simp
      rw [hf00] at hmvt
      linarith
    · have hp12 : (sp.p1 : ℝ) = (sp.p2 : ℝ) := hdp1_eq hdp1l hdp1h
      have hpi_lt_ay : Real.pi < (ay : ℝ) / (S : ℝ) := by
        have hlt : Real.pi < (piHi : ℝ) / (S : ℝ) := by
          have h128 := pi_lt_piHi128
          have hnum : (piHi128 : ℝ) / (S2 : ℝ) < (piHi : ℝ) / (S : ℝ) := by
            norm_num [piHi128, piHi, S, S2]
          linarith
        exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_right (by exact_mod_cast hyhi) S_pos_real.le)
      have hbylo_lt : b.y.lo < ay := by
        have : (b.y.lo : ℝ) / (S : ℝ) < (ay : ℝ) / (S : ℝ) :=
          lt_of_le_of_lt (hb.2.1.trans (by linarith)) hpi_lt_ay
        have : (b.y.lo : ℝ) < (ay : ℝ) := (div_lt_div_iff_of_pos_right S_pos_real).mp this
        exact_mod_cast this
      have hgy_nn : 0 ≤ gy.lo := mvtRem_zero_lo_ge_zero hry0 hbylo_lt
      have hpi_le_by : Real.pi ≤ (b.y.hi : ℝ) / (S : ℝ) :=
        le_of_lt (hpi_lt_ay.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hay.2) S_pos_real.le))
      have hf0pi : faceObj sp ρ 0 Real.pi (Real.pi - 0 - Real.pi) = (sp.p2 : ℝ) * Real.pi := by
        unfold faceObj faceLinC faceQuadA faceQuadB; rw [hp12]; simp
      have hstep1 : faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤
          faceObj sp ρ t0 Real.pi (Real.pi - t0 - Real.pi) := by
        have hm := directed_mvt_1d (f := fun v => faceObj sp ρ t0 v (Real.pi - t0 - v))
          (lo := t1) (hi := Real.pi) (a := Real.pi) (x := t1)
          (gLo := (gy.lo : ℝ) / (S : ℝ)) (gHi := (gy.hi : ℝ) / (S : ℝ))
          (by linarith) le_rfl le_rfl (by linarith)
          (fun v _ => hasDerivAt_faceObj_t1 sp ρ t0 v)
          (fun v hv => by
            have hg := (hgrad t0 v ⟨hb.1, ⟨hb.2.1.trans hv.1, hv.2.trans hpi_le_by⟩⟩).2.1
            unfold faceGradComp at hg; exact ⟨by linarith [hg.1], by linarith [hg.2]⟩)
        have hgyR : 0 ≤ (gy.lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hgy_nn) S_pos_real.le
        have h1 : max 0 ((gy.hi : ℝ) / (S : ℝ)) * (Real.pi - Real.pi) = 0 := by simp
        have h2 : max 0 (-((gy.lo : ℝ) / (S : ℝ))) * (Real.pi - t1) = 0 := by
          rw [max_eq_left (by linarith : -((gy.lo : ℝ) / (S : ℝ)) ≤ 0), zero_mul]
        rw [h1, h2, max_self] at hm; linarith
      have hstep2 : faceObj sp ρ t0 Real.pi (Real.pi - t0 - Real.pi) ≤
          faceObj sp ρ 0 Real.pi (Real.pi - 0 - Real.pi) := by
        by_cases ht00 : t0 = 0
        · rw [ht00]
        · have hxhi_gt : 0 < b.x.hi := by
            have : (0 : ℝ) < (b.x.hi : ℝ) / (S : ℝ) := lt_of_lt_of_le (lt_of_le_of_ne ht0 (Ne.symm ht00)) hb.1.2
            have : (0 : ℝ) < (b.x.hi : ℝ) := by linarith [(lt_div_iff₀ S_pos_real).mp this]
            exact_mod_cast this
          have hgx_np : gx.hi ≤ 0 := mvtRem_zero_hi_le_zero hrx0 hxhi_gt
          have hbxlo0 : (b.x.lo : ℝ) / (S : ℝ) ≤ 0 := by
            simpa using div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hax.1) S_pos_real.le
          have hm := directed_mvt_1d (f := fun u => faceObj sp ρ u Real.pi (Real.pi - u - Real.pi))
            (lo := 0) (hi := t0) (a := 0) (x := t0)
            (gLo := (gx.lo : ℝ) / (S : ℝ)) (gHi := (gx.hi : ℝ) / (S : ℝ))
            le_rfl ht0 ht0 le_rfl
            (fun u _ => hasDerivAt_faceObj_t0 sp ρ u Real.pi)
            (fun u hu => by
              have hg := (hgrad u Real.pi ⟨⟨hbxlo0.trans hu.1, hu.2.trans hb.1.2⟩,
                ⟨hb.2.1.trans (by linarith), hpi_le_by⟩⟩).1
              unfold faceGradComp at hg; exact ⟨by linarith [hg.1], by linarith [hg.2]⟩)
          have hgxR : (gx.hi : ℝ) / (S : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hgx_np) S_pos_real.le
          have h1 : max 0 ((gx.hi : ℝ) / (S : ℝ)) * (t0 - 0) = 0 := by
            rw [max_eq_left hgxR, zero_mul]
          have h2 : max 0 (-((gx.lo : ℝ) / (S : ℝ))) * (0 - 0) = 0 := by simp
          rw [h1, h2, max_self] at hm; linarith
      linarith
    · have hp02 : (sp.p0 : ℝ) = (sp.p2 : ℝ) := hdp0_eq hdp0l hdp0h
      have hpi_lt_ax : Real.pi < (ax : ℝ) / (S : ℝ) := by
        have hlt : Real.pi < (piHi : ℝ) / (S : ℝ) := by
          have h128 := pi_lt_piHi128
          have hnum : (piHi128 : ℝ) / (S2 : ℝ) < (piHi : ℝ) / (S : ℝ) := by
            norm_num [piHi128, piHi, S, S2]
          linarith
        exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_right (by exact_mod_cast hxhi) S_pos_real.le)
      have hbxlo_lt : b.x.lo < ax := by
        have : (b.x.lo : ℝ) / (S : ℝ) < (ax : ℝ) / (S : ℝ) :=
          lt_of_le_of_lt (hb.1.1.trans (by linarith)) hpi_lt_ax
        have : (b.x.lo : ℝ) < (ax : ℝ) := (div_lt_div_iff_of_pos_right S_pos_real).mp this
        exact_mod_cast this
      have hgx_nn : 0 ≤ gx.lo := mvtRem_zero_lo_ge_zero hrx0 hbxlo_lt
      have hpi_le_bx : Real.pi ≤ (b.x.hi : ℝ) / (S : ℝ) :=
        le_of_lt (hpi_lt_ax.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hax.2) S_pos_real.le))
      have hfpi0 : faceObj sp ρ Real.pi 0 (Real.pi - Real.pi - 0) = (sp.p2 : ℝ) * Real.pi := by
        unfold faceObj faceLinC faceQuadA faceQuadB; rw [hp02]; simp
      have hstep1 : faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤
          faceObj sp ρ Real.pi t1 (Real.pi - Real.pi - t1) := by
        have hm := directed_mvt_1d (f := fun u => faceObj sp ρ u t1 (Real.pi - u - t1))
          (lo := t0) (hi := Real.pi) (a := Real.pi) (x := t0)
          (gLo := (gx.lo : ℝ) / (S : ℝ)) (gHi := (gx.hi : ℝ) / (S : ℝ))
          (by linarith) le_rfl le_rfl (by linarith)
          (fun u _ => hasDerivAt_faceObj_t0 sp ρ u t1)
          (fun u hu => by
            have hg := (hgrad u t1 ⟨⟨hb.1.1.trans hu.1, hu.2.trans hpi_le_bx⟩, hb.2⟩).1
            unfold faceGradComp at hg; exact ⟨by linarith [hg.1], by linarith [hg.2]⟩)
        have hgxR : 0 ≤ (gx.lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hgx_nn) S_pos_real.le
        have h1 : max 0 ((gx.hi : ℝ) / (S : ℝ)) * (Real.pi - Real.pi) = 0 := by simp
        have h2 : max 0 (-((gx.lo : ℝ) / (S : ℝ))) * (Real.pi - t0) = 0 := by
          rw [max_eq_left (by linarith : -((gx.lo : ℝ) / (S : ℝ)) ≤ 0), zero_mul]
        rw [h1, h2, max_self] at hm; linarith
      have hstep2 : faceObj sp ρ Real.pi t1 (Real.pi - Real.pi - t1) ≤
          faceObj sp ρ Real.pi 0 (Real.pi - Real.pi - 0) := by
        by_cases ht10 : t1 = 0
        · rw [ht10]
        · have hyhi_gt : 0 < b.y.hi := by
            have : (0 : ℝ) < (b.y.hi : ℝ) / (S : ℝ) := lt_of_lt_of_le (lt_of_le_of_ne ht1 (Ne.symm ht10)) hb.2.2
            have : (0 : ℝ) < (b.y.hi : ℝ) := by linarith [(lt_div_iff₀ S_pos_real).mp this]
            exact_mod_cast this
          have hgy_np : gy.hi ≤ 0 := mvtRem_zero_hi_le_zero hry0 hyhi_gt
          have hbylo0 : (b.y.lo : ℝ) / (S : ℝ) ≤ 0 := by
            simpa using div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hay.1) S_pos_real.le
          have hm := directed_mvt_1d (f := fun v => faceObj sp ρ Real.pi v (Real.pi - Real.pi - v))
            (lo := 0) (hi := t1) (a := 0) (x := t1)
            (gLo := (gy.lo : ℝ) / (S : ℝ)) (gHi := (gy.hi : ℝ) / (S : ℝ))
            le_rfl ht1 ht1 le_rfl
            (fun v _ => hasDerivAt_faceObj_t1 sp ρ Real.pi v)
            (fun v hv => by
              have hg := (hgrad Real.pi v ⟨⟨hb.1.1.trans (by linarith), hpi_le_bx⟩,
                ⟨hbylo0.trans hv.1, hv.2.trans hb.2.2⟩⟩).2.1
              unfold faceGradComp at hg; exact ⟨by linarith [hg.1], by linarith [hg.2]⟩)
          have hgyR : (gy.hi : ℝ) / (S : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hgy_np) S_pos_real.le
          have h1 : max 0 ((gy.hi : ℝ) / (S : ℝ)) * (t1 - 0) = 0 := by
            rw [max_eq_left hgyR, zero_mul]
          have h2 : max 0 (-((gy.lo : ℝ) / (S : ℝ))) * (0 - 0) = 0 := by simp
          rw [h1, h2, max_self] at hm; linarith
      linarith

theorem faceStepWithTrig_sound (sp0 : FaceSpec) {boundRaw : Int} {b : Box2}
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : FixedIv}
    (htrig : FaceTrigValid b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2)
    (hcmax : (toFastFaceIv sp0).cMaxHi ≤ boundRaw)
    (hcan : (canonicalizeFaceSpec sp0).ordered = false →
      ((canonicalizeFaceSpec sp0).p0 : ℝ) ≤ ((canonicalizeFaceSpec sp0).p2 : ℝ) ∧
      ((canonicalizeFaceSpec sp0).p1 : ℝ) ≤ ((canonicalizeFaceSpec sp0).p2 : ℝ))
    (hstep : faceStepWithTrig (toFastFaceIv sp0) boundRaw b
      s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 = .ok)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain (canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hb : b.Contains t0 t1) :
    faceObj (canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
  set p := toFastFaceIv sp0
  set sp := canonicalizeFaceSpec sp0
  rcases hdom with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, hord⟩
  have ht2_eq : t2 = Real.pi - t0 - t1 := by linarith
  subst ht2_eq
  have hsum_le : t0 + t1 ≤ Real.pi := by linarith
  have hdom' : FaceDomain sp.ordered ρ t0 t1 (Real.pi - t0 - t1) :=
    ⟨hρ0, hρ1, ht0, ht1, ht2, by linarith, hord⟩
  have hfeas := htrig.feas t0 t1 hb ht0 ht1 hsum_le
  have hfull := htrig.full t0 t1 hb
  have hc_c : (FixedIv.add p.p2Pi (FixedIv.add (mulFast p.dp0 b.x) (mulFast p.dp1 b.y))).Contains
      (faceLinC sp t0 t1 (Real.pi - t0 - t1)) := by
    have heq : faceLinC sp t0 t1 (Real.pi - t0 - t1) =
        (sp.p2 : ℝ) * Real.pi + (((sp.p0 - sp.p2 : Rat) : ℝ) * t0 + ((sp.p1 - sp.p2 : Rat) : ℝ) * t1) := by
      unfold faceLinC; push_cast; ring
    rw [heq]
    exact add_contains (mulRatPi_contains sp.p2)
      (add_contains (mulFast_contains (ofRat_contains _) hb.1) (mulFast_contains (ofRat_contains _) hb.2))
  have ha_c : (FixedIv.add (FixedIv.add (FixedIv.add area2 (mulFast p.l0 s0sq)) (mulFast p.l1 s1sq))
      (mulFast p.l2 s2sq)).Contains (faceQuadA sp t0 t1 (Real.pi - t0 - t1)) := by
    unfold faceQuadA
    exact add_contains (add_contains (add_contains hfeas.2.2.2.2.2.2.1
      (mulFast_contains (ofRat_contains sp.l0) hfeas.2.2.2.1))
      (mulFast_contains (ofRat_contains sp.l1) hfeas.2.2.2.2.1))
      (mulFast_contains (ofRat_contains sp.l2) hfeas.2.2.2.2.2.1)
  have hb0_c : (FixedIv.add (FixedIv.add (mulFast p.m0 s0) (mulFast p.m1 s1)) (mulFast p.m2 s2)).Contains
      (faceQuadB sp t0 t1 (Real.pi - t0 - t1)) := by
    unfold faceQuadB
    exact add_contains (add_contains (mulFast_contains (ofRat_contains sp.m0) hfeas.1)
      (mulFast_contains (ofRat_contains sp.m1) hfeas.2.1))
      (mulFast_contains (ofRat_contains sp.m2) hfeas.2.2.1)
  have htri := face_b_tri_identity sp (t0 := t0) (t1 := t1) (t2 := Real.pi - t0 - t1) (by ring)
  have hbF2_c : (FixedIv.add (mulFast (FixedIv.add p.m0 (mulFast p.m2 c1_1)) s0)
      (mulFast (FixedIv.add p.m1 (mulFast p.m2 c1_0)) s1)).Contains
      (faceQuadB sp t0 t1 (Real.pi - t0 - t1)) := by
    rw [htri.1]
    exact add_contains
      (mulFast_contains (add_contains (ofRat_contains sp.m0) (mulFast_contains (ofRat_contains sp.m2) hfull.2.2.2.2.2.1)) hfeas.1)
      (mulFast_contains (add_contains (ofRat_contains sp.m1) (mulFast_contains (ofRat_contains sp.m2) hfull.2.2.1)) hfeas.2.1)
  have hbF1_c : (FixedIv.add (mulFast (FixedIv.add p.m0 (mulFast p.m1 c1_2)) s0)
      (mulFast (FixedIv.add p.m2 (mulFast p.m1 c1_0)) s2)).Contains
      (faceQuadB sp t0 t1 (Real.pi - t0 - t1)) := by
    rw [htri.2.1]
    exact add_contains
      (mulFast_contains (add_contains (ofRat_contains sp.m0) (mulFast_contains (ofRat_contains sp.m1) hfull.2.2.2.2.2.2.2.2)) hfeas.1)
      (mulFast_contains (add_contains (ofRat_contains sp.m2) (mulFast_contains (ofRat_contains sp.m1) hfull.2.2.1)) hfeas.2.2.1)
  have hbF0_c : (FixedIv.add (mulFast (FixedIv.add p.m1 (mulFast p.m0 c1_2)) s1)
      (mulFast (FixedIv.add p.m2 (mulFast p.m0 c1_1)) s2)).Contains
      (faceQuadB sp t0 t1 (Real.pi - t0 - t1)) := by
    rw [htri.2.2]
    exact add_contains
      (mulFast_contains (add_contains (ofRat_contains sp.m1) (mulFast_contains (ofRat_contains sp.m0) hfull.2.2.2.2.2.2.2.2)) hfeas.2.1)
      (mulFast_contains (add_contains (ofRat_contains sp.m2) (mulFast_contains (ofRat_contains sp.m0) hfull.2.2.2.2.2.1)) hfeas.2.2.1)
  have hb_c := interFast_contains (interFast_contains hb0_c hbF2_c) (interFast_contains hbF1_c hbF0_c)
  set cIv := FixedIv.add p.p2Pi (FixedIv.add (mulFast p.dp0 b.x) (mulFast p.dp1 b.y))
  set aIv := FixedIv.add (FixedIv.add (FixedIv.add area2 (mulFast p.l0 s0sq)) (mulFast p.l1 s1sq)) (mulFast p.l2 s2sq)
  set bIv := interFast
    (interFast
      (FixedIv.add (FixedIv.add (mulFast p.m0 s0) (mulFast p.m1 s1)) (mulFast p.m2 s2))
      (FixedIv.add (mulFast (FixedIv.add p.m0 (mulFast p.m2 c1_1)) s0) (mulFast (FixedIv.add p.m1 (mulFast p.m2 c1_0)) s1)))
    (interFast
      (FixedIv.add (mulFast (FixedIv.add p.m0 (mulFast p.m1 c1_2)) s0) (mulFast (FixedIv.add p.m2 (mulFast p.m1 c1_0)) s2))
      (FixedIv.add (mulFast (FixedIv.add p.m1 (mulFast p.m0 c1_2)) s1) (mulFast (FixedIv.add p.m2 (mulFast p.m0 c1_1)) s2)))
  unfold faceStepWithTrig at hstep
  dsimp only at hstep
  by_cases hnat : cIv.hi + quadMax01UpperIvFast aIv bIv ≤ boundRaw
  · have hq := quadMax01UpperIvFast_sound ha_c hb_c hρ0 hρ1
    have hnatR : (cIv.hi : ℝ) / (S : ℝ) +
        (quadMax01UpperIvFast aIv bIv : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) S_pos_real.le
    unfold faceObj; linarith [hc_c.2]
  · change (if cIv.hi + quadMax01UpperIvFast aIv bIv ≤ boundRaw then (StepRes.ok : StepRes Box2) else _) = .ok at hstep
    simp only [hnat, ↓reduceIte] at hstep
    -- First check ρ = 0 bound (already proved by `hcmax`)
    have hρ0_bound : faceObj sp 0 t0 t1 (Real.pi - t0 - t1) ≤ (boundRaw : ℝ) / (S : ℝ) := by
      have h1 := face_c_le_cMaxHi sp0 hdom' hcan
      have h2 : ((toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcmax) S_pos_real.le
      unfold faceObj; simp; linarith
    -- Prove ρ = 1 bound from `rho1Res = 0`
    have hbx_ord : b.x.lo ≤ b.x.hi := by
      have h1 := (contains_iff_mul b.x t0).mp hb.1; exact_mod_cast (h1.1.trans h1.2)
    have hby_ord : b.y.lo ≤ b.y.hi := by
      have h1 := (contains_iff_mul b.y t1).mp hb.2; exact_mod_cast (h1.1.trans h1.2)
    set da0 := FixedIv.add c2_0 (mulFast p.l0 s2_0)
    set da1 := FixedIv.add c2_1 (mulFast p.l1 s2_1)
    set da2 := FixedIv.add c2_2 (mulFast p.l2 s2_2)
    set daX := FixedIv.sub da0 da2
    set daY := FixedIv.sub da1 da2
    set db0 := mulFast p.m0 c1_0
    set db1 := mulFast p.m1 c1_1
    set db2 := mulFast p.m2 c1_2
    set dbX := FixedIv.sub db0 db2
    set dbY := FixedIv.sub db1 db2
    set gx1 := FixedIv.add p.dp0 (FixedIv.add daX dbX)
    set gy1 := FixedIv.add p.dp1 (FixedIv.add daY dbY)
    set g101 := FixedIv.add (FixedIv.sub p.dp0 p.dp1) (FixedIv.add (FixedIv.sub da0 da1) (FixedIv.sub db0 db1))
    set ax1 := mvtAnchor b.x gx1
    set ay1 := mvtAnchor b.y gy1
    set rx1 := mvtRem b.x gx1 ax1
    set ry1 := mvtRem b.y gy1 ay1
    set rho1Res : UInt8 :=
      if (((b.x.lo == 0 && piHi ≤ b.y.hi && p.dp1.lo == 0 && p.dp1.hi == 0) && g101.hi ≤ 0 && 0 ≤ gy1.lo) ||
          ((piHi ≤ b.x.hi && b.y.lo == 0 && p.dp0.lo == 0 && p.dp0.hi == 0) && 0 ≤ g101.lo && 0 ≤ gx1.lo) ||
          (rx1 == 0 && ry1 == 0 &&
            ((ax1 == 0 && ay1 == 0) ||
             (ax1 == 0 && piHi ≤ ay1 && p.dp1.lo == 0 && p.dp1.hi == 0) ||
             (piHi ≤ ax1 && ay1 == 0 && p.dp0.lo == 0 && p.dp0.hi == 0)))) = true then 0
      else if (FixedIv.add (FixedIv.add (evalFacePtCAB p ax1 ay1).1 (evalFacePtCAB p ax1 ay1).2.1)
        (evalFacePtCAB p ax1 ay1).2.2).hi + rx1 + ry1 ≤ boundRaw then 0
      else if (0 ≤ ax1 && 0 ≤ ay1 && ax1 + ay1 ≤ piLo && (!p.ordered || ax1 ≤ ay1 && ax1 + 2 * ay1 ≤ piLo)) &&
          boundRaw < (FixedIv.add (FixedIv.add (evalFacePtCAB p ax1 ay1).1 (evalFacePtCAB p ax1 ay1).2.1)
            (evalFacePtCAB p ax1 ay1).2.2).lo then 1 else 2
    have hrho1_ne1 : (rho1Res == 1) = false := by
      cases h1 : (rho1Res == 1)
      · rfl
      · simp only [h1, ↓reduceIte] at hstep; cases hstep
    have hrho1_ne2 : (rho1Res == 2) = false := by
      cases h2 : (rho1Res == 2)
      · rfl
      · simp only [hrho1_ne1, Bool.false_eq_true, ↓reduceIte, h2] at hstep; cases hstep
    simp only [hrho1_ne1, hrho1_ne2, Bool.false_eq_true, ↓reduceIte] at hstep
    have hrho1_zero : rho1Res = 0 := by
      have hne1 : rho1Res ≠ 1 := by intro heq; rw [heq] at hrho1_ne1; cases hrho1_ne1
      have hne2 : rho1Res ≠ 2 := by intro heq; rw [heq] at hrho1_ne2; cases hrho1_ne2
      dsimp only [rho1Res] at hne1 hne2 ⊢
      split_ifs at hne1 hne2 ⊢ <;> first | rfl | exact absurd rfl hne1 | exact absurd rfl hne2
    have hrho1_spec := face_fixed_rho_mvt_S64 sp0 htrig hcmax (ρBox := FixedIv.one) (ρ := 1)
      one_contains hb ht0 ht1 hsum_le
    have hmul1 : ∀ z : FixedIv, mulFast FixedIv.one z = z := by
      intro z; unfold mulFast FixedIv.one
      have hS0 : (0 : Int) ≤ S := S_pos.le
      have hf : ∀ k : Int, fdivS (S * k) = k := fun k => by
        rw [fdivS_eq_fdivPos]; unfold fdivPos; exact Int.mul_ediv_cancel_left k (ne_of_gt S_pos)
      have hc : ∀ k : Int, cdivS (S * k) = k := fun k => by
        rw [cdivS_eq_cdivPos]; unfold cdivPos
        have : -(S * k) = S * (-k) := by ring
        rw [this, Int.mul_ediv_cancel_left (-k) (ne_of_gt S_pos)]; omega
      simp only [hS0, ↓reduceIte, ite_self, hf, hc]
    have h1sq : sqFast FixedIv.one = FixedIv.one := by decide
    have hgx1_eq : FixedIv.add p.dp0 (FixedIv.add (mulFast (sqFast FixedIv.one) daX) (mulFast FixedIv.one dbX)) = gx1 := by
      rw [h1sq, hmul1, hmul1]
    have hgy1_eq : FixedIv.add p.dp1 (FixedIv.add (mulFast (sqFast FixedIv.one) daY) (mulFast FixedIv.one dbY)) = gy1 := by
      rw [h1sq, hmul1, hmul1]
    have hg101_eq : FixedIv.add (FixedIv.sub p.dp0 p.dp1)
        (FixedIv.add (mulFast (sqFast FixedIv.one) (FixedIv.sub da0 da1))
          (mulFast FixedIv.one (FixedIv.sub db0 db1))) = g101 := by
      rw [h1sq, hmul1, hmul1]
    have hρ1_bound : faceObj sp 1 t0 t1 (Real.pi - t0 - t1) ≤ (boundRaw : ℝ) / (S : ℝ) := by
      by_cases hfast1 : (((b.x.lo == 0 && piHi ≤ b.y.hi && p.dp1.lo == 0 && p.dp1.hi == 0) && g101.hi ≤ 0 && 0 ≤ gy1.lo) ||
          ((piHi ≤ b.x.hi && b.y.lo == 0 && p.dp0.lo == 0 && p.dp0.hi == 0) && 0 ≤ g101.lo && 0 ≤ gx1.lo) ||
          (rx1 == 0 && ry1 == 0 &&
            ((ax1 == 0 && ay1 == 0) ||
             (ax1 == 0 && piHi ≤ ay1 && p.dp1.lo == 0 && p.dp1.hi == 0) ||
             (piHi ≤ ax1 && ay1 == 0 && p.dp0.lo == 0 && p.dp0.hi == 0)))) = true
      · rcases Bool.or_eq_true_iff.mp hfast1 with hcor | hex
        · exact hrho1_spec.2.1 (by rwa [hgx1_eq, hgy1_eq, hg101_eq])
        · exact hrho1_spec.2.2 ax1 ay1 (mvtAnchor_mem hbx_ord) (mvtAnchor_mem hby_ord)
            (by rwa [hgx1_eq, hgy1_eq])
      · have hv1_ok : (FixedIv.add (FixedIv.add (evalFacePtCAB p ax1 ay1).1 (evalFacePtCAB p ax1 ay1).2.1)
            (evalFacePtCAB p ax1 ay1).2.2).hi + rx1 + ry1 ≤ boundRaw := by
          by_contra hnot
          have h0 : rho1Res = 0 := hrho1_zero
          dsimp only [rho1Res] at h0
          rw [Bool.eq_false_iff.mpr hfast1] at h0
          simp only [Bool.false_eq_true, ↓reduceIte, hnot] at h0
          split_ifs at h0 <;> cases h0
        have hax := mvtAnchor_mem (g := gx1) hbx_ord
        have hay := mvtAnchor_mem (g := gy1) hby_ord
        have hrb_x := mvtRem_bounds_mul (g := gx1) hax
        have hrb_y := mvtRem_bounds_mul (g := gy1) hay
        have hmvt := directed_mvt_2d
          (f := fun u v => faceObj sp 1 u v (Real.pi - u - v))
          (xLo := (b.x.lo : ℝ) / (S : ℝ)) (xHi := (b.x.hi : ℝ) / (S : ℝ))
          (yLo := (b.y.lo : ℝ) / (S : ℝ)) (yHi := (b.y.hi : ℝ) / (S : ℝ))
          (ax := (ax1 : ℝ) / (S : ℝ)) (ay := (ay1 : ℝ) / (S : ℝ)) (x := t0) (y := t1)
          (gxLo := (gx1.lo : ℝ) / (S : ℝ)) (gxHi := (gx1.hi : ℝ) / (S : ℝ))
          (gyLo := (gy1.lo : ℝ) / (S : ℝ)) (gyHi := (gy1.hi : ℝ) / (S : ℝ))
          (div_le_div_of_nonneg_right (by exact_mod_cast hax.1) S_pos_real.le)
          (div_le_div_of_nonneg_right (by exact_mod_cast hax.2) S_pos_real.le)
          (div_le_div_of_nonneg_right (by exact_mod_cast hay.1) S_pos_real.le)
          (div_le_div_of_nonneg_right (by exact_mod_cast hay.2) S_pos_real.le)
          hb.1.1 hb.1.2 hb.2.1 hb.2.2
          (fun u _ v _ => hasDerivAt_faceObj_t0 sp 1 u v)
          (fun u _ v _ => hasDerivAt_faceObj_t1 sp 1 u v)
          (fun u hu v hv => by
            have hg := (hrho1_spec.1 u v ⟨hu, hv⟩).1; rw [hgx1_eq] at hg
            unfold faceGradComp at hg; exact ⟨by linarith [hg.1], by linarith [hg.2]⟩)
          (fun u hu v hv => by
            have hg := (hrho1_spec.1 u v ⟨hu, hv⟩).2.1; rw [hgy1_eq] at hg
            unfold faceGradComp at hg; exact ⟨by linarith [hg.1], by linarith [hg.2]⟩)
        have hpt := evalFacePtCAB_contains sp0 ax1 ay1
        have hv1_c : (FixedIv.add (FixedIv.add (evalFacePtCAB p ax1 ay1).1 (evalFacePtCAB p ax1 ay1).2.1)
            (evalFacePtCAB p ax1 ay1).2.2).Contains
            (faceObj sp 1 ((ax1 : ℝ) / (S : ℝ)) ((ay1 : ℝ) / (S : ℝ))
              (Real.pi - (ax1 : ℝ) / (S : ℝ) - (ay1 : ℝ) / (S : ℝ))) := by
          unfold faceObj; simp only [one_pow, mul_one]
          exact add_contains (add_contains hpt.1 hpt.2.1) hpt.2.2
        have hv1_okR : ((FixedIv.add (FixedIv.add (evalFacePtCAB p ax1 ay1).1 (evalFacePtCAB p ax1 ay1).2.1)
            (evalFacePtCAB p ax1 ay1).2.2).hi : ℝ) / (S : ℝ) +
            (rx1 : ℝ) / (S : ℝ) + (ry1 : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
          have h1 : (((FixedIv.add (FixedIv.add (evalFacePtCAB p ax1 ay1).1 (evalFacePtCAB p ax1 ay1).2.1)
              (evalFacePtCAB p ax1 ay1).2.2).hi + rx1 + ry1 : Int) : ℝ) / (S : ℝ) ≤
              (boundRaw : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hv1_ok) S_pos_real.le
          push_cast at h1; linarith [add_div ((FixedIv.add (FixedIv.add (evalFacePtCAB p ax1 ay1).1
            (evalFacePtCAB p ax1 ay1).2.1) (evalFacePtCAB p ax1 ay1).2.2).hi : ℝ) (rx1 : ℝ) (S : ℝ),
            add_div (((FixedIv.add (FixedIv.add (evalFacePtCAB p ax1 ay1).1 (evalFacePtCAB p ax1 ay1).2.1)
              (evalFacePtCAB p ax1 ay1).2.2).hi : ℝ) + (rx1 : ℝ)) (ry1 : ℝ) (S : ℝ)]
        linarith [hv1_c.2]
    -- Now bound `faceObj sp ρ t0 t1 t2` by `max(ρ=0, ρ=1, interior ρ*)`.
    set aVal := faceQuadA sp t0 t1 (Real.pi - t0 - t1)
    set bVal := faceQuadB sp t0 t1 (Real.pi - t0 - t1)
    set cVal := faceLinC sp t0 t1 (Real.pi - t0 - t1)
    have hq_le := quad_le_quadMax01 (a := aVal) (b := bVal) hρ0 hρ1
    unfold quadMax01 at hq_le
    by_cases hint : aVal < 0 ∧ 0 < bVal ∧ bVal + 2 * aVal < 0
    · rcases hint with ⟨ha_lt, hb_pos, hba_lt⟩
      -- Interior maximizer `ρ* = -bVal / (2 * aVal) ∈ (0, 1)`.
      set ρStar : ℝ := -bVal / (2 * aVal)
      have hρs0 : 0 ≤ ρStar := by
        dsimp only [ρStar]; exact div_nonneg_of_nonpos (by linarith) (by linarith)
      have hρs1 : ρStar ≤ 1 := by
        dsimp only [ρStar]; rw [div_le_iff_of_neg (by linarith)]; linarith
      have hobj_le_star : faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤
          faceObj sp ρStar t0 t1 (Real.pi - t0 - t1) := by
        have hdiff : faceObj sp ρStar t0 t1 (Real.pi - t0 - t1) -
            faceObj sp ρ t0 t1 (Real.pi - t0 - t1) = -aVal * (ρ - ρStar) ^ 2 := by
          change (cVal + aVal * ρStar ^ 2 + bVal * ρStar) - (cVal + aVal * ρ ^ 2 + bVal * ρ) =
            -aVal * (ρ - ρStar) ^ 2
          dsimp only [ρStar]
          field_simp [ha_lt.ne]; ring
        have hnn : 0 ≤ -aVal * (ρ - ρStar) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      -- Show `needInt = true`.
      have hnoInt_false : p.noInt = false := by
        by_contra hni
        have hni' : (toFastFaceIv sp0).noInt = true := Bool.eq_true_of_not_eq_false hni
        dsimp only [toFastFaceIv] at hni'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hni'
        change (sp.m0.num ≤ 0 ∧ sp.m1.num ≤ 0) ∧ sp.m2.num ≤ 0 at hni'
        rcases hni' with ⟨⟨hm0, hm1⟩, hm2⟩
        have hm0R : (sp.m0 : ℝ) ≤ 0 := by rw [Rat.cast_def]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) (by positivity)
        have hm1R : (sp.m1 : ℝ) ≤ 0 := by rw [Rat.cast_def]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm1) (by positivity)
        have hm2R : (sp.m2 : ℝ) ≤ 0 := by rw [Rat.cast_def]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm2) (by positivity)
        have hs0_nn := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
        have hs1_nn := Real.sin_nonneg_of_nonneg_of_le_pi ht1 (by linarith)
        have hs2_nn := Real.sin_nonneg_of_nonneg_of_le_pi ht2 (by linarith)
        have : bVal ≤ 0 := by
          dsimp only [bVal]
          unfold faceQuadB
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hm0R hs0_nn,
            mul_nonpos_of_nonpos_of_nonneg hm1R hs1_nn,
            mul_nonpos_of_nonpos_of_nonneg hm2R hs2_nn]
        linarith
      have haIv_lo : aIv.lo < 0 := by
        have hlt : (aIv.lo : ℝ) / (S : ℝ) < 0 := lt_of_le_of_lt ha_c.1 ha_lt
        have : (aIv.lo : ℝ) < 0 := by
          have hm := mul_lt_mul_of_pos_right hlt S_pos_real
          rwa [div_mul_cancel₀ _ S_ne_zero_real, zero_mul] at hm
        exact_mod_cast this
      have hbIv_hi : 0 < bIv.hi := by
        have hlt : (0 : ℝ) < (bIv.hi : ℝ) / (S : ℝ) := lt_of_lt_of_le hb_pos hb_c.2
        have : (0 : ℝ) < (bIv.hi : ℝ) := by
          have hm := mul_lt_mul_of_pos_right hlt S_pos_real
          rwa [div_mul_cancel₀ _ S_ne_zero_real, zero_mul] at hm
        exact_mod_cast this
      have hbaIv_lo : (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0 := by
        have hba_c := add_contains hb_c (by simpa using scaleInt_contains 2 ha_c)
        have hlt : ((FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo : ℝ) / (S : ℝ) < 0 := lt_of_le_of_lt hba_c.1 hba_lt
        have : ((FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo : ℝ) < 0 := by
          have hm := mul_lt_mul_of_pos_right hlt S_pos_real
          rwa [div_mul_cancel₀ _ S_ne_zero_real, zero_mul] at hm
        exact_mod_cast this
      have hneed_true : (!p.noInt && aIv.lo < 0 && 0 < bIv.hi &&
          (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0) = true := by
        simp [hnoInt_false, haIv_lo, hbIv_hi, hbaIv_lo]
      change (if (!(!p.noInt && aIv.lo < 0 && 0 < bIv.hi &&
          (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0)) = true then (StepRes.ok : StepRes Box2) else _) = .ok at hstep
      rw [hneed_true] at hstep
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases halg : cIv.hi + min (-aIv.lo) (cdivPos bIv.hi 2) ≤ boundRaw
      · have hv_le := quad_vertex_le_bounds ha_lt hb_pos.le hba_lt.le
        have halg1 : -aVal ≤ (-(aIv.lo) : ℝ) / (S : ℝ) := by
          rw [neg_div]; linarith [ha_c.1]
        have halg2 : bVal / 2 ≤ (cdivPos bIv.hi 2 : ℝ) / (S : ℝ) := by
          have hc2 := real_le_cdivPos bIv.hi 2 (by norm_num)
          have hdiv := div_le_div_of_nonneg_right hc2 S_pos_real.le
          have h2 : bVal / 2 ≤ (bIv.hi : ℝ) / 2 / (S : ℝ) := by
            have := div_le_div_of_nonneg_right hb_c.2 (by norm_num : (0 : ℝ) ≤ 2)
            have hcomm : (bIv.hi : ℝ) / (S : ℝ) / 2 = (bIv.hi : ℝ) / 2 / (S : ℝ) := by ring
            linarith
          linarith
        have halg_le : -bVal ^ 2 / (4 * aVal) ≤ ((min (-aIv.lo) (cdivPos bIv.hi 2) : Int) : ℝ) / (S : ℝ) := by
          rw [Int.cast_min, Int.cast_neg, min_div_of_nonneg _ _ S_pos_real.le]
          exact le_min (hv_le.1.trans halg1) (hv_le.2.trans halg2)
        have hsumR : (cIv.hi : ℝ) / (S : ℝ) + ((min (-aIv.lo) (cdivPos bIv.hi 2) : Int) : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast halg) S_pos_real.le
        have hstar_eq : faceObj sp ρStar t0 t1 (Real.pi - t0 - t1) = cVal + (-bVal ^ 2 / (4 * aVal)) := by
          change cVal + aVal * ρStar ^ 2 + bVal * ρStar = cVal + (-bVal ^ 2 / (4 * aVal))
          dsimp only [ρStar]; field_simp [ha_lt.ne]; ring
        linarith [hc_c.2]
      · change (if cIv.hi + min (-aIv.lo) (cdivPos bIv.hi 2) ≤ boundRaw then (StepRes.ok : StepRes Box2) else _) = .ok at hstep
        simp only [halg, ↓reduceIte] at hstep
        set aFull := FixedIv.add (FixedIv.add (FixedIv.add area2f (mulFast p.l0 s0sq)) (mulFast p.l1 s1sq)) (mulFast p.l2 s2fsq)
        set bFull := FixedIv.add (FixedIv.add (mulFast p.m0 s0) (mulFast p.m1 s1)) (mulFast p.m2 s2f)
        have haFull_c : aFull.Contains aVal := by
          unfold aVal faceQuadA
          exact add_contains (add_contains (add_contains hfeas.2.2.2.2.2.2.2.2.2
            (mulFast_contains (ofRat_contains sp.l0) hfeas.2.2.2.1))
            (mulFast_contains (ofRat_contains sp.l1) hfeas.2.2.2.2.1))
            (mulFast_contains (ofRat_contains sp.l2) hfeas.2.2.2.2.2.2.2.2.1)
        have hbFull_c : bFull.Contains bVal := by
          unfold bVal faceQuadB
          exact add_contains (add_contains (mulFast_contains (ofRat_contains sp.m0) hfeas.1)
            (mulFast_contains (ofRat_contains sp.m1) hfeas.2.1))
            (mulFast_contains (ofRat_contains sp.m2) hfeas.2.2.2.2.2.2.2.1)
        set rhoBox : FixedIv :=
          if aFull.hi < 0 then
            match FixedIv.div (FixedIv.neg bFull) (FixedIv.scaleInt 2 aFull) with
            | some r => FixedIv.clamp r 0 S
            | none => ⟨0, S⟩
          else ⟨0, S⟩
        have hρBox_c : rhoBox.Contains ρStar := by
          have hunit : (FixedIv.mk 0 S).Contains ρStar :=
            ⟨by simpa using hρs0, by simpa [div_self S_ne_zero_real] using hρs1⟩
          dsimp only [rhoBox]; split_ifs
          · cases hdiv : FixedIv.div _ _ with
            | none => exact hunit
            | some r =>
              have hr := (div_contains hdiv (neg_contains hbFull_c) (by simpa using scaleInt_contains 2 haFull_c)).1
              exact clamp_contains hr (by simpa using hρs0) (by simpa [div_self S_ne_zero_real] using hρs1)
          · exact hunit
        have hspec := face_fixed_rho_mvt_S64 sp0 htrig hcmax hρBox_c hb ht0 ht1 hsum_le
        set rho2Box := sqFast rhoBox
        set gxi := FixedIv.add p.dp0 (FixedIv.add (mulFast rho2Box daX) (mulFast rhoBox dbX))
        set gyi := FixedIv.add p.dp1 (FixedIv.add (mulFast rho2Box daY) (mulFast rhoBox dbY))
        set gi01 := FixedIv.add (FixedIv.sub p.dp0 p.dp1)
          (FixedIv.add (mulFast rho2Box (FixedIv.sub da0 da1)) (mulFast rhoBox (FixedIv.sub db0 db1)))
        set axi := mvtAnchor b.x gxi
        set ayi := mvtAnchor b.y gyi
        set rxi := mvtRem b.x gxi axi
        set ryi := mvtRem b.y gyi ayi
        by_cases hcor_i : (((b.x.lo == 0 && piHi ≤ b.y.hi && p.dp1.lo == 0 && p.dp1.hi == 0) && gi01.hi ≤ 0 && 0 ≤ gyi.lo) ||
            ((piHi ≤ b.x.hi && b.y.lo == 0 && p.dp0.lo == 0 && p.dp0.hi == 0) && 0 ≤ gi01.lo && 0 ≤ gxi.lo) ||
            (rxi == 0 && ryi == 0 &&
              ((axi == 0 && ayi == 0) ||
               (axi == 0 && piHi ≤ ayi && p.dp1.lo == 0 && p.dp1.hi == 0) ||
               (piHi ≤ axi && ayi == 0 && p.dp0.lo == 0 && p.dp0.hi == 0)))) = true
        · rcases Bool.or_eq_true_iff.mp hcor_i with hcor | hex
          · exact hobj_le_star.trans (hspec.2.1 hcor)
          · exact hobj_le_star.trans (hspec.2.2 axi ayi (mvtAnchor_mem hbx_ord) (mvtAnchor_mem hby_ord) hex)
        · change (if (((b.x.lo == 0 && piHi ≤ b.y.hi && p.dp1.lo == 0 && p.dp1.hi == 0) && gi01.hi ≤ 0 && 0 ≤ gyi.lo) ||
              ((piHi ≤ b.x.hi && b.y.lo == 0 && p.dp0.lo == 0 && p.dp0.hi == 0) && 0 ≤ gi01.lo && 0 ≤ gxi.lo) ||
              (rxi == 0 && ryi == 0 &&
                ((axi == 0 && ayi == 0) ||
                 (axi == 0 && piHi ≤ ayi && p.dp1.lo == 0 && p.dp1.hi == 0) ||
                 (piHi ≤ axi && ayi == 0 && p.dp0.lo == 0 && p.dp0.hi == 0)))) = true then (StepRes.ok : StepRes Box2) else _) = .ok at hstep
          rw [Bool.eq_false_iff.mpr hcor_i] at hstep
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hmvt_i : (evalFacePtCAB p axi ayi).1.hi +
              quadMax01UpperIvFast (evalFacePtCAB p axi ayi).2.1 (evalFacePtCAB p axi ayi).2.2 +
              rxi + ryi ≤ boundRaw
          · have hax := mvtAnchor_mem (g := gxi) hbx_ord
            have hay := mvtAnchor_mem (g := gyi) hby_ord
            have hrb_x := mvtRem_bounds_mul (g := gxi) hax
            have hrb_y := mvtRem_bounds_mul (g := gyi) hay
            have hmvt := directed_mvt_2d
              (f := fun u v => faceObj sp ρStar u v (Real.pi - u - v))
              (xLo := (b.x.lo : ℝ) / (S : ℝ)) (xHi := (b.x.hi : ℝ) / (S : ℝ))
              (yLo := (b.y.lo : ℝ) / (S : ℝ)) (yHi := (b.y.hi : ℝ) / (S : ℝ))
              (ax := (axi : ℝ) / (S : ℝ)) (ay := (ayi : ℝ) / (S : ℝ)) (x := t0) (y := t1)
              (gxLo := (gxi.lo : ℝ) / (S : ℝ)) (gxHi := (gxi.hi : ℝ) / (S : ℝ))
              (gyLo := (gyi.lo : ℝ) / (S : ℝ)) (gyHi := (gyi.hi : ℝ) / (S : ℝ))
              (div_le_div_of_nonneg_right (by exact_mod_cast hax.1) S_pos_real.le)
              (div_le_div_of_nonneg_right (by exact_mod_cast hax.2) S_pos_real.le)
              (div_le_div_of_nonneg_right (by exact_mod_cast hay.1) S_pos_real.le)
              (div_le_div_of_nonneg_right (by exact_mod_cast hay.2) S_pos_real.le)
              hb.1.1 hb.1.2 hb.2.1 hb.2.2
              (fun u _ v _ => hasDerivAt_faceObj_t0 sp ρStar u v)
              (fun u _ v _ => hasDerivAt_faceObj_t1 sp ρStar u v)
              (fun u hu v hv => by
                have hg := (hspec.1 u v ⟨hu, hv⟩).1
                unfold faceGradComp at hg; exact ⟨by linarith [hg.1], by linarith [hg.2]⟩)
              (fun u hu v hv => by
                have hg := (hspec.1 u v ⟨hu, hv⟩).2.1
                unfold faceGradComp at hg; exact ⟨by linarith [hg.1], by linarith [hg.2]⟩)
            rcases hptEq : evalFacePtCAB p axi ayi with ⟨cai, aai, bai⟩
            rw [hptEq] at hmvt_i; dsimp only at hmvt_i
            have hpt : cai.Contains (faceLinC sp ((axi : ℝ) / (S : ℝ)) ((ayi : ℝ) / (S : ℝ))
                  (Real.pi - (axi : ℝ) / (S : ℝ) - (ayi : ℝ) / (S : ℝ))) ∧
                aai.Contains (faceQuadA sp ((axi : ℝ) / (S : ℝ)) ((ayi : ℝ) / (S : ℝ))
                  (Real.pi - (axi : ℝ) / (S : ℝ) - (ayi : ℝ) / (S : ℝ))) ∧
                bai.Contains (faceQuadB sp ((axi : ℝ) / (S : ℝ)) ((ayi : ℝ) / (S : ℝ))
                  (Real.pi - (axi : ℝ) / (S : ℝ) - (ayi : ℝ) / (S : ℝ))) := by
              have h0 := evalFacePtCAB_contains sp0 axi ayi
              have hptEq' : evalFacePtCAB (toFastFaceIv sp0) axi ayi = (cai, aai, bai) := hptEq
              rw [hptEq'] at h0; exact h0
            have hq := quadMax01UpperIvFast_sound hpt.2.1 hpt.2.2 hρs0 hρs1
            have hval_le : faceObj sp ρStar ((axi : ℝ) / (S : ℝ)) ((ayi : ℝ) / (S : ℝ))
                (Real.pi - (axi : ℝ) / (S : ℝ) - (ayi : ℝ) / (S : ℝ)) ≤
                (cai.hi : ℝ) / (S : ℝ) + (quadMax01UpperIvFast aai bai : ℝ) / (S : ℝ) := by
              unfold faceObj; linarith [hpt.1.2, hq]
            have hmvtR : (cai.hi : ℝ) / (S : ℝ) +
                (quadMax01UpperIvFast aai bai : ℝ) / (S : ℝ) +
                (rxi : ℝ) / (S : ℝ) + (ryi : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
              have h1 : (((cai.hi + quadMax01UpperIvFast aai bai + rxi + ryi : Int) : ℝ)) / (S : ℝ) ≤
                  (boundRaw : ℝ) / (S : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hmvt_i) S_pos_real.le
              push_cast at h1; linarith [add_div (cai.hi : ℝ) (quadMax01UpperIvFast aai bai : ℝ) (S : ℝ),
                add_div ((cai.hi : ℝ) + (quadMax01UpperIvFast aai bai : ℝ)) (rxi : ℝ) (S : ℝ),
                add_div ((cai.hi : ℝ) + (quadMax01UpperIvFast aai bai : ℝ) + (rxi : ℝ)) (ryi : ℝ) (S : ℝ)]
            linarith
          · change (if (evalFacePtCAB p axi ayi).1.hi +
                quadMax01UpperIvFast (evalFacePtCAB p axi ayi).2.1 (evalFacePtCAB p axi ayi).2.2 +
                rxi + ryi ≤ boundRaw then (StepRes.ok : StepRes Box2) else _) = .ok at hstep
            simp only [hmvt_i, ↓reduceIte] at hstep
            split_ifs at hstep
    · -- No strict interior maximizer: max on `[0, 1]` is attained at `ρ = 0` or `ρ = 1`.
      have hmax01 : aVal * ρ ^ 2 + bVal * ρ ≤ max 0 (aVal + bVal) := by
        by_cases h1 : aVal < 0 ∧ 0 ≤ bVal ∧ bVal + 2 * aVal ≤ 0
        · rcases h1 with ⟨ha_lt, hb_nn, hba_le⟩
          simp only [ha_lt, hb_nn, hba_le, and_self, ↓reduceIte] at hq_le
          have hbe : bVal = 0 ∨ bVal + 2 * aVal = 0 := by
            by_contra hne
            rcases not_or.mp hne with ⟨h1', h2'⟩
            exact hint ⟨ha_lt, lt_of_le_of_ne hb_nn (Ne.symm h1'), lt_of_le_of_ne hba_le h2'⟩
          rcases hbe with hb0 | hba0
          · have h0eq : -(bVal ^ 2) / (4 * aVal) = 0 := by rw [hb0]; simp
            rw [h0eq] at hq_le
            exact hq_le.trans (max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_left _ _)))
          · have hveq : -(bVal ^ 2) / (4 * aVal) = aVal + bVal := by
              have : bVal = -2 * aVal := by linarith
              rw [this]; field_simp [ha_lt.ne]; ring
            rw [hveq] at hq_le
            exact hq_le.trans (max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_right _ _)))
        · simp only [h1, ↓reduceIte] at hq_le
          exact hq_le.trans (max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_left _ _)))
      have h0 : cVal ≤ (boundRaw : ℝ) / (S : ℝ) := by unfold faceObj at hρ0_bound; simpa [cVal] using hρ0_bound
      have h1 : cVal + (aVal + bVal) ≤ (boundRaw : ℝ) / (S : ℝ) := by
        unfold faceObj at hρ1_bound; dsimp only [aVal, bVal, cVal]; linarith
      unfold faceObj
      by_cases h01 : (0 : ℝ) ≤ aVal + bVal
      · rw [max_eq_right h01] at hmax01; linarith
      · rw [max_eq_left (le_of_not_ge h01)] at hmax01; linarith

theorem faceStepBox_sound (sp0 : FaceSpec) {boundRaw : Int} {b : Box2}
    (hcmax : (toFastFaceIv sp0).cMaxHi ≤ boundRaw)
    (hcan : (canonicalizeFaceSpec sp0).ordered = false →
      ((canonicalizeFaceSpec sp0).p0 : ℝ) ≤ ((canonicalizeFaceSpec sp0).p2 : ℝ) ∧
      ((canonicalizeFaceSpec sp0).p1 : ℝ) ≤ ((canonicalizeFaceSpec sp0).p2 : ℝ)) :
    let sp := canonicalizeFaceSpec sp0
    let BoxOk (bx : Box2) : Prop := ∀ ρ t0 t1 t2, FaceDomain sp.ordered ρ t0 t1 t2 →
      bx.Contains t0 t1 → faceObj sp ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ)
    (faceStepBox (toFastFaceIv sp0) boundRaw b = .ok → BoxOk b) ∧
    (∀ ax b', faceStepBox (toFastFaceIv sp0) boundRaw b = .split ax b' → BoxOk b' → BoxOk b) := by
  set p := toFastFaceIv sp0
  set sp := canonicalizeFaceSpec sp0
  set x0 := max 0 b.x.lo
  set y0 := max 0 b.y.lo
  set x1 := min b.x.hi (piHi - y0)
  set y1 := min b.y.hi (piHi - x0)
  set tup : Int × Int × Int × Int :=
    if p.ordered then
      let y0a := max y0 x0
      let x1a := min x1 (min y1 (piHi - 2 * y0a))
      let y1a := min y1 (cdivPos (piHi - x0) 2)
      (x0, x1a, y0a, y1a)
    else (x0, x1, y0, y1)
  set b' : Box2 := ⟨⟨tup.1, tup.2.1⟩, ⟨tup.2.2.1, tup.2.2.2⟩⟩
  have htight : ∀ {ρ t0 t1 t2}, FaceDomain sp.ordered ρ t0 t1 t2 → b.Contains t0 t1 →
      b.x.lo ≤ b.x.hi ∧ b.y.lo ≤ b.y.hi ∧ x0 ≤ x1 ∧ y0 ≤ y1 ∧
      (p.ordered = true → x0 ≤ y1 ∧ x0 + 2 * y0 ≤ piHi) ∧
      tup.1 ≤ tup.2.1 ∧ tup.2.2.1 ≤ tup.2.2.2 ∧ b'.Contains t0 t1 := by
    intro ρ t0 t1 t2 hdom hb
    rcases hdom with ⟨_, _, ht0, ht1, ht2, hsum, hord⟩
    have hbx_ord : b.x.lo ≤ b.x.hi := by
      have h1 := (contains_iff_mul b.x t0).mp hb.1; exact_mod_cast (h1.1.trans h1.2)
    have hby_ord : b.y.lo ≤ b.y.hi := by
      have h1 := (contains_iff_mul b.y t1).mp hb.2; exact_mod_cast (h1.1.trans h1.2)
    have hx0_le : (x0 : ℝ) / (S : ℝ) ≤ t0 := by
      dsimp only [x0]; rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
      exact max_le (by simpa using ht0) hb.1.1
    have hy0_le : (y0 : ℝ) / (S : ℝ) ≤ t1 := by
      dsimp only [y0]; rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
      exact max_le (by simpa using ht1) hb.2.1
    have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
    have hx1_ge : t0 ≤ (x1 : ℝ) / (S : ℝ) := by
      dsimp only [x1]; rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
      refine le_min hb.1.2 ?_
      push_cast; rw [sub_div]; linarith
    have hy1_ge : t1 ≤ (y1 : ℝ) / (S : ℝ) := by
      dsimp only [y1]; rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
      refine le_min hb.2.2 ?_
      push_cast; rw [sub_div]; linarith
    have hx01 : x0 ≤ x1 := by
      have : (x0 : ℝ) ≤ (x1 : ℝ) := (div_le_div_iff_of_pos_right S_pos_real).mp (hx0_le.trans hx1_ge)
      exact_mod_cast this
    have hy01 : y0 ≤ y1 := by
      have : (y0 : ℝ) ≤ (y1 : ℝ) := (div_le_div_iff_of_pos_right S_pos_real).mp (hy0_le.trans hy1_ge)
      exact_mod_cast this
    have hpo_eq : p.ordered = sp.ordered := rfl
    have hord_chk : p.ordered = true → x0 ≤ y1 ∧ x0 + 2 * y0 ≤ piHi := by
      intro ho
      have ⟨h01, h12⟩ := hord (hpo_eq ▸ ho)
      have h1 : (x0 : ℝ) ≤ (y1 : ℝ) := (div_le_div_iff_of_pos_right S_pos_real).mp (hx0_le.trans (h01.trans hy1_ge))
      have h2 : (x0 : ℝ) + 2 * (y0 : ℝ) ≤ (piHi : ℝ) := by
        have hpiM : (S : ℝ) * Real.pi ≤ (piHi : ℝ) := (contains_iff_mul FixedIv.pi Real.pi).mp FixedIv.pi_contains |>.2
        have hx0m := (div_le_iff₀ S_pos_real).mp hx0_le
        have hy0m := (div_le_iff₀ S_pos_real).mp hy0_le
        nlinarith [S_pos_real]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    refine ⟨hbx_ord, hby_ord, hx01, hy01, hord_chk, ?_⟩
    dsimp only [b', tup]
    by_cases ho : p.ordered = true
    · simp only [ho, ↓reduceIte]
      have ⟨h01, h12⟩ := hord (hpo_eq ▸ ho)
      set y0a := max y0 x0
      set x1a := min x1 (min y1 (piHi - 2 * y0a))
      set y1a := min y1 (cdivPos (piHi - x0) 2)
      have hy0a_le : (y0a : ℝ) / (S : ℝ) ≤ t1 := by
        dsimp only [y0a]; rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
        exact max_le hy0_le (hx0_le.trans h01)
      have hx1a_ge : t0 ≤ (x1a : ℝ) / (S : ℝ) := by
        show t0 ≤ ((min x1 (min y1 (piHi - 2 * y0a)) : Int) : ℝ) / (S : ℝ)
        rw [show ((min x1 (min y1 (piHi - 2 * y0a)) : Int) : ℝ) = min (x1 : ℝ) ((min y1 (piHi - 2 * y0a) : Int) : ℝ) from Int.cast_min,
            min_div_of_nonneg _ _ S_pos_real.le,
            show ((min y1 (piHi - 2 * y0a) : Int) : ℝ) = min (y1 : ℝ) ((piHi - 2 * y0a : Int) : ℝ) from Int.cast_min,
            min_div_of_nonneg _ _ S_pos_real.le]
        refine le_min hx1_ge (le_min (h01.trans hy1_ge) ?_)
        push_cast; rw [sub_div, mul_div_assoc]; linarith
      have hy1a_ge : t1 ≤ (y1a : ℝ) / (S : ℝ) := by
        show t1 ≤ ((min y1 (cdivPos (piHi - x0) 2) : Int) : ℝ) / (S : ℝ)
        rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
        refine le_min hy1_ge ?_
        have h2t1 : 2 * t1 ≤ ((piHi - x0 : Int) : ℝ) / (S : ℝ) := by
          push_cast; rw [sub_div]; linarith
        have hc : ((piHi - x0 : Int) : ℝ) / 2 ≤ (cdivPos (piHi - x0) 2 : ℝ) := by
          simpa using real_le_cdivPos (piHi - x0) 2 (by norm_num)
        have hc' := div_le_div_of_nonneg_right hc S_pos_real.le
        have hhalf : t1 ≤ ((piHi - x0 : Int) : ℝ) / 2 / (S : ℝ) := by
          have := div_le_div_of_nonneg_right h2t1 (by norm_num : (0 : ℝ) ≤ 2)
          have hcomm : ((piHi - x0 : Int) : ℝ) / (S : ℝ) / 2 = ((piHi - x0 : Int) : ℝ) / 2 / (S : ℝ) := by ring
          linarith
        exact hhalf.trans hc'
      have hx_ord' : x0 ≤ x1a := by
        exact_mod_cast (div_le_div_iff_of_pos_right S_pos_real).mp (hx0_le.trans hx1a_ge)
      have hy_ord' : y0a ≤ y1a := by
        exact_mod_cast (div_le_div_iff_of_pos_right S_pos_real).mp (hy0a_le.trans hy1a_ge)
      exact ⟨hx_ord', hy_ord', ⟨⟨hx0_le, hx1a_ge⟩, ⟨hy0a_le, hy1a_ge⟩⟩⟩
    · simp only [ho]
      exact ⟨hx01, hy01, ⟨⟨hx0_le, hx1_ge⟩, ⟨hy0_le, hy1_ge⟩⟩⟩
  constructor
  · intro hok ρ t0 t1 t2 hdom hb
    have ht := htight hdom hb
    unfold faceStepBox at hok
    dsimp only at hok
    have h1 : (b.x.hi < b.x.lo || b.y.hi < b.y.lo) = false := by
      simp [not_lt.mpr ht.1, not_lt.mpr ht.2.1]
    have h2 : (x1 < x0 || y1 < y0) = false := by
      simp [not_lt.mpr ht.2.2.1, not_lt.mpr ht.2.2.2.1]
    have h3 : (p.ordered && (y1 < x0 || piHi < x0 + 2 * y0)) = false := by
      cases ho : p.ordered
      · simp
      · have ⟨ha, hb'⟩ := ht.2.2.2.2.1 ho
        simp [not_lt.mpr ha, not_lt.mpr hb']
    have h4 : (tup.2.1 < tup.1 || tup.2.2.2 < tup.2.2.1) = false := by
      simp [not_lt.mpr ht.2.2.2.2.2.1, not_lt.mpr ht.2.2.2.2.2.2.1]
    change (if (b.x.hi < b.x.lo || b.y.hi < b.y.lo) = true then (StepRes.ok : StepRes Box2)
      else if (x1 < x0 || y1 < y0) = true then .ok
      else if (p.ordered && (y1 < x0 || piHi < x0 + 2 * y0)) = true then .ok
      else if (tup.2.1 < tup.1 || tup.2.2.2 < tup.2.2.1) = true then .ok else _) = .ok at hok
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte] at hok
    have hb' : b'.Contains t0 t1 := ht.2.2.2.2.2.2.2
    rcases hdom with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, hord⟩
    have ht2_eq : t2 = Real.pi - t0 - t1 := by linarith
    have hdom' : FaceDomain sp.ordered ρ t0 t1 t2 := ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, hord⟩
    have htrig0 := mkFaceCell_valid b'
    dsimp only [mkFaceCell] at htrig0
    rcases hsc0 : sinCosIvFast b'.x with ⟨s0Raw, c1_0⟩
    rcases hsc1 : sinCosIvFast b'.y with ⟨s1Raw, c1_1⟩
    rw [hsc0, hsc1] at hok htrig0; dsimp only at hok htrig0
    set t2Full := FixedIv.sub FixedIv.pi (FixedIv.add b'.x b'.y)
    set t2Iv := FixedIv.clamp t2Full 0 piHi
    set s0 := FixedIv.clampNonneg s0Raw
    set s1 := FixedIv.clampNonneg s1Raw
    set s2 := FixedIv.clampNonneg (sinFast t2Iv)
    set s0sq := sqFast s0
    set s1sq := sqFast s1
    set s2sq := sqFast s2
    set area2 := FixedIv.scaleInt 2 (mulFast (mulFast s0 s1) s2)
    set cIv := FixedIv.add p.p2Pi (FixedIv.add (mulFast p.dp0 b'.x) (mulFast p.dp1 b'.y))
    set aIv := FixedIv.add (FixedIv.add (FixedIv.add area2 (mulFast p.l0 s0sq)) (mulFast p.l1 s1sq)) (mulFast p.l2 s2sq)
    set bIv := interFast
      (FixedIv.add (FixedIv.add (mulFast p.m0 s0) (mulFast p.m1 s1)) (mulFast p.m2 s2))
      (FixedIv.add (mulFast (FixedIv.add p.m0 (mulFast p.m2 c1_1)) s0) (mulFast (FixedIv.add p.m1 (mulFast p.m2 c1_0)) s1))
    by_cases hnat : cIv.hi + quadMax01UpperIvFast aIv bIv ≤ boundRaw
    · have hfeas := htrig0.feas t0 t1 hb' ht0 ht1 (by linarith)
      have hfull := htrig0.full t0 t1 hb'
      have hc_c : cIv.Contains (faceLinC sp t0 t1 t2) := by
        rw [ht2_eq]
        have heq : faceLinC sp t0 t1 (Real.pi - t0 - t1) =
            (sp.p2 : ℝ) * Real.pi + (((sp.p0 - sp.p2 : Rat) : ℝ) * t0 + ((sp.p1 - sp.p2 : Rat) : ℝ) * t1) := by
          unfold faceLinC; push_cast; ring
        rw [heq]
        exact add_contains (mulRatPi_contains sp.p2)
          (add_contains (mulFast_contains (ofRat_contains _) hb'.1) (mulFast_contains (ofRat_contains _) hb'.2))
      have ha_c : aIv.Contains (faceQuadA sp t0 t1 t2) := by
        rw [ht2_eq]; unfold faceQuadA
        exact add_contains (add_contains (add_contains hfeas.2.2.2.2.2.2.1
          (mulFast_contains (ofRat_contains sp.l0) hfeas.2.2.2.1))
          (mulFast_contains (ofRat_contains sp.l1) hfeas.2.2.2.2.1))
          (mulFast_contains (ofRat_contains sp.l2) hfeas.2.2.2.2.2.1)
      have hb0_c : (FixedIv.add (FixedIv.add (mulFast p.m0 s0) (mulFast p.m1 s1)) (mulFast p.m2 s2)).Contains
          (faceQuadB sp t0 t1 t2) := by
        rw [ht2_eq]; unfold faceQuadB
        exact add_contains (add_contains (mulFast_contains (ofRat_contains sp.m0) hfeas.1)
          (mulFast_contains (ofRat_contains sp.m1) hfeas.2.1))
          (mulFast_contains (ofRat_contains sp.m2) hfeas.2.2.1)
      have htri := face_b_tri_identity sp (t0 := t0) (t1 := t1) (t2 := t2) hsum
      have hbF2_c : (FixedIv.add (mulFast (FixedIv.add p.m0 (mulFast p.m2 c1_1)) s0)
          (mulFast (FixedIv.add p.m1 (mulFast p.m2 c1_0)) s1)).Contains (faceQuadB sp t0 t1 t2) := by
        rw [htri.1]
        exact add_contains
          (mulFast_contains (add_contains (ofRat_contains sp.m0) (mulFast_contains (ofRat_contains sp.m2) hfull.2.2.2.2.2.1)) hfeas.1)
          (mulFast_contains (add_contains (ofRat_contains sp.m1) (mulFast_contains (ofRat_contains sp.m2) hfull.2.2.1)) hfeas.2.1)
      have hb_c := interFast_contains hb0_c hbF2_c
      have hq := quadMax01UpperIvFast_sound ha_c hb_c hρ0 hρ1
      have hnatR : (cIv.hi : ℝ) / (S : ℝ) + (quadMax01UpperIvFast aIv bIv : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) S_pos_real.le
      unfold faceObj; linarith [hc_c.2]
    · change (if cIv.hi + quadMax01UpperIvFast aIv bIv ≤ boundRaw then (StepRes.ok : StepRes Box2) else _) = .ok at hok
      simp only [hnat, ↓reduceIte] at hok
      rcases hsc2 : sinCosIvFast t2Full with ⟨s2f, c1_2⟩
      rcases hsc20 : sinCosIvFast (FixedIv.scaleInt 2 b'.x) with ⟨s2_0, c2_0⟩
      rcases hsc21 : sinCosIvFast (FixedIv.scaleInt 2 b'.y) with ⟨s2_1, c2_1⟩
      rcases hsc22 : sinCosIvFast (FixedIv.scaleInt 2 t2Full) with ⟨s2_2, c2_2⟩
      rw [hsc2, hsc20, hsc21, hsc22] at hok htrig0; dsimp only at hok htrig0
      exact faceStepWithTrig_sound sp0 htrig0 hcmax hcan hok hdom' hb'
  · intro ax bOut hsp hok' ρ t0 t1 t2 hdom hb
    have ht := htight hdom hb
    unfold faceStepBox at hsp
    dsimp only at hsp
    have h1 : (b.x.hi < b.x.lo || b.y.hi < b.y.lo) = false := by
      simp [not_lt.mpr ht.1, not_lt.mpr ht.2.1]
    have h2 : (x1 < x0 || y1 < y0) = false := by
      simp [not_lt.mpr ht.2.2.1, not_lt.mpr ht.2.2.2.1]
    have h3 : (p.ordered && (y1 < x0 || piHi < x0 + 2 * y0)) = false := by
      cases ho : p.ordered
      · simp
      · have ⟨ha, hb'⟩ := ht.2.2.2.2.1 ho
        simp [not_lt.mpr ha, not_lt.mpr hb']
    have h4 : (tup.2.1 < tup.1 || tup.2.2.2 < tup.2.2.1) = false := by
      simp [not_lt.mpr ht.2.2.2.2.2.1, not_lt.mpr ht.2.2.2.2.2.2.1]
    change (if (b.x.hi < b.x.lo || b.y.hi < b.y.lo) = true then (StepRes.ok : StepRes Box2)
      else if (x1 < x0 || y1 < y0) = true then .ok
      else if (p.ordered && (y1 < x0 || piHi < x0 + 2 * y0)) = true then .ok
      else if (tup.2.1 < tup.1 || tup.2.2.2 < tup.2.2.1) = true then .ok else _) = .split ax bOut at hsp
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte] at hsp
    rcases hsc0 : sinCosIvFast b'.x with ⟨s0Raw, c1_0⟩
    rcases hsc1 : sinCosIvFast b'.y with ⟨s1Raw, c1_1⟩
    rw [hsc0, hsc1] at hsp; dsimp only at hsp
    have hsp_eq : bOut = b' := by
      refine ite_split_eq (fun h => by cases h) (fun h => ?_) hsp
      rcases hsc2 : sinCosIvFast (FixedIv.sub FixedIv.pi (FixedIv.add b'.x b'.y)) with ⟨s2f, c1_2⟩
      rcases hsc20 : sinCosIvFast (FixedIv.scaleInt 2 b'.x) with ⟨s2_0, c2_0⟩
      rcases hsc21 : sinCosIvFast (FixedIv.scaleInt 2 b'.y) with ⟨s2_1, c2_1⟩
      rcases hsc22 : sinCosIvFast (FixedIv.scaleInt 2 (FixedIv.sub FixedIv.pi (FixedIv.add b'.x b'.y))) with ⟨s2_2, c2_2⟩
      rw [hsc2, hsc20, hsc21, hsc22] at h; dsimp only at h
      exact faceStepWithTrig_split_box p boundRaw b' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    rw [hsp_eq] at hok'
    exact hok' ρ t0 t1 t2 hdom ht.2.2.2.2.2.2.2

theorem autoCheckFaceBudget64_sound (sp0 : FaceSpec) {boundRaw : Int} {maxDepth maxBoxes : Nat}
    (hcmax : (toFastFaceIv sp0).cMaxHi ≤ boundRaw)
    (h : autoCheckFaceBudget64 (toFastFaceIv sp0) boundRaw maxDepth maxBoxes = true)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain sp0.ordered ρ t0 t1 t2) :
    faceObj sp0 ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
  obtain ⟨u0, u1, u2, hdomC, hobjEq, hcan⟩ := canonicalizeFaceSpec_sound sp0 hdom
  rw [← hobjEq]
  set p := toFastFaceIv sp0
  set sp := canonicalizeFaceSpec sp0
  have hcover : ∀ i : Nat, faceCoarseSweepAux p boundRaw maxDepth maxBoxes i = true →
      ∀ idx : Nat, i ≤ idx → (hidx : idx < faceCoarseGrid.size) →
        (faceCoarseGrid[idx]).box.Contains u0 u1 →
        faceObj sp ρ u0 u1 u2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
    intro i
    induction hrem : faceCoarseGrid.size - i generalizing i with
    | zero =>
      intro _ idx hle hidx
      omega
    | succ rem ih =>
      intro hsweep idx hle hidx hin
      unfold faceCoarseSweepAux at hsweep
      have hi : i < faceCoarseGrid.size := by omega
      simp only [hi, ↓reduceDIte] at hsweep
      have hnext : ∀ hs : faceCoarseSweepAux p boundRaw maxDepth maxBoxes (i + 1) = true,
          i < idx → faceObj sp ρ u0 u1 u2 ≤ (boundRaw : ℝ) / (S : ℝ) := fun hs hlt =>
        ih (i + 1) (by omega) hs idx (by omega) hidx hin
      by_cases heq : i = idx
      · subst heq
        have htrig := faceCoarseGrid_valid i hi
        generalize hc_eq : faceCoarseGrid[i] = c at htrig hin hsweep
        have hskip_false : (p.ordered && (c.box.y.hi < c.box.x.lo || piHi < c.box.x.lo + 2 * c.box.y.lo)) = false := by
          cases ho : p.ordered
          · simp
          · rcases hdomC with ⟨_, _, _, _, _, hsum, hord⟩
            have ⟨h01, h12⟩ := hord ho
            have h1 : c.box.x.lo ≤ c.box.y.hi := by
              have : (c.box.x.lo : ℝ) ≤ (c.box.y.hi : ℝ) :=
                (div_le_div_iff_of_pos_right S_pos_real).mp (hin.1.1.trans (h01.trans hin.2.2))
              exact_mod_cast this
            have h2 : c.box.x.lo + 2 * c.box.y.lo ≤ piHi := by
              have hpiM : (S : ℝ) * Real.pi ≤ (piHi : ℝ) := (contains_iff_mul FixedIv.pi Real.pi).mp FixedIv.pi_contains |>.2
              have hxm := (div_le_iff₀ S_pos_real).mp hin.1.1
              have hym := (div_le_iff₀ S_pos_real).mp hin.2.1
              have : (c.box.x.lo : ℝ) + 2 * (c.box.y.lo : ℝ) ≤ (piHi : ℝ) := by nlinarith [S_pos_real]
              exact_mod_cast this
            simp [not_lt.mpr h1, not_lt.mpr h2]
        simp only [hskip_false, Bool.false_eq_true, ↓reduceIte] at hsweep
        set cIv := FixedIv.add p.p2Pi (FixedIv.add (mulFast p.dp0 c.box.x) (mulFast p.dp1 c.box.y))
        set aIv := FixedIv.add (FixedIv.add (FixedIv.add c.area2 (mulFast p.l0 c.s0sq)) (mulFast p.l1 c.s1sq)) (mulFast p.l2 c.s2sq)
        set bIv := FixedIv.add (FixedIv.add (mulFast p.m0 c.s0) (mulFast p.m1 c.s1)) (mulFast p.m2 c.s2)
        by_cases hnat : cIv.hi + quadMax01UpperIvFast aIv bIv ≤ boundRaw
        · rcases hdomC with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, _⟩
          have ht2_eq : u2 = Real.pi - u0 - u1 := by linarith
          have hfeas := htrig.feas u0 u1 hin ht0 ht1 (by linarith)
          have hc_c : cIv.Contains (faceLinC sp u0 u1 u2) := by
            rw [ht2_eq]
            have heq : faceLinC sp u0 u1 (Real.pi - u0 - u1) =
                (sp.p2 : ℝ) * Real.pi + (((sp.p0 - sp.p2 : Rat) : ℝ) * u0 + ((sp.p1 - sp.p2 : Rat) : ℝ) * u1) := by
              unfold faceLinC; push_cast; ring
            rw [heq]
            exact add_contains (mulRatPi_contains sp.p2)
              (add_contains (mulFast_contains (ofRat_contains _) hin.1) (mulFast_contains (ofRat_contains _) hin.2))
          have ha_c : aIv.Contains (faceQuadA sp u0 u1 u2) := by
            rw [ht2_eq]; unfold faceQuadA
            exact add_contains (add_contains (add_contains hfeas.2.2.2.2.2.2.1
              (mulFast_contains (ofRat_contains sp.l0) hfeas.2.2.2.1))
              (mulFast_contains (ofRat_contains sp.l1) hfeas.2.2.2.2.1))
              (mulFast_contains (ofRat_contains sp.l2) hfeas.2.2.2.2.2.1)
          have hb_c : bIv.Contains (faceQuadB sp u0 u1 u2) := by
            rw [ht2_eq]; unfold faceQuadB
            exact add_contains (add_contains (mulFast_contains (ofRat_contains sp.m0) hfeas.1)
              (mulFast_contains (ofRat_contains sp.m1) hfeas.2.1))
              (mulFast_contains (ofRat_contains sp.m2) hfeas.2.2.1)
          have hq := quadMax01UpperIvFast_sound ha_c hb_c hρ0 hρ1
          have hnatR : (cIv.hi : ℝ) / (S : ℝ) + (quadMax01UpperIvFast aIv bIv : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) S_pos_real.le
          unfold faceObj; linarith [hc_c.2]
        · change (if cIv.hi + quadMax01UpperIvFast aIv bIv ≤ boundRaw then _ else _) = true at hsweep
          simp only [hnat, ↓reduceIte] at hsweep
          cases hst : faceStepWithTrig p boundRaw c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2
              c.s2f c.s2fsq c.area2f c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 with
          | ok => exact faceStepWithTrig_sound sp0 htrig hcmax hcan hst hdomC hin
          | refute => simp [hst] at hsweep
          | split ax b' =>
            simp only [hst] at hsweep
            have hbeq : b' = c.box :=
              faceStepWithTrig_split_box p boundRaw c.box _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst
            subst hbeq
            by_cases hax : (ax == 0) = true
            · simp only [hax, ↓reduceIte] at hsweep
              by_cases hwl : worklist2Aux (faceStepBox p boundRaw) maxBoxes
                  [(maxDepth, ⟨c.box.x.split.1, c.box.y⟩), (maxDepth, ⟨c.box.x.split.2, c.box.y⟩)] = true
              · have hall := worklist2Aux_sound
                  (BoxOk := fun bx => ∀ ρ' t0' t1' t2', FaceDomain sp.ordered ρ' t0' t1' t2' →
                    bx.Contains t0' t1' → faceObj sp ρ' t0' t1' t2' ≤ (boundRaw : ℝ) / (S : ℝ))
                  (fun bx hok => (faceStepBox_sound sp0 hcmax hcan).1 hok)
                  (fun bx a bx' hsp hok' => (faceStepBox_sound sp0 hcmax hcan).2 a bx' hsp hok')
                  (fun bx h1 h2 ρ' t0' t1' t2' hd hbx =>
                    (split_cover hbx.1).elim (fun hl => h1 ρ' t0' t1' t2' hd ⟨hl, hbx.2⟩)
                      (fun hr => h2 ρ' t0' t1' t2' hd ⟨hr, hbx.2⟩))
                  (fun bx h1 h2 ρ' t0' t1' t2' hd hbx =>
                    (split_cover hbx.2).elim (fun hl => h1 ρ' t0' t1' t2' hd ⟨hbx.1, hl⟩)
                      (fun hr => h2 ρ' t0' t1' t2' hd ⟨hbx.1, hr⟩))
                  maxBoxes _ hwl
                rcases split_cover hin.1 with hl | hr
                · exact hall (maxDepth, ⟨c.box.x.split.1, c.box.y⟩) (by simp) ρ u0 u1 u2 hdomC ⟨hl, hin.2⟩
                · exact hall (maxDepth, ⟨c.box.x.split.2, c.box.y⟩) (by simp) ρ u0 u1 u2 hdomC ⟨hr, hin.2⟩
              · rw [Bool.eq_false_iff.mpr hwl] at hsweep; simp at hsweep
            · rw [Bool.eq_false_iff.mpr hax] at hsweep; simp only [Bool.false_eq_true, ↓reduceIte] at hsweep
              by_cases hwl : worklist2Aux (faceStepBox p boundRaw) maxBoxes
                  [(maxDepth, ⟨c.box.x, c.box.y.split.1⟩), (maxDepth, ⟨c.box.x, c.box.y.split.2⟩)] = true
              · have hall := worklist2Aux_sound
                  (BoxOk := fun bx => ∀ ρ' t0' t1' t2', FaceDomain sp.ordered ρ' t0' t1' t2' →
                    bx.Contains t0' t1' → faceObj sp ρ' t0' t1' t2' ≤ (boundRaw : ℝ) / (S : ℝ))
                  (fun bx hok => (faceStepBox_sound sp0 hcmax hcan).1 hok)
                  (fun bx a bx' hsp hok' => (faceStepBox_sound sp0 hcmax hcan).2 a bx' hsp hok')
                  (fun bx h1 h2 ρ' t0' t1' t2' hd hbx =>
                    (split_cover hbx.1).elim (fun hl => h1 ρ' t0' t1' t2' hd ⟨hl, hbx.2⟩)
                      (fun hr => h2 ρ' t0' t1' t2' hd ⟨hr, hbx.2⟩))
                  (fun bx h1 h2 ρ' t0' t1' t2' hd hbx =>
                    (split_cover hbx.2).elim (fun hl => h1 ρ' t0' t1' t2' hd ⟨hbx.1, hl⟩)
                      (fun hr => h2 ρ' t0' t1' t2' hd ⟨hbx.1, hr⟩))
                  maxBoxes _ hwl
                rcases split_cover hin.2 with hl | hr
                · exact hall (maxDepth, ⟨c.box.x, c.box.y.split.1⟩) (by simp) ρ u0 u1 u2 hdomC ⟨hin.1, hl⟩
                · exact hall (maxDepth, ⟨c.box.x, c.box.y.split.2⟩) (by simp) ρ u0 u1 u2 hdomC ⟨hin.1, hr⟩
              · rw [Bool.eq_false_iff.mpr hwl] at hsweep; simp at hsweep
      · have hlt : i < idx := by omega
        generalize hc_eq : faceCoarseGrid[i] = c at hsweep
        by_cases hskip : (p.ordered && (c.box.y.hi < c.box.x.lo ||
            piHi < c.box.x.lo + 2 * c.box.y.lo)) = true
        · simp only [hskip, ↓reduceIte] at hsweep; exact hnext hsweep hlt
        · rw [Bool.eq_false_iff.mpr hskip] at hsweep; simp only [Bool.false_eq_true, ↓reduceIte] at hsweep
          split_ifs at hsweep with hnat
          · exact hnext hsweep hlt
          · cases hst : faceStepWithTrig p boundRaw c.box
                c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2
                c.s2f c.s2fsq c.area2f c.c2_0 c.s2_0 c.c1_0
                c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 with
            | ok => simp only [hst] at hsweep; exact hnext hsweep hlt
            | refute => simp [hst] at hsweep
            | split ax b' =>
              simp only [hst] at hsweep
              set pair : Box2 × Box2 :=
                if ax == 0 then (⟨b'.x.split.1, b'.y⟩, ⟨b'.x.split.2, b'.y⟩)
                else (⟨b'.x, b'.y.split.1⟩, ⟨b'.x, b'.y.split.2⟩)
              by_cases hwl : worklist2Aux (faceStepBox p boundRaw) maxBoxes
                  [(maxDepth, pair.1), (maxDepth, pair.2)] = true
              · simp only [hwl, ↓reduceIte] at hsweep; exact hnext hsweep hlt
              · rw [Bool.eq_false_iff.mpr hwl] at hsweep; simp at hsweep
  rcases hdomC with ⟨_, _, hu0, hu1, hu2, hsum, _⟩
  obtain ⟨idx, hidx, hin⟩ := faceCoarseGrid_cover hu0 hu1 (by linarith)
  exact hcover 0 h idx (Nat.zero_le idx) hidx hin

theorem checkFaceTreeFast_sound {sp : FaceSpec} {boundRaw : Int} {t : BoxTree 2}
    (h : checkFaceTreeFast sp boundRaw t = true)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain sp.ordered ρ t0 t1 t2) :
    faceObj sp ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
  obtain ⟨u0, u1, u2, hdomC, hobjEq, hcan⟩ := canonicalizeFaceSpec_sound sp hdom
  rw [← hobjEq]
  have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
  have hroot : (faceRootBoxFast sp.ordered).Contains u0 u1 := by
    rcases hdomC with ⟨_, _, hu0, hu1, hu2, hsum, hord⟩
    unfold faceRootBoxFast
    by_cases ho : sp.ordered = true
    · have ho' : (canonicalizeFaceSpec sp).ordered = true := by
        unfold canonicalizeFaceSpec; simp [ho]
      have ⟨h01, h12⟩ := hord ho'
      simp only [ho, ↓reduceIte]
      refine ⟨⟨by simpa using hu0, ?_⟩, ⟨by simpa using hu1, ?_⟩⟩
      · have h3 : u0 ≤ (piHi : ℝ) / 3 / (S : ℝ) := by
          have : 3 * u0 ≤ (piHi : ℝ) / (S : ℝ) := by linarith
          have hd : (piHi : ℝ) / (S : ℝ) / 3 = (piHi : ℝ) / 3 / (S : ℝ) := by ring
          linarith
        have hc : (piHi : ℝ) / 3 ≤ (cdivPos piHi 3 : ℝ) := by simpa using real_le_cdivPos piHi 3 (by norm_num)
        exact h3.trans (div_le_div_of_nonneg_right hc S_pos_real.le)
      · have h2 : u1 ≤ (piHi : ℝ) / 2 / (S : ℝ) := by
          have : 2 * u1 ≤ (piHi : ℝ) / (S : ℝ) := by linarith
          have hd : (piHi : ℝ) / (S : ℝ) / 2 = (piHi : ℝ) / 2 / (S : ℝ) := by ring
          linarith
        have hc : (piHi : ℝ) / 2 ≤ (cdivPos piHi 2 : ℝ) := by simpa using real_le_cdivPos piHi 2 (by norm_num)
        exact h2.trans (div_le_div_of_nonneg_right hc S_pos_real.le)
    · simp only [ho, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨by simpa using hu0, le_trans (by linarith) hpi⟩,
        ⟨by simpa using hu1, le_trans (by linarith) hpi⟩⟩
  exact checkTree2_sound
    (P := fun x y => ∀ ρ' t2', FaceDomain (canonicalizeFaceSpec sp).ordered ρ' x y t2' →
      faceObj (canonicalizeFaceSpec sp) ρ' x y t2' ≤ (boundRaw : ℝ) / (S : ℝ))
    (fun b hleaf x y hxy ρ' t2' hd => by
      unfold faceLeafCheckFast at hleaf
      by_cases hc : boundRaw < (toFastFaceIv sp).cMaxHi
      · simp [hc] at hleaf
      · simp only [hc, ↓reduceIte] at hleaf
        cases hst : faceStepBox (toFastFaceIv sp) boundRaw b with
        | ok => exact (faceStepBox_sound sp (le_of_not_gt hc) hcan).1 hst ρ' x y t2' hd hxy
        | refute => simp [hst] at hleaf
        | split _ _ => simp [hst] at hleaf)
    t (faceRootBoxFast sp.ordered) h u0 u1 hroot ρ u2 hdomC

/-! ### 2D. Shared Smooth `η` Branch & Fast `S64` Pad Oracle (`T_pad`) -/

/-- Smooth `η` branch selector shared by `Pad` and `Boundary` at scale `S = 2^64`:
- `branch == 1`: `etaAngle = η_i = atan(dy_i / dx_i)`
- `branch == 2`: `etaAngle = η_j = atan(dy_j / dx_j)` (Form 2, dependency-free in `δ`)
- `branch == 3`: `etaAngle = η_i = π/2 - atan(dx_i / dy_i)`
- `branch == 0`: non-smooth fallback `[0, π]`. -/
def evalEtaBranchFast (dxi dxj dyi dyj r2 : FixedIv) : Nat × FixedIv :=
  if 0 < r2.lo && 0 < dxi.lo then
    match FixedIv.div dyi dxi with
    | some q => (1, FixedIv.clamp (atanFast q) 0 piHi)
    | none => (0, ⟨0, piHi⟩)
  else if 0 < r2.lo && 0 < dxj.lo then
    match FixedIv.div dyj dxj with
    | some q => (2, FixedIv.clamp (atanFast q) 0 piHi)
    | none => (0, ⟨0, piHi⟩)
  else if 0 < r2.lo && 0 < dyi.lo then
    match FixedIv.div dxi dyi with
    | some q => (3, FixedIv.clamp (FixedIv.sub FixedIv.halfPi (atanFast q)) 0 piHi)
    | none => (0, ⟨0, piHi⟩)
  else
    (0, ⟨0, piHi⟩)

theorem evalEtaBranchFast_sound {dxi dxj dyi dyj r2 : FixedIv} {si sj d : ℝ}
    (hsi : 0 ≤ si) (hsj : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hdxi : dxi.Contains (dxI si sj d)) (hdxj : dxj.Contains (dxJ si sj d))
    (hdyi : dyi.Contains (dyI sj d)) (hdyj : dyj.Contains (dyJ si d))
    (hr2 : r2.Contains (chordSq si sj d)) :
    let res := evalEtaBranchFast dxi dxj dyi dyj r2
    (res.1 ≠ 0 → 0 < chordSq si sj d ∧ SmoothBranchCond res.1 si sj d) ∧
    (res.1 = 2 → res.2.Contains (Real.pi - d - geomEtaI si sj d)) ∧
    (res.1 ≠ 2 → (0 < chordSq si sj d → res.2.Contains (geomEtaI si sj d)) ∧
      (∀ etaI, 0 ≤ etaI → etaI ≤ Real.pi → res.1 = 0 → res.2.Contains etaI)) := by
  have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
  have h0pi : ∀ etaI : ℝ, 0 ≤ etaI → etaI ≤ Real.pi → (FixedIv.mk 0 piHi).Contains etaI :=
    fun e h0 h1 => ⟨by simpa using h0, h1.trans hpi⟩
  have hfb : ((0 : Nat) ≠ 0 → 0 < chordSq si sj d ∧ SmoothBranchCond 0 si sj d) ∧
      ((0 : Nat) = 2 → (FixedIv.mk 0 piHi).Contains (Real.pi - d - geomEtaI si sj d)) ∧
      ((0 : Nat) ≠ 2 → (0 < chordSq si sj d → (FixedIv.mk 0 piHi).Contains (geomEtaI si sj d)) ∧
        (∀ etaI, 0 ≤ etaI → etaI ≤ Real.pi → (0 : Nat) = 0 → (FixedIv.mk 0 piHi).Contains etaI)) :=
    ⟨fun h => absurd rfl h, (fun h => by cases h),
     fun _ => ⟨fun _ => h0pi _ (Real.arccos_nonneg _) (Real.arccos_le_pi _), fun e h0 h1 _ => h0pi e h0 h1⟩⟩
  unfold evalEtaBranchFast
  by_cases h1 : (0 < r2.lo && 0 < dxi.lo) = true
  · simp only [h1, ↓reduceIte]
    rcases Bool.and_eq_true_iff.mp h1 with ⟨hr2p, hdxip⟩
    have hr2_pos : 0 < chordSq si sj d := lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true hr2p) S_pos_real) hr2.1
    have hdxi_pos : 0 < dxI si sj d := lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true hdxip) S_pos_real) hdxi.1
    cases hd : FixedIv.div dyi dxi with
    | none => exact hfb
    | some q =>
      have hq := (div_contains hd hdyi hdxi).1
      have heq := geomEtaI_eq_atan_branch1 hsj hd0 hd1 hdxi_pos
      refine ⟨fun _ => ⟨hr2_pos, Or.inl ⟨rfl, hdxi_pos⟩⟩, (fun h => by cases h),
        fun _ => ⟨fun _ => ?_, (fun _ _ _ h => by cases h)⟩⟩
      rw [heq]
      exact clamp_contains (atanFast_contains hq)
        (by rw [← heq]; unfold geomEtaI; simpa using Real.arccos_nonneg _)
        (by rw [← heq]; unfold geomEtaI; exact (Real.arccos_le_pi _).trans hpi)
  · rw [Bool.eq_false_iff.mpr h1]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (0 < r2.lo && 0 < dxj.lo) = true
    · simp only [h2, ↓reduceIte]
      rcases Bool.and_eq_true_iff.mp h2 with ⟨hr2p, hdxjp⟩
      have hr2_pos : 0 < chordSq si sj d := lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true hr2p) S_pos_real) hr2.1
      have hdxj_pos : 0 < dxJ si sj d := lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true hdxjp) S_pos_real) hdxj.1
      cases hd : FixedIv.div dyj dxj with
      | none => exact hfb
      | some q =>
        have hq := (div_contains hd hdyj hdxj).1
        have heq := geomEtaI_eq_atan_branch2 hsi hsj hd0 hd1 hdxj_pos
        have hat_eq : Real.pi - d - geomEtaI si sj d = Real.arctan (dyJ si d / dxJ si sj d) := by linarith
        have hat_nn : 0 ≤ Real.arctan (dyJ si d / dxJ si sj d) := by
          have hdyj_nn : 0 ≤ dyJ si d := mul_nonneg hsi (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)
          simpa [Real.arctan_zero] using arctan_le_arctan (div_nonneg hdyj_nn hdxj_pos.le)
        have hat_le : Real.arctan (dyJ si d / dxJ si sj d) ≤ Real.pi :=
          (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])
        refine ⟨fun _ => ⟨hr2_pos, Or.inr (Or.inl ⟨rfl, hdxj_pos⟩)⟩, fun _ => ?_, fun h => absurd rfl h⟩
        rw [hat_eq]
        exact clamp_contains (atanFast_contains hq) (by simpa using hat_nn) (hat_le.trans hpi)
    · rw [Bool.eq_false_iff.mpr h2]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (0 < r2.lo && 0 < dyi.lo) = true
      · simp only [h3, ↓reduceIte]
        rcases Bool.and_eq_true_iff.mp h3 with ⟨hr2p, hdyip⟩
        have hr2_pos : 0 < chordSq si sj d := lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true hr2p) S_pos_real) hr2.1
        have hdyi_pos : 0 < dyI sj d := lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true hdyip) S_pos_real) hdyi.1
        cases hd : FixedIv.div dxi dyi with
        | none => exact hfb
        | some q =>
          have hq := (div_contains hd hdxi hdyi).1
          have heq := geomEtaI_eq_atan_branch3 (si := si) hdyi_pos
          refine ⟨fun _ => ⟨hr2_pos, Or.inr (Or.inr ⟨rfl, hdyi_pos⟩)⟩, (fun h => by cases h),
            fun _ => ⟨fun _ => ?_, (fun _ _ _ h => by cases h)⟩⟩
          rw [heq]
          exact clamp_contains (sub_contains FixedIv.halfPi_contains (atanFast_contains hq))
            (by rw [← heq]; unfold geomEtaI; simpa using Real.arccos_nonneg _)
            (by rw [← heq]; unfold geomEtaI; exact (Real.arccos_le_pi _).trans hpi)
      · rw [Bool.eq_false_iff.mpr h3]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => absurd rfl h, (fun h => by cases h),
          fun _ => ⟨fun _ => h0pi _ (Real.arccos_nonneg _) (Real.arccos_le_pi _), fun e h0 h1 _ => h0pi e h0 h1⟩⟩

/-- Fast `S64` precomputed parameters for `T_pad` (aligned with `NativeKernelVoronoi.PadIv`). -/
structure FastPadIv where
  cConst : FixedIv
  cConst2 : FixedIv
  cTheta : FixedIv
  cTheta2 : FixedIv
  cThetaA : FixedIv
  cThetaD : FixedIv
  lxAD : FixedIv
  leAD : FixedIv
  lxD : FixedIv
  leD : FixedIv
  lxA : FixedIv
  leA : FixedIv
  areaSgn : Int

def toFastPadIv (sp : PadSpec) : FastPadIv :=
  let cConstQ := if sp.ccw then sp.pD else 2 * sp.pP - sp.pD
  let cThetaQ := if sp.ccw then sp.pP - sp.pD else sp.pD - sp.pP
  let cThetaAQ := if sp.ccw then sp.pA - sp.pD else sp.pD - sp.pA
  let cConst2Q := cConstQ + cThetaAQ
  let cTheta2Q := cThetaQ - cThetaAQ
  { cConst := mulRatPi cConstQ
    cConst2 := mulRatPi cConst2Q
    cTheta := FixedIv.ofRat cThetaQ
    cTheta2 := FixedIv.ofRat cTheta2Q
    cThetaA := FixedIv.ofRat cThetaAQ
    cThetaD := FixedIv.ofRat (-cThetaAQ)
    lxAD := FixedIv.ofRat sp.lxAD
    leAD := FixedIv.ofRat sp.leAD
    lxD := FixedIv.ofRat sp.lxD
    leD := FixedIv.ofRat sp.leD
    lxA := FixedIv.ofRat sp.lxA
    leA := FixedIv.ofRat sp.leA
    areaSgn := if sp.ccw then 2 else -2 }

private theorem fastPadIv_coeffs (sp : PadSpec) :
    let p := toFastPadIv sp
    let cConst : ℝ := if sp.ccw then (sp.pD : ℝ) * Real.pi else (2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi
    let cTh : ℝ := if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)
    let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
    p.cConst.Contains cConst ∧
    p.cConst2.Contains (cConst + cThA * Real.pi) ∧
    p.cTheta.Contains cTh ∧
    p.cTheta2.Contains (cTh - cThA) ∧
    p.cThetaA.Contains cThA ∧
    p.cThetaD.Contains (-cThA) ∧
    ((p.areaSgn : ℝ) = if sp.ccw then 2 else -2) := by
  unfold toFastPadIv
  cases sp.ccw
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · have h := mulRatPi_contains (2 * sp.pP - sp.pD); push_cast at h; exact h
    · have h := mulRatPi_contains ((2 * sp.pP - sp.pD) + (sp.pD - sp.pA))
      convert h using 1; push_cast; ring
    · have h := ofRat_contains (sp.pD - sp.pP); push_cast at h; exact h
    · have h := ofRat_contains ((sp.pD - sp.pP) - (sp.pD - sp.pA))
      convert h using 1; push_cast; ring
    · have h := ofRat_contains (sp.pD - sp.pA); push_cast at h; exact h
    · have h := ofRat_contains (-(sp.pD - sp.pA)); push_cast at h; exact h
  · simp only [↓reduceIte]
    refine ⟨mulRatPi_contains sp.pD, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · have h := mulRatPi_contains (sp.pD + (sp.pA - sp.pD))
      convert h using 1; push_cast; ring
    · have h := ofRat_contains (sp.pP - sp.pD); push_cast at h; exact h
    · have h := ofRat_contains ((sp.pP - sp.pD) - (sp.pA - sp.pD))
      convert h using 1; push_cast; ring
    · have h := ofRat_contains (sp.pA - sp.pD); push_cast at h; exact h
    · have h := ofRat_contains (-(sp.pA - sp.pD)); push_cast at h; exact h

def evalPadObjFast (p : FastPadIv) (uIv vIv thIv wIv : FixedIv) (branch : Nat) (thAng : FixedIv) : FixedIv :=
  let scIv := sincIv thIv
  let areaCoeff := FixedIv.scaleInt p.areaSgn (mulFast (mulFast uIv vIv) scIv)
  let angPlusArea :=
    if branch == 2 then
      FixedIv.add (FixedIv.add p.cConst2 (mulFast (FixedIv.add p.cTheta2 areaCoeff) thIv))
        (mulFast p.cThetaD thAng)
    else
      FixedIv.add (FixedIv.add p.cConst (mulFast (FixedIv.add p.cTheta areaCoeff) thIv))
        (mulFast p.cThetaA thAng)
  let eAD := quadRangeFast p.lxAD p.leAD wIv
  let eD := quadRangeFast p.lxD p.leD vIv
  let eA := quadRangeFast p.lxA p.leA uIv
  FixedIv.add angPlusArea (FixedIv.add (FixedIv.add eAD eD) eA)

def evalPadObjPoint (p : FastPadIv) (uIv vIv thIv st wIv : FixedIv) (branch : Nat) (thAng : FixedIv) : FixedIv :=
  let area := FixedIv.scaleInt p.areaSgn (mulFast (mulFast uIv vIv) st)
  let ang :=
    if branch == 2 then
      FixedIv.add (FixedIv.add p.cConst2 (mulFast p.cTheta2 thIv)) (mulFast p.cThetaD thAng)
    else
      FixedIv.add (FixedIv.add p.cConst (mulFast p.cTheta thIv)) (mulFast p.cThetaA thAng)
  let eAD := quadRangeFast p.lxAD p.leAD wIv
  let eD := quadRangeFast p.lxD p.leD vIv
  let eA := quadRangeFast p.lxA p.leA uIv
  FixedIv.add (FixedIv.add area ang) (FixedIv.add (FixedIv.add eAD eD) eA)

theorem evalPadObjFast_sound (sp : PadSpec)
    {uIv vIv thIv wIv thAng : FixedIv} {branch : Nat} {u v th thA : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hth0 : 0 ≤ th) (hth1 : th ≤ Real.pi)
    (hu : uIv.Contains u) (hv : vIv.Contains v) (hth : thIv.Contains th)
    (hw : wIv.Contains (Real.sqrt (chordSq u v th)))
    (hang : if branch = 2 then thAng.Contains (Real.pi - th - thA) else thAng.Contains thA) :
    (evalPadObjFast (toFastPadIv sp) uIv vIv thIv wIv branch thAng).Contains (padObj sp u v th thA) := by
  have hc := fastPadIv_coeffs sp
  have hw2_nn : 0 ≤ chordSq u v th := by unfold chordSq; positivity
  have hsq_w : Real.sqrt (chordSq u v th) ^ 2 = chordSq u v th := Real.sq_sqrt hw2_nn
  have heAD : (quadRangeFast (toFastPadIv sp).lxAD (toFastPadIv sp).leAD wIv).Contains
      ((sp.lxAD : ℝ) * chordSq u v th + (sp.leAD : ℝ) * Real.sqrt (chordSq u v th)) := by
    have h := quadRangeFast_contains (ofRat_contains sp.lxAD) (ofRat_contains sp.leAD) hw
    rwa [hsq_w] at h
  have heD : (quadRangeFast (toFastPadIv sp).lxD (toFastPadIv sp).leD vIv).Contains
      ((sp.lxD : ℝ) * v ^ 2 + (sp.leD : ℝ) * v) :=
    quadRangeFast_contains (ofRat_contains sp.lxD) (ofRat_contains sp.leD) hv
  have heA : (quadRangeFast (toFastPadIv sp).lxA (toFastPadIv sp).leA uIv).Contains
      ((sp.lxA : ℝ) * u ^ 2 + (sp.leA : ℝ) * u) :=
    quadRangeFast_contains (ofRat_contains sp.lxA) (ofRat_contains sp.leA) hu
  have hsc := sincIv_contains hth0 hth1 hth
  have hsinc_mul : th * sincReal th = Real.sin th := by
    unfold sincReal
    by_cases h0 : th = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; exact mul_div_cancel₀ _ h0
  have hs_eq : u * v * sincReal th * th = u * v * Real.sin th := by
    calc u * v * sincReal th * th = u * v * (th * sincReal th) := by ring
      _ = u * v * Real.sin th := by rw [hsinc_mul]
  have hareaCoeff := scaleInt_contains (toFastPadIv sp).areaSgn
    (mulFast_contains (mulFast_contains hu hv) hsc)
  rw [hc.2.2.2.2.2.2] at hareaCoeff
  unfold evalPadObjFast
  by_cases hbr : branch = 2
  · simp only [hbr, beq_self_eq_true, ↓reduceIte] at hang ⊢
    have h1 := add_contains (add_contains hc.2.1 (mulFast_contains (add_contains hc.2.2.2.1 hareaCoeff) hth))
      (mulFast_contains hc.2.2.2.2.2.1 hang)
    have htot := add_contains h1 (add_contains (add_contains heAD heD) heA)
    exact contains_of_eq htot (by
      unfold padObj; dsimp only
      linear_combination (if sp.ccw = true then (2 : ℝ) else -2) * hs_eq)
  · have hbr_f : (branch == 2) = false := beq_false_of_ne hbr
    simp only [hbr, ↓reduceIte] at hang
    simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
    have h1 := add_contains (add_contains hc.1 (mulFast_contains (add_contains hc.2.2.1 hareaCoeff) hth))
      (mulFast_contains hc.2.2.2.2.1 hang)
    have htot := add_contains h1 (add_contains (add_contains heAD heD) heA)
    exact contains_of_eq htot (by
      unfold padObj; dsimp only
      linear_combination (if sp.ccw = true then (2 : ℝ) else -2) * hs_eq)

theorem evalPadObjPoint_sound (sp : PadSpec)
    {uIv vIv thIv stIv wIv thAng : FixedIv} {branch : Nat} {u v th thA : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hu : uIv.Contains u) (hv : vIv.Contains v) (hth : thIv.Contains th)
    (hst : stIv.Contains (Real.sin th)) (hw : wIv.Contains (Real.sqrt (chordSq u v th)))
    (hang : if branch = 2 then thAng.Contains (Real.pi - th - thA) else thAng.Contains thA) :
    (evalPadObjPoint (toFastPadIv sp) uIv vIv thIv stIv wIv branch thAng).Contains (padObj sp u v th thA) := by
  have hc := fastPadIv_coeffs sp
  have hw2_nn : 0 ≤ chordSq u v th := by unfold chordSq; positivity
  have hsq_w : Real.sqrt (chordSq u v th) ^ 2 = chordSq u v th := Real.sq_sqrt hw2_nn
  have heAD : (quadRangeFast (toFastPadIv sp).lxAD (toFastPadIv sp).leAD wIv).Contains
      ((sp.lxAD : ℝ) * chordSq u v th + (sp.leAD : ℝ) * Real.sqrt (chordSq u v th)) := by
    have h := quadRangeFast_contains (ofRat_contains sp.lxAD) (ofRat_contains sp.leAD) hw
    rwa [hsq_w] at h
  have heD : (quadRangeFast (toFastPadIv sp).lxD (toFastPadIv sp).leD vIv).Contains
      ((sp.lxD : ℝ) * v ^ 2 + (sp.leD : ℝ) * v) :=
    quadRangeFast_contains (ofRat_contains sp.lxD) (ofRat_contains sp.leD) hv
  have heA : (quadRangeFast (toFastPadIv sp).lxA (toFastPadIv sp).leA uIv).Contains
      ((sp.lxA : ℝ) * u ^ 2 + (sp.leA : ℝ) * u) :=
    quadRangeFast_contains (ofRat_contains sp.lxA) (ofRat_contains sp.leA) hu
  have harea := scaleInt_contains (toFastPadIv sp).areaSgn
    (mulFast_contains (mulFast_contains hu hv) hst)
  rw [hc.2.2.2.2.2.2] at harea
  unfold evalPadObjPoint
  by_cases hbr : branch = 2
  · simp only [hbr, beq_self_eq_true, ↓reduceIte] at hang ⊢
    have hangC := add_contains (add_contains hc.2.1 (mulFast_contains hc.2.2.2.1 hth))
      (mulFast_contains hc.2.2.2.2.2.1 hang)
    have htot := add_contains (add_contains harea hangC) (add_contains (add_contains heAD heD) heA)
    exact contains_of_eq htot (by unfold padObj; dsimp only; ring)
  · have hbr_f : (branch == 2) = false := beq_false_of_ne hbr
    simp only [hbr, ↓reduceIte] at hang
    simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
    have hangC := add_contains (add_contains hc.1 (mulFast_contains hc.2.2.1 hth))
      (mulFast_contains hc.2.2.2.2.1 hang)
    have htot := add_contains (add_contains harea hangC) (add_contains (add_contains heAD heD) heA)
    exact contains_of_eq htot (by unfold padObj; dsimp only)

def evalPadGrad3Fast (p : FastPadIv) (uIv vIv st ct dxA dxD dyA dyD w2Iv wIv : FixedIv) :
    Option (FixedIv × FixedIv × FixedIv) :=
  match FixedIv.inv w2Iv, FixedIv.inv wIv with
  | some invW2, some invW =>
    let dthADu := interFast (mulFast (FixedIv.neg dyA) invW2) ⟨-invW.hi, 0⟩
    let dthADv := interFast (mulFast dyD invW2) ⟨0, invW.hi⟩
    let vOverW := mulFast vIv invW
    let dthADt := interFast (mulFast (FixedIv.neg (mulFast vIv dxD)) invW2) ⟨-vOverW.hi, vOverW.hi⟩
    let dxACl := interFast dxA ⟨-wIv.hi, wIv.hi⟩
    let dxDCl := interFast dxD ⟨-wIv.hi, wIv.hi⟩
    let xAOverW := interFast (mulFast dxA invW) ⟨-S, S⟩
    let xDOverW := interFast (mulFast dxD invW) ⟨-S, S⟩
    let gu := FixedIv.add
      (FixedIv.add
        (FixedIv.add (FixedIv.scaleInt p.areaSgn (mulFast vIv st))
          (mulFast p.cThetaA dthADu))
        (FixedIv.add (mulFast (FixedIv.scaleInt 2 p.lxAD) dxACl) (mulFast p.leAD xAOverW)))
      (FixedIv.add (mulFast (FixedIv.scaleInt 2 p.lxA) uIv) p.leA)
    let gv := FixedIv.add
      (FixedIv.add
        (FixedIv.add (FixedIv.scaleInt p.areaSgn (mulFast uIv st))
          (mulFast p.cThetaA dthADv))
        (FixedIv.add (mulFast (FixedIv.scaleInt 2 p.lxAD) dxDCl) (mulFast p.leAD xDOverW)))
      (FixedIv.add (mulFast (FixedIv.scaleInt 2 p.lxD) vIv) p.leD)
    let uv := mulFast uIv vIv
    let coeffW := FixedIv.add (FixedIv.scaleInt 2 p.lxAD) (mulFast p.leAD invW)
    let gt := FixedIv.add
      (FixedIv.add
        (FixedIv.add (FixedIv.scaleInt p.areaSgn (mulFast uv ct)) p.cTheta)
        (mulFast p.cThetaA dthADt))
      (mulFast coeffW (mulFast uv st))
    some (gu, gv, gt)
  | _, _ => none

theorem evalPadGrad3Fast_sound (sp : PadSpec)
    {uIv vIv st ct dxA dxD dyA dyD w2Iv wIv gu gv gt : FixedIv}
    (he : evalPadGrad3Fast (toFastPadIv sp) uIv vIv st ct dxA dxD dyA dyD w2Iv wIv = some (gu, gv, gt))
    {u v th : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hth0 : 0 ≤ th) (hth1 : th ≤ Real.pi)
    (hu : uIv.Contains u) (hv : vIv.Contains v)
    (hst : st.Contains (Real.sin th)) (hct : ct.Contains (Real.cos th))
    (hdxA : dxA.Contains (dxI u v th)) (hdxD : dxD.Contains (dxJ u v th))
    (hdyA : dyA.Contains (dyI v th)) (hdyD : dyD.Contains (dyJ u th))
    (hw2 : w2Iv.Contains (chordSq u v th)) (hw : wIv.Contains (Real.sqrt (chordSq u v th))) :
    gu.Contains (dPadDu sp u v th) ∧
    gv.Contains (dPadDv sp u v th) ∧
    gt.Contains (dPadDth sp u v th) := by
  have hc := fastPadIv_coeffs sp
  unfold evalPadGrad3Fast at he
  cases hi1 : FixedIv.inv w2Iv with
  | none => simp [hi1] at he
  | some invW2 =>
    cases hi2 : FixedIv.inv wIv with
    | none => simp [hi1, hi2] at he
    | some invW =>
      simp only [hi1, hi2, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, rfl⟩
      have hinvW2_p := inv_contains hi1 hw2
      have hinvW_p := inv_contains hi2 hw
      have hinvW2 := hinvW2_p.1
      have hinvW := hinvW_p.1
      have hw2_nn : 0 ≤ chordSq u v th := by unfold chordSq; positivity
      have hw2_pos : 0 < chordSq u v th := lt_of_le_of_ne hw2_nn (Ne.symm hinvW2_p.2)
      rcases chord_geom_clamps hu0 hv0 hth0 hth1 hw2_pos with
        ⟨hdxIl, hdxIh, hdxJl, hdxJh, _, _, _, _, hduL, hduH, hdvL, hdvH, hdtL, hdtH, hxIL, hxIH, hxJL, hxJH⟩
      have hdthU : (interFast (mulFast (FixedIv.neg dyA) invW2) ⟨-invW.hi, 0⟩).Contains
          (-(dyI v th) * (chordSq u v th)⁻¹) :=
        interFast_contains (mulFast_contains (neg_contains hdyA) hinvW2)
          ⟨by rw [Int.cast_neg, neg_div]; linarith [hduL, hinvW.2], by simpa using hduH⟩
      have hdthV : (interFast (mulFast dyD invW2) ⟨0, invW.hi⟩).Contains
          (dyJ u th * (chordSq u v th)⁻¹) :=
        interFast_contains (mulFast_contains hdyD hinvW2)
          ⟨by simpa using hdvL, hdvH.trans hinvW.2⟩
      have hvOverW := mulFast_contains hv hinvW
      have hdthT : (interFast (mulFast (FixedIv.neg (mulFast vIv dxD)) invW2)
          ⟨-(mulFast vIv invW).hi, (mulFast vIv invW).hi⟩).Contains
          (-(v * dxJ u v th) * (chordSq u v th)⁻¹) :=
        interFast_contains (mulFast_contains (neg_contains (mulFast_contains hv hdxD)) hinvW2)
          ⟨by rw [Int.cast_neg, neg_div]; linarith [hdtL, hvOverW.2], hdtH.trans hvOverW.2⟩
      have hdxACl : (interFast dxA ⟨-wIv.hi, wIv.hi⟩).Contains (dxI u v th) :=
        interFast_contains hdxA ⟨by rw [Int.cast_neg, neg_div]; linarith [hdxIl, hw.2], hdxIh.trans hw.2⟩
      have hdxDCl : (interFast dxD ⟨-wIv.hi, wIv.hi⟩).Contains (dxJ u v th) :=
        interFast_contains hdxD ⟨by rw [Int.cast_neg, neg_div]; linarith [hdxJl, hw.2], hdxJh.trans hw.2⟩
      have hxAW : (interFast (mulFast dxA invW) ⟨-S, S⟩).Contains (dxI u v th * (Real.sqrt (chordSq u v th))⁻¹) :=
        interFast_contains (mulFast_contains hdxA hinvW)
          ⟨by simp [neg_div, div_self S_ne_zero_real]; exact hxIL,
           by simp [div_self S_ne_zero_real]; exact hxIH⟩
      have hxDW : (interFast (mulFast dxD invW) ⟨-S, S⟩).Contains (dxJ u v th * (Real.sqrt (chordSq u v th))⁻¹) :=
        interFast_contains (mulFast_contains hdxD hinvW)
          ⟨by simp [neg_div, div_self S_ne_zero_real]; exact hxJL,
           by simp [div_self S_ne_zero_real]; exact hxJH⟩
      refine ⟨?_, ?_, ?_⟩
      · have h1 := scaleInt_contains (toFastPadIv sp).areaSgn (mulFast_contains hv hst)
        rw [hc.2.2.2.2.2.2] at h1
        have htot := add_contains
          (add_contains (add_contains h1 (mulFast_contains hc.2.2.2.2.1 hdthU))
            (add_contains (mulFast_contains (by simpa using scaleInt_contains 2 (ofRat_contains sp.lxAD)) hdxACl)
              (mulFast_contains (ofRat_contains sp.leAD) hxAW)))
          (add_contains (mulFast_contains (by simpa using scaleInt_contains 2 (ofRat_contains sp.lxA)) hu)
            (ofRat_contains sp.leA))
        exact contains_of_eq htot (by unfold dPadDu; dsimp only; ring)
      · have h1 := scaleInt_contains (toFastPadIv sp).areaSgn (mulFast_contains hu hst)
        rw [hc.2.2.2.2.2.2] at h1
        have htot := add_contains
          (add_contains (add_contains h1 (mulFast_contains hc.2.2.2.2.1 hdthV))
            (add_contains (mulFast_contains (by simpa using scaleInt_contains 2 (ofRat_contains sp.lxAD)) hdxDCl)
              (mulFast_contains (ofRat_contains sp.leAD) hxDW)))
          (add_contains (mulFast_contains (by simpa using scaleInt_contains 2 (ofRat_contains sp.lxD)) hv)
            (ofRat_contains sp.leD))
        exact contains_of_eq htot (by unfold dPadDv; dsimp only; ring)
      · have huv := mulFast_contains hu hv
        have h1 := scaleInt_contains (toFastPadIv sp).areaSgn (mulFast_contains huv hct)
        rw [hc.2.2.2.2.2.2] at h1
        have hcw := add_contains (by simpa using scaleInt_contains 2 (ofRat_contains sp.lxAD))
          (mulFast_contains (ofRat_contains sp.leAD) hinvW)
        have htot := add_contains
          (add_contains (add_contains h1 hc.2.2.1) (mulFast_contains hc.2.2.2.2.1 hdthT))
          (mulFast_contains hcw (mulFast_contains huv hst))
        exact contains_of_eq htot (by unfold dPadDth; dsimp only)

/-- Exact `S64` Pad anchor evaluation (with Fix #6: `sinFast (FixedIv.divPosInt thIv 2)` for exact half-angle). -/
def evalPadAnchorIv (p : FastPadIv) (branch : Nat) (au av at_ : Int) : Option FixedIv :=
  let uIv := FixedIv.point au
  let vIv := FixedIv.point av
  let thIv := FixedIv.point at_
  let st := (sinCosPtFast at_).1
  let st2 := sinFast (FixedIv.divPosInt thIv 2)
  let st2sq := sqFast st2
  let du := FixedIv.sub uIv vIv
  let w2 := FixedIv.clampNonneg
    (FixedIv.add (sqFast du) (FixedIv.scaleInt 4 (mulFast (mulFast uIv vIv) st2sq)))
  match FixedIv.sqrt w2 with
  | none => none
  | some wIv =>
    let dxA := FixedIv.add du (FixedIv.scaleInt 2 (mulFast vIv st2sq))
    let dxD := FixedIv.add (FixedIv.neg du) (FixedIv.scaleInt 2 (mulFast uIv st2sq))
    let dyA := mulFast vIv st
    let dyD := mulFast uIv st
    let thOpt : Option (Nat × FixedIv) :=
      if branch == 1 then
        (FixedIv.div dyA dxA).map (fun q => (1, FixedIv.clamp (atanFast q) 0 piHi))
      else if branch == 2 then
        (FixedIv.div dyD dxD).map (fun q => (2, FixedIv.clamp (atanFast q) 0 piHi))
      else if branch == 3 then
        (FixedIv.div dxA dyA).map (fun q =>
          (3, FixedIv.clamp (FixedIv.sub FixedIv.halfPi (atanFast q)) 0 piHi))
      else none
    match thOpt with
    | none => none
    | some (br, thAng) => some (evalPadObjPoint p uIv vIv thIv st wIv br thAng)

theorem evalPadAnchorIv_sound (sp : PadSpec) {branch : Nat} {au av at_ : Int} {va : FixedIv}
    (he : evalPadAnchorIv (toFastPadIv sp) branch au av at_ = some va)
    (hu0 : 0 ≤ (au : ℝ) / (S : ℝ)) (hv0 : 0 ≤ (av : ℝ) / (S : ℝ))
    (ht0 : 0 ≤ (at_ : ℝ) / (S : ℝ)) (ht1 : (at_ : ℝ) / (S : ℝ) ≤ Real.pi)
    (hcond : SmoothBranchCond branch ((au : ℝ) / (S : ℝ)) ((av : ℝ) / (S : ℝ)) ((at_ : ℝ) / (S : ℝ))) :
    va.Contains (smoothPadObj sp branch ((au : ℝ) / (S : ℝ)) ((av : ℝ) / (S : ℝ)) ((at_ : ℝ) / (S : ℝ))) := by
  set u : ℝ := (au : ℝ) / (S : ℝ)
  set v : ℝ := (av : ℝ) / (S : ℝ)
  set th : ℝ := (at_ : ℝ) / (S : ℝ)
  have hu := point_contains au
  have hv := point_contains av
  have hth := point_contains at_
  have hst := (sinCosPtFast_contains at_).1
  have hst2 := sinFast_contains (by simpa using divPosInt_contains (by norm_num : (0 : Int) < 2) hth)
  have hst2sq := sqFast_contains hst2
  have hdu := sub_contains hu hv
  have hw2_nn : 0 ≤ chordSq u v th := by unfold chordSq; positivity
  unfold evalPadAnchorIv at he; dsimp only at he
  generalize hw2_eq : FixedIv.clampNonneg (FixedIv.add (sqFast (FixedIv.sub (FixedIv.point au) (FixedIv.point av)))
      (FixedIv.scaleInt 4 (mulFast (mulFast (FixedIv.point au) (FixedIv.point av))
        (sqFast (sinFast (FixedIv.divPosInt (FixedIv.point at_) 2)))))) = w2 at he
  have hw2 : w2.Contains (chordSq u v th) := by
    rw [← hw2_eq]
    refine clampNonneg_contains ?_ hw2_nn
    have h := add_contains (sqFast_contains hdu)
      (scaleInt_contains 4 (mulFast_contains (mulFast_contains hu hv) hst2sq))
    unfold chordSq; simpa only [Int.cast_ofNat, mul_assoc] using h
  cases hsq : FixedIv.sqrt w2 with
  | none => simp [hsq] at he
  | some wIv =>
    simp only [hsq] at he
    have hwC := (sqrt_contains hsq hw2).1
    set dxA := FixedIv.add (FixedIv.sub (FixedIv.point au) (FixedIv.point av))
      (FixedIv.scaleInt 2 (mulFast (FixedIv.point av) (sqFast (sinFast (FixedIv.divPosInt (FixedIv.point at_) 2)))))
    set dxD := FixedIv.add (FixedIv.neg (FixedIv.sub (FixedIv.point au) (FixedIv.point av)))
      (FixedIv.scaleInt 2 (mulFast (FixedIv.point au) (sqFast (sinFast (FixedIv.divPosInt (FixedIv.point at_) 2)))))
    set dyA := mulFast (FixedIv.point av) (sinCosPtFast at_).1
    set dyD := mulFast (FixedIv.point au) (sinCosPtFast at_).1
    have hdxA : dxA.Contains (dxI u v th) :=
      contains_of_eq (add_contains hdu (scaleInt_contains 2 (mulFast_contains hv hst2sq)))
        (b := dxI u v th) (by unfold dxI; norm_num; ring)
    have hdxD : dxD.Contains (dxJ u v th) :=
      contains_of_eq (add_contains (neg_contains hdu) (scaleInt_contains 2 (mulFast_contains hu hst2sq)))
        (b := dxJ u v th) (by unfold dxJ; norm_num; ring)
    have hdyA : dyA.Contains (dyI v th) := mulFast_contains hv hst
    have hdyD : dyD.Contains (dyJ u th) := mulFast_contains hu hst
    have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
    have heta_eq := smoothEtaI_eq_geom hu0 hv0 ht0 ht1 hcond
    rcases hcond with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
    · simp only [beq_self_eq_true, ↓reduceIte] at he
      cases hdiv : FixedIv.div dyA dxA with
      | none => rw [hdiv] at he; simp at he
      | some q =>
        rw [hdiv] at he; simp only [Option.map_some, Option.some.injEq] at he; subst he
        have hq := (div_contains hdiv hdyA hdxA).1
        have hthA_c : (FixedIv.clamp (atanFast q) 0 piHi).Contains (smoothEtaI 1 u v th) := by
          have he1 : smoothEtaI 1 u v th = Real.arctan (dyI v th / dxI u v th) := by simp [smoothEtaI]
          rw [he1]
          exact clamp_contains (atanFast_contains hq)
            (by rw [← he1, heta_eq]; unfold geomEtaI; simpa using Real.arccos_nonneg _)
            (by rw [← he1, heta_eq]; unfold geomEtaI; exact (Real.arccos_le_pi _).trans hpi)
        exact evalPadObjPoint_sound sp hu0 hv0 hu hv hth hst hwC (by simpa using hthA_c)
    · simp only [show (2 == 1) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at he
      cases hdiv : FixedIv.div dyD dxD with
      | none => rw [hdiv] at he; simp at he
      | some q =>
        rw [hdiv] at he; simp only [Option.map_some, Option.some.injEq] at he; subst he
        have hq := (div_contains hdiv hdyD hdxD).1
        have hthD_eq : Real.pi - th - smoothEtaI 2 u v th = Real.arctan (dyJ u th / dxJ u v th) := by
          simp [smoothEtaI]
        have hdyD_nn : 0 ≤ dyJ u th := mul_nonneg hu0 (Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht1)
        have hthD_c : (FixedIv.clamp (atanFast q) 0 piHi).Contains (Real.pi - th - smoothEtaI 2 u v th) := by
          rw [hthD_eq]
          exact clamp_contains (atanFast_contains hq)
            (by simpa [Real.arctan_zero] using arctan_le_arctan (div_nonneg hdyD_nn h2.le))
            (((Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])).trans hpi)
        exact evalPadObjPoint_sound sp hu0 hv0 hu hv hth hst hwC (by simpa using hthD_c)
    · simp only [show (3 == 1) = false by decide, show (3 == 2) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at he
      cases hdiv : FixedIv.div dxA dyA with
      | none => rw [hdiv] at he; simp at he
      | some q =>
        rw [hdiv] at he; simp only [Option.map_some, Option.some.injEq] at he; subst he
        have hq := (div_contains hdiv hdxA hdyA).1
        have hthA_c : (FixedIv.clamp (FixedIv.sub FixedIv.halfPi (atanFast q)) 0 piHi).Contains
            (smoothEtaI 3 u v th) := by
          have he3 : smoothEtaI 3 u v th = Real.pi / 2 - Real.arctan (dxI u v th / dyI v th) := by simp [smoothEtaI]
          rw [he3]
          exact clamp_contains (sub_contains FixedIv.halfPi_contains (atanFast_contains hq))
            (by rw [← he3, heta_eq]; unfold geomEtaI; simpa using Real.arccos_nonneg _)
            (by rw [← he3, heta_eq]; unfold geomEtaI; exact (Real.arccos_le_pi _).trans hpi)
        exact evalPadObjPoint_sound sp hu0 hv0 hu hv hth hst hwC (by simpa using hthA_c)

def padStepBox (p : FastPadIv) (boundRaw : Int) (b : Box3) : StepRes Box3 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo then .ok
  else if b.x.hi < 0 || S < b.x.lo || b.y.hi < 0 || S < b.y.lo || b.z.hi < 0 then .ok
  else
    let (st, ct) := sinCosIvFast b.z
    let st2 := sinFast (FixedIv.divPosInt b.z 2)
    let st2sq := sqFast st2
    let du := FixedIv.sub b.x b.y
    let w2 := FixedIv.clampNonneg
      (FixedIv.add (sqFast du) (FixedIv.scaleInt 4 (mulFast (mulFast b.x b.y) st2sq)))
    match FixedIv.sqrt w2 with
    | none => .split 2 b
    | some wIv =>
      let dxA := FixedIv.add du (FixedIv.scaleInt 2 (mulFast b.y st2sq))
      let dxD := FixedIv.add (FixedIv.neg du) (FixedIv.scaleInt 2 (mulFast b.x st2sq))
      let dyA := mulFast b.y st
      let dyD := mulFast b.x st
      let (branch, thAng) := evalEtaBranchFast dxA dxD dyA dyD w2
      let nat := evalPadObjFast p b.x b.y b.z wIv branch thAng
      if nat.hi ≤ boundRaw then .ok
      else if branch != 0 && 0 ≤ b.x.lo && 0 ≤ b.y.lo && 0 ≤ b.z.lo && b.z.hi ≤ piLo then
        match evalPadGrad3Fast p b.x b.y st ct dxA dxD dyA dyD w2 wIv with
        | none => .split 2 b
        | some (gu, gv, gt) =>
          let au := mvtAnchor b.x gu
          let av := mvtAnchor b.y gv
          let at_ := mvtAnchor b.z gt
          let ru := mvtRem b.x gu au
          let rv := mvtRem b.y gv av
          let rt := mvtRem b.z gt at_
          match evalPadAnchorIv p branch au av at_ with
          | some va =>
            if va.hi + ru + rv + rt ≤ boundRaw then .ok
            else if 0 ≤ au && au ≤ S && 0 ≤ av && av ≤ S && 0 ≤ at_ && at_ ≤ piLo &&
                    boundRaw < va.lo then .refute
            else
              let scU := (b.x.hi - b.x.lo) * (gu.absMax + S)
              let scV := (b.y.hi - b.y.lo) * (gv.absMax + S)
              let scT := (b.z.hi - b.z.lo) * (gt.absMax + S)
              let ax := if scU ≥ scV && scU ≥ scT then 0 else if scV ≥ scT then 1 else 2
              .split ax b
          | none =>
            let wx := b.x.hi - b.x.lo
            let wy := b.y.hi - b.y.lo
            let wz := b.z.hi - b.z.lo
            let ax := if wx ≥ wy && wx ≥ wz then 0 else if wy ≥ wz then 1 else 2
            .split ax b
      else
        let wx := b.x.hi - b.x.lo
        let wy := b.y.hi - b.y.lo
        let wz := b.z.hi - b.z.lo
        let ax := if wx ≥ wy && wx ≥ wz then 0 else if wy ≥ wz then 1 else 2
        .split ax b

def padLeafCheckFast (p : FastPadIv) (boundRaw : Int) (b : Box3) : Bool :=
  match padStepBox p boundRaw b with | .ok => true | _ => false

def padRootBoxFast : Box3 := ⟨⟨0, S⟩, ⟨0, S⟩, ⟨0, piHi⟩⟩

@[noinline] def checkPadTreeFast (sp : PadSpec) (boundRaw : Int) (t : BoxTree 3) : Bool :=
  checkTree3 (padLeafCheckFast (toFastPadIv sp) boundRaw) t padRootBoxFast

@[noinline] def autoCheckPadBudget64 (p : FastPadIv) (boundRaw : Int) (maxDepth maxBoxes : Nat) : Bool :=
  worklist3Aux (padStepBox p boundRaw) maxBoxes [(maxDepth, padRootBoxFast)]

private theorem padStepBox_split_box (p : FastPadIv) (boundRaw : Int) (b : Box3) {ax : Nat} {b' : Box3}
    (h : padStepBox p boundRaw b = .split ax b') : b' = b := by
  unfold padStepBox at h; dsimp only at h
  refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
  refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
  rcases hsc : sinCosIvFast b.z with ⟨st, ct⟩
  rw [hsc] at h; dsimp only at h
  set st2 := sinFast (FixedIv.divPosInt b.z 2)
  set st2sq := sqFast st2
  set du := FixedIv.sub b.x b.y
  set w2 := FixedIv.clampNonneg (FixedIv.add (sqFast du) (FixedIv.scaleInt 4 (mulFast (mulFast b.x b.y) st2sq)))
  cases hsq : FixedIv.sqrt w2 with
  | none => simp [hsq] at h; exact h.2.symm
  | some wIv =>
    simp only [hsq] at h
    set dxA := FixedIv.add du (FixedIv.scaleInt 2 (mulFast b.y st2sq))
    set dxD := FixedIv.add (FixedIv.neg du) (FixedIv.scaleInt 2 (mulFast b.x st2sq))
    set dyA := mulFast b.y st
    set dyD := mulFast b.x st
    rcases heta : evalEtaBranchFast dxA dxD dyA dyD w2 with ⟨branch, thAng⟩
    rw [heta] at h; dsimp only at h
    refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
    refine ite_split_eq (fun h => ?_) (fun h => (StepRes.split.inj h).2.symm) h
    cases hg : evalPadGrad3Fast p b.x b.y st ct dxA dxD dyA dyD w2 wIv with
    | none => simp [hg] at h; exact h.2.symm
    | some g3 =>
      rcases g3 with ⟨gu, gv, gt⟩
      simp only [hg] at h
      cases ha : evalPadAnchorIv p branch (mvtAnchor b.x gu) (mvtAnchor b.y gv) (mvtAnchor b.z gt) with
      | none => simp [ha] at h; exact h.2.symm
      | some va =>
        simp only [ha] at h
        refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
        exact ite_split_eq (fun h => by cases h) (fun h => (StepRes.split.inj h).2.symm) h

theorem padStepBox_sound (sp : PadSpec) {boundRaw : Int} {b : Box3}
    (hok : padStepBox (toFastPadIv sp) boundRaw b = .ok)
    {u v th thA : ℝ} (hdom : PadDomain u v th thA) (hb : b.Contains u v th) :
    padObj sp u v th thA ≤ (boundRaw : ℝ) / (S : ℝ) := by
  rcases hdom with ⟨hu0, hu1, hv0, hv1, ht0, ht1, hthA0, hthA1, hthAEq⟩
  have hordX : b.x.lo ≤ b.x.hi := by have h := (contains_iff_mul b.x u).mp hb.1; exact_mod_cast (h.1.trans h.2)
  have hordY : b.y.lo ≤ b.y.hi := by have h := (contains_iff_mul b.y v).mp hb.2.1; exact_mod_cast (h.1.trans h.2)
  have hordZ : b.z.lo ≤ b.z.hi := by have h := (contains_iff_mul b.z th).mp hb.2.2; exact_mod_cast (h.1.trans h.2)
  have hb1 : (b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo) = false := by
    simp [not_lt.mpr hordX, not_lt.mpr hordY, not_lt.mpr hordZ]
  have hxhi_nn : 0 ≤ b.x.hi := by
    have h0 : (0 : ℝ) ≤ (b.x.hi : ℝ) := by linarith [(le_div_iff₀ S_pos_real).mp (hu0.trans hb.1.2)]
    exact_mod_cast h0
  have hxlo_le : b.x.lo ≤ S := by
    have h0 : (b.x.lo : ℝ) ≤ (S : ℝ) := by linarith [(div_le_iff₀ S_pos_real).mp (hb.1.1.trans hu1)]
    exact_mod_cast h0
  have hyhi_nn : 0 ≤ b.y.hi := by
    have h0 : (0 : ℝ) ≤ (b.y.hi : ℝ) := by linarith [(le_div_iff₀ S_pos_real).mp (hv0.trans hb.2.1.2)]
    exact_mod_cast h0
  have hylo_le : b.y.lo ≤ S := by
    have h0 : (b.y.lo : ℝ) ≤ (S : ℝ) := by linarith [(div_le_iff₀ S_pos_real).mp (hb.2.1.1.trans hv1)]
    exact_mod_cast h0
  have hzhi_nn : 0 ≤ b.z.hi := by
    have h0 : (0 : ℝ) ≤ (b.z.hi : ℝ) := by linarith [(le_div_iff₀ S_pos_real).mp (ht0.trans hb.2.2.2)]
    exact_mod_cast h0
  have hb2 : (b.x.hi < 0 || S < b.x.lo || b.y.hi < 0 || S < b.y.lo || b.z.hi < 0) = false := by
    simp [not_lt.mpr hxhi_nn, not_lt.mpr hxlo_le, not_lt.mpr hyhi_nn, not_lt.mpr hylo_le, not_lt.mpr hzhi_nn]
  unfold padStepBox at hok; dsimp only at hok
  simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hok
  have hscC := sinCosIvFast_contains hb.2.2
  rcases hsc : sinCosIvFast b.z with ⟨st, ct⟩
  rw [hsc] at hok hscC; dsimp only at hok hscC
  set st2 := sinFast (FixedIv.divPosInt b.z 2)
  set st2sq := sqFast st2
  set du := FixedIv.sub b.x b.y
  set w2 := FixedIv.clampNonneg (FixedIv.add (sqFast du) (FixedIv.scaleInt 4 (mulFast (mulFast b.x b.y) st2sq)))
  have hgeom : ∀ u' v' t', b.Contains u' v' t' → 0 ≤ u' → 0 ≤ v' →
      w2.Contains (chordSq u' v' t') ∧
      (FixedIv.add du (FixedIv.scaleInt 2 (mulFast b.y st2sq))).Contains (dxI u' v' t') ∧
      (FixedIv.add (FixedIv.neg du) (FixedIv.scaleInt 2 (mulFast b.x st2sq))).Contains (dxJ u' v' t') ∧
      (mulFast b.y st).Contains (dyI v' t') ∧ (mulFast b.x st).Contains (dyJ u' t') := by
    intro u' v' t' h' hu' hv'
    have hsc' := sinCosIvFast_contains h'.2.2; rw [hsc] at hsc'
    have hst2' := sinFast_contains (by simpa using divPosInt_contains (by norm_num : (0 : Int) < 2) h'.2.2)
    have hst2sq' := sqFast_contains hst2'
    have hdu' := sub_contains h'.1 h'.2.1
    refine ⟨clampNonneg_contains ?_ (by unfold chordSq; positivity), ?_, ?_,
      mulFast_contains h'.2.1 hsc'.1, mulFast_contains h'.1 hsc'.1⟩
    · have h := add_contains (sqFast_contains hdu')
        (scaleInt_contains 4 (mulFast_contains (mulFast_contains h'.1 h'.2.1) hst2sq'))
      unfold chordSq; simpa only [Int.cast_ofNat, mul_assoc] using h
    · unfold dxI; simpa only [Int.cast_ofNat, mul_assoc] using add_contains hdu' (scaleInt_contains 2 (mulFast_contains h'.2.1 hst2sq'))
    · unfold dxJ
      have h := add_contains (neg_contains hdu') (scaleInt_contains 2 (mulFast_contains h'.1 hst2sq'))
      convert h using 1; norm_num; ring
  cases hsq : FixedIv.sqrt w2 with
  | none => simp [hsq] at hok
  | some wIv =>
    simp only [hsq] at hok
    set dxA := FixedIv.add du (FixedIv.scaleInt 2 (mulFast b.y st2sq))
    set dxD := FixedIv.add (FixedIv.neg du) (FixedIv.scaleInt 2 (mulFast b.x st2sq))
    set dyA := mulFast b.y st
    set dyD := mulFast b.x st
    rcases heta : evalEtaBranchFast dxA dxD dyA dyD w2 with ⟨branch, thAng⟩
    rw [heta] at hok; dsimp only at hok
    have hg0 := hgeom u v th hb hu0 hv0
    have hwC := (sqrt_contains hsq hg0.1).1
    have hbr := evalEtaBranchFast_sound hu0 hv0 ht0 ht1 hg0.2.1 hg0.2.2.1 hg0.2.2.2.1 hg0.2.2.2.2 hg0.1
    rw [heta] at hbr; dsimp only at hbr
    by_cases hnat : (evalPadObjFast (toFastPadIv sp) b.x b.y b.z wIv branch thAng).hi ≤ boundRaw
    · have hangC : if branch = 2 then thAng.Contains (Real.pi - th - thA) else thAng.Contains thA := by
        by_cases h2 : branch = 2
        · simp only [h2, ↓reduceIte]
          have hpos := (hbr.1 (by omega)).1
          rw [hthAEq hpos]; exact hbr.2.1 h2
        · simp only [h2, ↓reduceIte]
          by_cases h0 : branch = 0
          · exact (hbr.2.2 h2).2 thA hthA0 hthA1 h0
          · have hpos := (hbr.1 h0).1
            rw [hthAEq hpos]; exact (hbr.2.2 h2).1 hpos
      have hobj := evalPadObjFast_sound sp hu0 hv0 ht0 ht1 hb.1 hb.2.1 hb.2.2 hwC hangC
      exact hobj.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hnat) S_pos_real.le)
    · simp only [hnat, ↓reduceIte] at hok
      by_cases hmvt_cond : (branch != 0 && 0 ≤ b.x.lo && 0 ≤ b.y.lo && 0 ≤ b.z.lo && b.z.hi ≤ piLo) = true
      · simp only [hmvt_cond, ↓reduceIte] at hok
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hmvt_cond
        rcases hmvt_cond with ⟨⟨⟨⟨hbr0, hx0⟩, hy0⟩, hz0⟩, hzpi⟩
        have hbox_dom : ∀ u' v' t', b.Contains u' v' t' →
            0 ≤ u' ∧ 0 ≤ v' ∧ 0 ≤ t' ∧ t' ≤ Real.pi := fun u' v' t' h' =>
          ⟨le_trans (div_nonneg (by exact_mod_cast hx0) S_pos_real.le) h'.1.1,
           le_trans (div_nonneg (by exact_mod_cast hy0) S_pos_real.le) h'.2.1.1,
           le_trans (div_nonneg (by exact_mod_cast hz0) S_pos_real.le) h'.2.2.1,
           h'.2.2.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hzpi) S_pos_real.le).trans FixedIv.pi_contains.1)⟩
        cases hg : evalPadGrad3Fast (toFastPadIv sp) b.x b.y st ct dxA dxD dyA dyD w2 wIv with
        | none => simp [hg] at hok
        | some g3 =>
          rcases g3 with ⟨gu, gv, gt⟩
          simp only [hg] at hok
          set au := mvtAnchor b.x gu
          set av := mvtAnchor b.y gv
          set at_ := mvtAnchor b.z gt
          set ru := mvtRem b.x gu au
          set rv := mvtRem b.y gv av
          set rt := mvtRem b.z gt at_
          cases ha : evalPadAnchorIv (toFastPadIv sp) branch au av at_ with
          | none => simp [ha] at hok
          | some va =>
            simp only [ha] at hok
            have hok_sum : va.hi + ru + rv + rt ≤ boundRaw := by
              by_contra hnot
              simp only [hnot, ↓reduceIte] at hok
              split_ifs at hok
            have hau := mvtAnchor_mem (g := gu) hordX
            have hav := mvtAnchor_mem (g := gv) hordY
            have hat := mvtAnchor_mem (g := gt) hordZ
            have ha_in : b.Contains ((au : ℝ) / (S : ℝ)) ((av : ℝ) / (S : ℝ)) ((at_ : ℝ) / (S : ℝ)) :=
              ⟨⟨div_le_div_of_nonneg_right (by exact_mod_cast hau.1) S_pos_real.le,
                div_le_div_of_nonneg_right (by exact_mod_cast hau.2) S_pos_real.le⟩,
               ⟨div_le_div_of_nonneg_right (by exact_mod_cast hav.1) S_pos_real.le,
                div_le_div_of_nonneg_right (by exact_mod_cast hav.2) S_pos_real.le⟩,
               ⟨div_le_div_of_nonneg_right (by exact_mod_cast hat.1) S_pos_real.le,
                div_le_div_of_nonneg_right (by exact_mod_cast hat.2) S_pos_real.le⟩⟩
            have hcond_all : ∀ u' v' t', b.Contains u' v' t' → SmoothBranchCond branch u' v' t' := by
              intro u' v' t' h'
              rcases hbox_dom u' v' t' h' with ⟨hu', hv', ht0', ht1'⟩
              have hg' := hgeom u' v' t' h' hu' hv'
              have hbr' := evalEtaBranchFast_sound hu' hv' ht0' ht1' hg'.2.1 hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2 hg'.1
              rw [heta] at hbr'; exact (hbr'.1 hbr0).2
            have hgrad_all : ∀ u' v' t', b.Contains u' v' t' →
                gu.Contains (dPadDu sp u' v' t') ∧ gv.Contains (dPadDv sp u' v' t') ∧
                gt.Contains (dPadDth sp u' v' t') := by
              intro u' v' t' h'
              rcases hbox_dom u' v' t' h' with ⟨hu', hv', ht0', ht1'⟩
              have hg' := hgeom u' v' t' h' hu' hv'
              have hsc' := sinCosIvFast_contains h'.2.2; rw [hsc] at hsc'
              exact evalPadGrad3Fast_sound sp hg hu' hv' ht0' ht1' h'.1 h'.2.1 hsc'.1 hsc'.2
                hg'.2.1 hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2 hg'.1 (sqrt_contains hsq hg'.1).1
            have ha_dom := hbox_dom _ _ _ ha_in
            have hva := evalPadAnchorIv_sound sp ha ha_dom.1 ha_dom.2.1 ha_dom.2.2.1 ha_dom.2.2.2
              (hcond_all _ _ _ ha_in)
            have hmvt := directed_mvt_3d
              (f := fun u' v' t' => smoothPadObj sp branch u' v' t')
              (xLo := (b.x.lo : ℝ) / (S : ℝ)) (xHi := (b.x.hi : ℝ) / (S : ℝ))
              (yLo := (b.y.lo : ℝ) / (S : ℝ)) (yHi := (b.y.hi : ℝ) / (S : ℝ))
              (zLo := (b.z.lo : ℝ) / (S : ℝ)) (zHi := (b.z.hi : ℝ) / (S : ℝ))
              (ax := (au : ℝ) / (S : ℝ)) (ay := (av : ℝ) / (S : ℝ)) (az := (at_ : ℝ) / (S : ℝ))
              (gxLo := (gu.lo : ℝ) / (S : ℝ)) (gxHi := (gu.hi : ℝ) / (S : ℝ))
              (gyLo := (gv.lo : ℝ) / (S : ℝ)) (gyHi := (gv.hi : ℝ) / (S : ℝ))
              (gzLo := (gt.lo : ℝ) / (S : ℝ)) (gzHi := (gt.hi : ℝ) / (S : ℝ))
              (x := u) (y := v) (z := th)
              ha_in.1.1 ha_in.1.2 ha_in.2.1.1 ha_in.2.1.2 ha_in.2.2.1 ha_in.2.2.2
              hb.1.1 hb.1.2 hb.2.1.1 hb.2.1.2 hb.2.2.1 hb.2.2.2
              (fun u' hu' v' hv' t' ht' => hasDerivAt_smoothPadObj_u sp (hcond_all u' v' t' ⟨hu', hv', ht'⟩))
              (fun u' hu' v' hv' t' ht' => hasDerivAt_smoothPadObj_v sp (hcond_all u' v' t' ⟨hu', hv', ht'⟩))
              (fun u' hu' v' hv' t' ht' => hasDerivAt_smoothPadObj_th sp (hcond_all u' v' t' ⟨hu', hv', ht'⟩))
              (fun u' hu' v' hv' t' ht' => (hgrad_all u' v' t' ⟨hu', hv', ht'⟩).1)
              (fun u' hu' v' hv' t' ht' => (hgrad_all u' v' t' ⟨hu', hv', ht'⟩).2.1)
              (fun u' hu' v' hv' t' ht' => (hgrad_all u' v' t' ⟨hu', hv', ht'⟩).2.2)
            have hrb_u := mvtRem_bounds_mul (g := gu) hau
            have hrb_v := mvtRem_bounds_mul (g := gv) hav
            have hrb_t := mvtRem_bounds_mul (g := gt) hat
            have hcond_self := hcond_all u v th hb
            have hobj_eq : padObj sp u v th thA = smoothPadObj sp branch u v th := by
              unfold smoothPadObj
              rw [hthAEq (smoothBranchCond_chordSq_pos hcond_self),
                  smoothEtaI_eq_geom hu0 hv0 ht0 ht1 hcond_self]
            have hsumR : (va.hi : ℝ) / (S : ℝ) + (ru : ℝ) / (S : ℝ) + (rv : ℝ) / (S : ℝ) +
                (rt : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
              have h1 : (((va.hi + ru + rv + rt : Int) : ℝ)) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hok_sum) S_pos_real.le
              push_cast at h1
              linarith [add_div (va.hi : ℝ) (ru : ℝ) (S : ℝ),
                add_div ((va.hi : ℝ) + (ru : ℝ)) (rv : ℝ) (S : ℝ),
                add_div ((va.hi : ℝ) + (ru : ℝ) + (rv : ℝ)) (rt : ℝ) (S : ℝ)]
            rw [hobj_eq]; linarith [hva.2]
      · rw [Bool.eq_false_iff.mpr hmvt_cond] at hok; simp at hok

private theorem padDomain_in_padRootBoxFast {u v th thA : ℝ} (hdom : PadDomain u v th thA) :
    padRootBoxFast.Contains u v th := by
  rcases hdom with ⟨hu0, hu1, hv0, hv1, ht0, ht1, _, _, _⟩
  unfold padRootBoxFast
  exact ⟨⟨by simpa using hu0, by simpa [div_self S_ne_zero_real] using hu1⟩,
    ⟨by simpa using hv0, by simpa [div_self S_ne_zero_real] using hv1⟩,
    ⟨by simpa using ht0, ht1.trans FixedIv.pi_contains.2⟩⟩

theorem autoCheckPadBudget64_sound (sp : PadSpec) {boundRaw : Int} {maxDepth maxBoxes : Nat}
    (h : autoCheckPadBudget64 (toFastPadIv sp) boundRaw maxDepth maxBoxes = true)
    {u v th thA : ℝ} (hdom : PadDomain u v th thA) :
    padObj sp u v th thA ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hall := worklist3Aux_sound
    (BoxOk := fun bx => ∀ u' v' t' tA', PadDomain u' v' t' tA' → bx.Contains u' v' t' →
      padObj sp u' v' t' tA' ≤ (boundRaw : ℝ) / (S : ℝ))
    (fun bx hok u' v' t' tA' hd hbx => padStepBox_sound sp hok hd hbx)
    (fun bx _ bx' hsp hok' => by rw [← padStepBox_split_box _ _ bx hsp]; exact hok')
    (fun bx h1 h2 u' v' t' tA' hd hbx =>
      (split_cover hbx.1).elim (fun hl => h1 u' v' t' tA' hd ⟨hl, hbx.2.1, hbx.2.2⟩)
        (fun hr => h2 u' v' t' tA' hd ⟨hr, hbx.2.1, hbx.2.2⟩))
    (fun bx h1 h2 u' v' t' tA' hd hbx =>
      (split_cover hbx.2.1).elim (fun hl => h1 u' v' t' tA' hd ⟨hbx.1, hl, hbx.2.2⟩)
        (fun hr => h2 u' v' t' tA' hd ⟨hbx.1, hr, hbx.2.2⟩))
    (fun bx h1 h2 u' v' t' tA' hd hbx =>
      (split_cover hbx.2.2).elim (fun hl => h1 u' v' t' tA' hd ⟨hbx.1, hbx.2.1, hl⟩)
        (fun hr => h2 u' v' t' tA' hd ⟨hbx.1, hbx.2.1, hr⟩))
    maxBoxes [(maxDepth, padRootBoxFast)] h
  exact hall (maxDepth, padRootBoxFast) (by simp) u v th thA hdom (padDomain_in_padRootBoxFast hdom)

theorem checkPadTreeFast_sound {sp : PadSpec} {boundRaw : Int} {t : BoxTree 3}
    (h : checkPadTreeFast sp boundRaw t = true)
    {u v th thA : ℝ} (hdom : PadDomain u v th thA) :
    padObj sp u v th thA ≤ (boundRaw : ℝ) / (S : ℝ) :=
  checkTree3_sound
    (P := fun u' v' t' => ∀ tA', PadDomain u' v' t' tA' →
      padObj sp u' v' t' tA' ≤ (boundRaw : ℝ) / (S : ℝ))
    (fun b hleaf u' v' t' hbv tA' hd => by
      unfold padLeafCheckFast at hleaf
      cases hst : padStepBox (toFastPadIv sp) boundRaw b with
      | ok => exact padStepBox_sound sp hst hd hbv
      | refute => simp [hst] at hleaf
      | split _ _ => simp [hst] at hleaf)
    t padRootBoxFast h u v th (padDomain_in_padRootBoxFast hdom) thA hdom

/-! ### 2E. Fast `S64` Boundary Oracle (`C_ORD`, `C_CUT`, `C_ADJ`, `C_LEAF`, `C_E2`) -/

/-- Precomputed scale constants (`Q`, `Q²+1`, `2Q`, `α_0`, `D_max`, `√(Q²-1)`, `dGrid`). -/
structure ScaleConsts where
  qIv : FixedIv
  q2p1 : FixedIv
  twoQ : FixedIv
  alphaIv : FixedIv
  dMaxIv : FixedIv
  sMaxIv : FixedIv
  dGrid : Int

def mkScaleConsts (qNum qDen : Int) : Option ScaleConsts :=
  let qIv := FixedIv.ofFrac qNum qDen
  let q2 := sqFast qIv
  let q2p1 := FixedIv.add q2 FixedIv.one
  let twoQ := FixedIv.scaleInt 2 qIv
  match FixedIv.inv qIv, FixedIv.sqrt (FixedIv.sub q2 FixedIv.one) with
  | some invQ, some sMaxIv =>
    match asinFast invQ, acosFast invQ with
    | some alphaIv, some dMaxIv =>
      let rem := dMaxIv.hi % 1024
      let dGrid := if rem == 0 then dMaxIv.hi else dMaxIv.hi + (1024 - rem)
      if dGrid ≤ piLo then some ⟨qIv, q2p1, twoQ, alphaIv, dMaxIv, sMaxIv, dGrid⟩ else none
    | _, _ => none
  | _, _ => none

def n30ScaleConsts : Option ScaleConsts :=
  mkScaleConsts 1000000000 218039432

/-- Fast `S64` precomputed parameters for `BoundaryOracle` (aligned with `NativeKernelVoronoi.BoundaryIv`). -/
structure FastBoundaryIv where
  Q : FixedIv
  Q2p1 : FixedIv
  twoQ : FixedIv
  alpha : FixedIv
  dMax : FixedIv
  sMax : FixedIv
  L : FixedIv
  pi : FixedIv
  pj : FixedIv
  lx : FixedIv
  le : FixedIv
  p1i : FixedIv
  p1j : FixedIv
  p2i : FixedIv
  p2j : FixedIv
  wi : FixedIv
  wj : FixedIv
  enforceLo : Bool
  cutMult : Nat
  lMaxSq : FixedIv
  negPiPi : FixedIv
  negPjPi : FixedIv
  negMinPPi : FixedIv
  pMin : FixedIv
  dpJI : FixedIv
  dpIJ : FixedIv
  cutTermLo : Int
  cutTermHi : Int
  dMaxGrid : Int
  isN30Q : Bool
  symPhi : Bool

def toFastBoundaryIv (sp : BoundarySpec) : Option FastBoundaryIv :=
  if sp.qDen ≤ 0 || sp.qNum ≤ sp.qDen then none
  else
    let isN30 := sp.qNum == 1000000000 && sp.qDen == 218039432
    let scOpt := if isN30 then n30ScaleConsts else mkScaleConsts sp.qNum sp.qDen
    match scOpt with
    | none => none
    | some sc =>
      let piIv := FixedIv.ofRat sp.pi
      let pjIv := FixedIv.ofRat sp.pj
      let minP := ratMin sp.pi sp.pj
      some
        { Q := sc.qIv, Q2p1 := sc.q2p1, twoQ := sc.twoQ, alpha := sc.alphaIv
          dMax := sc.dMaxIv, sMax := sc.sMaxIv
          L := FixedIv.ofRat sp.L, pi := piIv, pj := pjIv
          lx := FixedIv.ofRat sp.lx, le := FixedIv.ofRat sp.le
          p1i := FixedIv.ofRat sp.p1i, p1j := FixedIv.ofRat sp.p1j
          p2i := FixedIv.ofRat sp.p2i, p2j := FixedIv.ofRat sp.p2j
          wi := FixedIv.ofRat sp.wi, wj := FixedIv.ofRat sp.wj
          enforceLo := sp.enforceLo, cutMult := sp.cutMult
          lMaxSq := FixedIv.ofRat sp.lMaxSq
          negPiPi := mulRatPi (ratNeg sp.pi)
          negPjPi := mulRatPi (ratNeg sp.pj)
          negMinPPi := mulRatPi (ratNeg minP)
          pMin := FixedIv.ofRat minP
          dpJI := FixedIv.sub pjIv piIv
          dpIJ := FixedIv.sub piIv pjIv
          cutTermLo := Int.ofNat sp.cutMult * sc.alphaIv.lo
          cutTermHi := Int.ofNat sp.cutMult * sc.alphaIv.hi
          dMaxGrid := sc.dGrid
          isN30Q := isN30
          symPhi := sp.p1i == sp.p1j && sp.p2i == sp.p2j }

/-- Certified real-semantic invariant for a compiled `FastBoundaryIv`. -/
structure FastBoundaryValid (sp : BoundarySpec) (p : FastBoundaryIv) : Prop where
  qDen_pos : 0 < sp.qDen
  qNum_gt : sp.qDen < sp.qNum
  hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)
  cQ : p.Q.Contains ((sp.qNum : ℝ) / (sp.qDen : ℝ))
  cQ2p1 : p.Q2p1.Contains (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 + 1)
  cTwoQ : p.twoQ.Contains (2 * ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
  cAlpha : p.alpha.Contains (alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
  cDMax : p.dMax.Contains (xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
  cSMax : p.sMax.Contains (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
  dMax_le_grid : p.dMax.hi ≤ p.dMaxGrid
  grid_le_piLo : p.dMaxGrid ≤ piLo
  cL : p.L.Contains (sp.L : ℝ)
  cpi : p.pi.Contains (sp.pi : ℝ)
  cpj : p.pj.Contains (sp.pj : ℝ)
  clx : p.lx.Contains (sp.lx : ℝ)
  cle : p.le.Contains (sp.le : ℝ)
  cp1i : p.p1i.Contains (sp.p1i : ℝ)
  cp1j : p.p1j.Contains (sp.p1j : ℝ)
  cp2i : p.p2i.Contains (sp.p2i : ℝ)
  cp2j : p.p2j.Contains (sp.p2j : ℝ)
  cwi : p.wi.Contains (sp.wi : ℝ)
  cwj : p.wj.Contains (sp.wj : ℝ)
  cLMaxSq : p.lMaxSq.Contains (sp.lMaxSq : ℝ)
  cNegPiPi : p.negPiPi.Contains (-(sp.pi : ℝ) * Real.pi)
  cNegPjPi : p.negPjPi.Contains (-(sp.pj : ℝ) * Real.pi)
  cNegMinPPi : p.negMinPPi.Contains (-(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi)
  cPMin : p.pMin.Contains (min (sp.pi : ℝ) (sp.pj : ℝ))
  cDpJI : p.dpJI.Contains ((sp.pj : ℝ) - (sp.pi : ℝ))
  cDpIJ : p.dpIJ.Contains ((sp.pi : ℝ) - (sp.pj : ℝ))
  enf_eq : p.enforceLo = sp.enforceLo
  cut_eq : p.cutMult = sp.cutMult
  cutLo_eq : p.cutTermLo = Int.ofNat sp.cutMult * p.alpha.lo
  cutHi_eq : p.cutTermHi = Int.ofNat sp.cutMult * p.alpha.hi
  n30_eq : p.isN30Q = true → sp.qNum = 1000000000 ∧ sp.qDen = 218039432
  sym_eq : p.symPhi = true → sp.p1i = sp.p1j ∧ sp.p2i = sp.p2j

private theorem mkScaleConsts_sound {qNum qDen : Int} {sc : ScaleConsts}
    (hden : 0 < qDen) (hnum : qDen < qNum) (h : mkScaleConsts qNum qDen = some sc) :
    let Q : ℝ := (qNum : ℝ) / (qDen : ℝ)
    1 < Q ∧ sc.qIv.Contains Q ∧ sc.q2p1.Contains (Q ^ 2 + 1) ∧ sc.twoQ.Contains (2 * Q) ∧
    sc.alphaIv.Contains (alphaMax Q) ∧ sc.dMaxIv.Contains (xMax Q) ∧
    sc.sMaxIv.Contains (Real.sqrt (Q ^ 2 - 1)) ∧ sc.dMaxIv.hi ≤ sc.dGrid ∧ sc.dGrid ≤ piLo := by
  set Q : ℝ := (qNum : ℝ) / (qDen : ℝ)
  have hQ : 1 < Q := (one_lt_div (by exact_mod_cast hden)).mpr (by exact_mod_cast hnum)
  have hQ0 : 0 < Q := by linarith
  have hcQ : (FixedIv.ofFrac qNum qDen).Contains Q := FixedIv.ofFrac_contains hden.ne'
  have hcQ2 := sqFast_contains hcQ
  have hcQ2p1 := add_contains hcQ2 one_contains
  have hcTwoQ : (FixedIv.scaleInt 2 (FixedIv.ofFrac qNum qDen)).Contains (2 * Q) := by
    simpa using scaleInt_contains 2 hcQ
  unfold mkScaleConsts at h; dsimp only at h
  cases hi : FixedIv.inv (FixedIv.ofFrac qNum qDen) with
  | none => simp [hi] at h
  | some invQ =>
    cases hs : FixedIv.sqrt (FixedIv.sub (sqFast (FixedIv.ofFrac qNum qDen)) FixedIv.one) with
    | none => simp [hi, hs] at h
    | some sMaxIv =>
      simp only [hi, hs] at h
      cases ha : asinFast invQ with
      | none => simp [ha] at h
      | some alphaIv =>
        cases hd : acosFast invQ with
        | none => simp [ha, hd] at h
        | some dMaxIv =>
          simp only [ha, hd] at h
          by_cases hle : (if dMaxIv.hi % 1024 == 0 then dMaxIv.hi else dMaxIv.hi + (1024 - dMaxIv.hi % 1024)) ≤ piLo
          · simp only [hle, ↓reduceIte, Option.some.injEq] at h; subst h
            have hinv := (inv_contains hi hcQ).1
            rw [inv_eq_one_div] at hinv
            have hsM := (sqrt_contains hs (sub_contains hcQ2 one_contains)).1
            have hal := asinFast_contains hinv ha
            have hdm := acosFast_contains hinv hd
            have hrem_le : dMaxIv.hi ≤ (if dMaxIv.hi % 1024 == 0 then dMaxIv.hi else dMaxIv.hi + (1024 - dMaxIv.hi % 1024)) := by
              split_ifs <;> omega
            exact ⟨hQ, hcQ, hcQ2p1, hcTwoQ, hal, hdm, hsM, hrem_le, hle⟩
          · simp only [hle, ↓reduceIte] at h; cases h

theorem toFastBoundaryIv_valid {sp : BoundarySpec} {p : FastBoundaryIv}
    (h : toFastBoundaryIv sp = some p) : FastBoundaryValid sp p := by
  unfold toFastBoundaryIv at h; dsimp only at h
  by_cases hbad : (sp.qDen ≤ 0 || sp.qNum ≤ sp.qDen) = true
  · simp [hbad] at h
  · rw [Bool.eq_false_iff.mpr hbad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hden : 0 < sp.qDen := by
      by_contra hc; exact hbad (by simp [le_of_not_gt hc])
    have hnum : sp.qDen < sp.qNum := by
      by_contra hc; exact hbad (by simp [le_of_not_gt hc])
    have hsc_eq : (if sp.qNum == 1000000000 && sp.qDen == 218039432 then n30ScaleConsts
        else mkScaleConsts sp.qNum sp.qDen) = mkScaleConsts sp.qNum sp.qDen := by
      by_cases hn : (sp.qNum == 1000000000 && sp.qDen == 218039432) = true
      · simp only [hn, ↓reduceIte]
        rcases Bool.and_eq_true_iff.mp hn with ⟨h1, h2⟩
        rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]; rfl
      · rw [Bool.eq_false_iff.mpr hn]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsc_eq] at h
    cases hsc : mkScaleConsts sp.qNum sp.qDen with
    | none => simp [hsc] at h
    | some sc =>
      simp only [hsc, Option.some.injEq] at h; subst h
      obtain ⟨hQ, cQ, cQ2p1, cTwoQ, cAl, cDm, cSm, hdle, hgle⟩ := mkScaleConsts_sound hden hnum hsc
      exact
        { qDen_pos := hden, qNum_gt := hnum, hQ := hQ
          cQ := cQ, cQ2p1 := cQ2p1, cTwoQ := cTwoQ, cAlpha := cAl, cDMax := cDm, cSMax := cSm
          dMax_le_grid := hdle, grid_le_piLo := hgle
          cL := ofRat_contains sp.L, cpi := ofRat_contains sp.pi, cpj := ofRat_contains sp.pj
          clx := ofRat_contains sp.lx, cle := ofRat_contains sp.le
          cp1i := ofRat_contains sp.p1i, cp1j := ofRat_contains sp.p1j
          cp2i := ofRat_contains sp.p2i, cp2j := ofRat_contains sp.p2j
          cwi := ofRat_contains sp.wi, cwj := ofRat_contains sp.wj
          cLMaxSq := ofRat_contains sp.lMaxSq
          cNegPiPi := by simpa [ratNeg_cast] using mulRatPi_contains (ratNeg sp.pi)
          cNegPjPi := by simpa [ratNeg_cast] using mulRatPi_contains (ratNeg sp.pj)
          cNegMinPPi := by simpa [ratNeg_cast, ratMin_cast] using mulRatPi_contains (ratNeg (ratMin sp.pi sp.pj))
          cPMin := by simpa [ratMin_cast] using ofRat_contains (ratMin sp.pi sp.pj)
          cDpJI := sub_contains (ofRat_contains sp.pj) (ofRat_contains sp.pi)
          cDpIJ := sub_contains (ofRat_contains sp.pi) (ofRat_contains sp.pj)
          enf_eq := rfl, cut_eq := rfl, cutLo_eq := rfl, cutHi_eq := rfl
          n30_eq := fun hn => by
            rcases Bool.and_eq_true_iff.mp hn with ⟨h1, h2⟩
            exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
          sym_eq := fun hs => by
            rcases Bool.and_eq_true_iff.mp hs with ⟨h1, h2⟩
            exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩ }

structure SBetaPt where
  sx : FixedIv
  cx : FixedIv
  s : FixedIv
  beta : FixedIv

structure SBetaIvFast where
  s : FixedIv
  beta : FixedIv
  dsdx : FixedIv
  dbdx : FixedIv

def evalSBetaPtRaw (qIv q2p1 twoQ alphaIv : FixedIv) (x : Int) : Option SBetaPt :=
  if x == 0 then
    let s0 := FixedIv.sub qIv FixedIv.one
    some ⟨FixedIv.zero, FixedIv.one, s0, FixedIv.zero⟩
  else
    let (sx, cx) := sinCosPtFast x
    let s2 := FixedIv.clampNonneg (FixedIv.sub q2p1 (mulFast twoQ cx))
    match FixedIv.sqrt s2 with
    | none => none
    | some sIv =>
      match FixedIv.div sx (FixedIv.sub qIv cx) with
      | none => none
      | some ratio =>
        let betaIv := FixedIv.clamp (atanFast ratio) 0 alphaIv.hi
        some ⟨sx, cx, sIv, betaIv⟩

theorem evalSBetaPtRaw_sound {Q : ℝ} {qIv q2p1 twoQ alphaIv : FixedIv} {x : Int} {pt : SBetaPt}
    (hQ : 1 < Q) (cQ : qIv.Contains Q) (cQ2p1 : q2p1.Contains (Q ^ 2 + 1))
    (cTwoQ : twoQ.Contains (2 * Q)) (cAl : alphaIv.Contains (alphaMax Q))
    (hx0 : 0 ≤ x) (hx1 : x ≤ piLo)
    (h : evalSBetaPtRaw qIv q2p1 twoQ alphaIv x = some pt) :
    let t : ℝ := (x : ℝ) / (S : ℝ)
    pt.sx.Contains (Real.sin t) ∧ pt.cx.Contains (Real.cos t) ∧
    pt.s.Contains (sOfX Q t) ∧ pt.beta.Contains (betaOfX Q t) := by
  set t : ℝ := (x : ℝ) / (S : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast hx0) S_pos_real.le
  have ht1 : t ≤ Real.pi := (div_le_div_of_nonneg_right (by exact_mod_cast hx1) S_pos_real.le).trans FixedIv.pi_contains.1
  unfold evalSBetaPtRaw at h
  by_cases h0 : (x == 0) = true
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
    have hx_eq : x = 0 := beq_iff_eq.mp h0
    have ht_eq : t = 0 := by dsimp only [t]; rw [hx_eq]; simp
    rw [ht_eq]
    refine ⟨by simpa using zero_contains, by simpa using one_contains, ?_, ?_⟩
    · have hs0 : sOfX Q 0 = Q - 1 := by
        unfold sOfX; rw [Real.cos_zero]
        have : Q ^ 2 + 1 - 2 * Q * 1 = (Q - 1) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by linarith)]
      rw [hs0]; exact sub_contains cQ one_contains
    · have hb0 : betaOfX Q 0 = 0 := by unfold betaOfX; simp
      rw [hb0]; exact zero_contains
  · rw [Bool.eq_false_iff.mpr h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hsc := sinCosPtFast_contains x
    rcases hscEq : sinCosPtFast x with ⟨sx, cx⟩
    rw [hscEq] at h hsc; dsimp only at h hsc
    set s2 := FixedIv.clampNonneg (FixedIv.sub q2p1 (mulFast twoQ cx))
    have hs2 : s2.Contains (Q ^ 2 + 1 - 2 * Q * Real.cos t) :=
      clampNonneg_contains (sub_contains cQ2p1 (mulFast_contains cTwoQ hsc.2)) (sOfX_sq_pos hQ).le
    cases hsq : FixedIv.sqrt s2 with
    | none => simp [hsq] at h
    | some sIv =>
      simp only [hsq] at h
      cases hdiv : FixedIv.div sx (FixedIv.sub qIv cx) with
      | none => simp [hdiv] at h
      | some ratio =>
        simp only [hdiv, Option.some.injEq] at h; subst h
        have hbm := betaOfX_mem_Icc_pi hQ ht0 ht1
        have hr := (div_contains hdiv hsc.1 (sub_contains cQ hsc.2)).1
        exact ⟨hsc.1, hsc.2, (sqrt_contains hsq hs2).1,
          clamp_contains (atanFast_contains hr) (by simpa using hbm.1) (hbm.2.trans cAl.2)⟩

/-- Precomputed 257-point `Option SBetaPt` table for canonical N=30 scale `Q = 10^9 / 218039432`. -/
structure N30SBetaCache where
  step : Int
  dGrid : Int
  dMaxLo : Int
  pts : Array (Option SBetaPt)

def buildN30SBetaAux (qIv q2p1 twoQ alphaIv : FixedIv) (step : Int) :
    Nat → Nat → Array (Option SBetaPt) → Array (Option SBetaPt)
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let x := Int.ofNat k * step
    let pt := evalSBetaPtRaw qIv q2p1 twoQ alphaIv x
    buildN30SBetaAux qIv q2p1 twoQ alphaIv step rem (k + 1) (acc.push pt)

def n30SBetaCache : N30SBetaCache :=
  match n30ScaleConsts with
  | none => ⟨1, 0, 0, #[]⟩
  | some sc =>
    let rem := sc.dMaxIv.hi % 256
    let dGrid := if rem == 0 then sc.dMaxIv.hi else sc.dMaxIv.hi + (256 - rem)
    let step := fdivPos dGrid 256
    let pts := buildN30SBetaAux sc.qIv sc.q2p1 sc.twoQ sc.alphaIv step 257 0 (Array.emptyWithCapacity 257)
    ⟨step, dGrid, sc.dMaxIv.lo, pts⟩

private theorem buildN30SBetaAux_spec (qIv q2p1 twoQ alphaIv : FixedIv) (step : Int) :
    ∀ (rem k : Nat) (acc : Array (Option SBetaPt)),
      acc.size = k →
      (∀ j, (hj : j < acc.size) → acc[j] = evalSBetaPtRaw qIv q2p1 twoQ alphaIv (Int.ofNat j * step)) →
      ∀ j, (hj : j < (buildN30SBetaAux qIv q2p1 twoQ alphaIv step rem k acc).size) →
        (buildN30SBetaAux qIv q2p1 twoQ alphaIv step rem k acc)[j] =
          evalSBetaPtRaw qIv q2p1 twoQ alphaIv (Int.ofNat j * step)
  | 0, _, acc, _, hacc, j, hj => hacc j hj
  | rem + 1, k, acc, hsize, hacc, j, hj => by
    unfold buildN30SBetaAux at hj ⊢
    refine buildN30SBetaAux_spec qIv q2p1 twoQ alphaIv step rem (k + 1) _ (by simp [hsize]) (fun m hm => ?_) j hj
    rw [Array.size_push] at hm
    by_cases hlt : m < acc.size
    · rw [Array.getElem_push_lt hlt]; exact hacc m hlt
    · have hm_eq : m = acc.size := by omega
      subst hm_eq; rw [Array.getElem_push_eq, hsize]

@[inline] def evalSBetaPt (p : FastBoundaryIv) (x : Int) : Option SBetaPt :=
  if p.isN30Q && 0 ≤ x && x ≤ n30SBetaCache.dGrid && 0 < n30SBetaCache.step &&
     x % n30SBetaCache.step == 0 then
    let k := (fdivPos x n30SBetaCache.step).toNat
    if hk : k < n30SBetaCache.pts.size then n30SBetaCache.pts[k]
    else evalSBetaPtRaw p.Q p.Q2p1 p.twoQ p.alpha x
  else
    evalSBetaPtRaw p.Q p.Q2p1 p.twoQ p.alpha x

theorem evalSBetaPt_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {x : Int} {pt : SBetaPt}
    (hx0 : 0 ≤ x) (hx1 : x ≤ piLo) (h : evalSBetaPt p x = some pt) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let t : ℝ := (x : ℝ) / (S : ℝ)
    pt.sx.Contains (Real.sin t) ∧ pt.cx.Contains (Real.cos t) ∧
    pt.s.Contains (sOfX Q t) ∧ pt.beta.Contains (betaOfX Q t) := by
  unfold evalSBetaPt at h
  by_cases hcond : (p.isN30Q && 0 ≤ x && x ≤ n30SBetaCache.dGrid &&
      0 < n30SBetaCache.step && x % n30SBetaCache.step == 0) = true
  · simp only [hcond, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hn30, _⟩, _⟩, hstep_pos⟩, hmod⟩
    set k := (fdivPos x n30SBetaCache.step).toNat
    by_cases hk : k < n30SBetaCache.pts.size
    · simp only [hk, ↓reduceDIte] at h
      have hsc_n30 := hp.n30_eq hn30
      unfold n30SBetaCache at h hk hstep_pos hmod
      cases hsc : n30ScaleConsts with
      | none => simp [hsc] at hk
      | some sc =>
        simp only [hsc] at h hk hstep_pos hmod
        set dGrid := if sc.dMaxIv.hi % 256 == 0 then sc.dMaxIv.hi else sc.dMaxIv.hi + (256 - sc.dMaxIv.hi % 256)
        set step := fdivPos dGrid 256
        have hspec := buildN30SBetaAux_spec sc.qIv sc.q2p1 sc.twoQ sc.alphaIv step 257 0
          (Array.emptyWithCapacity 257) (by simp) (fun j hj => by simp at hj) k hk
        rw [hspec] at h
        have hkx : Int.ofNat k * step = x := by
          have hk_nn : 0 ≤ fdivPos x step := by
            unfold fdivPos; exact Int.ediv_nonneg hx0 hstep_pos.le
          have hk_cast : Int.ofNat k = fdivPos x step := by
            dsimp only [k]; unfold n30SBetaCache; rw [hsc]; dsimp only
            rw [Int.ofNat_eq_natCast]; exact Int.toNat_of_nonneg hk_nn
          rw [hk_cast]; unfold fdivPos
          exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod)
        rw [hkx] at h
        have hsc' : mkScaleConsts 1000000000 218039432 = some sc := hsc
        obtain ⟨hQ, cQ, cQ2p1, cTwoQ, cAl, _, _, _, _⟩ :=
          mkScaleConsts_sound (by norm_num : (0 : Int) < 218039432) (by norm_num : (218039432 : Int) < 1000000000) hsc'
        have hQ_eq : ((1000000000 : Int) : ℝ) / ((218039432 : Int) : ℝ) = (sp.qNum : ℝ) / (sp.qDen : ℝ) := by
          rw [hsc_n30.1, hsc_n30.2]
        rw [← hQ_eq]
        exact evalSBetaPtRaw_sound hQ cQ cQ2p1 cTwoQ cAl hx0 hx1 h
    · simp only [hk, ↓reduceDIte] at h
      exact evalSBetaPtRaw_sound hp.hQ hp.cQ hp.cQ2p1 hp.cTwoQ hp.cAlpha hx0 hx1 h
  · rw [Bool.eq_false_iff.mpr hcond] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact evalSBetaPtRaw_sound hp.hQ hp.cQ hp.cQ2p1 hp.cTwoQ hp.cAlpha hx0 hx1 h

def evalSBetaIvFast (p : FastBoundaryIv) (xIv : FixedIv) : Option SBetaIvFast :=
  if xIv.hi < xIv.lo || xIv.lo < 0 || piLo < xIv.hi then none
  else if xIv.lo == xIv.hi then
    match evalSBetaPt p xIv.lo with
    | none => none
    | some pt =>
      let s2 := sqFast pt.s
      match FixedIv.div (mulFast p.Q pt.sx) pt.s,
            FixedIv.div (FixedIv.sub (mulFast p.Q pt.cx) FixedIv.one) s2 with
      | some dsdx, some dbdx => some ⟨pt.s, pt.beta, dsdx, dbdx⟩
      | _, _ => none
  else
    match evalSBetaPt p xIv.lo, evalSBetaPt p xIv.hi with
    | some pa, some pb =>
      let sIv : FixedIv := ⟨pa.s.lo, pb.s.hi⟩
      let betaLo := min pa.beta.lo pb.beta.lo
      let betaHi := if xIv.hi ≤ p.dMax.lo then pb.beta.hi else p.alpha.hi
      let betaIv : FixedIv := ⟨max 0 betaLo, min p.alpha.hi betaHi⟩
      let sx : FixedIv := if xIv.hi ≤ halfPiLo then ⟨pa.sx.lo, pb.sx.hi⟩ else sinFast xIv
      let cx : FixedIv := ⟨pb.cx.lo, pa.cx.hi⟩
      let s2 := FixedIv.clampNonneg (FixedIv.sub p.Q2p1 (mulFast p.twoQ cx))
      match FixedIv.div (mulFast p.Q sx) sIv,
            FixedIv.div (FixedIv.sub (mulFast p.Q cx) FixedIv.one) s2 with
      | some dsdx, some dbdx => some ⟨sIv, betaIv, dsdx, dbdx⟩
      | _, _ => none
    | _, _ => none

/-- Monotonicity of `sOfX Q` on `[0, π]` and unimodality of `betaOfX Q` on `[0, π]`. -/
private theorem sOfX_mono_Icc {Q a b : ℝ} (hQ : 1 < Q)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) : sOfX Q a ≤ sOfX Q b := by
  unfold sOfX
  have hcos : Real.cos b ≤ Real.cos a := Real.antitoneOn_cos ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  exact Real.sqrt_le_sqrt (by nlinarith)

private theorem betaOfX_mono_Icc_dMax {Q a b : ℝ} (hQ : 1 < Q)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ xMax Q) : betaOfX Q a ≤ betaOfX Q b := by
  have hmono : MonotoneOn (betaOfX Q) (Set.Icc 0 (xMax Q)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (hasDerivAt_betaOfX hQ).continuousAt.continuousWithinAt
    · exact fun t _ => (hasDerivAt_betaOfX hQ).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_betaOfX hQ).deriv]
      have hQ0 : 0 < Q := by linarith
      have h1Q : 1 / Q ≤ 1 := (div_le_one hQ0).mpr hQ.le
      have hcos_ge : 1 / Q ≤ Real.cos t := by
        have h := Real.antitoneOn_cos ⟨ht.1.le, ht.2.le.trans (Real.arccos_le_pi _)⟩
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ht.2.le
        rwa [Real.cos_arccos (by linarith [div_pos one_pos hQ0]) h1Q] at h
      have hnum : 0 ≤ Q * Real.cos t - 1 := by linarith [(div_le_iff₀ hQ0).mp hcos_ge]
      exact div_nonneg hnum (sq_nonneg _)
  exact hmono ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

private theorem betaOfX_anti_Icc_pi {Q a b : ℝ} (hQ : 1 < Q)
    (ha : xMax Q ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) : betaOfX Q b ≤ betaOfX Q a := by
  have hanti : AntitoneOn (betaOfX Q) (Set.Icc (xMax Q) Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t _ => (hasDerivAt_betaOfX hQ).continuousAt.continuousWithinAt
    · exact fun t _ => (hasDerivAt_betaOfX hQ).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_betaOfX hQ).deriv]
      have hQ0 : 0 < Q := by linarith
      have h1Q : 1 / Q ≤ 1 := (div_le_one hQ0).mpr hQ.le
      have hcos_le : Real.cos t ≤ 1 / Q := by
        have h := Real.antitoneOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
          ⟨(Real.arccos_nonneg _).trans ht.1.le, ht.2.le⟩ ht.1.le
        rwa [Real.cos_arccos (by linarith [div_pos one_pos hQ0]) h1Q] at h
      have hnum : Q * Real.cos t - 1 ≤ 0 := by linarith [(le_div_iff₀ hQ0).mp hcos_le]
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  exact hanti ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

private theorem betaOfX_ge_min_endpoints {Q a b t : ℝ} (hQ : 1 < Q)
    (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hat : a ≤ t) (htb : t ≤ b) :
    min (betaOfX Q a) (betaOfX Q b) ≤ betaOfX Q t := by
  by_cases ht : t ≤ xMax Q
  · exact le_trans (min_le_left _ _) (betaOfX_mono_Icc_dMax hQ ha hat ht)
  · exact le_trans (min_le_right _ _) (betaOfX_anti_Icc_pi hQ (le_of_not_ge ht) htb hb)

theorem evalSBetaIvFast_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {xIv : FixedIv} {bi : SBetaIvFast}
    (he : evalSBetaIvFast p xIv = some bi) {x : ℝ} (hx : xIv.Contains x) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    0 ≤ x ∧ x ≤ Real.pi ∧
    bi.s.Contains (sOfX Q x) ∧ bi.beta.Contains (betaOfX Q x) ∧
    bi.dsdx.Contains (Q * Real.sin x / sOfX Q x) ∧
    bi.dbdx.Contains ((Q * Real.cos x - 1) / sOfX Q x ^ 2) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  unfold evalSBetaIvFast at he
  by_cases hbad : (xIv.hi < xIv.lo || xIv.lo < 0 || piLo < xIv.hi) = true
  · simp [hbad] at he
  · rw [Bool.eq_false_iff.mpr hbad] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
    have hord : xIv.lo ≤ xIv.hi := by by_contra h; exact hbad (by simp [lt_of_not_ge h])
    have hlo0 : 0 ≤ xIv.lo := by by_contra h; exact hbad (by simp [lt_of_not_ge h])
    have hhipi : xIv.hi ≤ piLo := by by_contra h; exact hbad (by simp [lt_of_not_ge h])
    have ha0 : 0 ≤ (xIv.lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hlo0) S_pos_real.le
    have hbpi : (xIv.hi : ℝ) / (S : ℝ) ≤ Real.pi :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hhipi) S_pos_real.le).trans FixedIv.pi_contains.1
    have hx0 : 0 ≤ x := ha0.trans hx.1
    have hxpi : x ≤ Real.pi := hx.2.trans hbpi
    by_cases heq : (xIv.lo == xIv.hi) = true
    · simp only [heq, ↓reduceIte] at he
      have hEq : xIv.lo = xIv.hi := beq_iff_eq.mp heq
      have hx_eq : x = (xIv.lo : ℝ) / (S : ℝ) := le_antisymm (by rw [hEq]; exact hx.2) hx.1
      cases hpt : evalSBetaPt p xIv.lo with
      | none => simp [hpt] at he
      | some pt =>
        simp only [hpt] at he
        have hpc := evalSBetaPt_sound hp hlo0 (hord.trans hhipi) hpt
        rw [← hx_eq] at hpc
        cases hd1 : FixedIv.div (mulFast p.Q pt.sx) pt.s with
        | none => simp [hd1] at he
        | some dsdx =>
          cases hd2 : FixedIv.div (FixedIv.sub (mulFast p.Q pt.cx) FixedIv.one) (sqFast pt.s) with
          | none => simp [hd1, hd2] at he
          | some dbdx =>
            simp only [hd1, hd2, Option.some.injEq] at he; subst he
            exact ⟨hx0, hxpi, hpc.2.2.1, hpc.2.2.2,
              (div_contains hd1 (mulFast_contains hp.cQ hpc.1) hpc.2.2.1).1,
              (div_contains hd2 (sub_contains (mulFast_contains hp.cQ hpc.2.1) one_contains) (sqFast_contains hpc.2.2.1)).1⟩
    · rw [Bool.eq_false_iff.mpr heq] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
      cases hpa : evalSBetaPt p xIv.lo with
      | none => simp [hpa] at he
      | some pa =>
        cases hpb : evalSBetaPt p xIv.hi with
        | none => simp [hpa, hpb] at he
        | some pb =>
          simp only [hpa, hpb] at he
          have hca := evalSBetaPt_sound hp hlo0 (hord.trans hhipi) hpa
          have hcb := evalSBetaPt_sound hp (hlo0.trans hord) hhipi hpb
          have hsIv : (FixedIv.mk pa.s.lo pb.s.hi).Contains (sOfX Q x) :=
            ⟨hca.2.2.1.1.trans (sOfX_mono_Icc hp.hQ ha0 hx.1 hxpi),
             (sOfX_mono_Icc hp.hQ hx0 hx.2 hbpi).trans hcb.2.2.1.2⟩
          have hbm := betaOfX_mem_Icc_pi hp.hQ hx0 hxpi
          have hbetaIv : (FixedIv.mk (max 0 (min pa.beta.lo pb.beta.lo))
              (min p.alpha.hi (if xIv.hi ≤ p.dMax.lo then pb.beta.hi else p.alpha.hi))).Contains (betaOfX Q x) := by
            constructor
            · rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
              refine max_le (by simpa using hbm.1) ?_
              rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
              exact (min_le_min hca.2.2.2.1 hcb.2.2.2.1).trans (betaOfX_ge_min_endpoints hp.hQ ha0 hbpi hx.1 hx.2)
            · rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
              refine le_min (hbm.2.trans hp.cAlpha.2) ?_
              split_ifs with hdm
              · have hb_dm : (xIv.hi : ℝ) / (S : ℝ) ≤ xMax Q :=
                  (div_le_div_of_nonneg_right (by exact_mod_cast hdm) S_pos_real.le).trans hp.cDMax.1
                exact (betaOfX_mono_Icc_dMax hp.hQ hx0 hx.2 hb_dm).trans hcb.2.2.2.2
              · exact hbm.2.trans hp.cAlpha.2
          have hsxIv : (if xIv.hi ≤ halfPiLo then FixedIv.mk pa.sx.lo pb.sx.hi else sinFast xIv).Contains (Real.sin x) := by
            split_ifs with hhp
            · have hb_hp : (xIv.hi : ℝ) / (S : ℝ) ≤ Real.pi / 2 :=
                (div_le_div_of_nonneg_right (by exact_mod_cast hhp) S_pos_real.le).trans FixedIv.halfPi_contains.1
              have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (hx.2.trans hb_hp) hx.1
              have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb_hp hx.2
              exact ⟨hca.1.1.trans h1, h2.trans hcb.1.2⟩
            · exact sinFast_contains hx
          have hcxIv : (FixedIv.mk pb.cx.lo pa.cx.hi).Contains (Real.cos x) :=
            ⟨hcb.2.1.1.trans (Real.antitoneOn_cos ⟨hx0, hxpi⟩ ⟨ha0.trans (hx.1.trans hx.2), hbpi⟩ hx.2),
             (Real.antitoneOn_cos ⟨ha0, hx.1.trans hxpi⟩ ⟨hx0, hxpi⟩ hx.1).trans hca.2.1.2⟩
          have hs2 : (FixedIv.clampNonneg (FixedIv.sub p.Q2p1 (mulFast p.twoQ ⟨pb.cx.lo, pa.cx.hi⟩))).Contains
              (sOfX Q x ^ 2) := by
            rw [sOfX_sq hp.hQ]
            exact clampNonneg_contains (sub_contains hp.cQ2p1 (mulFast_contains hp.cTwoQ hcxIv)) (sOfX_sq_pos hp.hQ).le
          cases hd1 : FixedIv.div (mulFast p.Q (if xIv.hi ≤ halfPiLo then ⟨pa.sx.lo, pb.sx.hi⟩ else sinFast xIv))
              ⟨pa.s.lo, pb.s.hi⟩ with
          | none => simp [hd1] at he
          | some dsdx =>
            cases hd2 : FixedIv.div (FixedIv.sub (mulFast p.Q ⟨pb.cx.lo, pa.cx.hi⟩) FixedIv.one)
                (FixedIv.clampNonneg (FixedIv.sub p.Q2p1 (mulFast p.twoQ ⟨pb.cx.lo, pa.cx.hi⟩))) with
            | none => simp [hd1, hd2] at he
            | some dbdx =>
              simp only [hd1, hd2, Option.some.injEq] at he; subst he
              exact ⟨hx0, hxpi, hsIv, hbetaIv,
                (div_contains hd1 (mulFast_contains hp.cQ hsxIv) hsIv).1,
                (div_contains hd2 (sub_contains (mulFast_contains hp.cQ hcxIv) one_contains) hs2).1⟩

def evalBoundaryObjFast (p : FastBoundaryIv)
    (si sj bi bj dIv r2cl ell : FixedIv) (branch : Nat) (etaIv : FixedIv)
    (useLeInD : Bool) : FixedIv :=
  let scIv := sincIv dIv
  let halfProd := FixedIv.divPosInt (mulFast (mulFast si sj) scIv) 2
  let (dCoeff0, edge) :=
    if useLeInD && 0 < p.le.lo then
      let (leEff, edgeLx) :=
        if 0 ≤ p.lx.lo then
          (p.le, mulFast (FixedIv.neg p.lx) (FixedIv.divPosInt r2cl 4))
        else
          (FixedIv.add p.le (mulFast ⟨p.lx.lo, p.lx.lo⟩ ⟨ell.hi, ell.hi⟩), FixedIv.zero)
      if 0 < leEff.lo then
        let sincHalf : FixedIv := ⟨sincLo (cdivPos dIv.hi 2), S⟩
        let sqrtSiSj := match FixedIv.sqrt (mulFast si sj) with | some v => v | none => FixedIv.zero
        let leFactor := FixedIv.divPosInt (mulFast leEff (mulFast sqrtSiSj sincHalf)) 2
        (FixedIv.add halfProd leFactor, edgeLx)
      else
        (halfProd, quadRangeFast (FixedIv.neg p.lx) (FixedIv.neg p.le) ell)
    else
      (halfProd, quadRangeFast (FixedIv.neg p.lx) (FixedIv.neg p.le) ell)
  let angMinusArea :=
    if branch == 2 then
      FixedIv.add
        (FixedIv.add (mulFast (FixedIv.sub (FixedIv.add p.L p.pi) dCoeff0) dIv) p.negPiPi)
        (mulFast p.dpIJ etaIv)
    else
      FixedIv.add
        (FixedIv.add (mulFast (FixedIv.sub (FixedIv.add p.L p.pj) dCoeff0) dIv) p.negPjPi)
        (mulFast p.dpJI etaIv)
  let phiI := quadRangeFast p.p2i p.p1i si
  let phiJ := quadRangeFast p.p2j p.p1j sj
  let psiI := mulFast p.wi (FixedIv.sub bi p.alpha)
  let psiJ := mulFast p.wj (FixedIv.sub bj p.alpha)
  FixedIv.add
    (FixedIv.add (FixedIv.add angMinusArea edge) (FixedIv.sub phiI phiJ))
    (FixedIv.add psiI psiJ)

def evalBoundaryObjPoint (p : FastBoundaryIv)
    (si sj bi bj dIv sd ell : FixedIv) (branch : Nat) (etaIv : FixedIv) : FixedIv :=
  let area := FixedIv.divPosInt (mulFast (mulFast si sj) sd) 2
  let ang :=
    if branch == 2 then
      FixedIv.add (FixedIv.add (mulFast (FixedIv.add p.L p.pi) dIv) p.negPiPi)
        (mulFast p.dpIJ etaIv)
    else
      FixedIv.add (FixedIv.add (mulFast (FixedIv.add p.L p.pj) dIv) p.negPjPi)
        (mulFast p.dpJI etaIv)
  let edge := quadRangeFast (FixedIv.neg p.lx) (FixedIv.neg p.le) ell
  let phiI := quadRangeFast p.p2i p.p1i si
  let phiJ := quadRangeFast p.p2j p.p1j sj
  let psiI := mulFast p.wi (FixedIv.sub bi p.alpha)
  let psiJ := mulFast p.wj (FixedIv.sub bj p.alpha)
  FixedIv.add
    (FixedIv.add (FixedIv.add (FixedIv.sub ang area) edge) (FixedIv.sub phiI phiJ))
    (FixedIv.add psiI psiJ)

theorem evalBoundaryObjPoint_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p)
    {siIv sjIv biIv bjIv dIv sdIv ellIv etaIv : FixedIv} {branch : Nat}
    {si sj bi bj d etaI : ℝ}
    (hsi0 : 0 ≤ si) (hsj0 : 0 ≤ sj)
    (hsi : siIv.Contains si) (hsj : sjIv.Contains sj)
    (hbi : biIv.Contains bi) (hbj : bjIv.Contains bj)
    (hd : dIv.Contains d) (hsd : sdIv.Contains (Real.sin d))
    (hell : ellIv.Contains (halfChord si sj d))
    (heta : if branch = 2 then etaIv.Contains (Real.pi - d - etaI) else etaIv.Contains etaI) :
    (evalBoundaryObjPoint p siIv sjIv biIv bjIv dIv sdIv ellIv branch etaIv).Contains
      (boundaryObj sp si sj bi bj d etaI) := by
  have hr2_nn : 0 ≤ chordSq si sj d := by unfold chordSq; positivity
  have hell_sq : halfChord si sj d ^ 2 = chordSq si sj d / 4 := Real.sq_sqrt (by linarith)
  have harea : (FixedIv.divPosInt (mulFast (mulFast siIv sjIv) sdIv) 2).Contains (si * sj * Real.sin d / 2) := by
    simpa using divPosInt_contains (by norm_num : (0 : Int) < 2) (mulFast_contains (mulFast_contains hsi hsj) hsd)
  have hedge : (quadRangeFast (FixedIv.neg p.lx) (FixedIv.neg p.le) ellIv).Contains
      (-((sp.lx : ℝ) * (chordSq si sj d / 4) + (sp.le : ℝ) * halfChord si sj d)) := by
    have h := quadRangeFast_contains (neg_contains hp.clx) (neg_contains hp.cle) hell
    rw [hell_sq] at h; convert h using 1; ring
  have hphiI : (quadRangeFast p.p2i p.p1i siIv).Contains ((sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2) := by
    have h := quadRangeFast_contains hp.cp2i hp.cp1i hsi; convert h using 1; ring
  have hphiJ : (quadRangeFast p.p2j p.p1j sjIv).Contains ((sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2) := by
    have h := quadRangeFast_contains hp.cp2j hp.cp1j hsj; convert h using 1; ring
  have hpsiI := mulFast_contains hp.cwi (sub_contains hbi hp.cAlpha)
  have hpsiJ := mulFast_contains hp.cwj (sub_contains hbj hp.cAlpha)
  unfold evalBoundaryObjPoint
  by_cases hbr : branch = 2
  · simp only [hbr, beq_self_eq_true, ↓reduceIte] at heta ⊢
    have hang := add_contains (add_contains (mulFast_contains (add_contains hp.cL hp.cpi) hd) hp.cNegPiPi)
      (mulFast_contains hp.cDpIJ heta)
    have htot := add_contains (add_contains (add_contains (sub_contains hang harea) hedge) (sub_contains hphiI hphiJ))
      (add_contains hpsiI hpsiJ)
    exact contains_of_eq htot (by unfold boundaryObj; dsimp only; ring)
  · have hbr_f : (branch == 2) = false := beq_false_of_ne hbr
    simp only [hbr, ↓reduceIte] at heta
    simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
    have hang := add_contains (add_contains (mulFast_contains (add_contains hp.cL hp.cpj) hd) hp.cNegPjPi)
      (mulFast_contains hp.cDpJI heta)
    have htot := add_contains (add_contains (add_contains (sub_contains hang harea) hedge) (sub_contains hphiI hphiJ))
      (add_contains hpsiI hpsiJ)
    exact contains_of_eq htot (by unfold boundaryObj; dsimp only; ring)

theorem evalBoundaryObjFast_upper {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p)
    {siIv sjIv biIv bjIv dIv r2cl ellIv etaIv : FixedIv} {branch : Nat} {useLeInD : Bool}
    {si sj bi bj d etaI : ℝ}
    (hsi0 : 0 ≤ si) (hsj0 : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hsi : siIv.Contains si) (hsj : sjIv.Contains sj)
    (hbi : biIv.Contains bi) (hbj : bjIv.Contains bj)
    (hd : dIv.Contains d) (hr2 : r2cl.Contains (chordSq si sj d))
    (hell : ellIv.Contains (halfChord si sj d))
    (heta : if branch = 2 then etaIv.Contains (Real.pi - d - etaI) else etaIv.Contains etaI) :
    boundaryObj sp si sj bi bj d etaI ≤
      ((evalBoundaryObjFast p siIv sjIv biIv bjIv dIv r2cl ellIv branch etaIv useLeInD).hi : ℝ) / (S : ℝ) := by
  have hr2_nn : 0 ≤ chordSq si sj d := by unfold chordSq; positivity
  have hell_nn : 0 ≤ halfChord si sj d := Real.sqrt_nonneg _
  have hell_sq : halfChord si sj d ^ 2 = chordSq si sj d / 4 := Real.sq_sqrt (by linarith)
  have hsc := sincIv_contains hd0 hd1 hd
  have hhp : (FixedIv.divPosInt (mulFast (mulFast siIv sjIv) (sincIv dIv)) 2).Contains
      (si * sj * sincReal d / 2) := by
    simpa using divPosInt_contains (by norm_num : (0 : Int) < 2) (mulFast_contains (mulFast_contains hsi hsj) hsc)
  have hphiI : (quadRangeFast p.p2i p.p1i siIv).Contains ((sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2) := by
    have h := quadRangeFast_contains hp.cp2i hp.cp1i hsi; convert h using 1; ring
  have hphiJ : (quadRangeFast p.p2j p.p1j sjIv).Contains ((sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2) := by
    have h := quadRangeFast_contains hp.cp2j hp.cp1j hsj; convert h using 1; ring
  have hpsiI := mulFast_contains hp.cwi (sub_contains hbi hp.cAlpha)
  have hpsiJ := mulFast_contains hp.cwj (sub_contains hbj hp.cAlpha)
  have hedge_std : (quadRangeFast (FixedIv.neg p.lx) (FixedIv.neg p.le) ellIv).Contains
      (-((sp.lx : ℝ) * (chordSq si sj d / 4) + (sp.le : ℝ) * halfChord si sj d)) := by
    have h := quadRangeFast_contains (neg_contains hp.clx) (neg_contains hp.cle) hell
    rw [hell_sq] at h; convert h using 1; ring
  have hfinish : ∀ {dCoeff0 edgeIv : FixedIv} {cExtra eVal : ℝ},
      dCoeff0.Contains (si * sj * sincReal d / 2 + cExtra) →
      edgeIv.Contains eVal →
      -((sp.lx : ℝ) * (chordSq si sj d / 4) + (sp.le : ℝ) * halfChord si sj d) ≤ eVal - cExtra * d →
      boundaryObj sp si sj bi bj d etaI ≤
        ((FixedIv.add
          (FixedIv.add
            (FixedIv.add
              (if branch == 2 then
                FixedIv.add (FixedIv.add (mulFast (FixedIv.sub (FixedIv.add p.L p.pi) dCoeff0) dIv) p.negPiPi)
                  (mulFast p.dpIJ etaIv)
              else
                FixedIv.add (FixedIv.add (mulFast (FixedIv.sub (FixedIv.add p.L p.pj) dCoeff0) dIv) p.negPjPi)
                  (mulFast p.dpJI etaIv))
              edgeIv)
            (FixedIv.sub (quadRangeFast p.p2i p.p1i siIv) (quadRangeFast p.p2j p.p1j sjIv)))
          (FixedIv.add (mulFast p.wi (FixedIv.sub biIv p.alpha))
            (mulFast p.wj (FixedIv.sub bjIv p.alpha)))).hi : ℝ) / (S : ℝ) := by
    intro dCoeff0 edgeIv cExtra eVal hdC heC hineq
    have hsinc_d : si * sj * sincReal d / 2 * d = si * sj * Real.sin d / 2 := by
      rw [sin_eq_sincReal_mul d]; ring
    by_cases hbr : branch = 2
    · simp only [hbr, beq_self_eq_true, ↓reduceIte] at heta ⊢
      have hang := add_contains (add_contains (mulFast_contains (sub_contains (add_contains hp.cL hp.cpi) hdC) hd) hp.cNegPiPi)
        (mulFast_contains hp.cDpIJ heta)
      have htot := add_contains (add_contains (add_contains hang heC) (sub_contains hphiI hphiJ))
        (add_contains hpsiI hpsiJ)
      refine le_trans ?_ htot.2
      unfold boundaryObj; dsimp only; linarith [hsinc_d, hineq]
    · have hbr_f : (branch == 2) = false := beq_false_of_ne hbr
      simp only [hbr, ↓reduceIte] at heta
      simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
      have hang := add_contains (add_contains (mulFast_contains (sub_contains (add_contains hp.cL hp.cpj) hdC) hd) hp.cNegPjPi)
        (mulFast_contains hp.cDpJI heta)
      have htot := add_contains (add_contains (add_contains hang heC) (sub_contains hphiI hphiJ))
        (add_contains hpsiI hpsiJ)
      refine le_trans ?_ htot.2
      unfold boundaryObj; dsimp only; linarith [hsinc_d, hineq]
  unfold evalBoundaryObjFast; dsimp only
  by_cases huse : (useLeInD && 0 < p.le.lo) = true
  · simp only [huse, ↓reduceIte]
    have hle_pos : 0 < (sp.le : ℝ) := lt_of_lt_of_le
      (div_pos (by exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp huse).2) S_pos_real) hp.cle.1
    have hhalf_d : d / 2 ≤ (cdivPos dIv.hi 2 : ℝ) / (S : ℝ) := by
      have h1 : d / 2 ≤ (dIv.hi : ℝ) / 2 / (S : ℝ) := by
        have := div_le_div_of_nonneg_right hd.2 (by norm_num : (0 : ℝ) ≤ 2)
        have hcomm : (dIv.hi : ℝ) / (S : ℝ) / 2 = (dIv.hi : ℝ) / 2 / (S : ℝ) := by ring
        linarith
      exact h1.trans (div_le_div_of_nonneg_right (by simpa using real_le_cdivPos dIv.hi 2 (by norm_num)) S_pos_real.le)
    have hsincH : (FixedIv.mk (sincLo (cdivPos dIv.hi 2)) S).Contains (sincReal (d / 2)) :=
      ⟨sincLo_sound (by linarith) (by linarith [Real.pi_pos]) hhalf_d,
       by simpa [div_self S_ne_zero_real] using sincReal_le_one (by linarith)⟩
    have hell_ge : Real.sqrt (si * sj) * Real.sin (d / 2) ≤ halfChord si sj d := by
      unfold halfChord chordSq
      have h1 : (Real.sqrt (si * sj) * Real.sin (d / 2)) ^ 2 ≤ ((si - sj) ^ 2 + 4 * si * sj * Real.sin (d / 2) ^ 2) / 4 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hsi0 hsj0)]
        nlinarith [sq_nonneg (si - sj)]
      have hnn : 0 ≤ Real.sqrt (si * sj) * Real.sin (d / 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
      rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt h1
    have hsinH_eq : Real.sqrt (si * sj) * sincReal (d / 2) / 2 * d = Real.sqrt (si * sj) * Real.sin (d / 2) := by
      rw [sin_eq_sincReal_mul (d / 2)]; ring
    have hsqrt_le : ∀ {v : FixedIv},
        (v = match FixedIv.sqrt (mulFast siIv sjIv) with | some r => r | none => FixedIv.zero) →
        ∃ r : ℝ, 0 ≤ r ∧ r ≤ Real.sqrt (si * sj) ∧ v.Contains r := by
      intro v hv; rw [hv]
      cases hsq : FixedIv.sqrt (mulFast siIv sjIv) with
      | none => exact ⟨0, le_rfl, Real.sqrt_nonneg _, zero_contains⟩
      | some r => exact ⟨Real.sqrt (si * sj), Real.sqrt_nonneg _, le_rfl, (sqrt_contains hsq (mulFast_contains hsi hsj)).1⟩
    obtain ⟨rSq, hrSq0, hrSq_le, hrSqC⟩ := hsqrt_le rfl
    by_cases hlx : 0 ≤ p.lx.lo
    · simp only [hlx, ↓reduceIte]
      by_cases hle2 : 0 < p.le.lo
      · simp only [hle2, ↓reduceIte]
        have hleF := contains_of_eq
          (divPosInt_contains (by norm_num : (0 : Int) < 2)
            (mulFast_contains hp.cle (mulFast_contains hrSqC hsincH)))
          (b := (sp.le : ℝ) * (rSq * sincReal (d / 2)) / 2) (by norm_num)
        have heLx : (mulFast (FixedIv.neg p.lx) (FixedIv.divPosInt r2cl 4)).Contains
            (-(sp.lx : ℝ) * (chordSq si sj d / 4)) := by
          simpa using mulFast_contains (neg_contains hp.clx) (divPosInt_contains (by norm_num : (0 : Int) < 4) hr2)
        have hscH_nn : 0 ≤ sincReal (d / 2) := sincReal_nonneg (by linarith) (by linarith [Real.pi_pos])
        have hineq : -((sp.lx : ℝ) * (chordSq si sj d / 4) + (sp.le : ℝ) * halfChord si sj d) ≤
            -(sp.lx : ℝ) * (chordSq si sj d / 4) - ((sp.le : ℝ) * (rSq * sincReal (d / 2)) / 2) * d := by
          have h1 : rSq * sincReal (d / 2) / 2 * d ≤ Real.sqrt (si * sj) * sincReal (d / 2) / 2 * d := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrSq_le hscH_nn) (by linarith : 0 ≤ d / 2)
            linarith
          have h2 : (sp.le : ℝ) * (rSq * sincReal (d / 2) / 2 * d) ≤ (sp.le : ℝ) * halfChord si sj d :=
            mul_le_mul_of_nonneg_left (h1.trans (hsinH_eq.symm ▸ hell_ge)) hle_pos.le
          linarith
        exact hfinish (add_contains hhp hleF) heLx hineq
      · simp only [hle2, ↓reduceIte]
        exact hfinish (cExtra := 0) (by simpa using hhp) hedge_std (by linarith)
    · simp only [hlx, ↓reduceIte]
      set leEff := FixedIv.add p.le (mulFast ⟨p.lx.lo, p.lx.lo⟩ ⟨ellIv.hi, ellIv.hi⟩)
      by_cases hleEff : 0 < leEff.lo
      · simp only [hleEff, ↓reduceIte]
        set cEff : ℝ := (sp.le : ℝ) + ((p.lx.lo : ℝ) / (S : ℝ)) * ((ellIv.hi : ℝ) / (S : ℝ))
        have hcEffC : leEff.Contains cEff :=
          add_contains hp.cle (mulFast_contains (point_contains p.lx.lo) (point_contains ellIv.hi))
        have hcEff_pos : 0 < cEff :=
          lt_of_lt_of_le (div_pos (by exact_mod_cast hleEff) S_pos_real) hcEffC.1
        have hleF := contains_of_eq
          (divPosInt_contains (by norm_num : (0 : Int) < 2)
            (mulFast_contains hcEffC (mulFast_contains hrSqC hsincH)))
          (b := cEff * (rSq * sincReal (d / 2)) / 2) (by norm_num)
        have hlxLo_le0 : ((p.lx.lo : ℝ) / (S : ℝ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge hlx) S_pos_real.le
        have habs := edge_absorption_neg_lx (lx := sp.lx) (le := sp.le)
          (lxLo := (p.lx.lo : ℝ) / (S : ℝ)) (cEff := cEff) (ell := halfChord si sj d)
          (ellHi := (ellIv.hi : ℝ) / (S : ℝ)) hell_nn hell.2 hp.clx.1 hlxLo_le0 le_rfl
        have hscH_nn : 0 ≤ sincReal (d / 2) := sincReal_nonneg (by linarith) (by linarith [Real.pi_pos])
        have hineq : -((sp.lx : ℝ) * (chordSq si sj d / 4) + (sp.le : ℝ) * halfChord si sj d) ≤
            0 - (cEff * (rSq * sincReal (d / 2)) / 2) * d := by
          have h1 : rSq * sincReal (d / 2) / 2 * d ≤ Real.sqrt (si * sj) * sincReal (d / 2) / 2 * d := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrSq_le hscH_nn) (by linarith : 0 ≤ d / 2)
            linarith
          have h2 : cEff * (rSq * sincReal (d / 2) / 2 * d) ≤ cEff * halfChord si sj d :=
            mul_le_mul_of_nonneg_left (h1.trans (hsinH_eq.symm ▸ hell_ge)) hcEff_pos.le
          rw [← hell_sq]; linarith
        exact hfinish (add_contains hhp hleF) zero_contains hineq
      · simp only [hleEff, ↓reduceIte]
        exact hfinish (cExtra := 0) (by simpa using hhp) hedge_std (by linarith)
  · rw [Bool.eq_false_iff.mpr huse]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact hfinish (cExtra := 0) (by simpa using hhp) hedge_std (by linarith)

def evalGrad3Fast (p : FastBoundaryIv) (bi bj : SBetaIvFast)
    (sd cd dxi dxj dyi dyj r2 rIv : FixedIv) : Option (FixedIv × FixedIv × FixedIv) :=
  match FixedIv.inv r2, FixedIv.inv rIv with
  | some invR2, some invR =>
    let detaDsi := interFast (mulFast (FixedIv.neg dyi) invR2) ⟨-invR.hi, 0⟩
    let detaDsj := interFast (mulFast dyj invR2) ⟨0, invR.hi⟩
    let sjOverR := mulFast bj.s invR
    let detaDd := interFast (mulFast (FixedIv.neg (mulFast bj.s dxj)) invR2) ⟨-sjOverR.hi, sjOverR.hi⟩
    let dxiCl := interFast dxi ⟨-rIv.hi, rIv.hi⟩
    let dxjCl := interFast dxj ⟨-rIv.hi, rIv.hi⟩
    let xiOverR := interFast (mulFast dxi invR) ⟨-S, S⟩
    let xjOverR := interFast (mulFast dxj invR) ⟨-S, S⟩
    let half : Int := 2
    let gSi := FixedIv.sub
      (FixedIv.add
        (FixedIv.add
          (FixedIv.add (FixedIv.neg (FixedIv.divPosInt (mulFast bj.s sd) half)) p.p1i)
          (mulFast (FixedIv.scaleInt 2 p.p2i) bi.s))
        (mulFast p.dpJI detaDsi))
      (FixedIv.divPosInt (FixedIv.add (mulFast p.lx dxiCl) (mulFast p.le xiOverR)) half)
    let gSj := FixedIv.sub
      (FixedIv.add
        (FixedIv.sub
          (FixedIv.sub (FixedIv.neg (FixedIv.divPosInt (mulFast bi.s sd) half)) p.p1j)
          (mulFast (FixedIv.scaleInt 2 p.p2j) bj.s))
        (mulFast p.dpJI detaDsj))
      (FixedIv.divPosInt (FixedIv.add (mulFast p.lx dxjCl) (mulFast p.le xjOverR)) half)
    let sisj := mulFast bi.s bj.s
    let gD := FixedIv.sub
      (FixedIv.add
        (FixedIv.sub (FixedIv.add p.L p.pj) (FixedIv.divPosInt (mulFast sisj cd) half))
        (mulFast p.dpJI detaDd))
      (mulFast (FixedIv.divPosInt (FixedIv.add p.lx (mulFast p.le invR)) half) (mulFast sisj sd))
    let gXi := FixedIv.add (mulFast gSi bi.dsdx) (mulFast p.wi bi.dbdx)
    let gXj := FixedIv.add (mulFast gSj bj.dsdx) (mulFast p.wj bj.dbdx)
    some (gXi, gXj, gD)
  | _, _ => none

theorem evalGrad3Fast_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p)
    {bi bj : SBetaIvFast} {sd cd dxi dxj dyi dyj r2 rIv gxi gxj gd : FixedIv}
    (he : evalGrad3Fast p bi bj sd cd dxi dxj dyi dyj r2 rIv = some (gxi, gxj, gd))
    {xi xj d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hbi_s : bi.s.Contains (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi))
    (hbj_s : bj.s.Contains (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj))
    (hbi_ds : bi.dsdx.Contains (((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.sin xi / sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi))
    (hbj_ds : bj.dsdx.Contains (((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.sin xj / sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj))
    (hbi_db : bi.dbdx.Contains ((((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.cos xi - 1) / sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi ^ 2))
    (hbj_db : bj.dbdx.Contains ((((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.cos xj - 1) / sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj ^ 2))
    (hsd : sd.Contains (Real.sin d)) (hcd : cd.Contains (Real.cos d))
    (hdxi : dxi.Contains (dxI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hdxj : dxj.Contains (dxJ (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hdyi : dyi.Contains (dyI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hdyj : dyj.Contains (dyJ (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) d))
    (hr2 : r2.Contains (chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hr : rIv.Contains (Real.sqrt (chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))) :
    gxi.Contains (dSmoothBoundaryDxi sp xi xj d) ∧
    gxj.Contains (dSmoothBoundaryDxj sp xi xj d) ∧
    gd.Contains (dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi
  set sj := sOfX Q xj
  have hsi0 : 0 ≤ si := (sOfX_pos hp.hQ).le
  have hsj0 : 0 ≤ sj := (sOfX_pos hp.hQ).le
  unfold evalGrad3Fast at he
  cases hi1 : FixedIv.inv r2 with
  | none => simp [hi1] at he
  | some invR2 =>
    cases hi2 : FixedIv.inv rIv with
    | none => simp [hi1, hi2] at he
    | some invR =>
      simp only [hi1, hi2, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, rfl⟩
      have hinvR2_p := inv_contains hi1 hr2
      have hinvR := (inv_contains hi2 hr).1
      have hinvR2 := hinvR2_p.1
      have hr2_nn : 0 ≤ chordSq si sj d := by unfold chordSq; positivity
      have hr2_pos : 0 < chordSq si sj d := lt_of_le_of_ne hr2_nn (Ne.symm hinvR2_p.2)
      rcases chord_geom_clamps hsi0 hsj0 hd0 hd1 hr2_pos with
        ⟨hdxIl, hdxIh, hdxJl, hdxJh, _, _, _, _, hduL, hduH, hdvL, hdvH, hdtL, hdtH, hxIL, hxIH, hxJL, hxJH⟩
      have hdetaI : (interFast (mulFast (FixedIv.neg dyi) invR2) ⟨-invR.hi, 0⟩).Contains
          (-(dyI sj d) * (chordSq si sj d)⁻¹) :=
        interFast_contains (mulFast_contains (neg_contains hdyi) hinvR2)
          ⟨by rw [Int.cast_neg, neg_div]; linarith [hduL, hinvR.2], by simpa using hduH⟩
      have hdetaJ : (interFast (mulFast dyj invR2) ⟨0, invR.hi⟩).Contains
          (dyJ si d * (chordSq si sj d)⁻¹) :=
        interFast_contains (mulFast_contains hdyj hinvR2) ⟨by simpa using hdvL, hdvH.trans hinvR.2⟩
      have hsjR := mulFast_contains hbj_s hinvR
      have hdetaD : (interFast (mulFast (FixedIv.neg (mulFast bj.s dxj)) invR2)
          ⟨-(mulFast bj.s invR).hi, (mulFast bj.s invR).hi⟩).Contains
          (-(sj * dxJ si sj d) * (chordSq si sj d)⁻¹) :=
        interFast_contains (mulFast_contains (neg_contains (mulFast_contains hbj_s hdxj)) hinvR2)
          ⟨by rw [Int.cast_neg, neg_div]; linarith [hdtL, hsjR.2], hdtH.trans hsjR.2⟩
      have hdxiCl : (interFast dxi ⟨-rIv.hi, rIv.hi⟩).Contains (dxI si sj d) :=
        interFast_contains hdxi ⟨by rw [Int.cast_neg, neg_div]; linarith [hdxIl, hr.2], hdxIh.trans hr.2⟩
      have hdxjCl : (interFast dxj ⟨-rIv.hi, rIv.hi⟩).Contains (dxJ si sj d) :=
        interFast_contains hdxj ⟨by rw [Int.cast_neg, neg_div]; linarith [hdxJl, hr.2], hdxJh.trans hr.2⟩
      have hxiR : (interFast (mulFast dxi invR) ⟨-S, S⟩).Contains (dxI si sj d * (Real.sqrt (chordSq si sj d))⁻¹) :=
        interFast_contains (mulFast_contains hdxi hinvR)
          ⟨by simp [neg_div, div_self S_ne_zero_real]; exact hxIL,
           by simp [div_self S_ne_zero_real]; exact hxIH⟩
      have hxjR : (interFast (mulFast dxj invR) ⟨-S, S⟩).Contains (dxJ si sj d * (Real.sqrt (chordSq si sj d))⁻¹) :=
        interFast_contains (mulFast_contains hdxj hinvR)
          ⟨by simp [neg_div, div_self S_ne_zero_real]; exact hxJL,
           by simp [div_self S_ne_zero_real]; exact hxJH⟩
      have h2pos : (0 : Int) < 2 := by norm_num
      have hgSi := contains_of_eq (sub_contains (add_contains (add_contains (add_contains
          (neg_contains (by simpa using divPosInt_contains h2pos (mulFast_contains hbj_s hsd))) hp.cp1i)
          (mulFast_contains (by simpa using scaleInt_contains 2 hp.cp2i) hbi_s))
          (mulFast_contains hp.cDpJI hdetaI))
          (by simpa using divPosInt_contains h2pos (add_contains (mulFast_contains hp.clx hdxiCl) (mulFast_contains hp.cle hxiR))))
        (b := dBoundaryDsi sp si sj d) (by unfold dBoundaryDsi; dsimp only)
      have hgSj := contains_of_eq (sub_contains (add_contains (sub_contains (sub_contains
          (neg_contains (by simpa using divPosInt_contains h2pos (mulFast_contains hbi_s hsd))) hp.cp1j)
          (mulFast_contains (by simpa using scaleInt_contains 2 hp.cp2j) hbj_s))
          (mulFast_contains hp.cDpJI hdetaJ))
          (by simpa using divPosInt_contains h2pos (add_contains (mulFast_contains hp.clx hdxjCl) (mulFast_contains hp.cle hxjR))))
        (b := dBoundaryDsj sp si sj d) (by unfold dBoundaryDsj; dsimp only)
      have hsisj := mulFast_contains hbi_s hbj_s
      have hgD := contains_of_eq (sub_contains (add_contains (sub_contains (add_contains hp.cL hp.cpj)
          (by simpa using divPosInt_contains h2pos (mulFast_contains hsisj hcd)))
          (mulFast_contains hp.cDpJI hdetaD))
          (mulFast_contains (by simpa using divPosInt_contains h2pos (add_contains hp.clx (mulFast_contains hp.cle hinvR)))
            (mulFast_contains hsisj hsd)))
        (b := dBoundaryDd sp si sj d) (by unfold dBoundaryDd; dsimp only)
      exact ⟨add_contains (mulFast_contains hgSi hbi_ds) (mulFast_contains hp.cwi hbi_db),
             add_contains (mulFast_contains hgSj hbj_ds) (mulFast_contains hp.cwj hbj_db), hgD⟩

/-- Exact `S64` anchor evaluation (with Fix #5b: explicit branch positivity guard `0 < dxi.lo`/`dxj.lo`/`dyi.lo`). -/
def evalBoundaryAnchorIv (p : FastBoundaryIv) (branch : Nat) (ax ay : Int) (dIv : FixedIv) :
    Option (FixedIv × FixedIv) :=
  match evalSBetaPt p ax, evalSBetaPt p ay with
  | some pti, some ptj =>
    let sd := sinFast dIv
    let sd2 := sinFast (FixedIv.divPosInt dIv 2)
    let sd2sq := sqFast sd2
    let ds := FixedIv.sub pti.s ptj.s
    let r2 := FixedIv.clampNonneg
      (FixedIv.add (sqFast ds) (FixedIv.scaleInt 4 (mulFast (mulFast pti.s ptj.s) sd2sq)))
    match FixedIv.sqrt (FixedIv.divPosInt r2 4) with
    | none => none
    | some ell =>
      let dxi := FixedIv.add ds (FixedIv.scaleInt 2 (mulFast ptj.s sd2sq))
      let dxj := FixedIv.add (FixedIv.neg ds) (FixedIv.scaleInt 2 (mulFast pti.s sd2sq))
      let dyi := mulFast ptj.s sd
      let dyj := mulFast pti.s sd
      let etaOpt : Option (Nat × FixedIv) :=
        if branch == 1 && 0 < dxi.lo then
          (FixedIv.div dyi dxi).map (fun q => (1, FixedIv.clamp (atanFast q) 0 piHi))
        else if branch == 2 && 0 < dxj.lo then
          (FixedIv.div dyj dxj).map (fun q => (2, FixedIv.clamp (atanFast q) 0 piHi))
        else if branch == 3 && 0 < dyi.lo then
          (FixedIv.div dxi dyi).map (fun q =>
            (3, FixedIv.clamp (FixedIv.sub FixedIv.halfPi (atanFast q)) 0 piHi))
        else none
      match etaOpt with
      | none => none
      | some (br, etaAng) =>
        some (evalBoundaryObjPoint p pti.s ptj.s pti.beta ptj.beta dIv sd ell br etaAng, r2)
  | _, _ => none

theorem evalBoundaryAnchorIv_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {branch : Nat} {ax ay : Int} {dIv va r2a : FixedIv}
    (hax0 : 0 ≤ ax) (hax1 : ax ≤ piLo) (hay0 : 0 ≤ ay) (hay1 : ay ≤ piLo)
    (he : evalBoundaryAnchorIv p branch ax ay dIv = some (va, r2a))
    {d : ℝ} (hd : dIv.Contains d) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let x : ℝ := (ax : ℝ) / (S : ℝ)
    let y : ℝ := (ay : ℝ) / (S : ℝ)
    0 < chordSq (sOfX Q x) (sOfX Q y) d ∧
    va.Contains (boundaryObj sp (sOfX Q x) (sOfX Q y) (betaOfX Q x) (betaOfX Q y) d
      (geomEtaI (sOfX Q x) (sOfX Q y) d)) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set x : ℝ := (ax : ℝ) / (S : ℝ)
  set y : ℝ := (ay : ℝ) / (S : ℝ)
  set si := sOfX Q x
  set sj := sOfX Q y
  have hsi0 : 0 ≤ si := (sOfX_pos hp.hQ).le
  have hsj0 : 0 ≤ sj := (sOfX_pos hp.hQ).le
  have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
  unfold evalBoundaryAnchorIv at he
  cases hpi' : evalSBetaPt p ax with
  | none => simp [hpi'] at he
  | some pti =>
    cases hpj' : evalSBetaPt p ay with
    | none => simp [hpi', hpj'] at he
    | some ptj =>
      simp only [hpi', hpj'] at he
      have hci := evalSBetaPt_sound hp hax0 hax1 hpi'
      have hcj := evalSBetaPt_sound hp hay0 hay1 hpj'
      have hsd := sinFast_contains hd
      have hsd2 := sinFast_contains (by simpa using divPosInt_contains (by norm_num : (0 : Int) < 2) hd)
      have hsd2sq := sqFast_contains hsd2
      have hds := sub_contains hci.2.2.1 hcj.2.2.1
      set sd := sinFast dIv
      set sd2sq := sqFast (sinFast (FixedIv.divPosInt dIv 2))
      set ds := FixedIv.sub pti.s ptj.s
      set r2 := FixedIv.clampNonneg (FixedIv.add (sqFast ds) (FixedIv.scaleInt 4 (mulFast (mulFast pti.s ptj.s) sd2sq)))
      have hr2C : r2.Contains (chordSq si sj d) := by
        refine clampNonneg_contains ?_ (by unfold chordSq; positivity)
        have h := add_contains (sqFast_contains hds) (scaleInt_contains 4 (mulFast_contains (mulFast_contains hci.2.2.1 hcj.2.2.1) hsd2sq))
        unfold chordSq; simpa only [Int.cast_ofNat, mul_assoc] using h
      cases hsq : FixedIv.sqrt (FixedIv.divPosInt r2 4) with
      | none => simp [hsq] at he
      | some ell =>
        simp only [hsq] at he
        have hellC : ell.Contains (halfChord si sj d) :=
          (sqrt_contains hsq (by simpa using divPosInt_contains (by norm_num : (0 : Int) < 4) hr2C)).1
        set dxi := FixedIv.add ds (FixedIv.scaleInt 2 (mulFast ptj.s sd2sq))
        set dxj := FixedIv.add (FixedIv.neg ds) (FixedIv.scaleInt 2 (mulFast pti.s sd2sq))
        set dyi := mulFast ptj.s sd
        set dyj := mulFast pti.s sd
        have hdxi : dxi.Contains (dxI si sj d) := by
          unfold dxI; simpa only [Int.cast_ofNat, mul_assoc] using add_contains hds (scaleInt_contains 2 (mulFast_contains hcj.2.2.1 hsd2sq))
        have hdxj : dxj.Contains (dxJ si sj d) := by
          unfold dxJ
          have h := add_contains (neg_contains hds) (scaleInt_contains 2 (mulFast_contains hci.2.2.1 hsd2sq))
          convert h using 1; norm_num; ring
        have hdyi : dyi.Contains (dyI sj d) := mulFast_contains hcj.2.2.1 hsd
        have hdyj : dyj.Contains (dyJ si d) := mulFast_contains hci.2.2.1 hsd
        by_cases h1 : (branch == 1 && 0 < dxi.lo) = true
        · simp only [h1, ↓reduceIte] at he
          have hdxi_pos : 0 < dxI si sj d :=
            lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2) S_pos_real) hdxi.1
          cases hdiv : FixedIv.div dyi dxi with
          | none => simp [hdiv] at he
          | some q =>
            simp only [hdiv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
            rcases he with ⟨rfl, _⟩
            have hr2_pos : 0 < chordSq si sj d := by rw [← dxI_sq_add_dyI_sq]; positivity
            have heq := geomEtaI_eq_atan_branch1 hsj0 hd0 hd1 hdxi_pos
            have hetaC : (FixedIv.clamp (atanFast q) 0 piHi).Contains (geomEtaI si sj d) := by
              rw [heq]
              exact clamp_contains (atanFast_contains (div_contains hdiv hdyi hdxi).1)
                (by rw [← heq]; unfold geomEtaI; simpa using Real.arccos_nonneg _)
                (by rw [← heq]; unfold geomEtaI; exact (Real.arccos_le_pi _).trans hpi)
            exact ⟨hr2_pos, evalBoundaryObjPoint_sound hp hsi0 hsj0 hci.2.2.1 hcj.2.2.1 hci.2.2.2 hcj.2.2.2
              hd hsd hellC (by simpa using hetaC)⟩
        · rw [Bool.eq_false_iff.mpr h1] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
          by_cases h2 : (branch == 2 && 0 < dxj.lo) = true
          · simp only [h2, ↓reduceIte] at he
            have hdxj_pos : 0 < dxJ si sj d :=
              lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2) S_pos_real) hdxj.1
            cases hdiv : FixedIv.div dyj dxj with
            | none => simp [hdiv] at he
            | some q =>
              simp only [hdiv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
              rcases he with ⟨rfl, _⟩
              have hr2_pos : 0 < chordSq si sj d := by rw [← dxJ_sq_add_dyJ_sq]; positivity
              have heq := geomEtaI_eq_atan_branch2 hsi0 hsj0 hd0 hd1 hdxj_pos
              have hat_eq : Real.pi - d - geomEtaI si sj d = Real.arctan (dyJ si d / dxJ si sj d) := by linarith
              have hdyj_nn : 0 ≤ dyJ si d := mul_nonneg hsi0 (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)
              have hetaC : (FixedIv.clamp (atanFast q) 0 piHi).Contains (Real.pi - d - geomEtaI si sj d) := by
                rw [hat_eq]
                exact clamp_contains (atanFast_contains (div_contains hdiv hdyj hdxj).1)
                  (by simpa [Real.arctan_zero] using arctan_le_arctan (div_nonneg hdyj_nn hdxj_pos.le))
                  (((Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])).trans hpi)
              exact ⟨hr2_pos, evalBoundaryObjPoint_sound hp hsi0 hsj0 hci.2.2.1 hcj.2.2.1 hci.2.2.2 hcj.2.2.2
                hd hsd hellC (by simpa using hetaC)⟩
          · rw [Bool.eq_false_iff.mpr h2] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
            by_cases h3 : (branch == 3 && 0 < dyi.lo) = true
            · simp only [h3, ↓reduceIte] at he
              have hdyi_pos : 0 < dyI sj d :=
                lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp h3).2) S_pos_real) hdyi.1
              cases hdiv : FixedIv.div dxi dyi with
              | none => simp [hdiv] at he
              | some q =>
                simp only [hdiv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
                rcases he with ⟨rfl, _⟩
                have hr2_pos : 0 < chordSq si sj d := by rw [← dxI_sq_add_dyI_sq]; positivity
                have heq := geomEtaI_eq_atan_branch3 (si := si) hdyi_pos
                have hetaC : (FixedIv.clamp (FixedIv.sub FixedIv.halfPi (atanFast q)) 0 piHi).Contains (geomEtaI si sj d) := by
                  rw [heq]
                  exact clamp_contains (sub_contains FixedIv.halfPi_contains (atanFast_contains (div_contains hdiv hdxi hdyi).1))
                    (by rw [← heq]; unfold geomEtaI; simpa using Real.arccos_nonneg _)
                    (by rw [← heq]; unfold geomEtaI; exact (Real.arccos_le_pi _).trans hpi)
                exact ⟨hr2_pos, evalBoundaryObjPoint_sound hp hsi0 hsj0 hci.2.2.1 hcj.2.2.1 hci.2.2.2 hcj.2.2.2
                  hd hsd hellC (by simpa using hetaC)⟩
            · rw [Bool.eq_false_iff.mpr h3] at he; simp at he

/-- Exact 1D diagonal step (`r² = 0`, Fix #4: uses unclamped `bx.s` / `pt.s` for MVT containment!). -/
def boundaryDiagStep (p : FastBoundaryIv) (boundRaw : Int) (b : Box1) : StepRes Box1 :=
  if b.x.hi < b.x.lo then .ok
  else
    match evalSBetaIvFast p b.x with
    | none => .refute
    | some bx =>
      let dp1 := FixedIv.sub p.p1i p.p1j
      let dp2 := FixedIv.sub p.p2i p.p2j
      let wSum := FixedIv.add p.wi p.wj
      let sCl : FixedIv := ⟨bx.s.lo, min bx.s.hi p.sMax.hi⟩
      let nat := FixedIv.add
        (FixedIv.add p.negMinPPi (quadRangeFast dp2 dp1 sCl))
        (mulFast wSum (FixedIv.sub bx.beta p.alpha))
      if nat.hi ≤ boundRaw then .ok
      else
        let gS := FixedIv.add dp1 (mulFast (FixedIv.scaleInt 2 dp2) bx.s)
        let gx := FixedIv.add (mulFast gS bx.dsdx) (mulFast wSum bx.dbdx)
        let ax := mvtAnchor b.x gx
        let rx := mvtRem b.x gx ax
        match evalSBetaPt p ax with
        | none => .split 0 b
        | some pt =>
          let va := FixedIv.add
            (FixedIv.add p.negMinPPi (quadRangeFast dp2 dp1 pt.s))
            (mulFast wSum (FixedIv.sub pt.beta p.alpha))
          if va.hi + rx ≤ boundRaw then .ok
          else if 0 ≤ ax && ax ≤ p.dMax.lo && boundRaw < va.lo then .refute
          else .split 0 b

def checkDiagV1Ok (dp1 dp2 q2m1 : Rat) (negMinPPiHi boundRaw : Int) : Bool :=
  let rhsQ := ratSub (mkRat (boundRaw - negMinPPiHi) S.toNat) (ratMul dp2 q2m1)
  let rQ := ratMul (ratMul dp1 dp1) q2m1
  if 0 ≤ dp1.num then
    0 ≤ rhsQ.num && ratLe rQ (ratMul rhsQ rhsQ)
  else
    0 ≤ rhsQ.num || ratLe (ratMul rhsQ rhsQ) rQ

def checkDiagZeroW (dp1 dp2 q : Rat) (negMinPPi sMax : FixedIv) (boundRaw : Int) : Bool :=
  let s0 := ratSub q (mkRat 1 1)
  let q2m1 := ratSub (ratMul q q) (mkRat 1 1)
  let v0 := FixedIv.add negMinPPi
    (FixedIv.ofRat (ratAdd (ratMul dp1 s0) (ratMul dp2 (ratMul s0 s0))))
  let v1Ok := checkDiagV1Ok dp1 dp2 q2m1 negMinPPi.hi boundRaw
  if 0 ≤ dp2.num then
    v0.hi ≤ boundRaw && v1Ok
  else
    let vStarQ := ratDiv (ratNeg (ratMul dp1 dp1)) (ratMul (mkRat 4 1) dp2)
    let vStar := FixedIv.add negMinPPi (FixedIv.ofRat vStarQ)
    if vStar.hi ≤ boundRaw then true
    else
      let g0 := ratAdd dp1 (ratMul (mkRat 2 1) (ratMul dp2 s0))
      if g0.num ≤ 0 then v0.hi ≤ boundRaw
      else
        let g1 := FixedIv.add (FixedIv.ofRat dp1)
          (mulFast (FixedIv.ofRat (ratMul (mkRat 2 1) dp2)) sMax)
        if 0 ≤ g1.lo then v1Ok
        else false

/-- Exact 1D diagonal check (`r² = 0`, `s ∈ [Q - 1, √(Q² - 1)]`). -/
def checkBoundaryDiag (sp : BoundarySpec) (p : FastBoundaryIv) (boundRaw : Int) : Bool :=
  let wSumQ := ratAdd sp.wi sp.wj
  if wSumQ.num == 0 then
    checkDiagZeroW (ratSub sp.p1i sp.p1j) (ratSub sp.p2i sp.p2j)
      (mkRat sp.qNum sp.qDen.toNat) p.negMinPPi p.sMax boundRaw
  else
    worklist1Aux (boundaryDiagStep p boundRaw) 512 [(32, ⟨⟨0, p.dMax.hi⟩⟩)]

private theorem boundaryDiagStep_split_box (p : FastBoundaryIv) (boundRaw : Int) (b : Box1) {ax : Nat} {b' : Box1}
    (h : boundaryDiagStep p boundRaw b = .split ax b') : b' = b := by
  unfold boundaryDiagStep at h; dsimp only at h
  refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
  cases he : evalSBetaIvFast p b.x with
  | none => simp [he] at h
  | some bx =>
    simp only [he] at h
    refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
    generalize hpt : evalSBetaPt p _ = ptOpt at h
    cases ptOpt with
    | none => exact (StepRes.split.inj h).2.symm
    | some pt =>
      refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
      exact ite_split_eq (fun h => by cases h) (fun h => (StepRes.split.inj h).2.symm) h

private theorem checkDiagV1Ok_sound {dp1 dp2 q2m1 : Rat} {negMinPPiHi boundRaw : Int}
    {negMinPPiR Q2m1 : ℝ} (hq2m1 : (q2m1 : ℝ) = Q2m1) (hq2m1_nn : 0 ≤ Q2m1)
    (hnp : negMinPPiR ≤ (negMinPPiHi : ℝ) / (S : ℝ))
    (h : checkDiagV1Ok dp1 dp2 q2m1 negMinPPiHi boundRaw = true) :
    negMinPPiR + (dp1 : ℝ) * Real.sqrt Q2m1 + (dp2 : ℝ) * Q2m1 ≤ (boundRaw : ℝ) / (S : ℝ) := by
  unfold checkDiagV1Ok at h
  set rhsQ := ratSub (mkRat (boundRaw - negMinPPiHi) S.toNat) (ratMul dp2 q2m1)
  set rQ := ratMul (ratMul dp1 dp1) q2m1
  have hS_nat : ((S.toNat : Nat) : ℝ) = (S : ℝ) := by
    have : ((S.toNat : Nat) : Int) = S := Int.toNat_of_nonneg S_pos.le
    exact_mod_cast this
  have hrhs_cast : (rhsQ : ℝ) = (boundRaw : ℝ) / (S : ℝ) - (negMinPPiHi : ℝ) / (S : ℝ) - (dp2 : ℝ) * Q2m1 := by
    dsimp only [rhsQ]; rw [ratSub_cast, Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, hS_nat,
      ratMul_cast, hq2m1]
    push_cast; rw [sub_div]
  have hrQ_cast : (rQ : ℝ) = (dp1 : ℝ) ^ 2 * Q2m1 := by
    dsimp only [rQ]; rw [ratMul_cast, ratMul_cast, hq2m1]; ring
  have hrat_nn : ∀ a : Rat, (0 : Int) ≤ a.num ↔ (0 : ℝ) ≤ (a : ℝ) := fun a => by
    rw [Rat.cast_def]
    have hden : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr a.den_pos
    constructor
    · intro ha; exact div_nonneg (by exact_mod_cast ha) hden.le
    · intro ha; have hm := mul_nonneg ha hden.le; rw [div_mul_cancel₀ _ hden.ne'] at hm; exact_mod_cast hm
  have halg : (dp1 : ℝ) * Real.sqrt Q2m1 ≤ (rhsQ : ℝ) := by
    apply boundary_diag_alg_sqrt_le hq2m1_nn
    by_cases hdp : 0 ≤ (dp1 : ℝ)
    · have hdpN : 0 ≤ dp1.num := (hrat_nn dp1).mpr hdp
      simp only [hdp, ↓reduceIte]; simp only [hdpN, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨(hrat_nn rhsQ).mp h.1, ?_⟩
      have hle := (ratLe_iff rQ (ratMul rhsQ rhsQ)).mp h.2
      rw [hrQ_cast, ratMul_cast] at hle; linarith
    · have hdpN : ¬(0 ≤ dp1.num) := fun hc => hdp ((hrat_nn dp1).mp hc)
      simp only [hdp, ↓reduceIte]; simp only [hdpN, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h1 | h2
      · exact Or.inl ((hrat_nn rhsQ).mp h1)
      · have hle := (ratLe_iff (ratMul rhsQ rhsQ) rQ).mp h2
        rw [hrQ_cast, ratMul_cast] at hle; exact Or.inr (by linarith)
  linarith

private theorem checkDiagZeroW_sound {dp1 dp2 q : Rat} {negMinPPi sMax : FixedIv} {boundRaw : Int}
    {negMinPPiR Q s : ℝ} (hQ : 1 < Q) (hq_cast : (q : ℝ) = Q)
    (hnp : negMinPPi.Contains negMinPPiR) (hsm : sMax.Contains (Real.sqrt (Q ^ 2 - 1)))
    (hs0 : Q - 1 ≤ s) (hs1 : s ≤ Real.sqrt (Q ^ 2 - 1))
    (h : checkDiagZeroW dp1 dp2 q negMinPPi sMax boundRaw = true) :
    negMinPPiR + (dp1 : ℝ) * s + (dp2 : ℝ) * s ^ 2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hq2m1_nn : 0 ≤ Q ^ 2 - 1 := by nlinarith
  set s0R : ℝ := Q - 1
  set s1R : ℝ := Real.sqrt (Q ^ 2 - 1)
  have hs0_le_s1 : s0R ≤ s1R := hs0.trans hs1
  have hmkRat_cast : ∀ (a : Int) (b : Nat), ((mkRat a b : Rat) : ℝ) = (a : ℝ) / (b : ℝ) := fun a b => by
    rw [Rat.mkRat_eq_div]; push_cast; rfl
  have h1_cast : ((mkRat 1 1 : Rat) : ℝ) = 1 := by rw [hmkRat_cast]; norm_num
  have h2_cast : ((mkRat 2 1 : Rat) : ℝ) = 2 := by rw [hmkRat_cast]; norm_num
  have h4_cast : ((mkRat 4 1 : Rat) : ℝ) = 4 := by rw [hmkRat_cast]; norm_num
  have hs0_cast : ((ratSub q (mkRat 1 1) : Rat) : ℝ) = s0R := by rw [ratSub_cast, hq_cast, h1_cast]
  have hq2m1_cast : ((ratSub (ratMul q q) (mkRat 1 1) : Rat) : ℝ) = Q ^ 2 - 1 := by
    rw [ratSub_cast, ratMul_cast, hq_cast, h1_cast]; ring
  have hrat_nn : ∀ a : Rat, (0 : Int) ≤ a.num ↔ (0 : ℝ) ≤ (a : ℝ) := fun a => by
    rw [Rat.cast_def]
    have hden : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr a.den_pos
    constructor
    · intro ha; exact div_nonneg (by exact_mod_cast ha) hden.le
    · intro ha; have hm := mul_nonneg ha hden.le; rw [div_mul_cancel₀ _ hden.ne'] at hm; exact_mod_cast hm
  unfold checkDiagZeroW at h
  set s0 := ratSub q (mkRat 1 1)
  set q2m1 := ratSub (ratMul q q) (mkRat 1 1)
  set v0 := FixedIv.add negMinPPi (FixedIv.ofRat (ratAdd (ratMul dp1 s0) (ratMul dp2 (ratMul s0 s0))))
  have hv0_bound : v0.hi ≤ boundRaw → negMinPPiR + (dp1 : ℝ) * s0R + (dp2 : ℝ) * s0R ^ 2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
    intro hv0
    have hc := add_contains hnp (ofRat_contains (ratAdd (ratMul dp1 s0) (ratMul dp2 (ratMul s0 s0))))
    have hval : negMinPPiR + ((ratAdd (ratMul dp1 s0) (ratMul dp2 (ratMul s0 s0)) : Rat) : ℝ) =
        negMinPPiR + (dp1 : ℝ) * s0R + (dp2 : ℝ) * s0R ^ 2 := by
      rw [ratAdd_cast, ratMul_cast, ratMul_cast, ratMul_cast, hs0_cast]; ring
    rw [← hval]; exact hc.2.trans (div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hv0) S_pos_real.le)
  have hv1_bound : checkDiagV1Ok dp1 dp2 q2m1 negMinPPi.hi boundRaw = true →
      negMinPPiR + (dp1 : ℝ) * s1R + (dp2 : ℝ) * s1R ^ 2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
    intro hv1
    have h1 := checkDiagV1Ok_sound hq2m1_cast hq2m1_nn hnp.2 hv1
    rwa [Real.sq_sqrt hq2m1_nn]
  by_cases hdp2 : 0 ≤ dp2.num
  · simp only [hdp2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    have h0 := hv0_bound h.1
    have h1 := hv1_bound h.2
    have hdp2R : 0 ≤ (dp2 : ℝ) := (hrat_nn dp2).mp hdp2
    have hconv : (dp1 : ℝ) * s + (dp2 : ℝ) * s ^ 2 ≤
        max ((dp1 : ℝ) * s0R + (dp2 : ℝ) * s0R ^ 2) ((dp1 : ℝ) * s1R + (dp2 : ℝ) * s1R ^ 2) := by
      by_cases heq : s0R = s1R
      · rw [le_antisymm (hs1.trans_eq heq.symm) hs0]; exact le_max_left _ _
      · have hpos : 0 < s1R - s0R := sub_pos.mpr (lt_of_le_of_ne hs0_le_s1 heq)
        set θ := (s - s0R) / (s1R - s0R)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
        have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have hs_eq : s = (1 - θ) * s0R + θ * s1R := by dsimp only [θ]; field_simp [hpos.ne']; ring
        have hdiff : ((1 - θ) * ((dp1 : ℝ) * s0R + (dp2 : ℝ) * s0R ^ 2) +
            θ * ((dp1 : ℝ) * s1R + (dp2 : ℝ) * s1R ^ 2)) - ((dp1 : ℝ) * s + (dp2 : ℝ) * s ^ 2) =
            (dp2 : ℝ) * θ * (1 - θ) * (s1R - s0R) ^ 2 := by rw [hs_eq]; ring
        have hnn : 0 ≤ (dp2 : ℝ) * θ * (1 - θ) * (s1R - s0R) ^ 2 := by
          have : 0 ≤ 1 - θ := by linarith
          positivity
        nlinarith [le_max_left ((dp1 : ℝ) * s0R + (dp2 : ℝ) * s0R ^ 2) ((dp1 : ℝ) * s1R + (dp2 : ℝ) * s1R ^ 2),
          le_max_right ((dp1 : ℝ) * s0R + (dp2 : ℝ) * s0R ^ 2) ((dp1 : ℝ) * s1R + (dp2 : ℝ) * s1R ^ 2)]
    rcases max_choice ((dp1 : ℝ) * s0R + (dp2 : ℝ) * s0R ^ 2) ((dp1 : ℝ) * s1R + (dp2 : ℝ) * s1R ^ 2) with hm | hm
    · rw [hm] at hconv; linarith
    · rw [hm] at hconv; linarith
  · simp only [hdp2, ↓reduceIte] at h
    have hdp2_neg : (dp2 : ℝ) < 0 := by
      by_contra hge; exact hdp2 ((hrat_nn dp2).mpr (le_of_not_gt hge))
    set vStarQ := ratDiv (ratNeg (ratMul dp1 dp1)) (ratMul (mkRat 4 1) dp2)
    set vStar := FixedIv.add negMinPPi (FixedIv.ofRat vStarQ)
    by_cases hvst : vStar.hi ≤ boundRaw
    · have hcv := boundary_diag_concave_vertex (dp1 := (dp1 : ℝ)) (dp2 := (dp2 : ℝ)) (s := s) hdp2_neg
      have hc := add_contains hnp (ofRat_contains vStarQ)
      have hden_ne : (ratMul (mkRat 4 1) dp2).num ≠ 0 := by
        intro hz
        have h1 : ((ratMul (mkRat 4 1) dp2 : Rat) : ℝ) = 0 := by rw [Rat.cast_def, hz]; simp
        rw [ratMul_cast, h4_cast] at h1; linarith
      have hcast : (vStarQ : ℝ) = -((dp1 : ℝ) ^ 2) / (4 * (dp2 : ℝ)) := by
        dsimp only [vStarQ]; rw [ratDiv_cast _ _ hden_ne, ratNeg_cast, ratMul_cast, ratMul_cast, h4_cast]; ring
      rw [hcast] at hc
      have hle := hc.2.trans (div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hvst) S_pos_real.le)
      linarith
    · simp only [hvst, ↓reduceIte] at h
      set g0 := ratAdd dp1 (ratMul (mkRat 2 1) (ratMul dp2 s0))
      by_cases hg0 : g0.num ≤ 0
      · simp only [hg0, ↓reduceIte] at h
        have h0 := hv0_bound (of_decide_eq_true h)
        have hg0R : (dp1 : ℝ) + 2 * (dp2 : ℝ) * s0R ≤ 0 := by
          have h1 : (g0 : ℝ) ≤ 0 := by
            rw [Rat.cast_def]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hg0) (by positivity)
          dsimp only [g0] at h1; rw [ratAdd_cast, ratMul_cast, ratMul_cast, h2_cast, hs0_cast] at h1; linarith
        have hq_le : (dp1 : ℝ) * s + (dp2 : ℝ) * s ^ 2 ≤ (dp1 : ℝ) * s0R + (dp2 : ℝ) * s0R ^ 2 := by
          have hd : ((dp1 : ℝ) * s + (dp2 : ℝ) * s ^ 2) - ((dp1 : ℝ) * s0R + (dp2 : ℝ) * s0R ^ 2) =
              (s - s0R) * ((dp1 : ℝ) + 2 * (dp2 : ℝ) * s0R + (dp2 : ℝ) * (s - s0R)) := by ring
          have h1 : 0 ≤ s - s0R := by linarith
          have h2 : (dp1 : ℝ) + 2 * (dp2 : ℝ) * s0R + (dp2 : ℝ) * (s - s0R) ≤ 0 := by nlinarith
          nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 h2]
        linarith
      · simp only [hg0, ↓reduceIte] at h
        set g1 := FixedIv.add (FixedIv.ofRat dp1) (mulFast (FixedIv.ofRat (ratMul (mkRat 2 1) dp2)) sMax)
        by_cases hg1 : 0 ≤ g1.lo
        · simp only [hg1, ↓reduceIte] at h
          have h1 := hv1_bound h
          have hg1C := add_contains (ofRat_contains dp1)
            (mulFast_contains (ofRat_contains (ratMul (mkRat 2 1) dp2)) hsm)
          have hg1R : 0 ≤ (dp1 : ℝ) + 2 * (dp2 : ℝ) * s1R := by
            have hge := le_trans (div_nonneg (by exact_mod_cast hg1) S_pos_real.le) hg1C.1
            rw [ratMul_cast, h2_cast] at hge; linarith
          have hq_le : (dp1 : ℝ) * s + (dp2 : ℝ) * s ^ 2 ≤ (dp1 : ℝ) * s1R + (dp2 : ℝ) * s1R ^ 2 := by
            have hd : ((dp1 : ℝ) * s1R + (dp2 : ℝ) * s1R ^ 2) - ((dp1 : ℝ) * s + (dp2 : ℝ) * s ^ 2) =
                (s1R - s) * ((dp1 : ℝ) + 2 * (dp2 : ℝ) * s1R - (dp2 : ℝ) * (s1R - s)) := by ring
            have h1' : 0 ≤ s1R - s := by linarith
            have h2' : 0 ≤ (dp1 : ℝ) + 2 * (dp2 : ℝ) * s1R - (dp2 : ℝ) * (s1R - s) := by nlinarith
            nlinarith [mul_nonneg h1' h2']
          linarith
        · simp only [hg1, ↓reduceIte] at h; cases h

theorem checkBoundaryDiag_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {boundRaw : Int}
    (h : checkBoundaryDiag sp p boundRaw = true)
    {s etaI : ℝ}
    (hs0 : (sp.qNum : ℝ) / (sp.qDen : ℝ) - 1 ≤ s)
    (hs1 : s ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
    (he0 : 0 ≤ etaI) (he1 : etaI ≤ Real.pi) :
    boundaryObj sp s s (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s)
      (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) 0 etaI ≤ (boundRaw : ℝ) / (S : ℝ) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hdiag := boundary_diag_upper sp (s := s) (b := betaOfS Q s) he0 he1
  dsimp only at hdiag
  have hQ : 1 < Q := hp.hQ
  unfold checkBoundaryDiag at h; dsimp only at h
  by_cases hw0 : ((ratAdd sp.wi sp.wj).num == 0) = true
  · simp only [hw0, ↓reduceIte] at h
    have hwSum0 : (sp.wi : ℝ) + (sp.wj : ℝ) = 0 := by
      have hnum : (ratAdd sp.wi sp.wj).num = 0 := beq_iff_eq.mp hw0
      have h1 : ((ratAdd sp.wi sp.wj : Rat) : ℝ) = 0 := by rw [Rat.cast_def, hnum]; simp
      rwa [ratAdd_cast] at h1
    rw [hwSum0, zero_mul, add_zero] at hdiag
    have hq_cast : ((mkRat sp.qNum sp.qDen.toNat : Rat) : ℝ) = Q := by
      have hcast : ((sp.qDen.toNat : Nat) : Int) = sp.qDen := Int.toNat_of_nonneg hp.qDen_pos.le
      rw [Rat.mkRat_eq_div]; push_cast
      rw [show ((sp.qDen.toNat : Nat) : ℝ) = (sp.qDen : ℝ) by exact_mod_cast hcast]
    have hs0' : Q - 1 ≤ s := hs0
    have hs1' : s ≤ Real.sqrt (Q ^ 2 - 1) := hs1
    have hres := checkDiagZeroW_sound hQ hq_cast hp.cNegMinPPi hp.cSMax hs0' hs1' h
    rw [ratSub_cast, ratSub_cast] at hres
    linarith [hdiag, hres]
  · rw [Bool.eq_false_iff.mpr hw0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨x, hxI, hsx, hbx⟩ := exists_x_of_s hQ hs0 hs1
    set diagF : ℝ → ℝ := fun t =>
      -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi +
      (((sp.p1i : ℝ) - (sp.p1j : ℝ)) * sOfX Q t + ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q t ^ 2) +
      ((sp.wi : ℝ) + (sp.wj : ℝ)) * (betaOfX Q t - alphaMax Q)
    have hdiag_eq : -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi +
        ((sp.p1i : ℝ) - (sp.p1j : ℝ)) * s + ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * s ^ 2 +
        ((sp.wi : ℝ) + (sp.wj : ℝ)) * (betaOfS Q s - alphaMax Q) = diagF x := by
      dsimp only [diagF]; rw [hsx, hbx]; ring
    have hall := worklist1Aux_sound
      (BoxOk := fun b : Box1 => ∀ t, b.Contains t → 0 ≤ t → t ≤ xMax Q → diagF t ≤ (boundRaw : ℝ) / (S : ℝ))
      (fun b hok t ht ht0 ht1 => by
        unfold boundaryDiagStep at hok; dsimp only at hok
        have hord : b.x.lo ≤ b.x.hi := by
          have h1 := (contains_iff_mul b.x t).mp ht; exact_mod_cast (h1.1.trans h1.2)
        simp only [not_lt.mpr hord, ↓reduceIte] at hok
        cases he : evalSBetaIvFast p b.x with
        | none => simp [he] at hok
        | some bx =>
          simp only [he] at hok
          have hbc := evalSBetaIvFast_sound hp he ht
          have hdp1C := sub_contains hp.cp1i hp.cp1j
          have hdp2C := sub_contains hp.cp2i hp.cp2j
          have hwSumC := add_contains hp.cwi hp.cwj
          set dp1 := FixedIv.sub p.p1i p.p1j
          set dp2 := FixedIv.sub p.p2i p.p2j
          set wSum := FixedIv.add p.wi p.wj
          set sCl : FixedIv := ⟨bx.s.lo, min bx.s.hi p.sMax.hi⟩
          by_cases hnat : (FixedIv.add (FixedIv.add p.negMinPPi (quadRangeFast dp2 dp1 sCl))
              (mulFast wSum (FixedIv.sub bx.beta p.alpha))).hi ≤ boundRaw
          · have hs_le_sMax : sOfX Q t ≤ Real.sqrt (Q ^ 2 - 1) := by
              have h1 := sOfX_mono_Icc hQ ht0 ht1 (Real.arccos_le_pi _)
              have h2 : sOfX Q (xMax Q) = Real.sqrt (Q ^ 2 - 1) := (n30_corner_2alpha_eq sp hQ).1
              linarith
            have hsClC : sCl.Contains (sOfX Q t) :=
              ⟨hbc.2.2.1.1, by
                dsimp only [sCl]; rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
                exact le_min hbc.2.2.1.2 (hs_le_sMax.trans hp.cSMax.2)⟩
            have hqC : (quadRangeFast dp2 dp1 sCl).Contains
                (((sp.p1i : ℝ) - (sp.p1j : ℝ)) * sOfX Q t + ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q t ^ 2) := by
              have hq := quadRangeFast_contains hdp2C hdp1C hsClC; convert hq using 1; ring
            have htot := add_contains (add_contains hp.cNegMinPPi hqC)
              (mulFast_contains hwSumC (sub_contains hbc.2.2.2.1 hp.cAlpha))
            exact htot.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hnat) S_pos_real.le)
          · simp only [hnat, ↓reduceIte] at hok
            set gS := FixedIv.add dp1 (mulFast (FixedIv.scaleInt 2 dp2) bx.s)
            set gx := FixedIv.add (mulFast gS bx.dsdx) (mulFast wSum bx.dbdx)
            set ax := mvtAnchor b.x gx
            set rx := mvtRem b.x gx ax
            cases hpt : evalSBetaPt p ax with
            | none => simp [hpt] at hok
            | some pt =>
              simp only [hpt] at hok
              have hok_sum : (FixedIv.add (FixedIv.add p.negMinPPi (quadRangeFast dp2 dp1 pt.s))
                  (mulFast wSum (FixedIv.sub pt.beta p.alpha))).hi + rx ≤ boundRaw :=
                ite_ok_of_else_ne (by split_ifs <;> intro h <;> cases h) hok
              have hax := mvtAnchor_mem (g := gx) hord
              have hax_in : b.Contains ((ax : ℝ) / (S : ℝ)) :=
                ⟨div_le_div_of_nonneg_right (by exact_mod_cast hax.1) S_pos_real.le,
                 div_le_div_of_nonneg_right (by exact_mod_cast hax.2) S_pos_real.le⟩
              have hax_dom := evalSBetaIvFast_sound hp he hax_in
              have hax0 : 0 ≤ ax := by
                have h0 : (0 : ℝ) ≤ (ax : ℝ) := by linarith [(le_div_iff₀ S_pos_real).mp hax_dom.1]
                exact_mod_cast h0
              have hax1 : ax ≤ piLo := by
                have hbx_hi : b.x.hi ≤ piLo := by
                  unfold evalSBetaIvFast at he
                  by_contra hgt
                  have : (b.x.hi < b.x.lo || b.x.lo < 0 || piLo < b.x.hi) = true := by simp [lt_of_not_ge hgt]
                  simp [this] at he
                exact hax.2.trans hbx_hi
              have hptC := evalSBetaPt_sound hp hax0 hax1 hpt
              have hqPt : (quadRangeFast dp2 dp1 pt.s).Contains
                  (((sp.p1i : ℝ) - (sp.p1j : ℝ)) * sOfX Q ((ax : ℝ) / (S : ℝ)) +
                    ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q ((ax : ℝ) / (S : ℝ)) ^ 2) := by
                have hq := quadRangeFast_contains hdp2C hdp1C hptC.2.2.1; convert hq using 1; ring
              have hvaC : (FixedIv.add (FixedIv.add p.negMinPPi (quadRangeFast dp2 dp1 pt.s))
                  (mulFast wSum (FixedIv.sub pt.beta p.alpha))).Contains (diagF ((ax : ℝ) / (S : ℝ))) :=
                add_contains (add_contains hp.cNegMinPPi hqPt)
                  (mulFast_contains hwSumC (sub_contains hptC.2.2.2 hp.cAlpha))
              have hderiv : ∀ u, HasDerivAt diagF
                  ((((sp.p1i : ℝ) - (sp.p1j : ℝ)) + 2 * ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q u) *
                    (Q * Real.sin u / sOfX Q u) +
                   ((sp.wi : ℝ) + (sp.wj : ℝ)) * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)) u := by
                intro u
                have hs_d := hasDerivAt_sOfX (Q := Q) (x := u) hQ
                have hb_d := hasDerivAt_betaOfX (Q := Q) (x := u) hQ
                have h1 := ((hasDerivAt_const u (-(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi)).add
                  ((hs_d.const_mul ((sp.p1i : ℝ) - (sp.p1j : ℝ))).add
                    ((hs_d.pow 2).const_mul ((sp.p2i : ℝ) - (sp.p2j : ℝ))))).add
                  ((hb_d.sub_const (alphaMax Q)).const_mul ((sp.wi : ℝ) + (sp.wj : ℝ)))
                exact h1.congr_deriv (by ring)
              have hmvt := directed_mvt_1d (f := diagF)
                (lo := (b.x.lo : ℝ) / (S : ℝ)) (hi := (b.x.hi : ℝ) / (S : ℝ))
                (a := (ax : ℝ) / (S : ℝ)) (x := t)
                (gLo := (gx.lo : ℝ) / (S : ℝ)) (gHi := (gx.hi : ℝ) / (S : ℝ))
                hax_in.1 hax_in.2 ht.1 ht.2 (fun u _ => hderiv u)
                (fun u hu => by
                  have hbu := evalSBetaIvFast_sound hp he hu
                  exact add_contains
                    (mulFast_contains (add_contains hdp1C
                      (mulFast_contains (by simpa using scaleInt_contains 2 hdp2C) hbu.2.2.1)) hbu.2.2.2.2.1)
                    (mulFast_contains hwSumC hbu.2.2.2.2.2))
              have hrb := mvtRem_bounds_mul (g := gx) hax
              have hsumR : ((FixedIv.add (FixedIv.add p.negMinPPi (quadRangeFast dp2 dp1 pt.s))
                  (mulFast wSum (FixedIv.sub pt.beta p.alpha))).hi : ℝ) / (S : ℝ) +
                  (rx : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
                rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hok_sum) S_pos_real.le
              linarith [hvaC.2])
      (fun b _ b' hsp hok' => by rw [← boundaryDiagStep_split_box p boundRaw b hsp]; exact hok')
      (fun b h1 h2 t ht ht0 ht1 => (split_cover ht).elim (fun hl => h1 t hl ht0 ht1) (fun hr => h2 t hr ht0 ht1))
      512 [(32, ⟨⟨0, p.dMax.hi⟩⟩)] h
    have hroot : (Box1.mk ⟨0, p.dMax.hi⟩).Contains x := ⟨by simpa using hxI.1, hxI.2.trans hp.cDMax.2⟩
    have hfx := hall (32, ⟨⟨0, p.dMax.hi⟩⟩) (by simp) x hroot hxI.1 hxI.2
    linarith [hdiag, hdiag_eq]

def diagEtaClampIv (p : FastBoundaryIv) (bx by_ : FixedIv) (sLo zHi : Int) : Option FixedIv :=
  if !(p.enforceLo && 0 < zHi && zHi < piLo && 0 < sLo) then none
  else
    let xHull := FixedIv.hull bx by_
    match evalSBetaIvFast p xHull with
    | none => none
    | some bh =>
      if !(0 < bh.dbdx.lo) then none
      else
        let sc := sincLo zHi
        if sc ≤ 0 then none
        else
          let den1 := mulFast (mulFast bh.dbdx (FixedIv.point sLo)) (FixedIv.point sc)
          let (sh, ch) := sinCosPtFast (cdivPos zHi 2)
          if !(0 < ch.lo) then none
          else
            match FixedIv.div (FixedIv.point bh.dsdx.hi) den1, FixedIv.div sh ch with
            | some k1, some k2 =>
              let kHi := (FixedIv.add k1 k2).hi
              let atK := atanPtRawFast kHi
              let lo := max 0 (halfPiLo - atK.hi)
              let hi := min piHi (halfPiHi + atK.hi)
              some ⟨lo, hi⟩
            | _, _ => none

theorem diagEtaClampIv_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {bx by_ cl : FixedIv} {sLo zHi : Int}
    (hcl : diagEtaClampIv p bx by_ sLo zHi = some cl)
    {xi xj d : ℝ} (hxi : bx.Contains xi) (hxj : by_.Contains xj)
    (hd0 : 0 ≤ d) (hdHi : d ≤ (zHi : ℝ) / (S : ℝ))
    (hsLo : (sLo : ℝ) / (S : ℝ) ≤ sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
    (henf : sp.enforceLo = true → |betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi -
      betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj| ≤ d)
    (hr2 : 0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) :
    cl.Contains (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  unfold diagEtaClampIv at hcl
  by_cases hgate : (p.enforceLo && 0 < zHi && zHi < piLo && 0 < sLo) = true
  · simp only [hgate, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
    rcases hgate with ⟨⟨⟨henfP, hzpos⟩, hzpi⟩, hspos⟩
    have hz_lt_pi : (zHi : ℝ) / (S : ℝ) < Real.pi :=
      lt_of_lt_of_le (div_lt_div_of_pos_right (by exact_mod_cast hzpi) S_pos_real) FixedIv.pi_contains.1
    cases hbh : evalSBetaIvFast p (FixedIv.hull bx by_) with
    | none => simp [hbh] at hcl
    | some bh =>
      simp only [hbh] at hcl
      by_cases hdb : (0 < bh.dbdx.lo)
      · simp only [hdb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcl
        by_cases hsc : sincLo zHi ≤ 0
        · simp [hsc] at hcl
        · simp only [hsc, ↓reduceIte] at hcl
          have hscPt := sinCosPtFast_contains (cdivPos zHi 2)
          rcases hscEq : sinCosPtFast (cdivPos zHi 2) with ⟨sh, ch⟩
          rw [hscEq] at hcl hscPt; dsimp only at hcl hscPt
          by_cases hch : 0 < ch.lo
          · simp only [hch, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcl
            cases hk1 : FixedIv.div (FixedIv.point bh.dsdx.hi)
                (mulFast (mulFast bh.dbdx (FixedIv.point sLo)) (FixedIv.point (sincLo zHi))) with
            | none => simp [hk1] at hcl
            | some k1 =>
              cases hk2 : FixedIv.div sh ch with
              | none => simp [hk1, hk2] at hcl
              | some k2 =>
                simp only [hk1, hk2, Option.some.injEq] at hcl; subst hcl
                set hLo : ℝ := ((FixedIv.hull bx by_).lo : ℝ) / (S : ℝ)
                set hHi : ℝ := ((FixedIv.hull bx by_).hi : ℝ) / (S : ℝ)
                have hxi_h : xi ∈ Set.Icc hLo hHi := FixedIv.hull_contains_left hxi
                have hxj_h : xj ∈ Set.Icc hLo hHi := FixedIv.hull_contains_right hxj
                have hbh_all := fun t (ht : t ∈ Set.Icc hLo hHi) => evalSBetaIvFast_sound hp hbh ht
                have hhLo : 0 ≤ hLo := (hbh_all xi hxi_h).1 |> fun _ => by
                  have h0 := (evalSBetaIvFast_sound hp hbh ⟨le_rfl, hxi_h.1.trans hxi_h.2⟩).1; exact h0
                have hhHi : hHi ≤ Real.pi :=
                  (evalSBetaIvFast_sound hp hbh ⟨hxi_h.1.trans hxi_h.2, le_rfl⟩).2.1
                have hb'pos : 0 < (bh.dbdx.lo : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hdb) S_pos_real
                have hcl_r := diag_eta_clamp_sound hp.hQ hhLo hhHi hxi_h hxj_h hd0 (hdHi.trans_lt hz_lt_pi)
                  (henf (hp.enf_eq ▸ henfP)) hr2 hb'pos
                  (fun t ht => (hbh_all t ht).2.2.2.2.1.2) (fun t ht => (hbh_all t ht).2.2.2.2.2.1)
                -- Bound `s'Hi / (b'Lo * sj * sincReal d) + tan(d/2) ≤ kHi / S`
                have hsc_pos : 0 < (sincLo zHi : ℝ) / (S : ℝ) :=
                  div_pos (by exact_mod_cast (lt_of_not_ge hsc)) S_pos_real
                have hsLo_pos : 0 < (sLo : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hspos) S_pos_real
                have hsc_le : (sincLo zHi : ℝ) / (S : ℝ) ≤ sincReal d :=
                  sincLo_sound hd0 (hdHi.trans_lt hz_lt_pi).le hdHi
                have hden_le : (bh.dbdx.lo : ℝ) / (S : ℝ) * ((sLo : ℝ) / (S : ℝ)) * ((sincLo zHi : ℝ) / (S : ℝ)) ≤
                    (bh.dbdx.lo : ℝ) / (S : ℝ) * sOfX Q xj * sincReal d := by
                  have h1 : (bh.dbdx.lo : ℝ) / (S : ℝ) * ((sLo : ℝ) / (S : ℝ)) ≤ (bh.dbdx.lo : ℝ) / (S : ℝ) * sOfX Q xj :=
                    mul_le_mul_of_nonneg_left hsLo hb'pos.le
                  exact mul_le_mul h1 hsc_le hsc_pos.le (mul_nonneg hb'pos.le (sOfX_pos hp.hQ).le)
                have hs'Hi_nn : 0 ≤ (bh.dsdx.hi : ℝ) / (S : ℝ) := by
                  have hsx_nn : 0 ≤ Q * Real.sin xi / sOfX Q xi :=
                    div_nonneg (mul_nonneg (by linarith [hp.hQ]) (Real.sin_nonneg_of_nonneg_of_le_pi (hbh_all xi hxi_h).1 (hbh_all xi hxi_h).2.1))
                      (sOfX_pos hp.hQ).le
                  exact hsx_nn.trans (hbh_all xi hxi_h).2.2.2.2.1.2
                have hk1_c := (div_contains hk1 (point_contains bh.dsdx.hi)
                  (mulFast_contains (mulFast_contains ⟨le_rfl, (div_le_div_of_nonneg_right
                    (by exact_mod_cast (show bh.dbdx.lo ≤ bh.dbdx.hi by
                      have h := (hbh_all xi hxi_h).2.2.2.2.2
                      exact_mod_cast (div_le_div_iff_of_pos_right S_pos_real).mp (h.1.trans h.2))) S_pos_real.le)⟩
                    (point_contains sLo)) (point_contains (sincLo zHi)))).1
                have hk1_ge : (bh.dsdx.hi : ℝ) / (S : ℝ) / ((bh.dbdx.lo : ℝ) / (S : ℝ) * sOfX Q xj * sincReal d) ≤
                    (k1.hi : ℝ) / (S : ℝ) :=
                  (div_le_div_of_nonneg_left hs'Hi_nn (by positivity) hden_le).trans hk1_c.2
                have hd2_le : d / 2 ≤ (cdivPos zHi 2 : ℝ) / (S : ℝ) := by
                  have h1 : d / 2 ≤ (zHi : ℝ) / 2 / (S : ℝ) := by
                    have := div_le_div_of_nonneg_right hdHi (by norm_num : (0 : ℝ) ≤ 2)
                    have hcomm : (zHi : ℝ) / (S : ℝ) / 2 = (zHi : ℝ) / 2 / (S : ℝ) := by ring
                    linarith
                  exact h1.trans (div_le_div_of_nonneg_right (by simpa using real_le_cdivPos zHi 2 (by norm_num)) S_pos_real.le)
                have hcz_pos : 0 < Real.cos ((cdivPos zHi 2 : ℝ) / (S : ℝ)) :=
                  lt_of_lt_of_le (div_pos (by exact_mod_cast hch) S_pos_real) hscPt.2.1
                have hcz_lt : (cdivPos zHi 2 : ℝ) / (S : ℝ) < Real.pi / 2 := by
                  have hle_pi : (cdivPos zHi 2 : ℝ) / (S : ℝ) ≤ Real.pi := by
                    have h1 : cdivPos zHi 2 ≤ piLo := by
                      have : zHi ≤ piLo := hzpi.le
                      unfold cdivPos; omega
                    exact (div_le_div_of_nonneg_right (by exact_mod_cast h1) S_pos_real.le).trans FixedIv.pi_contains.1
                  by_contra hge
                  have hcos_np : Real.cos ((cdivPos zHi 2 : ℝ) / (S : ℝ)) ≤ 0 :=
                    Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hge) (hle_pi.trans (by linarith [Real.pi_pos]))
                  linarith
                have htan_le : Real.sin (d / 2) / Real.cos (d / 2) ≤
                    Real.sin ((cdivPos zHi 2 : ℝ) / (S : ℝ)) / Real.cos ((cdivPos zHi 2 : ℝ) / (S : ℝ)) := by
                  have hcd_pos : 0 < Real.cos (d / 2) :=
                    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd2_le.trans_lt hcz_lt⟩
                  rw [div_le_div_iff₀ hcd_pos hcz_pos]
                  have hs_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hcz_lt.le hd2_le
                  have hc_le := Real.antitoneOn_cos ⟨by linarith, hd2_le.trans (hcz_lt.le.trans (by linarith [Real.pi_pos]))⟩
                    ⟨by linarith, hcz_lt.le.trans (by linarith [Real.pi_pos])⟩ hd2_le
                  have hsd_nn : 0 ≤ Real.sin (d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
                  nlinarith
                have hk2_c := (div_contains hk2 hscPt.1 hscPt.2).1
                have hsum_le : |dxI (sOfX Q xi) (sOfX Q xj) d / dyI (sOfX Q xj) d| ≤
                    ((FixedIv.add k1 k2).hi : ℝ) / (S : ℝ) := by
                  have ha := (add_contains hk1_c hk2_c).2
                  have hadd : (k1.hi : ℝ) / (S : ℝ) + (k2.hi : ℝ) / (S : ℝ) = ((FixedIv.add k1 k2).hi : ℝ) / (S : ℝ) := by
                    unfold FixedIv.add; push_cast; rw [add_div]
                  linarith [hcl_r.2.2, hk1_ge, htan_le, hk2_c.2]
                have hatK := atanPtRawFast_contains (FixedIv.add k1 k2).hi
                have hat_abs : |Real.arctan (dxI (sOfX Q xi) (sOfX Q xj) d / dyI (sOfX Q xj) d)| ≤
                    ((atanPtRawFast (FixedIv.add k1 k2).hi).hi : ℝ) / (S : ℝ) := by
                  rw [abs_le]
                  have h1 := arctan_le_arctan (abs_le.mp hsum_le).2
                  have h2 := arctan_le_arctan (abs_le.mp hsum_le).1
                  rw [Real.arctan_neg] at h2
                  exact ⟨by linarith [hatK.2], h1.trans hatK.2⟩
                have hhp : (halfPiLo : ℝ) / (S : ℝ) ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ (halfPiHi : ℝ) / (S : ℝ) :=
                  FixedIv.halfPi_contains
                have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
                dsimp only [Q] at hat_abs
                constructor
                · rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
                  refine max_le (by unfold geomEtaI; simpa using Real.arccos_nonneg _) ?_
                  rw [hcl_r.2.1]; push_cast; rw [sub_div]; linarith [hhp.1, (abs_le.mp hat_abs).2]
                · rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
                  refine le_min ((Real.arccos_le_pi _).trans hpi) ?_
                  rw [hcl_r.2.1]; push_cast; rw [add_div]; linarith [hhp.2, (abs_le.mp hat_abs).1]
          · simp [hch] at hcl
      · simp [hdb] at hcl
  · rw [Bool.eq_false_iff.mpr hgate] at hcl; simp at hcl

def computeDLenBounds (p : FastBoundaryIv) (bi bj : SBetaIvFast) :
    Option (Int × Int × FixedIv × Bool) :=
  let dsMin : Int := max 0 (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi))
  let remHi := p.lMaxSq.hi - (sqFast (FixedIv.point dsMin)).lo
  if remHi < 0 then none
  else
    let twoSiSj := FixedIv.scaleInt 2 (mulFast bi.s bj.s)
    let numCos := FixedIv.sub (FixedIv.add (sqFast bi.s) (sqFast bj.s)) p.lMaxSq
    match FixedIv.div numCos twoSiSj with
    | none => some (0, piHi, ⟨-S, S⟩, false)
    | some cIv =>
      if S < cIv.lo then none
      else if cIv.hi ≤ -S then some (piHi, piHi, cIv, false)
      else
        let cCl := clampUnitFast cIv
        match acosFast cCl with
        | none => some (0, piHi, cIv, false)
        | some dLenIv =>
          let smoothActive := (-S < cIv.lo) && (cIv.hi < S)
          some (dLenIv.lo, dLenIv.hi, cIv, smoothActive)

theorem computeDLenBounds_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {bi bj : SBetaIvFast}
    {si sj d : ℝ} (hsi0 : 0 < si) (hsj0 : 0 < sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hsi : bi.s.Contains si) (hsj : bj.s.Contains sj)
    (hlmax : chordSq si sj d ≤ (sp.lMaxSq : ℝ)) :
    match computeDLenBounds p bi bj with
    | none => False
    | some (dlLo, dlHi, cIv, smooth) =>
      d ≤ (dlHi : ℝ) / (S : ℝ) ∧
      (smooth = true →
        let c := (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj);
        -1 < c ∧ c < 1 ∧ cIv.Contains c ∧
        (FixedIv.mk dlLo dlHi).Contains (Real.arccos c) ∧ d ≤ Real.arccos c) := by
  have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
  set dsMin : Int := max 0 (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi))
  have hdsMin_nn : 0 ≤ (dsMin : ℝ) / (S : ℝ) := by
    dsimp only [dsMin]; rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le, Int.cast_zero, zero_div]
    exact le_max_left _ _
  have hdsMin_le : (dsMin : ℝ) / (S : ℝ) ≤ |si - sj| := by
    dsimp only [dsMin]; rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
    refine max_le (by rw [Int.cast_zero, zero_div]; exact abs_nonneg _) ?_
    rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
    refine max_le ?_ ?_
    · push_cast; rw [sub_div]; exact (by linarith [hsi.1, hsj.2] : _ ≤ si - sj).trans (le_abs_self _)
    · push_cast; rw [sub_div]; exact (by linarith [hsj.1, hsi.2] : _ ≤ -(si - sj)).trans (neg_le_abs _)
  have hds_sq : ((sqFast (FixedIv.point dsMin)).lo : ℝ) / (S : ℝ) ≤ (si - sj) ^ 2 := by
    have hsq := (sqFast_contains (point_contains dsMin)).1
    have hle : ((dsMin : ℝ) / (S : ℝ)) ^ 2 ≤ (si - sj) ^ 2 := by
      rw [← sq_abs (si - sj)]; exact pow_le_pow_left₀ hdsMin_nn hdsMin_le 2
    exact hsq.trans hle
  have hcs_ge : (si - sj) ^ 2 ≤ chordSq si sj d := by
    unfold chordSq; have : 0 ≤ 4 * si * sj * Real.sin (d / 2) ^ 2 := by positivity
    linarith
  have hrem_nn : 0 ≤ p.lMaxSq.hi - (sqFast (FixedIv.point dsMin)).lo := by
    have h1 : ((sqFast (FixedIv.point dsMin)).lo : ℝ) / (S : ℝ) ≤ (p.lMaxSq.hi : ℝ) / (S : ℝ) :=
      hds_sq.trans (hcs_ge.trans (hlmax.trans hp.cLMaxSq.2))
    have h2 : ((sqFast (FixedIv.point dsMin)).lo : ℝ) ≤ (p.lMaxSq.hi : ℝ) :=
      (div_le_div_iff_of_pos_right S_pos_real).mp h1
    have h3 : (sqFast (FixedIv.point dsMin)).lo ≤ p.lMaxSq.hi := by exact_mod_cast h2
    omega
  unfold computeDLenBounds; dsimp only
  dsimp only [dsMin] at hrem_nn
  simp only [not_lt.mpr hrem_nn, ↓reduceIte]
  set c : ℝ := (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj)
  have hcos_ge : c ≤ Real.cos d := by
    rw [chordSq_eq_cos] at hlmax
    dsimp only [c]; rw [div_le_iff₀ (by positivity)]; linarith
  cases hdiv : FixedIv.div (FixedIv.sub (FixedIv.add (sqFast bi.s) (sqFast bj.s)) p.lMaxSq)
      (FixedIv.scaleInt 2 (mulFast bi.s bj.s)) with
  | none => exact ⟨hd1.trans hpi, fun h => by cases h⟩
  | some cIv =>
    have hcIv : cIv.Contains c := by
      have hnum := sub_contains (add_contains (sqFast_contains hsi) (sqFast_contains hsj)) hp.cLMaxSq
      have hden : (FixedIv.scaleInt 2 (mulFast bi.s bj.s)).Contains (2 * si * sj) := by
        simpa [mul_assoc] using scaleInt_contains 2 (mulFast_contains hsi hsj)
      exact (div_contains hdiv hnum hden).1
    have hc_le_one : c ≤ 1 := hcos_ge.trans (Real.cos_le_one d)
    have hS_not_lt : ¬(S < cIv.lo) := by
      intro hlt
      have : (1 : ℝ) < (cIv.lo : ℝ) / (S : ℝ) := by
        rw [lt_div_iff₀ S_pos_real, one_mul]; exact_mod_cast hlt
      linarith [hcIv.1]
    simp only [hS_not_lt, ↓reduceIte]
    by_cases hneg1 : cIv.hi ≤ -S
    · simp only [hneg1, ↓reduceIte]
      exact ⟨hd1.trans hpi, fun h => by cases h⟩
    · simp only [hneg1, ↓reduceIte]
      cases hac : acosFast (clampUnitFast cIv) with
      | none => exact ⟨hd1.trans hpi, fun h => by cases h⟩
      | some dLenIv =>
        have hcCl : (clampUnitFast cIv).Contains (max (-1) (min 1 c)) := by
          by_cases hcm1 : -1 ≤ c
          · rw [min_eq_right hc_le_one, max_eq_right hcm1]
            exact clampUnitFast_contains hcIv hcm1 hc_le_one
          · have hlt : c < -1 := lt_of_not_ge hcm1
            rw [min_eq_right hc_le_one, max_eq_left hlt.le]
            constructor
            · unfold clampUnitFast; simp [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le, neg_div, div_self S_ne_zero_real]
              have : (cIv.lo : ℝ) / (S : ℝ) ≤ -1 := hcIv.1.trans hlt.le
              linarith
            · unfold clampUnitFast; simp [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le, div_self S_ne_zero_real]
              have hgt : -S < cIv.hi := lt_of_not_ge hneg1
              have : (-1 : ℝ) < (cIv.hi : ℝ) / (S : ℝ) := by
                rw [lt_div_iff₀ S_pos_real]; exact_mod_cast (by linarith : (-S : Int) < cIv.hi)
              linarith
        have hdl := acosFast_contains hcCl hac
        have hd_le_ac : d ≤ Real.arccos (max (-1) (min 1 c)) := by
          rw [← Real.arccos_cos hd0 hd1]
          exact Real.arccos_le_arccos (max_le (Real.neg_one_le_cos d) ((min_le_right _ _).trans hcos_ge))
        refine ⟨hd_le_ac.trans hdl.2, fun hsm => ?_⟩
        rcases Bool.and_eq_true_iff.mp hsm with ⟨hlo, hhi⟩
        have hc1 : -1 < c := by
          have : (-1 : ℝ) < (cIv.lo : ℝ) / (S : ℝ) := by
            rw [lt_div_iff₀ S_pos_real]; exact_mod_cast (by linarith [of_decide_eq_true hlo] : (-S : Int) < cIv.lo)
          exact this.trans_le hcIv.1
        have hc2 : c < 1 := by
          have : (cIv.hi : ℝ) / (S : ℝ) < 1 := by
            rw [div_lt_iff₀ S_pos_real, one_mul]; exact_mod_cast (of_decide_eq_true hhi)
          exact hcIv.2.trans_lt this
        have hmax_eq : max (-1) (min 1 c) = c := by rw [min_eq_right hc2.le, max_eq_right hc1.le]
        rw [hmax_eq] at hdl hd_le_ac
        exact ⟨hc1, hc2, hcIv, hdl, hd_le_ac⟩

/-- 128-bit linear-combination enclosure for the N=30 `(D_max, D_max, 2α)` corner. -/
def n30Corner2AlphaCalc (cRat cAlpha cPi cSqrt : Rat) : FixedIv :=
  let lo0 := fdivPos (cRat.num * S2) (Int.ofNat cRat.den)
  let hi0 := cdivPos (cRat.num * S2) (Int.ofNat cRat.den)
  let (lo1, hi1) := mulRat128 cAlpha n30AlphaLo128 n30AlphaHi128
  let (lo2, hi2) := mulRat128 cPi piLo128 piHi128
  let (lo3, hi3) := mulRat128 cSqrt n30SMaxLo128 n30SMaxHi128
  ⟨fdivS (lo0 + lo1 + lo2 + lo3), cdivS (hi0 + hi1 + hi2 + hi3)⟩

private theorem n30Corner2AlphaCalc_sound (cRat cAlpha cPi cSqrt : Rat)
    {Q : ℝ} (hQ_eq : Q = (1000000000 : ℝ) / 218039432) :
    (n30Corner2AlphaCalc cRat cAlpha cPi cSqrt).Contains
      ((cRat : ℝ) + (cAlpha : ℝ) * alphaMax Q + (cPi : ℝ) * Real.pi +
        (cSqrt : ℝ) * Real.sqrt (Q ^ 2 - 1)) := by
  have h0 : (fdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) / (S2 : ℝ) ≤ (cRat : ℝ) ∧
      (cRat : ℝ) ≤ (cdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) / (S2 : ℝ) := by
    have hden : (0 : Int) < Int.ofNat cRat.den := by
      rw [Int.ofNat_eq_natCast]; exact Int.natCast_pos.mpr cRat.den_pos
    have hdenR : (0 : ℝ) < (cRat.den : ℝ) := Nat.cast_pos.mpr cRat.den_pos
    have h1 := fdivPos_le_real (cRat.num * S2) (Int.ofNat cRat.den) hden
    have h2 := real_le_cdivPos (cRat.num * S2) (Int.ofNat cRat.den) hden
    have hcast : ((cRat.num * S2 : Int) : ℝ) / ((Int.ofNat cRat.den : Int) : ℝ) / (S2 : ℝ) = (cRat : ℝ) := by
      rw [Rat.cast_def, Int.ofNat_eq_natCast]; push_cast; field_simp [S2_pos_real.ne', hdenR.ne']
    exact ⟨(div_le_div_of_nonneg_right h1 S2_pos_real.le).trans_eq hcast,
      hcast.symm.trans_le (div_le_div_of_nonneg_right h2 S2_pos_real.le)⟩
  have halB : (n30AlphaLo128 : ℝ) ≤ alphaMax Q * (S2 : ℝ) ∧ alphaMax Q * (S2 : ℝ) ≤ (n30AlphaHi128 : ℝ) := by
    have h := n30Alpha128_bounds; rw [hQ_eq]
    exact ⟨(div_le_iff₀ S2_pos_real).mp h.1, (le_div_iff₀ S2_pos_real).mp h.2⟩
  have hsmB : (n30SMaxLo128 : ℝ) ≤ Real.sqrt (Q ^ 2 - 1) * (S2 : ℝ) ∧
      Real.sqrt (Q ^ 2 - 1) * (S2 : ℝ) ≤ (n30SMaxHi128 : ℝ) := by
    have h := n30SMax128_bounds; rw [hQ_eq]
    exact ⟨(div_le_iff₀ S2_pos_real).mp h.1, (le_div_iff₀ S2_pos_real).mp h.2⟩
  have hpiB : (piLo128 : ℝ) ≤ Real.pi * (S2 : ℝ) ∧ Real.pi * (S2 : ℝ) ≤ (piHi128 : ℝ) :=
    ⟨(div_le_iff₀ S2_pos_real).mp piLo128_lt_pi.le, (le_div_iff₀ S2_pos_real).mp pi_lt_piHi128.le⟩
  have h1 := mulRat128_sound (q := cAlpha) halB
  have h2 := mulRat128_sound (q := cPi) hpiB
  have h3 := mulRat128_sound (q := cSqrt) hsmB
  have h1' : ((mulRat128 cAlpha n30AlphaLo128 n30AlphaHi128).1 : ℝ) / (S2 : ℝ) ≤ (cAlpha : ℝ) * alphaMax Q ∧
      (cAlpha : ℝ) * alphaMax Q ≤ ((mulRat128 cAlpha n30AlphaLo128 n30AlphaHi128).2 : ℝ) / (S2 : ℝ) :=
    ⟨(div_le_iff₀ S2_pos_real).mpr h1.1, (le_div_iff₀ S2_pos_real).mpr h1.2⟩
  have h2' : ((mulRat128 cPi piLo128 piHi128).1 : ℝ) / (S2 : ℝ) ≤ (cPi : ℝ) * Real.pi ∧
      (cPi : ℝ) * Real.pi ≤ ((mulRat128 cPi piLo128 piHi128).2 : ℝ) / (S2 : ℝ) :=
    ⟨(div_le_iff₀ S2_pos_real).mpr h2.1, (le_div_iff₀ S2_pos_real).mpr h2.2⟩
  have h3' : ((mulRat128 cSqrt n30SMaxLo128 n30SMaxHi128).1 : ℝ) / (S2 : ℝ) ≤ (cSqrt : ℝ) * Real.sqrt (Q ^ 2 - 1) ∧
      (cSqrt : ℝ) * Real.sqrt (Q ^ 2 - 1) ≤ ((mulRat128 cSqrt n30SMaxLo128 n30SMaxHi128).2 : ℝ) / (S2 : ℝ) :=
    ⟨(div_le_iff₀ S2_pos_real).mpr h3.1, (le_div_iff₀ S2_pos_real).mpr h3.2⟩
  have hS2_eq : (S2 : ℝ) = (S : ℝ) * (S : ℝ) := by norm_num [S, S2]
  unfold n30Corner2AlphaCalc
  set p1 := mulRat128 cAlpha n30AlphaLo128 n30AlphaHi128
  set p2 := mulRat128 cPi piLo128 piHi128
  set p3 := mulRat128 cSqrt n30SMaxLo128 n30SMaxHi128
  set sLo := fdivPos (cRat.num * S2) (Int.ofNat cRat.den) + p1.1 + p2.1 + p3.1
  set sHi := cdivPos (cRat.num * S2) (Int.ofNat cRat.den) + p1.2 + p2.2 + p3.2
  constructor
  · have hfl := fdivS_le_real sLo
    have hdiv := div_le_div_of_nonneg_right hfl S_pos_real.le
    rw [div_div, ← hS2_eq] at hdiv
    have hsum : (sLo : ℝ) / (S2 : ℝ) ≤ (cRat : ℝ) + (cAlpha : ℝ) * alphaMax Q + (cPi : ℝ) * Real.pi +
        (cSqrt : ℝ) * Real.sqrt (Q ^ 2 - 1) := by
      dsimp only [sLo]; push_cast
      linarith [h0.1, h1'.1, h2'.1, h3'.1,
        add_div (fdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) (p1.1 : ℝ) (S2 : ℝ),
        add_div ((fdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) + (p1.1 : ℝ)) (p2.1 : ℝ) (S2 : ℝ),
        add_div ((fdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) + (p1.1 : ℝ) + (p2.1 : ℝ)) (p3.1 : ℝ) (S2 : ℝ)]
    exact hdiv.trans hsum
  · have hcl := real_le_cdivS sHi
    have hdiv := div_le_div_of_nonneg_right hcl S_pos_real.le
    rw [div_div, ← hS2_eq] at hdiv
    have hsum : (cRat : ℝ) + (cAlpha : ℝ) * alphaMax Q + (cPi : ℝ) * Real.pi +
        (cSqrt : ℝ) * Real.sqrt (Q ^ 2 - 1) ≤ (sHi : ℝ) / (S2 : ℝ) := by
      dsimp only [sHi]; push_cast
      linarith [h0.2, h1'.2, h2'.2, h3'.2,
        add_div (cdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) (p1.2 : ℝ) (S2 : ℝ),
        add_div ((cdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) + (p1.2 : ℝ)) (p2.2 : ℝ) (S2 : ℝ),
        add_div ((cdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) + (p1.2 : ℝ) + (p2.2 : ℝ)) (p3.2 : ℝ) (S2 : ℝ)]
    exact hsum.trans hdiv

/-- Exact 0-ULP 128-bit evaluation of `F(D_max, D_max, 2α)` for N=30 (`cutMult = 0`). -/
def n30Corner2AlphaIv (sp : BoundarySpec) : Option FixedIv :=
  if sp.qNum == 1000000000 && sp.qDen == 218039432 && sp.cutMult == 0 then
    let q := mkRat 125000000 27254929
    let q2 := ratMul q q
    let q2m1 := ratSub q2 (mkRat 1 1)
    let ratio := ratDiv q2m1 q2
    let cRat := ratSub (ratMul (ratSub sp.p2i sp.p2j) q2m1) (ratMul sp.lx ratio)
    let pSum := ratAdd sp.pi sp.pj
    let cAlpha := ratAdd (ratMul (mkRat 2 1) sp.L) pSum
    let cPi := ratDiv (ratNeg pSum) (mkRat 2 1)
    let cSqrt := ratSub (ratSub (ratSub sp.p1i sp.p1j) (ratDiv sp.le q)) ratio
    some (n30Corner2AlphaCalc cRat cAlpha cPi cSqrt)
  else none

theorem n30Corner2AlphaIv_sound {sp : BoundarySpec} {civ : FixedIv}
    (h : n30Corner2AlphaIv sp = some civ) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let s := sOfX Q (xMax Q)
    let α := alphaMax Q
    sp.qNum = 1000000000 ∧ sp.qDen = 218039432 ∧ sp.cutMult = 0 ∧
    civ.Contains (boundaryObj sp s s α α (2 * α) (geomEtaI s s (2 * α))) := by
  unfold n30Corner2AlphaIv at h
  by_cases hcond : (sp.qNum == 1000000000 && sp.qDen == 218039432 && sp.cutMult == 0) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hqn, hqd⟩, hcm⟩
    refine ⟨hqn, hqd, hcm, ?_⟩
    set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    have hQ_eq : Q = (1000000000 : ℝ) / 218039432 := by dsimp only [Q]; rw [hqn, hqd]; norm_num
    have hQ : 1 < Q := by rw [hQ_eq]; norm_num
    have hclosed := (n30_corner_2alpha_eq sp hQ).2.2.2
    rw [hclosed]
    set q := mkRat 125000000 27254929
    have hqR : (q : ℝ) = Q := by dsimp only [q]; rw [Rat.mkRat_eq_div, hQ_eq]; norm_num
    have h1_cast : ((mkRat 1 1 : Rat) : ℝ) = 1 := by rw [Rat.mkRat_eq_div]; norm_num
    have h2_cast : ((mkRat 2 1 : Rat) : ℝ) = 2 := by rw [Rat.mkRat_eq_div]; norm_num
    have hq2m1R : ((ratSub (ratMul q q) (mkRat 1 1) : Rat) : ℝ) = Q ^ 2 - 1 := by
      rw [ratSub_cast, ratMul_cast, hqR, h1_cast]; ring
    have hq2_ne : (ratMul q q).num ≠ 0 := by
      intro hz; have h1 : ((ratMul q q : Rat) : ℝ) = 0 := by rw [Rat.cast_def, hz]; simp
      rw [ratMul_cast, hqR] at h1; nlinarith
    have hratioR : ((ratDiv (ratSub (ratMul q q) (mkRat 1 1)) (ratMul q q) : Rat) : ℝ) = (Q ^ 2 - 1) / Q ^ 2 := by
      rw [ratDiv_cast _ _ hq2_ne, hq2m1R, ratMul_cast, hqR]; ring
    have hq_ne : q.num ≠ 0 := by
      intro hz; have h1 : (q : ℝ) = 0 := by rw [Rat.cast_def, hz]; simp
      linarith
    have h2_ne : (mkRat 2 1).num ≠ 0 := by
      intro hz; have h1 : ((mkRat 2 1 : Rat) : ℝ) = 0 := by rw [Rat.cast_def, hz]; simp
      linarith
    set cRat := ratSub (ratMul (ratSub sp.p2i sp.p2j) (ratSub (ratMul q q) (mkRat 1 1)))
      (ratMul sp.lx (ratDiv (ratSub (ratMul q q) (mkRat 1 1)) (ratMul q q)))
    set cAlpha := ratAdd (ratMul (mkRat 2 1) sp.L) (ratAdd sp.pi sp.pj)
    set cPi := ratDiv (ratNeg (ratAdd sp.pi sp.pj)) (mkRat 2 1)
    set cSqrt := ratSub (ratSub (ratSub sp.p1i sp.p1j) (ratDiv sp.le q))
      (ratDiv (ratSub (ratMul q q) (mkRat 1 1)) (ratMul q q))
    have hcRatR : (cRat : ℝ) = ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * (Q ^ 2 - 1) - (sp.lx : ℝ) * ((Q ^ 2 - 1) / Q ^ 2) := by
      dsimp only [cRat]; rw [ratSub_cast, ratMul_cast, ratMul_cast, ratSub_cast, hq2m1R, hratioR]
    have hcAlR : (cAlpha : ℝ) = 2 * (sp.L : ℝ) + ((sp.pi : ℝ) + (sp.pj : ℝ)) := by
      dsimp only [cAlpha]; rw [ratAdd_cast, ratMul_cast, ratAdd_cast, h2_cast]
    have hcPiR : (cPi : ℝ) = -((sp.pi : ℝ) + (sp.pj : ℝ)) / 2 := by
      dsimp only [cPi]; rw [ratDiv_cast _ _ h2_ne, ratNeg_cast, ratAdd_cast, h2_cast]
    have hcSqR : (cSqrt : ℝ) = (((sp.p1i : ℝ) - (sp.p1j : ℝ)) - (sp.le : ℝ) / Q) - (Q ^ 2 - 1) / Q ^ 2 := by
      dsimp only [cSqrt]; rw [ratSub_cast, ratSub_cast, ratSub_cast, ratDiv_cast _ _ hq_ne, hqR, hratioR]
    rw [← hcRatR, ← hcAlR, ← hcPiR, ← hcSqR]
    exact n30Corner2AlphaCalc_sound cRat cAlpha cPi cSqrt hQ_eq
  · rw [Bool.eq_false_iff.mpr hcond] at h; simp at h

/-- Case 1 of `boundaryStepBox`: 2D upper angle-surface chain-rule collapse (`δ = β_i + cutMult α + β_j`). -/
def boundaryStepCase1 (p : FastBoundaryIv) (boundRaw : Int) (b' : Box3)
    (bx by_ : FixedIv) (bi bj : SBetaIvFast) (gxi gxj gd : FixedIv) (branch : Nat) : StepRes Box3 :=
  let tgx := FixedIv.add gxi (mulFast gd bi.dbdx)
  let tgy := FixedIv.add gxj (mulFast gd bj.dbdx)
  let ax := mvtAnchor bx tgx
  let ay := mvtAnchor by_ tgy
  let rx := mvtRem bx tgx ax
  let ry := mvtRem by_ tgy ay
  match evalSBetaPt p ax, evalSBetaPt p ay with
  | some pti, some ptj =>
    let dzA : FixedIv := ⟨pti.beta.lo + p.cutTermLo + ptj.beta.lo,
                          min piLo (pti.beta.hi + p.cutTermHi + ptj.beta.hi)⟩
    match evalBoundaryAnchorIv p branch ax ay dzA with
    | some (va, r2a) =>
      if va.hi + rx + ry ≤ boundRaw then .ok
      else if 0 ≤ ax && ax ≤ p.dMax.lo && 0 ≤ ay && ay ≤ p.dMax.lo &&
              r2a.hi ≤ p.lMaxSq.lo && dzA.hi ≤ piLo && boundRaw < va.lo then .refute
      else
        let scX := (bx.hi - bx.lo) * (tgx.absMax + S)
        let scY := (by_.hi - by_.lo) * (tgy.absMax + S)
        .split (if scX ≥ scY then 0 else 1) b'
    | none => .split (if bx.hi - bx.lo ≥ by_.hi - by_.lo then 0 else 1) b'
  | _, _ => .split 0 b'

/-- Case 2 of `boundaryStepBox`: 2D upper chord-length-surface collapse (`r² = lMaxSq`). -/
def boundaryStepCase2 (p : FastBoundaryIv) (boundRaw : Int) (b' : Box3)
    (bx by_ : FixedIv) (bi bj : SBetaIvFast) (sd gxi gxj gd : FixedIv) (branch : Nat) : StepRes Box3 :=
  let si2 := sqFast bi.s
  let sj2 := sqFast bj.s
  let denI := FixedIv.scaleInt 2 (mulFast (mulFast si2 bj.s) sd)
  let denJ := FixedIv.scaleInt 2 (mulFast (mulFast sj2 bi.s) sd)
  let numI := FixedIv.neg (FixedIv.add (FixedIv.sub si2 sj2) p.lMaxSq)
  let numJ := FixedIv.neg (FixedIv.add (FixedIv.sub sj2 si2) p.lMaxSq)
  match FixedIv.div numI denI, FixedIv.div numJ denJ with
  | some ddi, some ddj =>
    let tgx := FixedIv.add gxi (mulFast (mulFast gd ddi) bi.dsdx)
    let tgy := FixedIv.add gxj (mulFast (mulFast gd ddj) bj.dsdx)
    let ax := mvtAnchor bx tgx
    let ay := mvtAnchor by_ tgy
    let rx := mvtRem bx tgx ax
    let ry := mvtRem by_ tgy ay
    match evalSBetaPt p ax, evalSBetaPt p ay with
    | some pti, some ptj =>
      let cNum := FixedIv.sub (FixedIv.add (sqFast pti.s) (sqFast ptj.s)) p.lMaxSq
      let cDen := FixedIv.scaleInt 2 (mulFast pti.s ptj.s)
      match FixedIv.div cNum cDen with
      | some cA =>
        match acosFast (clampUnitFast cA) with
        | some dzA =>
          match evalBoundaryAnchorIv p branch ax ay dzA with
          | some (va, _) =>
            if va.hi + rx + ry ≤ boundRaw then .ok
            else if 0 ≤ ax && ax ≤ p.dMax.lo && 0 ≤ ay && ay ≤ p.dMax.lo &&
                    cA.hi < S && -S < cA.lo &&
                    dzA.hi ≤ pti.beta.lo + p.cutTermLo + ptj.beta.lo &&
                    (!p.enforceLo || max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo) ≤ dzA.lo) &&
                    boundRaw < va.lo then .refute
            else
              let scX := (bx.hi - bx.lo) * (tgx.absMax + S)
              let scY := (by_.hi - by_.lo) * (tgy.absMax + S)
              .split (if scX ≥ scY then 0 else 1) b'
          | none => .split (if bx.hi - bx.lo ≥ by_.hi - by_.lo then 0 else 1) b'
        | none => .split 0 b'
      | none => .split 0 b'
    | _, _ => .split 0 b'
  | _, _ => .split 0 b'

/-- Case 3 of `boundaryStepBox`: 2D lower angle-surface collapse (`δ = |β_i - β_j|`, with `β`-sign guard). -/
def boundaryStepCase3 (p : FastBoundaryIv) (boundRaw : Int) (b' : Box3)
    (bx by_ : FixedIv) (bi bj : SBetaIvFast) (gxi gxj gd : FixedIv) (branch : Nat) : StepRes Box3 :=
  let sgn : Int := if by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo) then 1 else -1
  let tgx := FixedIv.add gxi (FixedIv.scaleInt sgn (mulFast gd bi.dbdx))
  let tgy := FixedIv.add gxj (FixedIv.scaleInt (-sgn) (mulFast gd bj.dbdx))
  let ax := mvtAnchor bx tgx
  let ay := mvtAnchor by_ tgy
  let rx := mvtRem bx tgx ax
  let ry := mvtRem by_ tgy ay
  match evalSBetaPt p ax, evalSBetaPt p ay with
  | some pti, some ptj =>
    let dzA := FixedIv.clampNonneg
      (if sgn > 0 then FixedIv.sub pti.beta ptj.beta else FixedIv.sub ptj.beta pti.beta)
    match evalBoundaryAnchorIv p branch ax ay dzA with
    | some (va, r2a) =>
      if va.hi + rx + ry ≤ boundRaw then .ok
      else if 0 ≤ ax && ax ≤ p.dMax.lo && 0 ≤ ay && ay ≤ p.dMax.lo &&
              r2a.hi ≤ p.lMaxSq.lo && boundRaw < va.lo then .refute
      else
        let scX := (bx.hi - bx.lo) * (tgx.absMax + S)
        let scY := (by_.hi - by_.lo) * (tgy.absMax + S)
        .split (if scX ≥ scY then 0 else 1) b'
    | none => .split (if bx.hi - bx.lo ≥ by_.hi - by_.lo then 0 else 1) b'
  | _, _ => .split 0 b'

/-- Case 4 of `boundaryStepBox`: general 3D signed-MVT step. -/
def boundaryStepCase4 (p : FastBoundaryIv) (boundRaw : Int) (b' : Box3)
    (bx by_ zIv : FixedIv) (gxi gxj gd : FixedIv) (branch : Nat) : StepRes Box3 :=
  let ax := mvtAnchor bx gxi
  let ay := mvtAnchor by_ gxj
  let az := mvtAnchor zIv gd
  let rx := mvtRem bx gxi ax
  let ry := mvtRem by_ gxj ay
  let rz := mvtRem zIv gd az
  match evalBoundaryAnchorIv p branch ax ay (FixedIv.point az) with
  | some (va, r2a) =>
    if va.hi + rx + ry + rz ≤ boundRaw then .ok
    else
      let refuted :=
        if 0 ≤ ax && ax ≤ p.dMax.lo && 0 ≤ ay && ay ≤ p.dMax.lo &&
           0 ≤ az && az ≤ piLo && r2a.hi ≤ p.lMaxSq.lo && boundRaw < va.lo then
          match evalSBetaPt p ax, evalSBetaPt p ay with
          | some pti, some ptj =>
            let dHiF := pti.beta.lo + p.cutTermLo + ptj.beta.lo
            let dLoF := if p.enforceLo then
              max 0 (max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo))
            else 0
            dLoF ≤ az && az ≤ dHiF
          | _, _ => false
        else false
      if refuted then .refute
      else
        let scX := (bx.hi - bx.lo) * (gxi.absMax + S)
        let scY := (by_.hi - by_.lo) * (gxj.absMax + S)
        let scZ := (zIv.hi - zIv.lo) * (gd.absMax + S)
        .split (if scX ≥ scY && scX ≥ scZ then 0 else if scY ≥ scZ then 1 else 2) b'
  | none =>
    let wx := bx.hi - bx.lo; let wy := by_.hi - by_.lo; let wz := zIv.hi - zIv.lo
    .split (if wx ≥ wy && wx ≥ wz then 0 else if wy ≥ wz then 1 else 2) b'

/-- Fast guided 3D step for `BoundaryOracle` at `S = 2^64` (with `β`-sign guard for Case 3). -/
def boundaryStepBox (p : FastBoundaryIv) (boundRaw : Int) (b : Box3) : StepRes Box3 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo then .ok
  else if b.z.hi < 0 || p.dMax.hi < b.x.lo || p.dMax.hi < b.y.lo then .ok
  else
    let bx : FixedIv := ⟨b.x.lo, min b.x.hi p.dMax.hi⟩
    let by_ : FixedIv := ⟨b.y.lo, min b.y.hi p.dMax.hi⟩
    match evalSBetaIvFast p bx, evalSBetaIvFast p by_ with
    | none, _ | _, none => .refute
    | some bi, some bj =>
      let dAngLo := bi.beta.lo + p.cutTermLo + bj.beta.lo
      let dAngHi := min piHi (bi.beta.hi + p.cutTermHi + bj.beta.hi)
      let dLoAng := if p.enforceLo then
        max 0 (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi))
      else 0
      let zLo0 := max b.z.lo dLoAng
      let zHi0 := min b.z.hi dAngHi
      if zHi0 < zLo0 then .ok
      else
        let sd2Hi := sinFast (FixedIv.point (cdivPos zHi0 2))
        let dsMax : Int := max (Int.ofNat (bi.s.hi - bj.s.lo).natAbs) (Int.ofNat (bj.s.hi - bi.s.lo).natAbs)
        let r2HiEst := (FixedIv.add (sqFast (FixedIv.point dsMax))
          (FixedIv.scaleInt 4 (mulFast (mulFast bi.s bj.s) (sqFast sd2Hi)))).hi
        let dLenRes : Option (Int × Int × Bool) :=
          if r2HiEst ≤ p.lMaxSq.lo then some (piHi, piHi, false)
          else
            match computeDLenBounds p bi bj with
            | none => none
            | some (dlLo, dlHi, _, smAct) => some (dlLo, dlHi, smAct)
        match dLenRes with
        | none => .ok
        | some (dLenLo, dLenHi, dLenSmooth) =>
          let zHi := min zHi0 dLenHi
          if zHi < zLo0 then .ok
          else
            let zIv : FixedIv := ⟨zLo0, zHi⟩
            let b' : Box3 := ⟨b.x, b.y, zIv⟩
            let (sd, cd) := sinCosIvFast zIv
            let sd2 := sinFast (FixedIv.divPosInt zIv 2)
            let sd2sq := sqFast sd2
            let ds := FixedIv.sub bi.s bj.s
            let r2 := FixedIv.add (sqFast ds) (FixedIv.scaleInt 4 (mulFast (mulFast bi.s bj.s) sd2sq))
            if p.lMaxSq.hi < r2.lo then .ok
            else
              let r2cl := FixedIv.clamp r2 0 p.lMaxSq.hi
              match FixedIv.sqrt (FixedIv.divPosInt r2cl 4) with
              | none => .split 2 b'
              | some ell =>
                let dxi := FixedIv.add ds (FixedIv.scaleInt 2 (mulFast bj.s sd2sq))
                let dxj := FixedIv.add (FixedIv.neg ds) (FixedIv.scaleInt 2 (mulFast bi.s sd2sq))
                let dyi := mulFast bj.s sd
                let dyj := mulFast bi.s sd
                let (branch, etaAng0) := evalEtaBranchFast dxi dxj dyi dyj r2
                let etaAng :=
                  if branch == 0 then
                    match diagEtaClampIv p bx by_ (min bi.s.lo bj.s.lo) zIv.hi with
                    | some clamped => clamped
                    | none => etaAng0
                  else etaAng0
                let nat1 := evalBoundaryObjFast p bi.s bj.s bi.beta bj.beta zIv r2cl ell branch etaAng false
                if nat1.hi ≤ boundRaw then .ok
                else
                  let nat2Ok :=
                    if 0 < p.le.lo then
                      (evalBoundaryObjFast p bi.s bj.s bi.beta bj.beta zIv r2cl ell branch etaAng true).hi ≤ boundRaw
                    else false
                  if nat2Ok then .ok
                  else if branch != 0 && 0 ≤ zIv.lo && zIv.hi ≤ piLo then
                    match FixedIv.sqrt r2 with
                    | none => .split 2 b'
                    | some rIv =>
                      match evalGrad3Fast p bi bj sd cd dxi dxj dyi dyj r2 rIv with
                      | none => .split 2 b'
                      | some (gxi, gxj, gd) =>
                        if 0 ≤ gd.lo && zIv.lo ≤ dAngLo && dAngHi ≤ zIv.hi && dAngHi ≤ piLo then
                          boundaryStepCase1 p boundRaw b' bx by_ bi bj gxi gxj gd branch
                        else if 0 ≤ gd.lo && dLenSmooth && 0 < sd.lo && zIv.lo ≤ dLenLo && dLenHi ≤ zIv.hi then
                          boundaryStepCase2 p boundRaw b' bx by_ bi bj sd gxi gxj gd branch
                        else if p.enforceLo && gd.hi ≤ 0 &&
                                ((by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo)) ||
                                 (bx.hi ≤ by_.lo && (by_.hi ≤ p.dMax.lo || bi.beta.hi ≤ bj.beta.lo))) &&
                                zIv.lo ≤ dLoAng && max (bi.beta.hi - bj.beta.lo) (bj.beta.hi - bi.beta.lo) ≤ zIv.hi then
                          boundaryStepCase3 p boundRaw b' bx by_ bi bj gxi gxj gd branch
                        else
                          boundaryStepCase4 p boundRaw b' bx by_ zIv gxi gxj gd branch
                  else
                    let wx := bx.hi - bx.lo; let wy := by_.hi - by_.lo; let wz := zIv.hi - zIv.lo
                    .split (if wx ≥ wy && wx ≥ wz then 0 else if wy ≥ wz then 1 else 2) b'

def boundaryLeafCheckFast (p : FastBoundaryIv) (boundRaw : Int) (b : Box3) : Bool :=
  match boundaryStepBox p boundRaw b with | .ok => true | _ => false

def boundaryRootBoxFast (p : FastBoundaryIv) : Box3 :=
  let dCap := min piHi ((2 + Int.ofNat p.cutMult) * p.alpha.hi)
  ⟨⟨0, p.dMaxGrid⟩, ⟨0, p.dMaxGrid⟩, ⟨0, dCap⟩⟩

@[noinline] def checkBoundaryTreeFast (sp : BoundarySpec) (boundRaw : Int) (t : BoxTree 3) : Bool :=
  match toFastBoundaryIv sp with
  | none => false
  | some p => checkBoundaryDiag sp p boundRaw && checkTree3 (boundaryLeafCheckFast p boundRaw) t (boundaryRootBoxFast p)

@[noinline] def autoCheckBoundaryBudget64 (p : FastBoundaryIv) (boundRaw : Int) (maxDepth maxBoxes : Nat) : Bool :=
  worklist3Aux (boundaryStepBox p boundRaw) maxBoxes [(maxDepth, boundaryRootBoxFast p)]

/-- Feasible `r² > 0` `(xi, xj, d)` domain predicate for `boundaryStepBox` soundness. -/
def BoundaryXDom (sp : BoundarySpec) (xi xj d : ℝ) : Prop :=
  let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  0 ≤ xi ∧ xi ≤ xMax Q ∧ 0 ≤ xj ∧ xj ≤ xMax Q ∧
  0 ≤ d ∧ d ≤ Real.pi ∧
  (sp.enforceLo = true → |betaOfX Q xi - betaOfX Q xj| ≤ d) ∧
  d ≤ betaOfX Q xi + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q xj ∧
  chordSq (sOfX Q xi) (sOfX Q xj) d ≤ (sp.lMaxSq : ℝ) ∧
  0 < chordSq (sOfX Q xi) (sOfX Q xj) d

/-- 1D directed MVT requiring differentiability only on the open interval `Ioo lo hi`
(used for surfaces `δ = |β_i - β_j|` that can touch `0` on the box boundary). -/
theorem directed_mvt_1d_Ioo {f f' : ℝ → ℝ} {lo hi a gLo gHi x : ℝ}
    (hla : lo ≤ a) (hah : a ≤ hi) (hlx : lo ≤ x) (hxh : x ≤ hi)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (hder : ∀ t ∈ Set.Ioo lo hi, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Ioo lo hi, gLo ≤ f' t ∧ f' t ≤ gHi) :
    f x ≤ f a + max (max 0 gHi * (hi - a)) (max 0 (-gLo) * (a - lo)) := by
  rcases lt_trichotomy a x with hax_lt | rfl | hxa_lt
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hax_lt
      (hcont.mono (Set.Icc_subset_Icc hla hxh))
      (fun t ht => hder t ⟨hla.trans_lt ht.1, ht.2.trans_le hxh⟩)
    have hcb := hbd c ⟨hla.trans_lt hc.1, hc.2.trans_le hxh⟩
    have hdiff : f x - f a = f' c * (x - a) := by
      rw [hsl]; field_simp [(sub_pos.mpr hax_lt).ne']
    have h1 : f' c * (x - a) ≤ max 0 gHi * (hi - a) :=
      (mul_le_mul_of_nonneg_right (hcb.2.trans (le_max_right _ _)) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (le_max_left _ _))
    linarith [le_max_left (max 0 gHi * (hi - a)) (max 0 (-gLo) * (a - lo))]
  · have hnn : 0 ≤ max (max 0 gHi * (hi - a)) (max 0 (-gLo) * (a - lo)) :=
      le_trans (mul_nonneg (le_max_left _ _) (by linarith)) (le_max_left _ _)
    linarith
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hxa_lt
      (hcont.mono (Set.Icc_subset_Icc hlx hah))
      (fun t ht => hder t ⟨hlx.trans_lt ht.1, ht.2.trans_le hah⟩)
    have hcb := hbd c ⟨hlx.trans_lt hc.1, hc.2.trans_le hah⟩
    have hdiff : f x - f a = (-f' c) * (a - x) := by
      rw [hsl]; field_simp [(sub_pos.mpr hxa_lt).ne']; ring
    have h1 : (-f' c) * (a - x) ≤ max 0 (-gLo) * (a - lo) :=
      (mul_le_mul_of_nonneg_right ((by linarith : -f' c ≤ -gLo).trans (le_max_right _ _)) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (le_max_left _ _))
    linarith [le_max_right (max 0 gHi * (hi - a)) (max 0 (-gLo) * (a - lo))]

/-- Continuity of `t ↦ boundaryObj sp (s u) (s v) (β u) (β v) (δ t) (geomEtaI ...)` along a 1D surface slice. -/
private theorem continuousAt_geomBoundary_slice (sp : BoundarySpec)
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ))
    {uF vF dF : ℝ → ℝ} {t0 : ℝ}
    (huC : ContinuousAt uF t0) (hvC : ContinuousAt vF t0) (hdC : ContinuousAt dF t0)
    (hr2p : 0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) (uF t0))
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) (vF t0)) (dF t0)) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    ContinuousAt (fun t =>
      boundaryObj sp (sOfX Q (uF t)) (sOfX Q (vF t)) (betaOfX Q (uF t)) (betaOfX Q (vF t)) (dF t)
        (geomEtaI (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t))) t0 := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hcs : Continuous (sOfX Q) := by unfold sOfX; fun_prop
  have hcb : Continuous (betaOfX Q) := by
    unfold betaOfX
    exact Real.continuous_arctan.comp (Real.continuous_sin.div (continuous_const.sub Real.continuous_cos)
      (fun t => (Q_sub_cos_pos hQ).ne'))
  have hsu : ContinuousAt (fun t => sOfX Q (uF t)) t0 := hcs.continuousAt.comp huC
  have hsv : ContinuousAt (fun t => sOfX Q (vF t)) t0 := hcs.continuousAt.comp hvC
  have hbu : ContinuousAt (fun t => betaOfX Q (uF t)) t0 := hcb.continuousAt.comp huC
  have hbv : ContinuousAt (fun t => betaOfX Q (vF t)) t0 := hcb.continuousAt.comp hvC
  have hr2C : ContinuousAt (fun t => chordSq (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t)) t0 := by
    unfold chordSq; fun_prop
  have hdxC : ContinuousAt (fun t => dxI (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t)) t0 := by
    unfold dxI; fun_prop
  have hetaC : ContinuousAt (fun t => geomEtaI (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t)) t0 := by
    unfold geomEtaI
    exact Real.continuous_arccos.continuousAt.comp
      (hdxC.div (Real.continuous_sqrt.continuousAt.comp hr2C) (Real.sqrt_pos.mpr hr2p).ne')
  unfold boundaryObj halfChord
  have h1 : ContinuousAt (fun t => (sp.L : ℝ) * dF t - (sp.pi : ℝ) * geomEtaI (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t) -
      (sp.pj : ℝ) * (Real.pi - dF t - geomEtaI (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t))) t0 :=
    ((continuousAt_const.mul hdC).sub (continuousAt_const.mul hetaC)).sub
      (continuousAt_const.mul ((continuousAt_const.sub hdC).sub hetaC))
  have h2 : ContinuousAt (fun t => sOfX Q (uF t) * sOfX Q (vF t) * Real.sin (dF t) / 2) t0 := by fun_prop
  have h3 : ContinuousAt (fun t => (sp.lx : ℝ) * (chordSq (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t) / 4) +
      (sp.le : ℝ) * Real.sqrt (chordSq (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t) / 4)) t0 := by fun_prop
  have h4 : ContinuousAt (fun t => (sp.p1i : ℝ) * sOfX Q (uF t) + (sp.p2i : ℝ) * sOfX Q (uF t) ^ 2 -
      ((sp.p1j : ℝ) * sOfX Q (vF t) + (sp.p2j : ℝ) * sOfX Q (vF t) ^ 2)) t0 := by fun_prop
  have h5 : ContinuousAt (fun t => (sp.wi : ℝ) * (betaOfX Q (uF t) - alphaMax Q) +
      (sp.wj : ℝ) * (betaOfX Q (vF t) - alphaMax Q)) t0 := by fun_prop
  exact (((h1.sub h2).sub h3).add h4).add h5

private theorem boundaryStepCase1_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {boundRaw : Int} {b' : Box3} {bx by_ zIv : FixedIv}
    {bi bj : SBetaIvFast} {gxi gxj gd : FixedIv} {branch : Nat}
    {xi xj d : ℝ}
    (hbx_ord : bx.lo ≤ bx.hi) (hby_ord : by_.lo ≤ by_.hi)
    (hbx_bnd : 0 ≤ bx.lo ∧ bx.hi ≤ piLo) (hby_bnd : 0 ≤ by_.lo ∧ by_.hi ≤ piLo)
    (hzlo0 : 0 ≤ zIv.lo) (hzhipi : zIv.hi ≤ piLo)
    (hbi : evalSBetaIvFast p bx = some bi) (hbj : evalSBetaIvFast p by_ = some bj)
    (hxi : bx.Contains xi) (hxj : by_.Contains xj) (hzC : zIv.Contains d)
    (hd0 : 0 ≤ d) (hdAng : d ≤ betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi + (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) + betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
    (hgd0 : 0 ≤ gd.lo) (hloA : zIv.lo ≤ bi.beta.lo + p.cutTermLo + bj.beta.lo)
    (hhiA : min piHi (bi.beta.hi + p.cutTermHi + bj.beta.hi) ≤ zIv.hi)
    (hpiA : min piHi (bi.beta.hi + p.cutTermHi + bj.beta.hi) ≤ piLo)
    (hpos_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgrad_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
      gxi.Contains (dSmoothBoundaryDxi sp u v t) ∧ gxj.Contains (dSmoothBoundaryDxj sp u v t) ∧
      gd.Contains (dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t))
    (hok : boundaryStepCase1 p boundRaw b' bx by_ bi bj gxi gxj gd branch = .ok) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d
      (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set G : ℝ → ℝ → ℝ → ℝ := fun u v t =>
    boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) t (geomEtaI (sOfX Q u) (sOfX Q v) t)
  have hz_dom : ∀ t, zIv.Contains t → 0 ≤ t ∧ t ≤ Real.pi := fun t ht =>
    ⟨le_trans (div_nonneg (by exact_mod_cast hzlo0) S_pos_real.le) ht.1,
     ht.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hzhipi) S_pos_real.le).trans FixedIv.pi_contains.1)⟩
  unfold boundaryStepCase1 at hok; dsimp only at hok
  set tgx := FixedIv.add gxi (mulFast gd bi.dbdx)
  set tgy := FixedIv.add gxj (mulFast gd bj.dbdx)
  set ax := mvtAnchor bx tgx
  set ay := mvtAnchor by_ tgy
  set rx := mvtRem bx tgx ax
  set ry := mvtRem by_ tgy ay
  cases hpiA' : evalSBetaPt p ax with
  | none => simp [hpiA'] at hok
  | some pti =>
    cases hpjA' : evalSBetaPt p ay with
    | none => simp [hpiA', hpjA'] at hok
    | some ptj =>
      simp only [hpiA', hpjA'] at hok
      set dzA : FixedIv := ⟨pti.beta.lo + p.cutTermLo + ptj.beta.lo,
                            min piLo (pti.beta.hi + p.cutTermHi + ptj.beta.hi)⟩
      cases hanc : evalBoundaryAnchorIv p branch ax ay
          (FixedIv.mk (pti.beta.lo + p.cutTermLo + ptj.beta.lo)
            (min piLo (pti.beta.hi + p.cutTermHi + ptj.beta.hi))) with
      | none => simp [hanc] at hok
      | some vr =>
        rcases vr with ⟨va, r2a⟩
        simp only [hanc] at hok
        change evalBoundaryAnchorIv p branch ax ay dzA = some (va, r2a) at hanc
        have hok_sum : va.hi + rx + ry ≤ boundRaw :=
          ite_ok_of_else_ne (by split_ifs <;> intro h <;> cases h) hok
        set δ : ℝ → ℝ → ℝ := fun u v => betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v
        have hδ_in : ∀ u v, bx.Contains u → by_.Contains v → zIv.Contains (δ u v) := by
          intro u v hu hv
          have hcu := evalSBetaIvFast_sound hp hbi hu
          have hcv := evalSBetaIvFast_sound hp hbj hv
          have hcutLo : (p.cutTermLo : ℝ) / (S : ℝ) ≤ (sp.cutMult : ℝ) * alphaMax Q := by
            rw [hp.cutLo_eq]; push_cast; rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left hp.cAlpha.1 (Nat.cast_nonneg _)
          have hcutHi : (sp.cutMult : ℝ) * alphaMax Q ≤ (p.cutTermHi : ℝ) / (S : ℝ) := by
            rw [hp.cutHi_eq]; push_cast; rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left hp.cAlpha.2 (Nat.cast_nonneg _)
          constructor
          · have h1 : (zIv.lo : ℝ) / (S : ℝ) ≤ ((bi.beta.lo + p.cutTermLo + bj.beta.lo : Int) : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hloA) S_pos_real.le
            push_cast at h1
            linarith [hcu.2.2.2.1.1, hcv.2.2.2.1.1,
              add_div (bi.beta.lo : ℝ) (p.cutTermLo : ℝ) (S : ℝ),
              add_div ((bi.beta.lo : ℝ) + (p.cutTermLo : ℝ)) (bj.beta.lo : ℝ) (S : ℝ)]
          · have h1 : ((min piHi (bi.beta.hi + p.cutTermHi + bj.beta.hi) : Int) : ℝ) / (S : ℝ) ≤ (zIv.hi : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hhiA) S_pos_real.le
            have hpi_lt : ¬(piHi < bi.beta.hi + p.cutTermHi + bj.beta.hi) := by
              intro hgt
              have hlt : piLo < piHi := by decide
              rw [min_eq_left hgt.le] at hpiA; omega
            rw [min_eq_right (le_of_not_gt hpi_lt)] at h1; push_cast at h1
            linarith [hcu.2.2.2.1.2, hcv.2.2.2.1.2,
              add_div (bi.beta.hi : ℝ) (p.cutTermHi : ℝ) (S : ℝ),
              add_div ((bi.beta.hi : ℝ) + (p.cutTermHi : ℝ)) (bj.beta.hi : ℝ) (S : ℝ)]
        have hup : G xi xj d ≤ G xi xj (δ xi xj) := by
          have hsub : Set.Icc d (δ xi xj) ⊆ Set.Icc 0 Real.pi := fun t ht =>
            ⟨hd0.trans ht.1, ht.2.trans (hz_dom _ (hδ_in xi xj hxi hxj)).2⟩
          have hzsub : ∀ t ∈ Set.Icc d (δ xi xj), zIv.Contains t := fun t ht =>
            ⟨hzC.1.trans ht.1, ht.2.trans (hδ_in xi xj hxi hxj).2⟩
          have hmono : MonotoneOn (fun t => G xi xj t) (Set.Icc d (δ xi xj)) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            · exact fun t ht => ((hasDerivWithinAt_geomBoundaryObj_d sp hp.hQ
                (hsub ht).1 (hsub ht).2 (hpos_all xi xj t hxi hxj (hzsub t ht))).mono hsub).continuousWithinAt
            · intro t ht; rw [interior_Icc] at ht
              exact ((hasDerivWithinAt_geomBoundaryObj_d sp hp.hQ (hsub ⟨ht.1.le, ht.2.le⟩).1
                (hsub ⟨ht.1.le, ht.2.le⟩).2 (hpos_all xi xj t hxi hxj (hzsub t ⟨ht.1.le, ht.2.le⟩))).hasDerivAt
                (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)).differentiableAt.differentiableWithinAt
            · intro t ht; rw [interior_Icc] at ht
              have hd' := (hasDerivWithinAt_geomBoundaryObj_d sp hp.hQ (hsub ⟨ht.1.le, ht.2.le⟩).1
                (hsub ⟨ht.1.le, ht.2.le⟩).2 (hpos_all xi xj t hxi hxj (hzsub t ⟨ht.1.le, ht.2.le⟩))).hasDerivAt
                (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
              rw [hd'.deriv]
              exact le_trans (div_nonneg (by exact_mod_cast hgd0) S_pos_real.le)
                (hgrad_all xi xj t hxi hxj (hzsub t ⟨ht.1.le, ht.2.le⟩)).2.2.1
          exact hmono ⟨le_rfl, hdAng⟩ ⟨hdAng, le_rfl⟩ hdAng
        have hax := mvtAnchor_mem (g := tgx) hbx_ord
        have hay := mvtAnchor_mem (g := tgy) hby_ord
        have hax_in : bx.Contains ((ax : ℝ) / (S : ℝ)) :=
          ⟨div_le_div_of_nonneg_right (by exact_mod_cast hax.1) S_pos_real.le,
           div_le_div_of_nonneg_right (by exact_mod_cast hax.2) S_pos_real.le⟩
        have hay_in : by_.Contains ((ay : ℝ) / (S : ℝ)) :=
          ⟨div_le_div_of_nonneg_right (by exact_mod_cast hay.1) S_pos_real.le,
           div_le_div_of_nonneg_right (by exact_mod_cast hay.2) S_pos_real.le⟩
        have hδA_dom := hz_dom _ (hδ_in _ _ hax_in hay_in)
        have hδA_in : dzA.Contains (δ ((ax : ℝ) / (S : ℝ)) ((ay : ℝ) / (S : ℝ))) := by
          have hciA := evalSBetaPt_sound hp (hbx_bnd.1.trans hax.1) (hax.2.trans hbx_bnd.2) hpiA'
          have hcjA := evalSBetaPt_sound hp (hby_bnd.1.trans hay.1) (hay.2.trans hby_bnd.2) hpjA'
          have hcutLo : (p.cutTermLo : ℝ) / (S : ℝ) ≤ (sp.cutMult : ℝ) * alphaMax Q := by
            rw [hp.cutLo_eq]; push_cast; rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left hp.cAlpha.1 (Nat.cast_nonneg _)
          have hcutHi : (sp.cutMult : ℝ) * alphaMax Q ≤ (p.cutTermHi : ℝ) / (S : ℝ) := by
            rw [hp.cutHi_eq]; push_cast; rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left hp.cAlpha.2 (Nat.cast_nonneg _)
          constructor
          · dsimp only [dzA, δ]; push_cast
            linarith [hciA.2.2.2.1, hcjA.2.2.2.1,
              add_div (pti.beta.lo : ℝ) (p.cutTermLo : ℝ) (S : ℝ),
              add_div ((pti.beta.lo : ℝ) + (p.cutTermLo : ℝ)) (ptj.beta.lo : ℝ) (S : ℝ)]
          · dsimp only [dzA, δ]; rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
            refine le_min ((hδ_in _ _ hax_in hay_in).2.trans
              (div_le_div_of_nonneg_right (by exact_mod_cast hzhipi) S_pos_real.le)) ?_
            push_cast
            linarith [hciA.2.2.2.2, hcjA.2.2.2.2,
              add_div (pti.beta.hi : ℝ) (p.cutTermHi : ℝ) (S : ℝ),
              add_div ((pti.beta.hi : ℝ) + (p.cutTermHi : ℝ)) (ptj.beta.hi : ℝ) (S : ℝ)]
        have hva := (evalBoundaryAnchorIv_sound hp (hbx_bnd.1.trans hax.1) (hax.2.trans hbx_bnd.2)
          (hby_bnd.1.trans hay.1) (hay.2.trans hby_bnd.2) hanc hδA_in hδA_dom.1 hδA_dom.2).2
        have hpiLo_lt : (piLo : ℝ) / (S : ℝ) < Real.pi := by
          have hnum : (piLo : ℝ) / (S : ℝ) < (piLo128 : ℝ) / (S2 : ℝ) := by norm_num [piLo, piLo128, S, S2]
          exact hnum.trans piLo128_lt_pi
        have hδ_lt_pi : ∀ u v, bx.Contains u → by_.Contains v → 0 ≤ δ u v ∧ δ u v < Real.pi := fun u v hu hv =>
          ⟨(hz_dom _ (hδ_in u v hu hv)).1,
           (hδ_in u v hu hv).2.trans_lt ((div_le_div_of_nonneg_right (by exact_mod_cast hzhipi) S_pos_real.le).trans_lt hpiLo_lt)⟩
        have hδ_pos_all : ∀ u v, bx.Contains u → by_.Contains v → 0 < δ u v := by
          intro u v hu hv
          have hpos := hpos_all u v (δ u v) hu hv (hδ_in u v hu hv)
          by_contra hle0
          have hδ0 : δ u v = 0 := le_antisymm (le_of_not_gt hle0) (hδ_lt_pi u v hu hv).1
          have hcu := evalSBetaIvFast_sound hp hbi hu
          have hcv := evalSBetaIvFast_sound hp hbj hv
          have hbu := betaOfX_mem_Icc_pi hp.hQ hcu.1 hcu.2.1
          have hbv := betaOfX_mem_Icc_pi hp.hQ hcv.1 hcv.2.1
          have hal0 : 0 ≤ alphaMax Q := by
            unfold alphaMax; simpa [Real.arcsin_zero] using Real.arcsin_le_arcsin (div_pos one_pos (by linarith [hp.hQ])).le
          have hbu0 : betaOfX Q u = 0 := by dsimp only [δ] at hδ0; nlinarith [mul_nonneg (Nat.cast_nonneg sp.cutMult) hal0]
          have hbv0 : betaOfX Q v = 0 := by dsimp only [δ] at hδ0; nlinarith [mul_nonneg (Nat.cast_nonneg sp.cutMult) hal0]
          have hsin_u : Real.sin u = 0 := by
            have h1 := congrArg Real.tan hbu0
            unfold betaOfX at h1; rw [Real.tan_arctan, Real.tan_zero] at h1
            exact (div_eq_zero_iff.mp h1).resolve_right (Q_sub_cos_pos hp.hQ).ne'
          have hsin_v : Real.sin v = 0 := by
            have h1 := congrArg Real.tan hbv0
            unfold betaOfX at h1; rw [Real.tan_arctan, Real.tan_zero] at h1
            exact (div_eq_zero_iff.mp h1).resolve_right (Q_sub_cos_pos hp.hQ).ne'
          have hu0 : u = 0 := by
            have hlt : u < Real.pi := (hu.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hbx_bnd.2) S_pos_real.le)).trans_lt hpiLo_lt
            by_contra hne; linarith [Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hcu.1 (Ne.symm hne)) hlt]
          have hv0 : v = 0 := by
            have hlt : v < Real.pi := (hv.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hby_bnd.2) S_pos_real.le)).trans_lt hpiLo_lt
            by_contra hne; linarith [Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hcv.1 (Ne.symm hne)) hlt]
          rw [hδ0, hu0, hv0] at hpos; simp [chordSq] at hpos
        have hmvt2 := directed_mvt_2d (f := fun u v => G u v (δ u v))
          (xLo := (bx.lo : ℝ) / (S : ℝ)) (xHi := (bx.hi : ℝ) / (S : ℝ))
          (yLo := (by_.lo : ℝ) / (S : ℝ)) (yHi := (by_.hi : ℝ) / (S : ℝ))
          (ax := (ax : ℝ) / (S : ℝ)) (ay := (ay : ℝ) / (S : ℝ)) (x := xi) (y := xj)
          (gxLo := (tgx.lo : ℝ) / (S : ℝ)) (gxHi := (tgx.hi : ℝ) / (S : ℝ))
          (gyLo := (tgy.lo : ℝ) / (S : ℝ)) (gyHi := (tgy.hi : ℝ) / (S : ℝ))
          hax_in.1 hax_in.2 hay_in.1 hay_in.2 hxi.1 hxi.2 hxj.1 hxj.2
          (fun u hu v hv => by
            have hδd : HasDerivAt (fun t => δ t v) ((Q * Real.cos u - 1) / sOfX Q u ^ 2) u := by
              dsimp only [δ]
              exact ((hasDerivAt_betaOfX (x := u) hp.hQ).add_const ((sp.cutMult : ℝ) * alphaMax Q)).add_const (betaOfX Q v)
            have hev : ∀ᶠ t in nhds u, 0 ≤ δ t v ∧ δ t v ≤ Real.pi :=
              (hδd.continuousAt.eventually (Ioo_mem_nhds (hδ_pos_all u v hu hv) (hδ_lt_pi u v hu hv).2)).mono
                fun t ht => ⟨ht.1.le, ht.2.le⟩
            exact hasDerivAt_surface_xi sp hp.hQ (hpos_all u v (δ u v) hu hv (hδ_in u v hu hv)) hδd hev)
          (fun u hu v hv => by
            have hδd : HasDerivAt (fun t => δ u t) ((Q * Real.cos v - 1) / sOfX Q v ^ 2) v := by
              dsimp only [δ]
              exact ((hasDerivAt_const v (betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q)).add
                (hasDerivAt_betaOfX (x := v) hp.hQ)).congr_deriv (by ring)
            have hev : ∀ᶠ t in nhds v, 0 ≤ δ u t ∧ δ u t ≤ Real.pi :=
              (hδd.continuousAt.eventually (Ioo_mem_nhds (hδ_pos_all u v hu hv) (hδ_lt_pi u v hu hv).2)).mono
                fun t ht => ⟨ht.1.le, ht.2.le⟩
            exact hasDerivAt_surface_xj sp hp.hQ (hpos_all u v (δ u v) hu hv (hδ_in u v hu hv)) hδd hev)
          (fun u hu v hv => add_contains (hgrad_all u v (δ u v) hu hv (hδ_in u v hu hv)).1
            (mulFast_contains (hgrad_all u v (δ u v) hu hv (hδ_in u v hu hv)).2.2
              (evalSBetaIvFast_sound hp hbi hu).2.2.2.2.2))
          (fun u hu v hv => add_contains (hgrad_all u v (δ u v) hu hv (hδ_in u v hu hv)).2.1
            (mulFast_contains (hgrad_all u v (δ u v) hu hv (hδ_in u v hu hv)).2.2
              (evalSBetaIvFast_sound hp hbj hv).2.2.2.2.2))
        have hrb_x := mvtRem_bounds_mul (g := tgx) hax
        have hrb_y := mvtRem_bounds_mul (g := tgy) hay
        have hsumR : (va.hi : ℝ) / (S : ℝ) + (rx : ℝ) / (S : ℝ) + (ry : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
          have h1 : (((va.hi + rx + ry : Int) : ℝ)) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hok_sum) S_pos_real.le
          push_cast at h1; linarith [add_div (va.hi : ℝ) (rx : ℝ) (S : ℝ),
            add_div ((va.hi : ℝ) + (rx : ℝ)) (ry : ℝ) (S : ℝ)]
        linarith [hup, hmvt2, hva.2, hrb_x, hrb_y, hsumR]

private theorem boundaryStepCase2_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {boundRaw : Int} {b' : Box3} {bx by_ zIv : FixedIv}
    {bi bj : SBetaIvFast} {sd gxi gxj gd : FixedIv} {branch : Nat}
    {xi xj d : ℝ}
    (hbx_ord : bx.lo ≤ bx.hi) (hby_ord : by_.lo ≤ by_.hi)
    (hbx_bnd : 0 ≤ bx.lo ∧ bx.hi ≤ piLo) (hby_bnd : 0 ≤ by_.lo ∧ by_.hi ≤ piLo)
    (hzlo0 : 0 ≤ zIv.lo) (hzhipi : zIv.hi ≤ piLo)
    (hbi : evalSBetaIvFast p bx = some bi) (hbj : evalSBetaIvFast p by_ = some bj)
    (hxi : bx.Contains xi) (hxj : by_.Contains xj) (hzC : zIv.Contains d)
    (hd0 : 0 ≤ d) (hgd0 : 0 ≤ gd.lo)
    (hsd_all : ∀ t, zIv.Contains t → sd.Contains (Real.sin t))
    (hcdl_all : ∀ u v, bx.Contains u → by_.Contains v →
      let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ);
      let c := (sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v);
      -1 < c ∧ c < 1 ∧ zIv.Contains (Real.arccos c))
    (hd_le_δ : d ≤ Real.arccos ((sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi ^ 2 +
      sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj ^ 2 - (sp.lMaxSq : ℝ)) /
      (2 * sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi * sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)))
    (hpos_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgrad_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
      gxi.Contains (dSmoothBoundaryDxi sp u v t) ∧ gxj.Contains (dSmoothBoundaryDxj sp u v t) ∧
      gd.Contains (dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t))
    (hok : boundaryStepCase2 p boundRaw b' bx by_ bi bj sd gxi gxj gd branch = .ok) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d
      (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set G : ℝ → ℝ → ℝ → ℝ := fun u v t =>
    boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) t (geomEtaI (sOfX Q u) (sOfX Q v) t)
  set δ : ℝ → ℝ → ℝ := fun u v =>
    Real.arccos ((sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v))
  have hz_dom : ∀ t, zIv.Contains t → 0 ≤ t ∧ t ≤ Real.pi := fun t ht =>
    ⟨le_trans (div_nonneg (by exact_mod_cast hzlo0) S_pos_real.le) ht.1,
     ht.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hzhipi) S_pos_real.le).trans FixedIv.pi_contains.1)⟩
  unfold boundaryStepCase2 at hok; dsimp only at hok
  cases hddi : FixedIv.div (FixedIv.neg (FixedIv.add (FixedIv.sub (sqFast bi.s) (sqFast bj.s)) p.lMaxSq))
      (FixedIv.scaleInt 2 (mulFast (mulFast (sqFast bi.s) bj.s) sd)) with
  | none => simp [hddi] at hok
  | some ddi =>
    cases hddj : FixedIv.div (FixedIv.neg (FixedIv.add (FixedIv.sub (sqFast bj.s) (sqFast bi.s)) p.lMaxSq))
        (FixedIv.scaleInt 2 (mulFast (mulFast (sqFast bj.s) bi.s) sd)) with
    | none => simp [hddi, hddj] at hok
    | some ddj =>
      simp only [hddi, hddj] at hok
      set tgx := FixedIv.add gxi (mulFast (mulFast gd ddi) bi.dsdx)
      set tgy := FixedIv.add gxj (mulFast (mulFast gd ddj) bj.dsdx)
      set ax := mvtAnchor bx tgx
      set ay := mvtAnchor by_ tgy
      set rx := mvtRem bx tgx ax
      set ry := mvtRem by_ tgy ay
      cases hpiL : evalSBetaPt p ax with
      | none => simp [hpiL] at hok
      | some pti =>
        cases hpjL : evalSBetaPt p ay with
        | none => simp [hpiL, hpjL] at hok
        | some ptj =>
          simp only [hpiL, hpjL] at hok
          cases hcA : FixedIv.div (FixedIv.sub (FixedIv.add (sqFast pti.s) (sqFast ptj.s)) p.lMaxSq)
              (FixedIv.scaleInt 2 (mulFast pti.s ptj.s)) with
          | none => simp [hcA] at hok
          | some cA =>
            simp only [hcA] at hok
            cases hdzA : acosFast (clampUnitFast cA) with
            | none => simp [hdzA] at hok
            | some dzA =>
              simp only [hdzA] at hok
              cases hanc : evalBoundaryAnchorIv p branch ax ay dzA with
              | none => simp [hanc] at hok
              | some vr =>
                rcases vr with ⟨va, _⟩
                simp only [hanc] at hok
                have hok_sum : va.hi + rx + ry ≤ boundRaw :=
                  ite_ok_of_else_ne (by split_ifs <;> intro h <;> cases h) hok
                have hup : G xi xj d ≤ G xi xj (δ xi xj) := by
                  have hδ0_in := (hcdl_all xi xj hxi hxj).2.2
                  have hsub : Set.Icc d (δ xi xj) ⊆ Set.Icc 0 Real.pi := fun t ht =>
                    ⟨hd0.trans ht.1, ht.2.trans (hz_dom _ hδ0_in).2⟩
                  have hzsub : ∀ t ∈ Set.Icc d (δ xi xj), zIv.Contains t := fun t ht =>
                    ⟨hzC.1.trans ht.1, ht.2.trans hδ0_in.2⟩
                  have hmono : MonotoneOn (fun t => G xi xj t) (Set.Icc d (δ xi xj)) := by
                    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
                    · exact fun t ht => ((hasDerivWithinAt_geomBoundaryObj_d sp hp.hQ
                        (hsub ht).1 (hsub ht).2 (hpos_all xi xj t hxi hxj (hzsub t ht))).mono hsub).continuousWithinAt
                    · intro t ht; rw [interior_Icc] at ht
                      exact ((hasDerivWithinAt_geomBoundaryObj_d sp hp.hQ (hsub ⟨ht.1.le, ht.2.le⟩).1
                        (hsub ⟨ht.1.le, ht.2.le⟩).2 (hpos_all xi xj t hxi hxj (hzsub t ⟨ht.1.le, ht.2.le⟩))).hasDerivAt
                        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)).differentiableAt.differentiableWithinAt
                    · intro t ht; rw [interior_Icc] at ht
                      have hd' := (hasDerivWithinAt_geomBoundaryObj_d sp hp.hQ (hsub ⟨ht.1.le, ht.2.le⟩).1
                        (hsub ⟨ht.1.le, ht.2.le⟩).2 (hpos_all xi xj t hxi hxj (hzsub t ⟨ht.1.le, ht.2.le⟩))).hasDerivAt
                        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
                      rw [hd'.deriv]
                      exact le_trans (div_nonneg (by exact_mod_cast hgd0) S_pos_real.le)
                        (hgrad_all xi xj t hxi hxj (hzsub t ⟨ht.1.le, ht.2.le⟩)).2.2.1
                  exact hmono ⟨le_rfl, hd_le_δ⟩ ⟨hd_le_δ, le_rfl⟩ hd_le_δ
                have hax := mvtAnchor_mem (g := tgx) hbx_ord
                have hay := mvtAnchor_mem (g := tgy) hby_ord
                have hax_in : bx.Contains ((ax : ℝ) / (S : ℝ)) :=
                  ⟨div_le_div_of_nonneg_right (by exact_mod_cast hax.1) S_pos_real.le,
                   div_le_div_of_nonneg_right (by exact_mod_cast hax.2) S_pos_real.le⟩
                have hay_in : by_.Contains ((ay : ℝ) / (S : ℝ)) :=
                  ⟨div_le_div_of_nonneg_right (by exact_mod_cast hay.1) S_pos_real.le,
                   div_le_div_of_nonneg_right (by exact_mod_cast hay.2) S_pos_real.le⟩
                have hcdA := hcdl_all _ _ hax_in hay_in
                have hδA_dom := hz_dom _ hcdA.2.2
                have hδA_in : dzA.Contains (δ ((ax : ℝ) / (S : ℝ)) ((ay : ℝ) / (S : ℝ))) := by
                  have hciA := evalSBetaPt_sound hp (hbx_bnd.1.trans hax.1) (hax.2.trans hbx_bnd.2) hpiL
                  have hcjA := evalSBetaPt_sound hp (hby_bnd.1.trans hay.1) (hay.2.trans hby_bnd.2) hpjL
                  have hcAC : cA.Contains ((sOfX Q ((ax : ℝ) / (S : ℝ)) ^ 2 +
                      sOfX Q ((ay : ℝ) / (S : ℝ)) ^ 2 - (sp.lMaxSq : ℝ)) /
                      (2 * sOfX Q ((ax : ℝ) / (S : ℝ)) * sOfX Q ((ay : ℝ) / (S : ℝ)))) := by
                    have hnum := sub_contains (add_contains (sqFast_contains hciA.2.2.1) (sqFast_contains hcjA.2.2.1)) hp.cLMaxSq
                    have hden : (FixedIv.scaleInt 2 (mulFast pti.s ptj.s)).Contains
                        (2 * sOfX Q ((ax : ℝ) / (S : ℝ)) * sOfX Q ((ay : ℝ) / (S : ℝ))) := by
                      simpa [mul_assoc] using scaleInt_contains 2 (mulFast_contains hciA.2.2.1 hcjA.2.2.1)
                    exact (div_contains hcA hnum hden).1
                  exact acosFast_contains (clampUnitFast_contains hcAC hcdA.1.le hcdA.2.1.le) hdzA
                have hva := (evalBoundaryAnchorIv_sound hp (hbx_bnd.1.trans hax.1) (hax.2.trans hbx_bnd.2)
                  (hby_bnd.1.trans hay.1) (hay.2.trans hby_bnd.2) hanc hδA_in hδA_dom.1 hδA_dom.2).2
                have hmvt2 := directed_mvt_2d (f := fun u v => G u v (δ u v))
                  (xLo := (bx.lo : ℝ) / (S : ℝ)) (xHi := (bx.hi : ℝ) / (S : ℝ))
                  (yLo := (by_.lo : ℝ) / (S : ℝ)) (yHi := (by_.hi : ℝ) / (S : ℝ))
                  (ax := (ax : ℝ) / (S : ℝ)) (ay := (ay : ℝ) / (S : ℝ)) (x := xi) (y := xj)
                  (gxLo := (tgx.lo : ℝ) / (S : ℝ)) (gxHi := (tgx.hi : ℝ) / (S : ℝ))
                  (gyLo := (tgy.lo : ℝ) / (S : ℝ)) (gyHi := (tgy.hi : ℝ) / (S : ℝ))
                  hax_in.1 hax_in.2 hay_in.1 hay_in.2 hxi.1 hxi.2 hxj.1 hxj.2
                  (fun u hu v hv => by
                    have hcd := hcdl_all u v hu hv
                    have hδd := hasDerivAt_dLen_xi (lMaxSq := (sp.lMaxSq : ℝ)) hp.hQ hcd.1 hcd.2.1
                    have hev : ∀ᶠ t in nhds u, 0 ≤ δ t v ∧ δ t v ≤ Real.pi :=
                      (hδd.continuousAt.eventually (Ioo_mem_nhds (Real.arccos_pos.mpr hcd.2.1) (Real.arccos_lt_pi.mpr hcd.1))).mono
                        fun t ht => ⟨ht.1.le, ht.2.le⟩
                    exact hasDerivAt_surface_xi sp hp.hQ (hpos_all u v (δ u v) hu hv hcd.2.2) hδd hev)
                  (fun u hu v hv => by
                    have hcd := hcdl_all u v hu hv
                    have hδd := hasDerivAt_dLen_xj (lMaxSq := (sp.lMaxSq : ℝ)) hp.hQ hcd.1 hcd.2.1
                    have hev : ∀ᶠ t in nhds v, 0 ≤ δ u t ∧ δ u t ≤ Real.pi :=
                      (hδd.continuousAt.eventually (Ioo_mem_nhds (Real.arccos_pos.mpr hcd.2.1) (Real.arccos_lt_pi.mpr hcd.1))).mono
                        fun t ht => ⟨ht.1.le, ht.2.le⟩
                    exact hasDerivAt_surface_xj sp hp.hQ (hpos_all u v (δ u v) hu hv hcd.2.2) hδd hev)
                  (fun u hu v hv => by
                    have hcd := hcdl_all u v hu hv
                    have hcu := evalSBetaIvFast_sound hp hbi hu
                    have hcv := evalSBetaIvFast_sound hp hbj hv
                    have hddiC : ddi.Contains (-(sOfX Q u ^ 2 - sOfX Q v ^ 2 + (sp.lMaxSq : ℝ)) /
                        (2 * sOfX Q u ^ 2 * sOfX Q v * Real.sin (δ u v))) := by
                      have hnum := neg_contains (add_contains (sub_contains (sqFast_contains hcu.2.2.1) (sqFast_contains hcv.2.2.1)) hp.cLMaxSq)
                      have hden : (FixedIv.scaleInt 2 (mulFast (mulFast (sqFast bi.s) bj.s) sd)).Contains
                          (2 * sOfX Q u ^ 2 * sOfX Q v * Real.sin (δ u v)) :=
                        contains_of_eq (scaleInt_contains 2 (mulFast_contains (mulFast_contains (sqFast_contains hcu.2.2.1) hcv.2.2.1) (hsd_all _ hcd.2.2)))
                          (by dsimp only [δ]; norm_num; ring)
                      exact (div_contains hddi hnum hden).1
                    exact contains_of_eq (add_contains (hgrad_all u v (δ u v) hu hv hcd.2.2).1
                      (mulFast_contains (mulFast_contains (hgrad_all u v (δ u v) hu hv hcd.2.2).2.2 hddiC) hcu.2.2.2.2.1)) (by ring))
                  (fun u hu v hv => by
                    have hcd := hcdl_all u v hu hv
                    have hcu := evalSBetaIvFast_sound hp hbi hu
                    have hcv := evalSBetaIvFast_sound hp hbj hv
                    have hddjC : ddj.Contains (-(sOfX Q v ^ 2 - sOfX Q u ^ 2 + (sp.lMaxSq : ℝ)) /
                        (2 * sOfX Q v ^ 2 * sOfX Q u * Real.sin (δ u v))) := by
                      have hnum := neg_contains (add_contains (sub_contains (sqFast_contains hcv.2.2.1) (sqFast_contains hcu.2.2.1)) hp.cLMaxSq)
                      have hden : (FixedIv.scaleInt 2 (mulFast (mulFast (sqFast bj.s) bi.s) sd)).Contains
                          (2 * sOfX Q v ^ 2 * sOfX Q u * Real.sin (δ u v)) :=
                        contains_of_eq (scaleInt_contains 2 (mulFast_contains (mulFast_contains (sqFast_contains hcv.2.2.1) hcu.2.2.1) (hsd_all _ hcd.2.2)))
                          (by dsimp only [δ]; norm_num; ring)
                      exact (div_contains hddj hnum hden).1
                    exact contains_of_eq (add_contains (hgrad_all u v (δ u v) hu hv hcd.2.2).2.1
                      (mulFast_contains (mulFast_contains (hgrad_all u v (δ u v) hu hv hcd.2.2).2.2 hddjC) hcv.2.2.2.2.1)) (by ring))
                have hrb_x := mvtRem_bounds_mul (g := tgx) hax
                have hrb_y := mvtRem_bounds_mul (g := tgy) hay
                have hsumR : (va.hi : ℝ) / (S : ℝ) + (rx : ℝ) / (S : ℝ) + (ry : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
                  have h1 : (((va.hi + rx + ry : Int) : ℝ)) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) :=
                    div_le_div_of_nonneg_right (by exact_mod_cast hok_sum) S_pos_real.le
                  push_cast at h1; linarith [add_div (va.hi : ℝ) (rx : ℝ) (S : ℝ),
                    add_div ((va.hi : ℝ) + (rx : ℝ)) (ry : ℝ) (S : ℝ)]
                linarith [hup, hmvt2, hva.2, hrb_x, hrb_y, hsumR]

private theorem boundaryStepCase3_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {boundRaw : Int} {b' : Box3} {bx by_ zIv : FixedIv}
    {bi bj : SBetaIvFast} {gxi gxj gd : FixedIv} {branch : Nat}
    {xi xj d : ℝ}
    (hbx_ord : bx.lo ≤ bx.hi) (hby_ord : by_.lo ≤ by_.hi)
    (hbx_bnd : 0 ≤ bx.lo ∧ bx.hi ≤ piLo) (hby_bnd : 0 ≤ by_.lo ∧ by_.hi ≤ piLo)
    (hzlo0 : 0 ≤ zIv.lo) (hzhipi : zIv.hi ≤ piLo)
    (hbi : evalSBetaIvFast p bx = some bi) (hbj : evalSBetaIvFast p by_ = some bj)
    (hxi : bx.Contains xi) (hxj : by_.Contains xj) (hzC : zIv.Contains d)
    (hd1 : d ≤ Real.pi)
    (henf : sp.enforceLo = true → |betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi - betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj| ≤ d)
    (henfP : p.enforceLo = true) (hgdN : gd.hi ≤ 0)
    (hsep : (by_.hi ≤ bx.lo ∧ (bx.hi ≤ p.dMax.lo ∨ bj.beta.hi ≤ bi.beta.lo)) ∨
            (bx.hi ≤ by_.lo ∧ (by_.hi ≤ p.dMax.lo ∨ bi.beta.hi ≤ bj.beta.lo)))
    (hloL : zIv.lo ≤ max 0 (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi)))
    (hhiL : max (bi.beta.hi - bj.beta.lo) (bj.beta.hi - bi.beta.lo) ≤ zIv.hi)
    (hpos_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgrad_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
      gxi.Contains (dSmoothBoundaryDxi sp u v t) ∧ gxj.Contains (dSmoothBoundaryDxj sp u v t) ∧
      gd.Contains (dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t))
    (hok : boundaryStepCase3 p boundRaw b' bx by_ bi bj gxi gxj gd branch = .ok) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d
      (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set G : ℝ → ℝ → ℝ → ℝ := fun u v t =>
    boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) t (geomEtaI (sOfX Q u) (sOfX Q v) t)
  have hz_dom : ∀ t, zIv.Contains t → 0 ≤ t ∧ t ≤ Real.pi := fun t ht =>
    ⟨le_trans (div_nonneg (by exact_mod_cast hzlo0) S_pos_real.le) ht.1,
     ht.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hzhipi) S_pos_real.le).trans FixedIv.pi_contains.1)⟩
  unfold boundaryStepCase3 at hok; dsimp only at hok
  set sgn : Int := if by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo) then 1 else -1
  set tgx := FixedIv.add gxi (FixedIv.scaleInt sgn (mulFast gd bi.dbdx))
  set tgy := FixedIv.add gxj (FixedIv.scaleInt (-sgn) (mulFast gd bj.dbdx))
  set ax := mvtAnchor bx tgx
  set ay := mvtAnchor by_ tgy
  set rx := mvtRem bx tgx ax
  set ry := mvtRem by_ tgy ay
  cases hpi3 : evalSBetaPt p ax with
  | none => simp [hpi3] at hok
  | some pti =>
    cases hpj3 : evalSBetaPt p ay with
    | none => simp [hpi3, hpj3] at hok
    | some ptj =>
      simp only [hpi3, hpj3] at hok
      set dzA := FixedIv.clampNonneg (if sgn > 0 then FixedIv.sub pti.beta ptj.beta else FixedIv.sub ptj.beta pti.beta)
      cases hanc : evalBoundaryAnchorIv p branch ax ay dzA with
      | none => simp [hanc] at hok
      | some vr =>
        rcases vr with ⟨va, _⟩
        simp only [hanc] at hok
        have hok_sum : va.hi + rx + ry ≤ boundRaw :=
          ite_ok_of_else_ne (by split_ifs <;> intro h <;> cases h) hok
        set δ : ℝ → ℝ → ℝ := fun u v => (sgn : ℝ) * (betaOfX Q u - betaOfX Q v)
        have hδ_nn : ∀ u v, bx.Contains u → by_.Contains v → 0 ≤ δ u v := by
          intro u v hu hv
          have hcu := evalSBetaIvFast_sound hp hbi hu
          have hcv := evalSBetaIvFast_sound hp hbj hv
          by_cases hs1 : (by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo)) = true
          · have hsgn1 : sgn = 1 := by dsimp only [sgn]; simp [hs1]
            dsimp only [δ]; rw [hsgn1]; norm_num
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs1
            rcases hs1.2 with hdm | hbe
            · have hvu : v ≤ u := hv.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hs1.1) S_pos_real.le).trans hu.1)
              have hu_dm : u ≤ xMax Q := hu.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hdm) S_pos_real.le).trans hp.cDMax.1)
              exact betaOfX_mono_Icc_dMax hp.hQ hcv.1 hvu hu_dm
            · exact hcv.2.2.2.1.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hbe) S_pos_real.le).trans hcu.2.2.2.1.1)
          · have hsgnm : sgn = -1 := by dsimp only [sgn]; rw [Bool.eq_false_iff.mpr hs1]; simp
            dsimp only [δ]; rw [hsgnm]; norm_num
            have hs2 : bx.hi ≤ by_.lo ∧ (by_.hi ≤ p.dMax.lo ∨ bi.beta.hi ≤ bj.beta.lo) :=
              hsep.resolve_left (fun h => hs1 (by simp [h.1, h.2]))
            rcases hs2.2 with hdm | hbe
            · have huv : u ≤ v := hu.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hs2.1) S_pos_real.le).trans hv.1)
              have hv_dm : v ≤ xMax Q := hv.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hdm) S_pos_real.le).trans hp.cDMax.1)
              exact betaOfX_mono_Icc_dMax hp.hQ hcu.1 huv hv_dm
            · exact hcu.2.2.2.1.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hbe) S_pos_real.le).trans hcv.2.2.2.1.1)
        have hδ_eq_abs : ∀ u v, bx.Contains u → by_.Contains v → δ u v = |betaOfX Q u - betaOfX Q v| := by
          intro u v hu hv
          have hnn := hδ_nn u v hu hv
          by_cases hs1 : sgn = 1
          · dsimp only [δ] at hnn ⊢; rw [hs1] at hnn ⊢; norm_num at hnn ⊢; exact (abs_of_nonneg (by linarith)).symm
          · have hsgnm : sgn = -1 := by dsimp only [sgn] at hs1 ⊢; split_ifs at hs1 ⊢ <;> omega
            dsimp only [δ] at hnn ⊢; rw [hsgnm] at hnn ⊢; norm_num at hnn ⊢; rw [abs_of_nonpos (by linarith)]; ring
        have hδ_in : ∀ u v, bx.Contains u → by_.Contains v → zIv.Contains (δ u v) := by
          intro u v hu hv
          have hcu := evalSBetaIvFast_sound hp hbi hu
          have hcv := evalSBetaIvFast_sound hp hbj hv
          rw [hδ_eq_abs u v hu hv]
          constructor
          · have h1 : (zIv.lo : ℝ) / (S : ℝ) ≤ ((max 0 (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi)) : Int) : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hloL) S_pos_real.le
            rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le, Int.cast_zero, zero_div] at h1
            have h2 : max 0 (((max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi) : Int) : ℝ) / (S : ℝ)) ≤
                |betaOfX Q u - betaOfX Q v| := by
              refine max_le (abs_nonneg _) ?_
              rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
              refine max_le ?_ ?_
              · push_cast; rw [sub_div]; exact (by linarith [hcu.2.2.2.1.1, hcv.2.2.2.1.2] : _ ≤ betaOfX Q u - betaOfX Q v).trans (le_abs_self _)
              · push_cast; rw [sub_div]; exact (by linarith [hcv.2.2.2.1.1, hcu.2.2.2.1.2] : _ ≤ -(betaOfX Q u - betaOfX Q v)).trans (neg_le_abs _)
            exact h1.trans h2
          · have h1 : ((max (bi.beta.hi - bj.beta.lo) (bj.beta.hi - bi.beta.lo) : Int) : ℝ) / (S : ℝ) ≤ (zIv.hi : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hhiL) S_pos_real.le
            rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le] at h1
            have h2 : |betaOfX Q u - betaOfX Q v| ≤
                max (((bi.beta.hi - bj.beta.lo : Int) : ℝ) / (S : ℝ)) (((bj.beta.hi - bi.beta.lo : Int) : ℝ) / (S : ℝ)) := by
              rw [abs_le]; constructor
              · have : betaOfX Q v - betaOfX Q u ≤ ((bj.beta.hi - bi.beta.lo : Int) : ℝ) / (S : ℝ) := by
                  push_cast; rw [sub_div]; linarith [hcv.2.2.2.1.2, hcu.2.2.2.1.1]
                linarith [le_max_right (((bi.beta.hi - bj.beta.lo : Int) : ℝ) / (S : ℝ)) (((bj.beta.hi - bi.beta.lo : Int) : ℝ) / (S : ℝ))]
              · have : betaOfX Q u - betaOfX Q v ≤ ((bi.beta.hi - bj.beta.lo : Int) : ℝ) / (S : ℝ) := by
                  push_cast; rw [sub_div]; linarith [hcu.2.2.2.1.2, hcv.2.2.2.1.1]
                exact this.trans (le_max_left _ _)
            exact h2.trans h1
        have hδ_le_d : δ xi xj ≤ d := by rw [hδ_eq_abs xi xj hxi hxj]; exact henf (hp.enf_eq ▸ henfP)
        have hdown : G xi xj d ≤ G xi xj (δ xi xj) := by
          have hδ0_in := hδ_in xi xj hxi hxj
          have hsub : Set.Icc (δ xi xj) d ⊆ Set.Icc 0 Real.pi := fun t ht => ⟨(hδ_nn xi xj hxi hxj).trans ht.1, ht.2.trans hd1⟩
          have hzsub : ∀ t ∈ Set.Icc (δ xi xj) d, zIv.Contains t := fun t ht => ⟨hδ0_in.1.trans ht.1, ht.2.trans hzC.2⟩
          have hanti : AntitoneOn (fun t => G xi xj t) (Set.Icc (δ xi xj) d) := by
            apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            · exact fun t ht => ((hasDerivWithinAt_geomBoundaryObj_d sp hp.hQ
                (hsub ht).1 (hsub ht).2 (hpos_all xi xj t hxi hxj (hzsub t ht))).mono hsub).continuousWithinAt
            · intro t ht; rw [interior_Icc] at ht
              exact ((hasDerivWithinAt_geomBoundaryObj_d sp hp.hQ (hsub ⟨ht.1.le, ht.2.le⟩).1
                (hsub ⟨ht.1.le, ht.2.le⟩).2 (hpos_all xi xj t hxi hxj (hzsub t ⟨ht.1.le, ht.2.le⟩))).hasDerivAt
                (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)).differentiableAt.differentiableWithinAt
            · intro t ht; rw [interior_Icc] at ht
              have hd' := (hasDerivWithinAt_geomBoundaryObj_d sp hp.hQ (hsub ⟨ht.1.le, ht.2.le⟩).1
                (hsub ⟨ht.1.le, ht.2.le⟩).2 (hpos_all xi xj t hxi hxj (hzsub t ⟨ht.1.le, ht.2.le⟩))).hasDerivAt
                (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
              rw [hd'.deriv]
              exact (hgrad_all xi xj t hxi hxj (hzsub t ⟨ht.1.le, ht.2.le⟩)).2.2.2.trans
                (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hgdN) S_pos_real.le)
          exact hanti ⟨le_rfl, hδ_le_d⟩ ⟨hδ_le_d, le_rfl⟩ hδ_le_d
        have hax := mvtAnchor_mem (g := tgx) hbx_ord
        have hay := mvtAnchor_mem (g := tgy) hby_ord
        have hax_in : bx.Contains ((ax : ℝ) / (S : ℝ)) :=
          ⟨div_le_div_of_nonneg_right (by exact_mod_cast hax.1) S_pos_real.le,
           div_le_div_of_nonneg_right (by exact_mod_cast hax.2) S_pos_real.le⟩
        have hay_in : by_.Contains ((ay : ℝ) / (S : ℝ)) :=
          ⟨div_le_div_of_nonneg_right (by exact_mod_cast hay.1) S_pos_real.le,
           div_le_div_of_nonneg_right (by exact_mod_cast hay.2) S_pos_real.le⟩
        have hδA_dom := hz_dom _ (hδ_in _ _ hax_in hay_in)
        have hδA_in : dzA.Contains (δ ((ax : ℝ) / (S : ℝ)) ((ay : ℝ) / (S : ℝ))) := by
          have hciA := evalSBetaPt_sound hp (hbx_bnd.1.trans hax.1) (hax.2.trans hbx_bnd.2) hpi3
          have hcjA := evalSBetaPt_sound hp (hby_bnd.1.trans hay.1) (hay.2.trans hby_bnd.2) hpj3
          dsimp only [dzA]
          refine clampNonneg_contains ?_ (hδ_nn _ _ hax_in hay_in)
          by_cases hs1 : sgn > 0
          · have hsg : sgn = 1 := by dsimp only [sgn] at hs1 ⊢; split_ifs at hs1 ⊢ <;> omega
            simp only [hs1, ↓reduceIte]; dsimp only [δ]; rw [hsg]; norm_num
            exact sub_contains hciA.2.2.2 hcjA.2.2.2
          · have hsg : sgn = -1 := by dsimp only [sgn] at hs1 ⊢; split_ifs at hs1 ⊢ <;> omega
            simp only [hs1, ↓reduceIte]; dsimp only [δ]; rw [hsg]; norm_num
            exact contains_of_eq (sub_contains hcjA.2.2.2 hciA.2.2.2) (by ring)
        have hva := (evalBoundaryAnchorIv_sound hp (hbx_bnd.1.trans hax.1) (hax.2.trans hbx_bnd.2)
          (hby_bnd.1.trans hay.1) (hay.2.trans hby_bnd.2) hanc hδA_in hδA_dom.1 hδA_dom.2).2
        have hlt_pi : ∀ u v, bx.Contains u → by_.Contains v → δ u v < Real.pi := by
          intro u v hu hv
          have hnum : (piLo : ℝ) / (S : ℝ) < (piLo128 : ℝ) / (S2 : ℝ) := by norm_num [piLo, piLo128, S, S2]
          exact (hδ_in u v hu hv).2.trans_lt
            ((div_le_div_of_nonneg_right (by exact_mod_cast hzhipi) S_pos_real.le).trans_lt (hnum.trans piLo128_lt_pi))
        have hcb : Continuous (betaOfX Q) := by
          unfold betaOfX
          exact Real.continuous_arctan.comp (Real.continuous_sin.div (continuous_const.sub Real.continuous_cos)
            (fun t => (Q_sub_cos_pos hp.hQ).ne'))
        have hstepX := directed_mvt_1d_Ioo (f := fun u => G u xj (δ u xj))
          (f' := fun u => dSmoothBoundaryDxi sp u xj (δ u xj) + dBoundaryDd sp (sOfX Q u) (sOfX Q xj) (δ u xj) *
            ((sgn : ℝ) * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)))
          (lo := (bx.lo : ℝ) / (S : ℝ)) (hi := (bx.hi : ℝ) / (S : ℝ)) (a := (ax : ℝ) / (S : ℝ))
          (gLo := (tgx.lo : ℝ) / (S : ℝ)) (gHi := (tgx.hi : ℝ) / (S : ℝ)) (x := xi)
          hax_in.1 hax_in.2 hxi.1 hxi.2
          (fun u hu => (continuousAt_geomBoundary_slice sp hp.hQ
            (uF := fun t => t) (vF := fun _ => xj) (dF := fun t => δ t xj)
            continuousAt_id continuousAt_const
            (by dsimp only [δ]; exact continuousAt_const.mul (hcb.continuousAt.sub continuousAt_const))
            (hpos_all u xj (δ u xj) hu hxj (hδ_in u xj hu hxj))).continuousWithinAt)
          (fun u hu => by
            have huI : bx.Contains u := ⟨hu.1.le, hu.2.le⟩
            have hδd : HasDerivAt (fun t => δ t xj) ((sgn : ℝ) * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)) u := by
              dsimp only [δ]; simpa using ((hasDerivAt_betaOfX hp.hQ).sub_const (betaOfX Q xj)).const_mul (sgn : ℝ)
            have hev : ∀ᶠ t in nhds u, 0 ≤ δ t xj ∧ δ t xj ≤ Real.pi :=
              Filter.mem_of_superset (Icc_mem_nhds hu.1 hu.2) fun t ht => ⟨hδ_nn t xj ht hxj, (hlt_pi t xj ht hxj).le⟩
            exact hasDerivAt_surface_xi sp hp.hQ (hpos_all u xj (δ u xj) huI hxj (hδ_in u xj huI hxj)) hδd hev)
          (fun u hu => by
            have huI : bx.Contains u := ⟨hu.1.le, hu.2.le⟩
            exact contains_of_eq (add_contains (hgrad_all u xj (δ u xj) huI hxj (hδ_in u xj huI hxj)).1
              (scaleInt_contains sgn (mulFast_contains (hgrad_all u xj (δ u xj) huI hxj (hδ_in u xj huI hxj)).2.2
                (evalSBetaIvFast_sound hp hbi huI).2.2.2.2.2))) (by ring))
        have hstepY := directed_mvt_1d_Ioo (f := fun v => G ((ax : ℝ) / (S : ℝ)) v (δ ((ax : ℝ) / (S : ℝ)) v))
          (f' := fun v => dSmoothBoundaryDxj sp ((ax : ℝ) / (S : ℝ)) v (δ ((ax : ℝ) / (S : ℝ)) v) +
            dBoundaryDd sp (sOfX Q ((ax : ℝ) / (S : ℝ))) (sOfX Q v) (δ ((ax : ℝ) / (S : ℝ)) v) *
            ((-(sgn : ℝ)) * ((Q * Real.cos v - 1) / sOfX Q v ^ 2)))
          (lo := (by_.lo : ℝ) / (S : ℝ)) (hi := (by_.hi : ℝ) / (S : ℝ)) (a := (ay : ℝ) / (S : ℝ))
          (gLo := (tgy.lo : ℝ) / (S : ℝ)) (gHi := (tgy.hi : ℝ) / (S : ℝ)) (x := xj)
          hay_in.1 hay_in.2 hxj.1 hxj.2
          (fun v hv => (continuousAt_geomBoundary_slice sp hp.hQ
            (uF := fun _ => (ax : ℝ) / (S : ℝ)) (vF := fun t => t) (dF := fun t => δ ((ax : ℝ) / (S : ℝ)) t)
            continuousAt_const continuousAt_id
            (by dsimp only [δ]; exact continuousAt_const.mul (continuousAt_const.sub hcb.continuousAt))
            (hpos_all _ v (δ _ v) hax_in hv (hδ_in _ v hax_in hv))).continuousWithinAt)
          (fun v hv => by
            have hvI : by_.Contains v := ⟨hv.1.le, hv.2.le⟩
            have hδd : HasDerivAt (fun t => δ ((ax : ℝ) / (S : ℝ)) t)
                ((-(sgn : ℝ)) * ((Q * Real.cos v - 1) / sOfX Q v ^ 2)) v := by
              dsimp only [δ]
              exact (((hasDerivAt_const v (betaOfX Q ((ax : ℝ) / (S : ℝ)))).sub (hasDerivAt_betaOfX hp.hQ)).const_mul (sgn : ℝ)).congr_deriv (by ring)
            have hev : ∀ᶠ t in nhds v, 0 ≤ δ ((ax : ℝ) / (S : ℝ)) t ∧ δ ((ax : ℝ) / (S : ℝ)) t ≤ Real.pi :=
              Filter.mem_of_superset (Icc_mem_nhds hv.1 hv.2) fun t ht => ⟨hδ_nn _ t hax_in ht, (hlt_pi _ t hax_in ht).le⟩
            exact hasDerivAt_surface_xj sp hp.hQ (hpos_all _ v (δ _ v) hax_in hvI (hδ_in _ v hax_in hvI)) hδd hev)
          (fun v hv => by
            have hvI : by_.Contains v := ⟨hv.1.le, hv.2.le⟩
            exact contains_of_eq (add_contains (hgrad_all _ v (δ _ v) hax_in hvI (hδ_in _ v hax_in hvI)).2.1
              (scaleInt_contains (-sgn) (mulFast_contains (hgrad_all _ v (δ _ v) hax_in hvI (hδ_in _ v hax_in hvI)).2.2
                (evalSBetaIvFast_sound hp hbj hvI).2.2.2.2.2))) (by push_cast; ring))
        have hrb_x := mvtRem_bounds_mul (g := tgx) hax
        have hrb_y := mvtRem_bounds_mul (g := tgy) hay
        have hsumR : (va.hi : ℝ) / (S : ℝ) + (rx : ℝ) / (S : ℝ) + (ry : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
          have h1 : (((va.hi + rx + ry : Int) : ℝ)) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hok_sum) S_pos_real.le
          push_cast at h1; linarith [add_div (va.hi : ℝ) (rx : ℝ) (S : ℝ),
            add_div ((va.hi : ℝ) + (rx : ℝ)) (ry : ℝ) (S : ℝ)]
        linarith [hdown, hstepX, hstepY, hva.2, hrb_x, hrb_y, hsumR]

private theorem boundaryStepCase4_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {boundRaw : Int} {b' : Box3} {bx by_ zIv : FixedIv}
    {gxi gxj gd : FixedIv} {branch : Nat} {xi xj d : ℝ}
    (hbx_ord : bx.lo ≤ bx.hi) (hby_ord : by_.lo ≤ by_.hi) (hz_ord : zIv.lo ≤ zIv.hi)
    (hbx_bnd : 0 ≤ bx.lo ∧ bx.hi ≤ piLo) (hby_bnd : 0 ≤ by_.lo ∧ by_.hi ≤ piLo)
    (hzlo0 : 0 ≤ zIv.lo) (hzhipi : zIv.hi ≤ piLo)
    (hxi : bx.Contains xi) (hxj : by_.Contains xj) (hzC : zIv.Contains d)
    (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hcond_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
      SmoothBranchCond branch (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgrad_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
      gxi.Contains (dSmoothBoundaryDxi sp u v t) ∧ gxj.Contains (dSmoothBoundaryDxj sp u v t) ∧
      gd.Contains (dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t))
    (hok : boundaryStepCase4 p boundRaw b' bx by_ zIv gxi gxj gd branch = .ok) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d
      (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hz_dom : ∀ t, zIv.Contains t → 0 ≤ t ∧ t ≤ Real.pi := fun t ht =>
    ⟨le_trans (div_nonneg (by exact_mod_cast hzlo0) S_pos_real.le) ht.1,
     ht.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hzhipi) S_pos_real.le).trans FixedIv.pi_contains.1)⟩
  unfold boundaryStepCase4 at hok; dsimp only at hok
  set ax := mvtAnchor bx gxi
  set ay := mvtAnchor by_ gxj
  set az := mvtAnchor zIv gd
  set rx := mvtRem bx gxi ax
  set ry := mvtRem by_ gxj ay
  set rz := mvtRem zIv gd az
  cases hanc : evalBoundaryAnchorIv p branch ax ay (FixedIv.point az) with
  | none => simp [hanc] at hok
  | some vr =>
    rcases vr with ⟨va, _⟩
    simp only [hanc] at hok
    have hok_sum : va.hi + rx + ry + rz ≤ boundRaw :=
      ite_ok_of_else_ne (by split_ifs <;> intro h <;> cases h) hok
    have hax := mvtAnchor_mem (g := gxi) hbx_ord
    have hay := mvtAnchor_mem (g := gxj) hby_ord
    have haz := mvtAnchor_mem (g := gd) hz_ord
    have hax_in : bx.Contains ((ax : ℝ) / (S : ℝ)) :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast hax.1) S_pos_real.le,
       div_le_div_of_nonneg_right (by exact_mod_cast hax.2) S_pos_real.le⟩
    have hay_in : by_.Contains ((ay : ℝ) / (S : ℝ)) :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast hay.1) S_pos_real.le,
       div_le_div_of_nonneg_right (by exact_mod_cast hay.2) S_pos_real.le⟩
    have haz_in : zIv.Contains ((az : ℝ) / (S : ℝ)) :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast haz.1) S_pos_real.le,
       div_le_div_of_nonneg_right (by exact_mod_cast haz.2) S_pos_real.le⟩
    have haz_dom := hz_dom _ haz_in
    have hva := (evalBoundaryAnchorIv_sound hp (hbx_bnd.1.trans hax.1) (hax.2.trans hbx_bnd.2)
      (hby_bnd.1.trans hay.1) (hay.2.trans hby_bnd.2) hanc (point_contains az) haz_dom.1 haz_dom.2).2
    have hmvt3 := directed_mvt_3d (f := fun u v t => smoothBoundaryObj sp branch u v t)
      (xLo := (bx.lo : ℝ) / (S : ℝ)) (xHi := (bx.hi : ℝ) / (S : ℝ))
      (yLo := (by_.lo : ℝ) / (S : ℝ)) (yHi := (by_.hi : ℝ) / (S : ℝ))
      (zLo := (zIv.lo : ℝ) / (S : ℝ)) (zHi := (zIv.hi : ℝ) / (S : ℝ))
      (ax := (ax : ℝ) / (S : ℝ)) (ay := (ay : ℝ) / (S : ℝ)) (az := (az : ℝ) / (S : ℝ))
      (gxLo := (gxi.lo : ℝ) / (S : ℝ)) (gxHi := (gxi.hi : ℝ) / (S : ℝ))
      (gyLo := (gxj.lo : ℝ) / (S : ℝ)) (gyHi := (gxj.hi : ℝ) / (S : ℝ))
      (gzLo := (gd.lo : ℝ) / (S : ℝ)) (gzHi := (gd.hi : ℝ) / (S : ℝ))
      (x := xi) (y := xj) (z := d)
      hax_in.1 hax_in.2 hay_in.1 hay_in.2 haz_in.1 haz_in.2 hxi.1 hxi.2 hxj.1 hxj.2 hzC.1 hzC.2
      (fun u hu v hv t ht => hasDerivAt_smoothBoundaryObj_xi hp.hQ (hcond_all u v t hu hv ht))
      (fun u hu v hv t ht => hasDerivAt_smoothBoundaryObj_xj hp.hQ (hcond_all u v t hu hv ht))
      (fun u hu v hv t ht => hasDerivAt_smoothBoundaryObj_d (hcond_all u v t hu hv ht))
      (fun u hu v hv t ht => (hgrad_all u v t hu hv ht).1)
      (fun u hu v hv t ht => (hgrad_all u v t hu hv ht).2.1)
      (fun u hu v hv t ht => (hgrad_all u v t hu hv ht).2.2)
    have hsm_eq_self : smoothBoundaryObj sp branch xi xj d =
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) := by
      unfold smoothBoundaryObj; dsimp only
      rw [smoothEtaI_eq_geom (sOfX_pos hp.hQ).le (sOfX_pos hp.hQ).le hd0 hd1 (hcond_all xi xj d hxi hxj hzC)]
    have hsm_eq_anc : smoothBoundaryObj sp branch ((ax : ℝ) / (S : ℝ)) ((ay : ℝ) / (S : ℝ)) ((az : ℝ) / (S : ℝ)) =
        boundaryObj sp (sOfX Q ((ax : ℝ) / (S : ℝ))) (sOfX Q ((ay : ℝ) / (S : ℝ)))
          (betaOfX Q ((ax : ℝ) / (S : ℝ))) (betaOfX Q ((ay : ℝ) / (S : ℝ))) ((az : ℝ) / (S : ℝ))
          (geomEtaI (sOfX Q ((ax : ℝ) / (S : ℝ))) (sOfX Q ((ay : ℝ) / (S : ℝ))) ((az : ℝ) / (S : ℝ))) := by
      unfold smoothBoundaryObj; dsimp only
      rw [smoothEtaI_eq_geom (sOfX_pos hp.hQ).le (sOfX_pos hp.hQ).le haz_dom.1 haz_dom.2 (hcond_all _ _ _ hax_in hay_in haz_in)]
    have hrb_x := mvtRem_bounds_mul (g := gxi) hax
    have hrb_y := mvtRem_bounds_mul (g := gxj) hay
    have hrb_z := mvtRem_bounds_mul (g := gd) haz
    have hsumR : (va.hi : ℝ) / (S : ℝ) + (rx : ℝ) / (S : ℝ) + (ry : ℝ) / (S : ℝ) + (rz : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
      have h1 : (((va.hi + rx + ry + rz : Int) : ℝ)) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hok_sum) S_pos_real.le
      push_cast at h1; linarith [add_div (va.hi : ℝ) (rx : ℝ) (S : ℝ),
        add_div ((va.hi : ℝ) + (rx : ℝ)) (ry : ℝ) (S : ℝ),
        add_div ((va.hi : ℝ) + (rx : ℝ) + (ry : ℝ)) (rz : ℝ) (S : ℝ)]
    rw [hsm_eq_self, hsm_eq_anc] at hmvt3; linarith [hva.2]

private theorem boundaryStepCase1_split_eq {p : FastBoundaryIv} {boundRaw : Int} {b' bOut : Box3}
    {bx by_ : FixedIv} {bi bj : SBetaIvFast} {gxi gxj gd : FixedIv} {branch ax : Nat}
    (h : boundaryStepCase1 p boundRaw b' bx by_ bi bj gxi gxj gd branch = .split ax bOut) : bOut = b' := by
  unfold boundaryStepCase1 at h; dsimp only at h
  generalize evalSBetaPt p _ = o1 at h; cases o1 with
  | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
  | some pti =>
    generalize evalSBetaPt p _ = o2 at h; cases o2 with
    | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
    | some ptj =>
      dsimp only at h
      generalize evalBoundaryAnchorIv p _ _ _ _ = o3 at h; cases o3 with
      | none => exact (StepRes.split.inj h).2.symm
      | some vr =>
        rcases vr with ⟨va, r2a⟩
        refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
        exact ite_split_eq (fun h => by cases h) (fun h => (StepRes.split.inj h).2.symm) h

private theorem boundaryStepCase2_split_eq {p : FastBoundaryIv} {boundRaw : Int} {b' bOut : Box3}
    {bx by_ : FixedIv} {bi bj : SBetaIvFast} {sd gxi gxj gd : FixedIv} {branch ax : Nat}
    (h : boundaryStepCase2 p boundRaw b' bx by_ bi bj sd gxi gxj gd branch = .split ax bOut) : bOut = b' := by
  unfold boundaryStepCase2 at h; dsimp only at h
  generalize FixedIv.div _ _ = d1 at h; cases d1 with
  | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
  | some ddi =>
    generalize FixedIv.div _ _ = d2 at h; cases d2 with
    | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
    | some ddj =>
      dsimp only at h
      generalize evalSBetaPt p _ = o1 at h; cases o1 with
      | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
      | some pti =>
        generalize evalSBetaPt p _ = o2 at h; cases o2 with
        | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
        | some ptj =>
          dsimp only at h
          generalize FixedIv.div _ _ = o3 at h; cases o3 with
          | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
          | some cA =>
            dsimp only at h
            generalize acosFast _ = o4 at h; cases o4 with
            | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
            | some dzA =>
              dsimp only at h
              generalize evalBoundaryAnchorIv p _ _ _ _ = o5 at h; cases o5 with
              | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
              | some vr =>
                rcases vr with ⟨va, _⟩; dsimp only at h
                refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
                exact ite_split_eq (fun h => by cases h) (fun h => (StepRes.split.inj h).2.symm) h

private theorem boundaryStepCase3_split_eq {p : FastBoundaryIv} {boundRaw : Int} {b' bOut : Box3}
    {bx by_ : FixedIv} {bi bj : SBetaIvFast} {gxi gxj gd : FixedIv} {branch ax : Nat}
    (h : boundaryStepCase3 p boundRaw b' bx by_ bi bj gxi gxj gd branch = .split ax bOut) : bOut = b' := by
  unfold boundaryStepCase3 at h; dsimp only at h
  generalize evalSBetaPt p _ = o1 at h; cases o1 with
  | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
  | some pti =>
    generalize evalSBetaPt p _ = o2 at h; cases o2 with
    | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
    | some ptj =>
      dsimp only at h
      generalize evalBoundaryAnchorIv p _ _ _ _ = o3 at h; cases o3 with
      | none => exact (StepRes.split.inj h).2.symm
      | some vr =>
        rcases vr with ⟨va, r2a⟩
        refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
        exact ite_split_eq (fun h => by cases h) (fun h => (StepRes.split.inj h).2.symm) h

private theorem boundaryStepCase4_split_eq {p : FastBoundaryIv} {boundRaw : Int} {b' bOut : Box3}
    {bx by_ zIv : FixedIv} {gxi gxj gd : FixedIv} {branch ax : Nat}
    (h : boundaryStepCase4 p boundRaw b' bx by_ zIv gxi gxj gd branch = .split ax bOut) : bOut = b' := by
  unfold boundaryStepCase4 at h; dsimp only at h
  generalize evalBoundaryAnchorIv p _ _ _ _ = o1 at h; cases o1 with
  | none => exact (StepRes.split.inj h).2.symm
  | some vr =>
    rcases vr with ⟨va, r2a⟩
    refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
    exact ite_split_eq (fun h => by cases h) (fun h => (StepRes.split.inj h).2.symm) h

theorem boundaryStepBox_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {boundRaw : Int} {b : Box3} :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let BoxOk (bx : Box3) : Prop := ∀ xi xj d, BoundaryXDom sp xi xj d → bx.Contains xi xj d →
      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d
        (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (boundRaw : ℝ) / (S : ℝ)
    (boundaryStepBox p boundRaw b = .ok → BoxOk b) ∧
    (∀ ax bOut, boundaryStepBox p boundRaw b = .split ax bOut → BoxOk bOut → BoxOk b) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set bx : FixedIv := ⟨b.x.lo, min b.x.hi p.dMax.hi⟩
  set by_ : FixedIv := ⟨b.y.lo, min b.y.hi p.dMax.hi⟩
  -- Shared tightening lemma: any feasible `(xi, xj, d) ∈ b` survives every pruning check and lies in `b'`.
  have htight : ∀ {xi xj d}, BoundaryXDom sp xi xj d → b.Contains xi xj d →
      (b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo) = false ∧
      (b.z.hi < 0 || p.dMax.hi < b.x.lo || p.dMax.hi < b.y.lo) = false ∧
      bx.Contains xi ∧ by_.Contains xj := by
    intro xi xj d hdom hb
    rcases hdom with ⟨hxi0, hxi1, hxj0, hxj1, hd0, _, _, _, _, _⟩
    have hox : b.x.lo ≤ b.x.hi := by have h := (contains_iff_mul b.x xi).mp hb.1; exact_mod_cast (h.1.trans h.2)
    have hoy : b.y.lo ≤ b.y.hi := by have h := (contains_iff_mul b.y xj).mp hb.2.1; exact_mod_cast (h.1.trans h.2)
    have hoz : b.z.lo ≤ b.z.hi := by have h := (contains_iff_mul b.z d).mp hb.2.2; exact_mod_cast (h.1.trans h.2)
    have hzh : 0 ≤ b.z.hi := by
      have h0 : (0 : ℝ) ≤ (b.z.hi : ℝ) := by linarith [(le_div_iff₀ S_pos_real).mp (hd0.trans hb.2.2.2)]
      exact_mod_cast h0
    have hxl : b.x.lo ≤ p.dMax.hi := by
      have h0 : (b.x.lo : ℝ) ≤ (p.dMax.hi : ℝ) :=
        (div_le_div_iff_of_pos_right S_pos_real).mp (hb.1.1.trans (hxi1.trans hp.cDMax.2))
      exact_mod_cast h0
    have hyl : b.y.lo ≤ p.dMax.hi := by
      have h0 : (b.y.lo : ℝ) ≤ (p.dMax.hi : ℝ) :=
        (div_le_div_iff_of_pos_right S_pos_real).mp (hb.2.1.1.trans (hxj1.trans hp.cDMax.2))
      exact_mod_cast h0
    refine ⟨by simp [not_lt.mpr hox, not_lt.mpr hoy, not_lt.mpr hoz],
      by simp [not_lt.mpr hzh, not_lt.mpr hxl, not_lt.mpr hyl],
      ⟨hb.1.1, by dsimp only [bx]; rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]; exact le_min hb.1.2 (hxi1.trans hp.cDMax.2)⟩,
      ⟨hb.2.1.1, by dsimp only [by_]; rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]; exact le_min hb.2.1.2 (hxj1.trans hp.cDMax.2)⟩⟩
  have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
  have hz_tight : ∀ {bi bj : SBetaIvFast} {xi xj d},
      BoundaryXDom sp xi xj d → b.Contains xi xj d →
      evalSBetaIvFast p bx = some bi → evalSBetaIvFast p by_ = some bj → bx.Contains xi → by_.Contains xj →
      let dAngHi := min piHi (bi.beta.hi + p.cutTermHi + bj.beta.hi)
      let dLoAng := if p.enforceLo then max 0 (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi)) else 0
      let zLo0 := max b.z.lo dLoAng
      let zHi0 := min b.z.hi dAngHi
      zLo0 ≤ zHi0 ∧ (FixedIv.mk zLo0 zHi0).Contains d ∧
      (∀ dLenLo dLenHi dLenSmooth,
        (if (FixedIv.add (sqFast (FixedIv.point (max (Int.ofNat (bi.s.hi - bj.s.lo).natAbs) (Int.ofNat (bj.s.hi - bi.s.lo).natAbs))))
              (FixedIv.scaleInt 4 (mulFast (mulFast bi.s bj.s) (sqFast (sinFast (FixedIv.point (cdivPos zHi0 2))))))).hi ≤ p.lMaxSq.lo
          then some (piHi, piHi, false)
          else match computeDLenBounds p bi bj with | none => none | some (dlLo, dlHi, _, sm) => some (dlLo, dlHi, sm)) =
          some (dLenLo, dLenHi, dLenSmooth) →
        zLo0 ≤ min zHi0 dLenHi ∧ (FixedIv.mk zLo0 (min zHi0 dLenHi)).Contains d ∧
        (dLenSmooth = true →
          let c := (sOfX Q xi ^ 2 + sOfX Q xj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q xi * sOfX Q xj);
          -1 < c ∧ c < 1 ∧ (FixedIv.mk dLenLo dLenHi).Contains (Real.arccos c) ∧ d ≤ Real.arccos c)) ∧
      ((if (FixedIv.add (sqFast (FixedIv.point (max (Int.ofNat (bi.s.hi - bj.s.lo).natAbs) (Int.ofNat (bj.s.hi - bi.s.lo).natAbs))))
            (FixedIv.scaleInt 4 (mulFast (mulFast bi.s bj.s) (sqFast (sinFast (FixedIv.point (cdivPos zHi0 2))))))).hi ≤ p.lMaxSq.lo
        then some (piHi, piHi, false)
        else match computeDLenBounds p bi bj with | none => none | some (dlLo, dlHi, _, sm) => some (dlLo, dlHi, sm)) ≠ none) := by
    intro bi bj xi xj d hdom hb hbi hbj hxi hxj
    rcases hdom with ⟨_, _, _, _, hd0, hd1, henf, hdAng, hlmax, _⟩
    have hci := evalSBetaIvFast_sound hp hbi hxi
    have hcj := evalSBetaIvFast_sound hp hbj hxj
    set dAngHi := min piHi (bi.beta.hi + p.cutTermHi + bj.beta.hi)
    set dLoAng := if p.enforceLo then max 0 (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi)) else 0
    set zLo0 := max b.z.lo dLoAng
    set zHi0 := min b.z.hi dAngHi
    have hdLo_le : (dLoAng : ℝ) / (S : ℝ) ≤ d := by
      dsimp only [dLoAng]; split_ifs with he
      · have habs := henf (hp.enf_eq ▸ he)
        rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
        refine max_le (by simpa using hd0) ?_
        rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]
        refine max_le ?_ ?_
        · push_cast; rw [sub_div]; linarith [hci.2.2.2.1.1, hcj.2.2.2.1.2, (abs_le.mp habs).2]
        · push_cast; rw [sub_div]; linarith [hcj.2.2.2.1.1, hci.2.2.2.1.2, (abs_le.mp habs).1]
      · simpa using hd0
    have hdHi_ge : d ≤ (dAngHi : ℝ) / (S : ℝ) := by
      dsimp only [dAngHi]; rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
      refine le_min (hd1.trans hpi) ?_
      have hcut : (sp.cutMult : ℝ) * alphaMax Q ≤ (p.cutTermHi : ℝ) / (S : ℝ) := by
        rw [hp.cutHi_eq]; push_cast; rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hp.cAlpha.2 (Nat.cast_nonneg _)
      push_cast
      linarith [hci.2.2.2.1.2, hcj.2.2.2.1.2,
        add_div (bi.beta.hi : ℝ) (p.cutTermHi : ℝ) (S : ℝ),
        add_div ((bi.beta.hi : ℝ) + (p.cutTermHi : ℝ)) (bj.beta.hi : ℝ) (S : ℝ)]
    have hz0C : (FixedIv.mk zLo0 zHi0).Contains d :=
      ⟨by dsimp only [zLo0]; rw [Int.cast_max, max_div_of_nonneg _ _ S_pos_real.le]; exact max_le hb.2.2.1 hdLo_le,
       by dsimp only [zHi0]; rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]; exact le_min hb.2.2.2 hdHi_ge⟩
    have hz0_ord : zLo0 ≤ zHi0 := by
      exact_mod_cast (div_le_div_iff_of_pos_right S_pos_real).mp (hz0C.1.trans hz0C.2)
    have hdl := computeDLenBounds_sound hp (sOfX_pos hp.hQ) (sOfX_pos hp.hQ) hd0 hd1 hci.2.2.1 hcj.2.2.1 hlmax
    refine ⟨hz0_ord, hz0C, ?_, ?_⟩
    · intro dLenLo dLenHi dLenSmooth hres
      split_ifs at hres with hest
      · simp only [Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨_, rfl, rfl⟩
        have hzC : (FixedIv.mk zLo0 (min zHi0 piHi)).Contains d :=
          ⟨hz0C.1, by rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]; exact le_min hz0C.2 (hd1.trans hpi)⟩
        exact ⟨by exact_mod_cast (div_le_div_iff_of_pos_right S_pos_real).mp (hzC.1.trans hzC.2), hzC, fun h => by cases h⟩
      · cases hcdl : computeDLenBounds p bi bj with
        | none => rw [hcdl] at hdl; exact False.elim hdl
        | some quad =>
          rcases quad with ⟨dlLo, dlHi, cIv, sm⟩
          rw [hcdl] at hres hdl; simp only [Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl, rfl⟩
          have hzC : (FixedIv.mk zLo0 (min zHi0 dlHi)).Contains d :=
            ⟨hz0C.1, by rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]; exact le_min hz0C.2 hdl.1⟩
          refine ⟨by exact_mod_cast (div_le_div_iff_of_pos_right S_pos_real).mp (hzC.1.trans hzC.2), hzC, fun hsm => ?_⟩
          have hs := hdl.2 hsm
          exact ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
    · intro hnone
      split_ifs at hnone with hest
      cases hcdl : computeDLenBounds p bi bj with
      | none => rw [hcdl] at hdl; exact hdl
      | some quad => simp [hcdl] at hnone
  constructor
  · intro hok xi xj d hdom hb
    obtain ⟨hb1, hb2, hxi, hxj⟩ := htight hdom hb
    unfold boundaryStepBox at hok; dsimp only at hok
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hok
    cases hbi : evalSBetaIvFast p ⟨b.x.lo, min b.x.hi p.dMax.hi⟩ with
    | none => simp [hbi] at hok
    | some bi =>
      cases hbj : evalSBetaIvFast p ⟨b.y.lo, min b.y.hi p.dMax.hi⟩ with
      | none => simp [hbi, hbj] at hok
      | some bj =>
        simp only [hbi, hbj] at hok
        change evalSBetaIvFast p bx = some bi at hbi
        change evalSBetaIvFast p by_ = some bj at hbj
        obtain ⟨hz0_ord, hz0C, hdl_some, hdl_ne⟩ := hz_tight hdom hb hbi hbj hxi hxj
        set dAngLo := bi.beta.lo + p.cutTermLo + bj.beta.lo
        set dAngHi := min piHi (bi.beta.hi + p.cutTermHi + bj.beta.hi)
        set dLoAng := if p.enforceLo then max 0 (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi)) else 0
        set zLo0 := max b.z.lo dLoAng
        set zHi0 := min b.z.hi dAngHi
        simp only [not_lt.mpr hz0_ord, ↓reduceIte] at hok
        cases hdRes : (if (FixedIv.add (sqFast (FixedIv.point (max (Int.ofNat (bi.s.hi - bj.s.lo).natAbs) (Int.ofNat (bj.s.hi - bi.s.lo).natAbs))))
              (FixedIv.scaleInt 4 (mulFast (mulFast bi.s bj.s) (sqFast (sinFast (FixedIv.point (cdivPos zHi0 2))))))).hi ≤ p.lMaxSq.lo
            then some (piHi, piHi, false)
            else match computeDLenBounds p bi bj with | none => none | some (dlLo, dlHi, _, sm) => some (dlLo, dlHi, sm)) with
        | none => exact False.elim (hdl_ne hdRes)
        | some trip =>
          rcases trip with ⟨dLenLo, dLenHi, dLenSmooth⟩
          simp only [hdRes] at hok
          obtain ⟨hz_ord, hzC, hsm_spec⟩ := hdl_some dLenLo dLenHi dLenSmooth hdRes
          set zHi := min zHi0 dLenHi
          set zIv : FixedIv := ⟨zLo0, zHi⟩
          simp only [not_lt.mpr hz_ord, ↓reduceIte] at hok
          rcases hsc : sinCosIvFast zIv with ⟨sd, cd⟩
          rw [hsc] at hok; dsimp only at hok
          set sd2 := sinFast (FixedIv.divPosInt zIv 2)
          set sd2sq := sqFast sd2
          set ds := FixedIv.sub bi.s bj.s
          set r2 := FixedIv.add (sqFast ds) (FixedIv.scaleInt 4 (mulFast (mulFast bi.s bj.s) sd2sq))
          -- Geometry containment on all points of `bx × by_ × zIv`
          have hgeom : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
              r2.Contains (chordSq (sOfX Q u) (sOfX Q v) t) ∧
              (FixedIv.add ds (FixedIv.scaleInt 2 (mulFast bj.s sd2sq))).Contains (dxI (sOfX Q u) (sOfX Q v) t) ∧
              (FixedIv.add (FixedIv.neg ds) (FixedIv.scaleInt 2 (mulFast bi.s sd2sq))).Contains (dxJ (sOfX Q u) (sOfX Q v) t) ∧
              (mulFast bj.s sd).Contains (dyI (sOfX Q v) t) ∧
              (mulFast bi.s sd).Contains (dyJ (sOfX Q u) t) := by
            intro u v t hu hv ht
            have hcu := evalSBetaIvFast_sound hp hbi hu
            have hcv := evalSBetaIvFast_sound hp hbj hv
            have hsc' := sinCosIvFast_contains ht; rw [hsc] at hsc'
            have hsd2' := sinFast_contains (by simpa using divPosInt_contains (by norm_num : (0 : Int) < 2) ht)
            have hsd2sq' := sqFast_contains hsd2'
            have hds' := sub_contains hcu.2.2.1 hcv.2.2.1
            refine ⟨?_, ?_, ?_, mulFast_contains hcv.2.2.1 hsc'.1, mulFast_contains hcu.2.2.1 hsc'.1⟩
            · have h := add_contains (sqFast_contains hds')
                (scaleInt_contains 4 (mulFast_contains (mulFast_contains hcu.2.2.1 hcv.2.2.1) hsd2sq'))
              unfold chordSq; simpa only [Int.cast_ofNat, mul_assoc] using h
            · unfold dxI; simpa only [Int.cast_ofNat, mul_assoc] using add_contains hds' (scaleInt_contains 2 (mulFast_contains hcv.2.2.1 hsd2sq'))
            · unfold dxJ
              have h := add_contains (neg_contains hds') (scaleInt_contains 2 (mulFast_contains hcu.2.2.1 hsd2sq'))
              convert h using 1; norm_num; ring
          have hg0 := hgeom xi xj d hxi hxj hzC
          rcases hdom with ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, henf, hdAng, hlmax, hr2_pos⟩
          have hr2_not_hi : ¬(p.lMaxSq.hi < r2.lo) := by
            intro hlt
            have h1 : (p.lMaxSq.hi : ℝ) / (S : ℝ) < (r2.lo : ℝ) / (S : ℝ) :=
              div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
            linarith [hg0.1.1, hlmax, hp.cLMaxSq.2]
          simp only [hr2_not_hi, ↓reduceIte] at hok
          set r2cl := FixedIv.clamp r2 0 p.lMaxSq.hi
          have hr2cl : r2cl.Contains (chordSq (sOfX Q xi) (sOfX Q xj) d) :=
            clamp_contains hg0.1 (by simpa using hr2_pos.le) (hlmax.trans hp.cLMaxSq.2)
          cases hellSq : FixedIv.sqrt (FixedIv.divPosInt r2cl 4) with
          | none => simp [hellSq] at hok
          | some ell =>
            simp only [hellSq] at hok
            have hellC : ell.Contains (halfChord (sOfX Q xi) (sOfX Q xj) d) :=
              (sqrt_contains hellSq (by simpa using divPosInt_contains (by norm_num : (0 : Int) < 4) hr2cl)).1
            set dxi := FixedIv.add ds (FixedIv.scaleInt 2 (mulFast bj.s sd2sq))
            set dxj := FixedIv.add (FixedIv.neg ds) (FixedIv.scaleInt 2 (mulFast bi.s sd2sq))
            set dyi := mulFast bj.s sd
            set dyj := mulFast bi.s sd
            rcases heta : evalEtaBranchFast dxi dxj dyi dyj r2 with ⟨branch, etaAng0⟩
            rw [heta] at hok; dsimp only at hok
            have hci0 := evalSBetaIvFast_sound hp hbi hxi
            have hcj0 := evalSBetaIvFast_sound hp hbj hxj
            have hbr0 := evalEtaBranchFast_sound (sOfX_pos hp.hQ).le (sOfX_pos hp.hQ).le hd0 hd1
              hg0.2.1 hg0.2.2.1 hg0.2.2.2.1 hg0.2.2.2.2 hg0.1
            rw [heta] at hbr0; dsimp only at hbr0
            generalize hetaA_eq : (if branch == 0 then
              match diagEtaClampIv p ⟨b.x.lo, min b.x.hi p.dMax.hi⟩ ⟨b.y.lo, min b.y.hi p.dMax.hi⟩
                (min bi.s.lo bj.s.lo) (min zHi0 dLenHi) with | some cl => cl | none => etaAng0
              else etaAng0) = etaAng at hok
            have hetaAngC : if branch = 2 then etaAng.Contains (Real.pi - d - geomEtaI (sOfX Q xi) (sOfX Q xj) d)
                else etaAng.Contains (geomEtaI (sOfX Q xi) (sOfX Q xj) d) := by
              rw [← hetaA_eq]
              by_cases h2 : branch = 2
              · simp only [h2, ↓reduceIte]
                have h2ne0 : (2 == 0) = false := by decide
                simp only [h2ne0, Bool.false_eq_true, ↓reduceIte]
                exact hbr0.2.1 h2
              · simp only [h2, ↓reduceIte]
                by_cases h0 : branch = 0
                · simp only [h0, beq_self_eq_true, ↓reduceIte]
                  cases hcl : diagEtaClampIv p bx by_ (min bi.s.lo bj.s.lo) zIv.hi with
                  | none => exact (hbr0.2.2 h2).1 hr2_pos
                  | some cl =>
                    have hsLo : ((min bi.s.lo bj.s.lo : Int) : ℝ) / (S : ℝ) ≤ sOfX Q xj := by
                      rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
                      exact le_trans (min_le_right _ _) hcj0.2.2.1.1
                    exact diagEtaClampIv_sound hp hcl hxi hxj hd0 hzC.2 hsLo henf hr2_pos
                · have hne0 : (branch == 0) = false := beq_false_of_ne h0
                  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
                  exact (hbr0.2.2 h2).1 hr2_pos
            generalize hnat1_eq : (evalBoundaryObjFast p bi.s bj.s bi.beta bj.beta zIv r2cl ell branch etaAng false).hi = nat1Hi at hok
            by_cases hnat1 : nat1Hi ≤ boundRaw
            · rw [← hnat1_eq] at hnat1
              exact (evalBoundaryObjFast_upper hp (sOfX_pos hp.hQ).le (sOfX_pos hp.hQ).le hd0 hd1
                hci0.2.2.1 hcj0.2.2.1 hci0.2.2.2.1 hcj0.2.2.2.1 hzC hr2cl hellC hetaAngC).trans
                (div_le_div_of_nonneg_right (by exact_mod_cast hnat1) S_pos_real.le)
            · simp only [hnat1, ↓reduceIte] at hok
              by_cases hnat2 : (if 0 < p.le.lo then
                  (evalBoundaryObjFast p bi.s bj.s bi.beta bj.beta ⟨zLo0, zHi⟩ r2cl ell branch etaAng true).hi ≤ boundRaw
                else False)
              · split_ifs at hnat2 with hleP
                exact (evalBoundaryObjFast_upper hp (sOfX_pos hp.hQ).le (sOfX_pos hp.hQ).le hd0 hd1
                  hci0.2.2.1 hcj0.2.2.1 hci0.2.2.2.1 hcj0.2.2.2.1 hzC hr2cl hellC hetaAngC).trans
                  (div_le_div_of_nonneg_right (by exact_mod_cast hnat2) S_pos_real.le)
              · simp only [hnat2, ↓reduceIte] at hok
                by_cases hmvt : (branch != 0 && 0 ≤ zLo0 && zHi ≤ piLo) = true
                · simp only [hmvt, ↓reduceIte] at hok
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hmvt
                  rcases hmvt with ⟨⟨hbr_ne0, hzlo0⟩, hzhipi⟩
                  change 0 ≤ zIv.lo at hzlo0; change zIv.hi ≤ piLo at hzhipi
                  have hz_dom : ∀ t, zIv.Contains t → 0 ≤ t ∧ t ≤ Real.pi := fun t ht =>
                    ⟨le_trans (div_nonneg (by exact_mod_cast hzlo0) S_pos_real.le) ht.1,
                     ht.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hzhipi) S_pos_real.le).trans FixedIv.pi_contains.1)⟩
                  have hbx_ord : bx.lo ≤ bx.hi := by
                    have h := (contains_iff_mul bx xi).mp hxi; exact_mod_cast (h.1.trans h.2)
                  have hby_ord : by_.lo ≤ by_.hi := by
                    have h := (contains_iff_mul by_ xj).mp hxj; exact_mod_cast (h.1.trans h.2)
                  have hbx_bnd : 0 ≤ bx.lo ∧ bx.hi ≤ piLo := by
                    have h1 := evalSBetaIvFast_sound hp hbi hxi
                    have h2 : 0 ≤ bx.lo ∧ bx.hi ≤ piLo := by
                      unfold evalSBetaIvFast at hbi
                      by_contra hc
                      have : (bx.hi < bx.lo || bx.lo < 0 || piLo < bx.hi) = true := by
                        rcases not_and_or.mp hc with h | h <;> simp [lt_of_not_ge h]
                      simp [this] at hbi
                    exact h2
                  have hby_bnd : 0 ≤ by_.lo ∧ by_.hi ≤ piLo := by
                    unfold evalSBetaIvFast at hbj
                    by_contra hc
                    have : (by_.hi < by_.lo || by_.lo < 0 || piLo < by_.hi) = true := by
                      rcases not_and_or.mp hc with h | h <;> simp [lt_of_not_ge h]
                    simp [this] at hbj
                  cases hrSq : FixedIv.sqrt r2 with
                  | none => simp [hrSq] at hok
                  | some rIv =>
                    simp only [hrSq] at hok
                    cases hg3 : evalGrad3Fast p bi bj sd cd dxi dxj dyi dyj r2 rIv with
                    | none => simp [hg3] at hok
                    | some g3 =>
                      rcases g3 with ⟨gxi, gxj, gd⟩
                      simp only [hg3] at hok
                      -- On `bx × by_ × zIv`: `0 < chordSq` and `(gxi, gxj, gd)` encloses exact partial derivatives.
                      have hpos_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
                          0 < chordSq (sOfX Q u) (sOfX Q v) t := by
                        intro u v t hu hv ht
                        have hg' := hgeom u v t hu hv ht
                        have htD := hz_dom t ht
                        have hbr' := evalEtaBranchFast_sound (sOfX_pos hp.hQ).le (sOfX_pos hp.hQ).le htD.1 htD.2
                          hg'.2.1 hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2 hg'.1
                        rw [heta] at hbr'; exact (hbr'.1 hbr_ne0).1
                      have hgrad_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
                          gxi.Contains (dSmoothBoundaryDxi sp u v t) ∧
                          gxj.Contains (dSmoothBoundaryDxj sp u v t) ∧
                          gd.Contains (dBoundaryDd sp (sOfX Q u) (sOfX Q v) t) := by
                        intro u v t hu hv ht
                        have hcu := evalSBetaIvFast_sound hp hbi hu
                        have hcv := evalSBetaIvFast_sound hp hbj hv
                        have hsc' := sinCosIvFast_contains ht; rw [hsc] at hsc'
                        have hg' := hgeom u v t hu hv ht
                        have htD := hz_dom t ht
                        exact evalGrad3Fast_sound hp hg3 htD.1 htD.2 hcu.2.2.1 hcv.2.2.1
                          hcu.2.2.2.2.1 hcv.2.2.2.2.1 hcu.2.2.2.2.2 hcv.2.2.2.2.2 hsc'.1 hsc'.2
                          hg'.2.1 hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2 hg'.1 (sqrt_contains hrSq hg'.1).1
                      by_cases hc1 : (0 ≤ gd.lo && zLo0 ≤ dAngLo && dAngHi ≤ zHi && dAngHi ≤ piLo) = true
                      · simp only [hc1, ↓reduceIte] at hok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
                        rcases hc1 with ⟨⟨⟨hgd0, hloA⟩, hhiA⟩, hpiA⟩
                        exact boundaryStepCase1_sound hp hbx_ord hby_ord hbx_bnd hby_bnd hzlo0 hzhipi
                          hbi hbj hxi hxj hzC hd0 hdAng hgd0 hloA hhiA hpiA hpos_all hgrad_all hok
                      · rw [Bool.eq_false_iff.mpr hc1] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
                        by_cases hc2 : (0 ≤ gd.lo && dLenSmooth && 0 < sd.lo && zLo0 ≤ dLenLo && dLenHi ≤ zHi) = true
                        · simp only [hc2, ↓reduceIte] at hok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                          rcases hc2 with ⟨⟨⟨⟨hgd0, hsm⟩, _⟩, hloL⟩, hhiL⟩
                          have hcdl_all : ∀ u v, bx.Contains u → by_.Contains v →
                              let c := (sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v);
                              -1 < c ∧ c < 1 ∧ zIv.Contains (Real.arccos c) := by
                            intro u v hu hv
                            have hres := hdRes
                            split_ifs at hres with hest
                            · simp only [Option.some.injEq, Prod.mk.injEq] at hres
                              rw [← hres.2.2] at hsm; cases hsm
                            · cases hcb : computeDLenBounds p bi bj with
                              | none => simp [hcb] at hres
                              | some quad =>
                                rcases quad with ⟨dlLo, dlHi, cIv, sm⟩
                                simp only [hcb, Option.some.injEq, Prod.mk.injEq] at hres
                                rcases hres with ⟨rfl, rfl, rfl⟩
                                unfold computeDLenBounds at hcb; dsimp only at hcb
                                split_ifs at hcb with hr0
                                cases hdC : FixedIv.div (FixedIv.sub (FixedIv.add (sqFast bi.s) (sqFast bj.s)) p.lMaxSq)
                                    (FixedIv.scaleInt 2 (mulFast bi.s bj.s)) with
                                | none => simp [hdC, hsm] at hcb
                                | some cIv' =>
                                  simp only [hdC] at hcb
                                  split_ifs at hcb with hS1 hS2
                                  · simp [hsm] at hcb
                                  · cases hac : acosFast (clampUnitFast cIv') with
                                    | none => simp [hac, hsm] at hcb
                                    | some dlIv =>
                                      simp only [hac, Option.some.injEq, Prod.mk.injEq] at hcb
                                      rcases hcb with ⟨rfl, rfl, rfl, hsm_eq⟩
                                      rw [← hsm_eq] at hsm
                                      rcases Bool.and_eq_true_iff.mp hsm with ⟨hl, hh⟩
                                      have hcu := evalSBetaIvFast_sound hp hbi hu
                                      have hcv := evalSBetaIvFast_sound hp hbj hv
                                      have hcC : cIv'.Contains ((sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) /
                                          (2 * sOfX Q u * sOfX Q v)) := by
                                        have hnum := sub_contains (add_contains (sqFast_contains hcu.2.2.1) (sqFast_contains hcv.2.2.1)) hp.cLMaxSq
                                        have hden : (FixedIv.scaleInt 2 (mulFast bi.s bj.s)).Contains (2 * sOfX Q u * sOfX Q v) := by
                                          simpa [mul_assoc] using scaleInt_contains 2 (mulFast_contains hcu.2.2.1 hcv.2.2.1)
                                        exact (div_contains hdC hnum hden).1
                                      have hc1' : -1 < (sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v) := by
                                        have : (-1 : ℝ) < (cIv'.lo : ℝ) / (S : ℝ) := by
                                          rw [lt_div_iff₀ S_pos_real]; exact_mod_cast (by linarith [of_decide_eq_true hl] : (-S : Int) < cIv'.lo)
                                        exact this.trans_le hcC.1
                                      have hc2' : (sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v) < 1 := by
                                        have : (cIv'.hi : ℝ) / (S : ℝ) < 1 := by
                                          rw [div_lt_iff₀ S_pos_real, one_mul]; exact_mod_cast (of_decide_eq_true hh)
                                        exact hcC.2.trans_lt this
                                      have hacC := acosFast_contains (clampUnitFast_contains hcC hc1'.le hc2'.le) hac
                                      exact ⟨hc1', hc2',
                                        ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hloL) S_pos_real.le).trans hacC.1,
                                         hacC.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhiL) S_pos_real.le)⟩⟩
                          have hsd_all : ∀ t, zIv.Contains t → sd.Contains (Real.sin t) := fun t ht => by
                            have h' := sinCosIvFast_contains ht; rw [hsc] at h'; exact h'.1
                          exact boundaryStepCase2_sound hp hbx_ord hby_ord hbx_bnd hby_bnd hzlo0 hzhipi
                            hbi hbj hxi hxj hzC hd0 hgd0 hsd_all hcdl_all (hsm_spec hsm).2.2.2 hpos_all hgrad_all hok
                        · rw [Bool.eq_false_iff.mpr hc2] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
                          by_cases hc3 : (p.enforceLo && gd.hi ≤ 0 &&
                              ((min b.y.hi p.dMax.hi ≤ b.x.lo && (min b.x.hi p.dMax.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo)) ||
                               (min b.x.hi p.dMax.hi ≤ b.y.lo && (min b.y.hi p.dMax.hi ≤ p.dMax.lo || bi.beta.hi ≤ bj.beta.lo))) &&
                              zLo0 ≤ dLoAng && max (bi.beta.hi - bj.beta.lo) (bj.beta.hi - bi.beta.lo) ≤ zHi) = true
                          · simp only [hc3, ↓reduceIte] at hok
                            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc3
                            rcases hc3 with ⟨⟨⟨⟨henfP, hgdN⟩, hsep⟩, hloL⟩, hhiL⟩
                            have hloL' : zIv.lo ≤ max 0 (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi)) := by
                              dsimp only [dLoAng] at hloL; simp only [henfP, ↓reduceIte] at hloL; exact hloL
                            exact boundaryStepCase3_sound hp hbx_ord hby_ord hbx_bnd hby_bnd hzlo0 hzhipi
                              hbi hbj hxi hxj hzC hd1 henf henfP hgdN hsep hloL' hhiL hpos_all hgrad_all hok
                          · rw [Bool.eq_false_iff.mpr hc3] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
                            have hcond_all : ∀ u v t, bx.Contains u → by_.Contains v → zIv.Contains t →
                                SmoothBranchCond branch (sOfX Q u) (sOfX Q v) t := by
                              intro u v t hu hv ht
                              have hg' := hgeom u v t hu hv ht
                              have htD := hz_dom t ht
                              have hbr' := evalEtaBranchFast_sound (sOfX_pos hp.hQ).le (sOfX_pos hp.hQ).le htD.1 htD.2
                                hg'.2.1 hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2 hg'.1
                              rw [heta] at hbr'; exact (hbr'.1 hbr_ne0).2
                            exact boundaryStepCase4_sound hp hbx_ord hby_ord hz_ord hbx_bnd hby_bnd hzlo0 hzhipi
                              hxi hxj hzC hd0 hd1 hcond_all hgrad_all hok
                · rw [Bool.eq_false_iff.mpr hmvt] at hok; simp at hok
  · -- Split reduction: `boundaryStepBox p boundRaw b = .split ax bOut → BoxOk bOut → BoxOk b`
    intro ax bOut hsp hok' xi xj d hdom hb
    obtain ⟨hb1, hb2, hxi, hxj⟩ := htight hdom hb
    unfold boundaryStepBox at hsp; dsimp only at hsp
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hsp
    cases hbi : evalSBetaIvFast p ⟨b.x.lo, min b.x.hi p.dMax.hi⟩ with
    | none => simp [hbi] at hsp
    | some bi =>
      cases hbj : evalSBetaIvFast p ⟨b.y.lo, min b.y.hi p.dMax.hi⟩ with
      | none => simp [hbi, hbj] at hsp
      | some bj =>
        simp only [hbi, hbj] at hsp
        change evalSBetaIvFast p bx = some bi at hbi
        change evalSBetaIvFast p by_ = some bj at hbj
        obtain ⟨hz0_ord, _, hdl_some, hdl_ne⟩ := hz_tight hdom hb hbi hbj hxi hxj
        set dLoAng := if p.enforceLo then max 0 (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi)) else 0
        set zLo0 := max b.z.lo dLoAng
        set zHi0 := min b.z.hi (min piHi (bi.beta.hi + p.cutTermHi + bj.beta.hi))
        simp only [not_lt.mpr hz0_ord, ↓reduceIte] at hsp
        cases hdRes : (if (FixedIv.add (sqFast (FixedIv.point (max (Int.ofNat (bi.s.hi - bj.s.lo).natAbs) (Int.ofNat (bj.s.hi - bi.s.lo).natAbs))))
              (FixedIv.scaleInt 4 (mulFast (mulFast bi.s bj.s) (sqFast (sinFast (FixedIv.point (cdivPos zHi0 2))))))).hi ≤ p.lMaxSq.lo
            then some (piHi, piHi, false)
            else match computeDLenBounds p bi bj with | none => none | some (dlLo, dlHi, _, sm) => some (dlLo, dlHi, sm)) with
        | none => exact False.elim (hdl_ne hdRes)
        | some trip =>
          rcases trip with ⟨dLenLo, dLenHi, dLenSmooth⟩
          simp only [hdRes] at hsp
          obtain ⟨hz_ord, hzC, _⟩ := hdl_some dLenLo dLenHi dLenSmooth hdRes
          set zIv : FixedIv := ⟨zLo0, min zHi0 dLenHi⟩
          set b' : Box3 := ⟨b.x, b.y, zIv⟩
          simp only [not_lt.mpr hz_ord, ↓reduceIte] at hsp
          rcases hsc : sinCosIvFast zIv with ⟨sd, cd⟩
          rw [hsc] at hsp; dsimp only at hsp
          have hbOut_eq : bOut = b' := by
            refine ite_split_eq (fun h => by cases h) (fun h => ?_) hsp
            generalize FixedIv.sqrt (FixedIv.divPosInt _ 4) = oEll at h; cases oEll with
            | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
            | some ell =>
              dsimp only at h
              rcases heta : evalEtaBranchFast _ _ _ _ _ with ⟨branch, etaAng0⟩
              rw [heta] at h; dsimp only at h
              refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
              refine ite_split_eq (fun h => by cases h) (fun h => ?_) h
              refine ite_split_eq (fun h => ?_) (fun h => (StepRes.split.inj h).2.symm) h
              generalize FixedIv.sqrt _ = oR at h; cases oR with
              | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
              | some rIv =>
                dsimp only at h
                generalize evalGrad3Fast p bi bj sd cd _ _ _ _ _ rIv = oG at h; cases oG with
                | none => dsimp only at h; exact (StepRes.split.inj h).2.symm
                | some g3 =>
                  rcases g3 with ⟨gxi, gxj, gd⟩; dsimp only at h
                  refine ite_split_eq (fun h => boundaryStepCase1_split_eq h) (fun h => ?_) h
                  refine ite_split_eq (fun h => boundaryStepCase2_split_eq h) (fun h => ?_) h
                  exact ite_split_eq (fun h => boundaryStepCase3_split_eq h)
                    (fun h => boundaryStepCase4_split_eq h) h
          rw [hbOut_eq] at hok'
          exact hok' xi xj d hdom ⟨hb.1, hb.2.1, hzC⟩

private theorem boundaryXDom_in_rootBox {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {xi xj d : ℝ} (hdom : BoundaryXDom sp xi xj d) :
    (boundaryRootBoxFast p).Contains xi xj d := by
  rcases hdom with ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, _, hdAng, _, _⟩
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
  have hdGrid : xMax Q ≤ (p.dMaxGrid : ℝ) / (S : ℝ) :=
    hp.cDMax.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hp.dMax_le_grid) S_pos_real.le)
  have hbi := betaOfX_mem hp.hQ hxi0 hxi1
  have hbj := betaOfX_mem hp.hQ hxj0 hxj1
  unfold boundaryRootBoxFast
  refine ⟨⟨by simpa using hxi0, hxi1.trans hdGrid⟩, ⟨by simpa using hxj0, hxj1.trans hdGrid⟩,
    ⟨by simpa using hd0, ?_⟩⟩
  rw [Int.cast_min, min_div_of_nonneg _ _ S_pos_real.le]
  refine le_min (hd1.trans hpi) ?_
  have hd_le : d ≤ (2 + (sp.cutMult : ℝ)) * alphaMax Q := by linarith [hbi.2, hbj.2]
  have hmul : (2 + (sp.cutMult : ℝ)) * alphaMax Q ≤ ((2 + Int.ofNat p.cutMult) * p.alpha.hi : ℝ) / (S : ℝ) := by
    rw [hp.cut_eq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hp.cAlpha.2 (by positivity)
  exact hd_le.trans (by simpa [Int.cast_mul, Int.cast_add] using hmul)

theorem autoCheckBoundaryBudget64_sound {sp : BoundarySpec} {p : FastBoundaryIv}
    (hp : FastBoundaryValid sp p) {boundRaw : Int} {maxDepth maxBoxes : Nat}
    (hdiag : checkBoundaryDiag sp p boundRaw = true)
    (h3d : autoCheckBoundaryBudget64 p boundRaw maxDepth maxBoxes = true)
    {si sj d etaI : ℝ} (hdom : BoundaryDomain sp si sj d etaI) :
    boundaryObj sp si sj (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) si)
      (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) sj) d etaI ≤ (boundRaw : ℝ) / (S : ℝ) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  rcases hdom with ⟨hsi0, hsi1, hsj0, hsj1, hd0, hd1, henf, hdAng, hlmax, he0, he1, heEq⟩
  have hsi_pos : 0 < si := by linarith [hp.hQ]
  have hsj_pos : 0 < sj := by linarith [hp.hQ]
  by_cases hr2_0 : chordSq si sj d = 0
  · obtain ⟨rfl, rfl⟩ := (boundary_diag_r2_zero_iff hsi_pos hsj_pos hd0 hd1).mp hr2_0
    exact checkBoundaryDiag_sound hp hdiag hsi0 hsi1 he0 he1
  · have hr2_pos : 0 < chordSq si sj d := lt_of_le_of_ne (by unfold chordSq; positivity) (Ne.symm hr2_0)
    obtain ⟨xi, hxiI, hsi_eq, hbi_eq⟩ := exists_x_of_s hp.hQ hsi0 hsi1
    obtain ⟨xj, hxjI, hsj_eq, hbj_eq⟩ := exists_x_of_s hp.hQ hsj0 hsj1
    have hxdom : BoundaryXDom sp xi xj d := by
      refine ⟨hxiI.1, hxiI.2, hxjI.1, hxjI.2, hd0, hd1, ?_, ?_, ?_, ?_⟩
      · intro h; rw [hbi_eq, hbj_eq]; exact henf h
      · rw [hbi_eq, hbj_eq]; exact hdAng
      · rw [hsi_eq, hsj_eq]; exact hlmax
      · rw [hsi_eq, hsj_eq]; exact hr2_pos
    have hall := worklist3Aux_sound
      (BoxOk := fun bx => ∀ xi' xj' d', BoundaryXDom sp xi' xj' d' → bx.Contains xi' xj' d' →
        boundaryObj sp (sOfX Q xi') (sOfX Q xj') (betaOfX Q xi') (betaOfX Q xj') d'
          (geomEtaI (sOfX Q xi') (sOfX Q xj') d') ≤ (boundRaw : ℝ) / (S : ℝ))
      (fun bx hok => (boundaryStepBox_sound hp).1 hok)
      (fun bx ax bx' hsp hok' => (boundaryStepBox_sound hp).2 ax bx' hsp hok')
      (fun bx h1 h2 xi' xj' d' hd hbx =>
        (split_cover hbx.1).elim (fun hl => h1 xi' xj' d' hd ⟨hl, hbx.2.1, hbx.2.2⟩)
          (fun hr => h2 xi' xj' d' hd ⟨hr, hbx.2.1, hbx.2.2⟩))
      (fun bx h1 h2 xi' xj' d' hd hbx =>
        (split_cover hbx.2.1).elim (fun hl => h1 xi' xj' d' hd ⟨hbx.1, hl, hbx.2.2⟩)
          (fun hr => h2 xi' xj' d' hd ⟨hbx.1, hr, hbx.2.2⟩))
      (fun bx h1 h2 xi' xj' d' hd hbx =>
        (split_cover hbx.2.2).elim (fun hl => h1 xi' xj' d' hd ⟨hbx.1, hbx.2.1, hl⟩)
          (fun hr => h2 xi' xj' d' hd ⟨hbx.1, hbx.2.1, hr⟩))
      maxBoxes [(maxDepth, boundaryRootBoxFast p)] h3d
    have hres := hall (maxDepth, boundaryRootBoxFast p) (by simp) xi xj d hxdom (boundaryXDom_in_rootBox hp hxdom)
    rw [heEq hr2_pos, ← hbi_eq, ← hbj_eq, ← hsi_eq, ← hsj_eq]; exact hres

theorem checkBoundaryTreeFast_sound {sp : BoundarySpec} {boundRaw : Int} {t : BoxTree 3}
    (h : checkBoundaryTreeFast sp boundRaw t = true)
    {si sj d etaI : ℝ} (hdom : BoundaryDomain sp si sj d etaI) :
    boundaryObj sp si sj (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) si)
      (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) sj) d etaI ≤ (boundRaw : ℝ) / (S : ℝ) := by
  unfold checkBoundaryTreeFast at h
  cases hpEq : toFastBoundaryIv sp with
  | none => simp [hpEq] at h
  | some p =>
    simp only [hpEq, Bool.and_eq_true] at h
    have hp := toFastBoundaryIv_valid hpEq
    set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    rcases hdom with ⟨hsi0, hsi1, hsj0, hsj1, hd0, hd1, henf, hdAng, hlmax, he0, he1, heEq⟩
    by_cases hr2_0 : chordSq si sj d = 0
    · obtain ⟨rfl, rfl⟩ := (boundary_diag_r2_zero_iff (by linarith [hp.hQ]) (by linarith [hp.hQ]) hd0 hd1).mp hr2_0
      exact checkBoundaryDiag_sound hp h.1 hsi0 hsi1 he0 he1
    · have hsi_pos : 0 < si := by linarith [hp.hQ]
      have hsj_pos : 0 < sj := by linarith [hp.hQ]
      have hr2_pos : 0 < chordSq si sj d := lt_of_le_of_ne (by unfold chordSq; positivity) (Ne.symm hr2_0)
      obtain ⟨xi, hxiI, hsi_eq, hbi_eq⟩ := exists_x_of_s hp.hQ hsi0 hsi1
      obtain ⟨xj, hxjI, hsj_eq, hbj_eq⟩ := exists_x_of_s hp.hQ hsj0 hsj1
      have hxdom : BoundaryXDom sp xi xj d := by
        refine ⟨hxiI.1, hxiI.2, hxjI.1, hxjI.2, hd0, hd1, ?_, ?_, ?_, ?_⟩
        · intro h'; rw [hbi_eq, hbj_eq]; exact henf h'
        · rw [hbi_eq, hbj_eq]; exact hdAng
        · rw [hsi_eq, hsj_eq]; exact hlmax
        · rw [hsi_eq, hsj_eq]; exact hr2_pos
      have hres := checkTree3_sound
        (P := fun xi' xj' d' => BoundaryXDom sp xi' xj' d' →
          boundaryObj sp (sOfX Q xi') (sOfX Q xj') (betaOfX Q xi') (betaOfX Q xj') d'
            (geomEtaI (sOfX Q xi') (sOfX Q xj') d') ≤ (boundRaw : ℝ) / (S : ℝ))
        (fun b hleaf xi' xj' d' hbv hd' => by
          unfold boundaryLeafCheckFast at hleaf
          cases hst : boundaryStepBox p boundRaw b with
          | ok => exact (boundaryStepBox_sound hp).1 hst xi' xj' d' hd' hbv
          | refute => simp [hst] at hleaf
          | split _ _ => simp [hst] at hleaf)
        t (boundaryRootBoxFast p) h.2 xi xj d (boundaryXDom_in_rootBox hp hxdom) hxdom
      rw [heEq hr2_pos, ← hbi_eq, ← hbj_eq, ← hsi_eq, ← hsj_eq]; exact hres

end S64Engine

/-! ## Section 3: Fast `Iv48` (`2^48` Unboxed `Int64`/`UInt64`) Engine & Soundness -/

namespace Iv48Core

def S48 : Int64 := 281474976710656           -- 2^48
def S48U : UInt64 := 281474976710656         -- 2^48
def LIM48 : Int64 := 2305843009213693952     -- 2^61 = 8192 * 2^48
def HALF_LIM48 : Int64 := 1152921504606846976 -- 2^60 (safe 4-term Int64 sum bound)
def NEG_LIM48 : Int64 := -2305843009213693952
def LIM48U : UInt64 := 2305843009213693952
def MAX_HI_MUL : UInt64 := 35184372088832    -- 2^45 (so (hi <<< 16) < 2^61 = LIM48)
def MASK32 : UInt64 := 0xFFFFFFFF
def MASK48 : UInt64 := 0xFFFFFFFFFFFF

-- Exact outward 2^48 endpoints of π and π/2 (certified from piLo128/piHi128)
def piLo48 : Int64 := 884279719003555
def piHi48 : Int64 := 884279719003556
def halfPiLo48 : Int64 := 442139859501777
def halfPiHi48 : Int64 := 442139859501778
def OVERFLOW48 : Int64 := -9223372036854775808

noncomputable def S48R : ℝ := (281474976710656 : ℝ)

theorem S48R_pos : (0 : ℝ) < S48R := by unfold S48R; positivity

theorem S48_toInt_eq : S48.toInt = 281474976710656 := by decide
theorem LIM48_toInt_eq : LIM48.toInt = 2305843009213693952 := by decide
theorem HALF_LIM48_toInt_eq : HALF_LIM48.toInt = 1152921504606846976 := by decide
theorem NEG_LIM48_toInt_eq : NEG_LIM48.toInt = -2305843009213693952 := by decide
theorem piLo48_toInt_eq : piLo48.toInt = 884279719003555 := by decide
theorem piHi48_toInt_eq : piHi48.toInt = 884279719003556 := by decide
theorem halfPiLo48_toInt_eq : halfPiLo48.toInt = 442139859501777 := by decide
theorem halfPiHi48_toInt_eq : halfPiHi48.toInt = 442139859501778 := by decide
theorem OVERFLOW48_toInt_eq : OVERFLOW48.toInt = -9223372036854775808 := by decide

theorem S_eq_S48R_mul : (S : ℝ) = S48R * 65536 := by unfold S S48R; norm_num

theorem pi48_bounds : (piLo48.toInt : ℝ) / S48R ≤ Real.pi ∧ Real.pi ≤ (piHi48.toInt : ℝ) / S48R := by
  have hp := FixedIv.pi_contains
  rw [piLo48_toInt_eq, piHi48_toInt_eq]
  unfold FixedIv.Contains FixedIv.pi at hp
  simp only [S_eq_S48R_mul, S48R, piLo, piHi] at hp ⊢
  constructor <;> linarith [hp.1, hp.2]

theorem halfPi48_bounds :
    (halfPiLo48.toInt : ℝ) / S48R ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ (halfPiHi48.toInt : ℝ) / S48R := by
  have hp := pi48_bounds
  rw [piLo48_toInt_eq, piHi48_toInt_eq] at hp
  rw [halfPiLo48_toInt_eq, halfPiHi48_toInt_eq]
  unfold S48R at hp ⊢
  constructor <;> linarith [hp.1, hp.2]

/-! ### Exact `Int64`/`UInt64` Arithmetic Bridge Lemmas -/

private theorem int_bmod_eq_self {x : Int} (h1 : -(2 ^ 63 : Int) ≤ x) (h2 : x < 2 ^ 63) :
    x.bmod (2 ^ 64) = x := by
  rw [Int.bmod_def]; omega

theorem int64_toInt_ofInt {x : Int} (h1 : -(2 ^ 63 : Int) ≤ x) (h2 : x < 2 ^ 63) :
    (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]; exact int_bmod_eq_self h1 h2

theorem int64_toInt_add {a b : Int64}
    (h1 : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]; exact int_bmod_eq_self h1 h2

theorem int64_toInt_sub {a b : Int64}
    (h1 : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]; exact int_bmod_eq_self h1 h2

theorem int64_toInt_neg {a : Int64} (h : -(2 ^ 63 : Int) < a.toInt) :
    (-a).toInt = -a.toInt := by
  rw [Int64.toInt_neg]; exact int_bmod_eq_self (by have := Int64.toInt_lt a; omega) (by omega)

theorem int64_toInt_mul {a b : Int64}
    (h1 : -(2 ^ 63 : Int) ≤ a.toInt * b.toInt) (h2 : a.toInt * b.toInt < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul]; exact int_bmod_eq_self h1 h2

@[simp] private theorem int64_toInt_zero : (0 : Int64).toInt = 0 := rfl
@[simp] private theorem int64_toInt_one : (1 : Int64).toInt = 1 := rfl
@[simp] private theorem int64_toInt_two : (2 : Int64).toInt = 2 := rfl
@[simp] private theorem uint64_toNat_zero : (0 : UInt64).toNat = 0 := rfl
@[simp] private theorem uint64_toNat_one : (1 : UInt64).toNat = 1 := rfl

private theorem uint64_ext {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa [UInt64.toNat_toBitVec] using h))

private theorem int64_toInt_min (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  rw [Int64.min_def]; split_ifs with h
  · exact (min_eq_left (Int64.le_iff_toInt_le.mp h)).symm
  · have := mt Int64.le_iff_toInt_le.mpr h; exact (min_eq_right (le_of_not_ge this)).symm

private theorem int64_toInt_max (a b : Int64) : (max a b).toInt = max a.toInt b.toInt := by
  rw [Int64.max_def]; split_ifs with h
  · exact (max_eq_right (Int64.le_iff_toInt_le.mp h)).symm
  · have := mt Int64.le_iff_toInt_le.mpr h; exact (max_eq_left (le_of_not_ge this)).symm

private theorem int64_min_le_left (a b : Int64) : min a b ≤ a := by
  rw [Int64.le_iff_toInt_le, int64_toInt_min]; exact min_le_left _ _
private theorem int64_min_le_right (a b : Int64) : min a b ≤ b := by
  rw [Int64.le_iff_toInt_le, int64_toInt_min]; exact min_le_right _ _
private theorem int64_le_max_left (a b : Int64) : a ≤ max a b := by
  rw [Int64.le_iff_toInt_le, int64_toInt_max]; exact le_max_left _ _
private theorem int64_le_max_right (a b : Int64) : b ≤ max a b := by
  rw [Int64.le_iff_toInt_le, int64_toInt_max]; exact le_max_right _ _
private theorem int64_min_eq_left {a b : Int64} (h : a ≤ b) : min a b = a := by
  rw [Int64.min_def]; simp [h]
private theorem int64_min_eq_right {a b : Int64} (h : b ≤ a) : min a b = b := by
  rw [Int64.min_def]; split_ifs with h'
  · exact Int64.toBitVec_inj.mp (BitVec.eq_of_toInt_eq (by
      have h1 := Int64.le_iff_toInt_le.mp h; have h2 := Int64.le_iff_toInt_le.mp h'
      simpa [Int64.toInt_toBitVec] using le_antisymm h2 h1))
  · rfl
private theorem int64_max_eq_right {a b : Int64} (h : a ≤ b) : max a b = b := by
  rw [Int64.max_def]; simp [h]
private theorem int64_max_eq_left {a b : Int64} (h : b ≤ a) : max a b = a := by
  rw [Int64.max_def]; split_ifs with h'
  · exact Int64.toBitVec_inj.mp (BitVec.eq_of_toInt_eq (by
      have h1 := Int64.le_iff_toInt_le.mp h; have h2 := Int64.le_iff_toInt_le.mp h'
      simpa [Int64.toInt_toBitVec] using le_antisymm h1 h2))
  · rfl
private theorem int64_le_of_not_ge {a b : Int64} (h : ¬a ≤ b) : b ≤ a := by
  rw [Int64.le_iff_toInt_le]; have := mt Int64.le_iff_toInt_le.mpr h; omega
private theorem int64_max_le {a b c : Int64} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c := by
  rw [Int64.le_iff_toInt_le, int64_toInt_max]
  exact max_le (Int64.le_iff_toInt_le.mp h1) (Int64.le_iff_toInt_le.mp h2)
private theorem uint64_toNat_max (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
  rw [UInt64.max_def]; split_ifs with h
  · exact (max_eq_right (UInt64.le_iff_toNat_le.mp h)).symm
  · have := mt UInt64.le_iff_toNat_le.mpr h; exact (max_eq_left (le_of_not_ge this)).symm
private theorem uint64_le_max_left (a b : UInt64) : a ≤ max a b := by
  rw [UInt64.le_iff_toNat_le, uint64_toNat_max]; exact le_max_left _ _
private theorem uint64_le_max_right (a b : UInt64) : b ≤ max a b := by
  rw [UInt64.le_iff_toNat_le, uint64_toNat_max]; exact le_max_right _ _

private theorem int64_nonneg {a : Int64} (h : (0 : Int64) ≤ a) : 0 ≤ a.toInt := Int64.le_iff_toInt_le.mp h
private theorem int64_nonpos {a : Int64} (h : a ≤ (0 : Int64)) : a.toInt ≤ 0 := Int64.le_iff_toInt_le.mp h
private theorem int64_pos {a : Int64} (h : (0 : Int64) < a) : 0 < a.toInt := Int64.lt_iff_toInt_lt.mp h
private theorem int64_neg {a : Int64} (h : a < (0 : Int64)) : a.toInt < 0 := Int64.lt_iff_toInt_lt.mp h
private theorem int64_not_nonneg {a : Int64} (h : ¬((0 : Int64) ≤ a)) : a.toInt < 0 := by
  have := mt Int64.le_iff_toInt_le.mpr h; simp only [int64_toInt_zero] at this; omega
private theorem int64_not_nonpos {a : Int64} (h : ¬(a ≤ (0 : Int64))) : 0 < a.toInt := by
  have := mt Int64.le_iff_toInt_le.mpr h; simp only [int64_toInt_zero] at this; omega
private theorem int64_not_neg {a : Int64} (h : ¬(a < (0 : Int64))) : 0 ≤ a.toInt := by
  have := mt Int64.lt_iff_toInt_lt.mpr h; simp only [int64_toInt_zero] at this; omega

theorem int64_toUInt64_toNat {x : Int64} (h : 0 ≤ x.toInt) :
    (x.toUInt64.toNat : Int) = x.toInt := by
  have hb := Int64.toBitVec_toUInt64 x
  have h1 : x.toBitVec.toInt = x.toInt := Int64.toInt_toBitVec x
  have h2 : x.toUInt64.toBitVec.toNat = x.toUInt64.toNat := UInt64.toNat_toBitVec x.toUInt64
  rw [← h1, BitVec.toInt_eq_toNat_cond] at h ⊢
  rw [← h2, hb]
  split_ifs with hc
  · rfl
  · have hlt := x.toBitVec.isLt; omega

theorem uint64_toInt64_toInt {u : UInt64} (h : u.toNat < 2 ^ 63) :
    u.toInt64.toInt = (u.toNat : Int) := by
  have hb := UInt64.toBitVec_toInt64 u
  have h1 : u.toInt64.toBitVec.toInt = u.toInt64.toInt := Int64.toInt_toBitVec u.toInt64
  have h2 : u.toBitVec.toNat = u.toNat := UInt64.toNat_toBitVec u
  rw [← h1, hb, BitVec.toInt_eq_toNat_cond, h2]
  split_ifs with hc
  · rfl
  · omega

private theorem nat_lor_shiftLeft_eq_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a <<< k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_comm a (2 ^ k), Nat.testBit_two_pow_mul_add a hb i]
  by_cases hi : i < k
  · simp [show ¬(i ≥ k) by omega, hi]
  · have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [show i ≥ k by omega, hi, hb0]

private theorem nat_lor_shiftLeft_eq_add_comm {a b k : Nat} (hb : b < 2 ^ k) :
    b ||| (a <<< k) = a * 2 ^ k + b := by
  rw [Nat.or_comm]; exact nat_lor_shiftLeft_eq_add hb

/-! ### Unboxed 128-Bit & 64-Bit Fixed-Point Primitives -/

@[inline] def mul128U (a b : UInt64) : UInt64 × UInt64 :=
  let a0 := a &&& MASK32
  let a1 := a >>> (32 : UInt64)
  let b0 := b &&& MASK32
  let b1 := b >>> (32 : UInt64)
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> (32 : UInt64)) + (p01 &&& MASK32) + (p10 &&& MASK32)
  let lo := (p00 &&& MASK32) ||| (mid <<< (32 : UInt64))
  let hi := p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))
  (hi, lo)

@[inline] def le128U (a b : UInt64 × UInt64) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

@[inline] def lt128U (a b : UInt64 × UInt64) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

@[inline] def sub128U (a b : UInt64 × UInt64) : UInt64 × UInt64 :=
  let borrow : UInt64 := if a.2 < b.2 then (1 : UInt64) else (0 : UInt64)
  (a.1 - b.1 - borrow, a.2 - b.2)

@[inline] def shr128ToU64 (p : UInt64 × UInt64) (s : UInt64) : UInt64 :=
  if s == (0 : UInt64) then p.2
  else if s ≥ (64 : UInt64) then p.1 >>> (s - (64 : UInt64))
  else (p.1 <<< ((64 : UInt64) - s)) ||| (p.2 >>> s)

@[inline] def bitLen64 (x0 : UInt64) : UInt64 :=
  if x0 == (0 : UInt64) then (0 : UInt64)
  else
    let (x, n) := if x0 ≥ ((1 : UInt64) <<< (32 : UInt64)) then (x0 >>> (32 : UInt64), (32 : UInt64)) else (x0, (0 : UInt64))
    let (x, n) := if x ≥ ((1 : UInt64) <<< (16 : UInt64)) then (x >>> (16 : UInt64), n + (16 : UInt64)) else (x, n)
    let (x, n) := if x ≥ ((1 : UInt64) <<< (8 : UInt64)) then (x >>> (8 : UInt64), n + (8 : UInt64)) else (x, n)
    let (x, n) := if x ≥ ((1 : UInt64) <<< (4 : UInt64)) then (x >>> (4 : UInt64), n + (4 : UInt64)) else (x, n)
    let (x, n) := if x ≥ ((1 : UInt64) <<< (2 : UInt64)) then (x >>> (2 : UInt64), n + (2 : UInt64)) else (x, n)
    if x ≥ (2 : UInt64) then n + (2 : UInt64) else n + (1 : UInt64)

@[inline] def fdivPos64 (a : Int64) (d : UInt64) : Int64 :=
  if (0 : Int64) ≤ a then (a.toUInt64 / d).toInt64
  else
    let ua := (-a).toUInt64
    let q := ua / d
    let r := ua % d
    let q1 := if r == (0 : UInt64) then q else q + (1 : UInt64)
    0 - q1.toInt64

@[inline] def cdivPos64 (a : Int64) (d : UInt64) : Int64 :=
  0 - fdivPos64 (0 - a) d

@[inline] def absU64 (a : Int64) : UInt64 :=
  if a < (0 : Int64) then (-a).toUInt64 else a.toUInt64

/-- Unboxed `floor(a * b / 2^48)` returning `OVERFLOW48` on overflow. -/
def mul48Floor (a b : Int64) : Int64 :=
  let neg := (a < (0 : Int64)) != (b < (0 : Int64))
  let ua := absU64 a
  let ub := absU64 b
  let a0 := ua &&& MASK32
  let a1 := ua >>> (32 : UInt64)
  let b0 := ub &&& MASK32
  let b1 := ub >>> (32 : UInt64)
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> (32 : UInt64)) + (p01 &&& MASK32) + (p10 &&& MASK32)
  let lo := (p00 &&& MASK32) ||| (mid <<< (32 : UInt64))
  let hi := p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))
  if MAX_HI_MUL ≤ hi then OVERFLOW48
  else
    let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
    let hasRem := (lo &&& MASK48) != (0 : UInt64)
    if neg then
      let qHi := if hasRem then q + (1 : UInt64) else q
      if LIM48U < qHi then OVERFLOW48 else 0 - qHi.toInt64
    else
      if LIM48U < q then OVERFLOW48 else q.toInt64

/-- Unboxed `ceil(a * b / 2^48)` returning `OVERFLOW48` on overflow. -/
def mul48Ceil (a b : Int64) : Int64 :=
  let neg := (a < (0 : Int64)) != (b < (0 : Int64))
  let ua := absU64 a
  let ub := absU64 b
  let a0 := ua &&& MASK32
  let a1 := ua >>> (32 : UInt64)
  let b0 := ub &&& MASK32
  let b1 := ub >>> (32 : UInt64)
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> (32 : UInt64)) + (p01 &&& MASK32) + (p10 &&& MASK32)
  let lo := (p00 &&& MASK32) ||| (mid <<< (32 : UInt64))
  let hi := p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))
  if MAX_HI_MUL ≤ hi then OVERFLOW48
  else
    let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
    let hasRem := (lo &&& MASK48) != (0 : UInt64)
    if neg then
      if LIM48U < q then OVERFLOW48 else 0 - q.toInt64
    else
      let qHi := if hasRem then q + (1 : UInt64) else q
      if LIM48U < qHi then OVERFLOW48 else qHi.toInt64

def val128U (p : UInt64 × UInt64) : Nat := p.1.toNat * 2 ^ 64 + p.2.toNat

theorem mul128U_spec (a b : UInt64) : val128U (mul128U a b) = a.toNat * b.toNat := by
  unfold val128U mul128U
  have hmask32 : MASK32.toNat = 2 ^ 32 - 1 := by decide
  have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb_lt : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  set a0 := a &&& MASK32
  set a1 := a >>> (32 : UInt64)
  set b0 := b &&& MASK32
  set b1 := b >>> (32 : UInt64)
  have ha0 : a0.toNat = a.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, hmask32]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have ha1 : a1.toNat = a.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hb0 : b0.toNat = b.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, hmask32]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hb1 : b1.toNat = b.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have ha0_lt : a0.toNat < 2 ^ 32 := by omega
  have ha1_lt : a1.toNat < 2 ^ 32 := by omega
  have hb0_lt : b0.toNat < 2 ^ 32 := by omega
  have hb1_lt : b1.toNat < 2 ^ 32 := by omega
  set p00 := a0 * b0
  set p01 := a0 * b1
  set p10 := a1 * b0
  set p11 := a1 * b1
  have hp00 : p00.toNat = a0.toNat * b0.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]; nlinarith
  have hp01 : p01.toNat = a0.toNat * b1.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]; nlinarith
  have hp10 : p10.toNat = a1.toNat * b0.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]; nlinarith
  have hp11 : p11.toNat = a1.toNat * b1.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]; nlinarith
  have hp00_lt : p00.toNat < 2 ^ 64 := by nlinarith
  have hp01_lt : p01.toNat < 2 ^ 64 := by nlinarith
  have hp10_lt : p10.toNat < 2 ^ 64 := by nlinarith
  have hp01_le : p01.toNat ≤ 18446744065119617025 := by
    calc p01.toNat = a0.toNat * b1.toNat := hp01
      _ ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
      _ = 18446744065119617025 := by norm_num
  have hp10_le : p10.toNat ≤ 18446744065119617025 := by
    calc p10.toNat = a1.toNat * b0.toNat := hp10
      _ ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
      _ = 18446744065119617025 := by norm_num
  have hp11_lt : p11.toNat ≤ 18446744065119617025 := by
    calc p11.toNat = a1.toNat * b1.toNat := hp11
      _ ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
      _ = 18446744065119617025 := by norm_num
  set mid := (p00 >>> (32 : UInt64)) + (p01 &&& MASK32) + (p10 &&& MASK32)
  have hmid_val : mid.toNat = p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 + p10.toNat % 2 ^ 32 := by
    have h1 : (p00 >>> (32 : UInt64)).toNat = p00.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have h2 : (p01 &&& MASK32).toNat = p01.toNat % 2 ^ 32 := by
      rw [UInt64.toNat_and, hmask32]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
    have h3 : (p10 &&& MASK32).toNat = p10.toNat % 2 ^ 32 := by
      rw [UInt64.toNat_and, hmask32]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
    simp only [mid, UInt64.toNat_add, h1, h2, h3]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlo_val : ((p00 &&& MASK32) ||| (mid <<< (32 : UInt64))).toNat =
      (mid.toNat % 2 ^ 32) * 2 ^ 32 + p00.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_or, UInt64.toNat_and, hmask32, Nat.and_two_pow_sub_one_eq_mod,
      UInt64.toNat_shiftLeft]
    have hsh : (mid.toNat <<< ((32 : UInt64).toNat % 64)) % 2 ^ 64 = (mid.toNat % 2 ^ 32) <<< 32 := by
      have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
      rw [h32, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      have hd : mid.toNat = (mid.toNat / 2 ^ 32) * 2 ^ 32 + mid.toNat % 2 ^ 32 := by omega
      have hmul : mid.toNat * 2 ^ 32 = (mid.toNat / 2 ^ 32) * 2 ^ 64 + (mid.toNat % 2 ^ 32) * 2 ^ 32 := by
        calc mid.toNat * 2 ^ 32 = ((mid.toNat / 2 ^ 32) * 2 ^ 32 + mid.toNat % 2 ^ 32) * 2 ^ 32 := by rw [← hd]
          _ = (mid.toNat / 2 ^ 32) * 2 ^ 64 + (mid.toNat % 2 ^ 32) * 2 ^ 32 := by ring
      rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsh]
    exact nat_lor_shiftLeft_eq_add_comm (Nat.mod_lt _ (by omega))
  have hhi_val : (p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))).toNat =
      p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32 := by
    have h1 : (p01 >>> (32 : UInt64)).toNat = p01.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have h2 : (p10 >>> (32 : UInt64)).toNat = p10.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have h3 : (mid >>> (32 : UInt64)).toNat = mid.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have hm_lt : mid.toNat / 2 ^ 32 ≤ 2 := by omega
    have hp01_d : p01.toNat / 2 ^ 32 ≤ 4294967294 := by omega
    have hp10_d : p10.toNat / 2 ^ 32 ≤ 4294967294 := by omega
    simp only [UInt64.toNat_add, h1, h2, h3]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hhi_val, hlo_val]
  have ha_eq : a.toNat = a1.toNat * 2 ^ 32 + a0.toNat := by omega
  have hb_eq : b.toNat = b1.toNat * 2 ^ 32 + b0.toNat := by omega
  have hp00_eq : p00.toNat = (p00.toNat / 2 ^ 32) * 2 ^ 32 + p00.toNat % 2 ^ 32 := by omega
  have hp01_eq : p01.toNat = (p01.toNat / 2 ^ 32) * 2 ^ 32 + p01.toNat % 2 ^ 32 := by omega
  have hp10_eq : p10.toNat = (p10.toNat / 2 ^ 32) * 2 ^ 32 + p10.toNat % 2 ^ 32 := by omega
  have hmid_eq : mid.toNat = (mid.toNat / 2 ^ 32) * 2 ^ 32 + mid.toNat % 2 ^ 32 := by omega
  calc (p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32) * 2 ^ 64 +
        ((mid.toNat % 2 ^ 32) * 2 ^ 32 + p00.toNat % 2 ^ 32)
      = p11.toNat * 2 ^ 64 + (p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32) * 2 ^ 64 +
        ((mid.toNat / 2 ^ 32) * 2 ^ 32 + mid.toNat % 2 ^ 32) * 2 ^ 32 + p00.toNat % 2 ^ 32 := by ring
    _ = p11.toNat * 2 ^ 64 + (p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32) * 2 ^ 64 +
        (p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 + p10.toNat % 2 ^ 32) * 2 ^ 32 + p00.toNat % 2 ^ 32 := by
        rw [← hmid_eq, hmid_val]
    _ = p11.toNat * 2 ^ 64 +
        ((p01.toNat / 2 ^ 32) * 2 ^ 32 + p01.toNat % 2 ^ 32) * 2 ^ 32 +
        ((p10.toNat / 2 ^ 32) * 2 ^ 32 + p10.toNat % 2 ^ 32) * 2 ^ 32 +
        ((p00.toNat / 2 ^ 32) * 2 ^ 32 + p00.toNat % 2 ^ 32) := by ring
    _ = p11.toNat * 2 ^ 64 + p01.toNat * 2 ^ 32 + p10.toNat * 2 ^ 32 + p00.toNat := by
        rw [← hp01_eq, ← hp10_eq, ← hp00_eq]
    _ = (a1.toNat * 2 ^ 32 + a0.toNat) * (b1.toNat * 2 ^ 32 + b0.toNat) := by
        rw [hp11, hp01, hp10, hp00]; ring
    _ = a.toNat * b.toNat := by rw [← ha_eq, ← hb_eq]

theorem le128U_iff (a b : UInt64 × UInt64) : le128U a b = true ↔ val128U a ≤ val128U b := by
  unfold le128U val128U
  have ha2 : a.2.toNat < 2 ^ 64 := a.2.toBitVec.isLt
  have hb2 : b.2.toNat < 2 ^ 64 := b.2.toBitVec.isLt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  constructor
  · rintro (h | ⟨heq, hle⟩)
    · nlinarith
    · rw [heq]; omega
  · intro h
    by_cases h1 : a.1.toNat < b.1.toNat
    · exact Or.inl h1
    · right
      have h1e : a.1.toNat = b.1.toNat := by omega
      exact ⟨uint64_ext h1e, by omega⟩

theorem absU64_spec {a : Int64} (h : -(2 ^ 63 : Int) < a.toInt) :
    (absU64 a).toNat = a.toInt.natAbs := by
  unfold absU64
  by_cases ha : a < (0 : Int64)
  · simp only [ha, ↓reduceIte]
    have ha' : a.toInt < 0 := by simpa using Int64.lt_iff_toInt_lt.mp ha
    have hneg : (-a).toInt = -a.toInt := int64_toInt_neg h
    have h1 := int64_toUInt64_toNat (x := -a) (by omega)
    omega
  · simp only [ha, ↓reduceIte]
    have ha' : 0 ≤ a.toInt := by
      have := mt Int64.lt_iff_toInt_lt.mpr ha; simp only [int64_toInt_zero] at this; omega
    have h1 := int64_toUInt64_toNat ha'
    omega

theorem fdivPos64_spec {a : Int64} {d : UInt64}
    (ha : -(2 ^ 62 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 62) (hd : 0 < d.toNat) :
    (fdivPos64 a d).toInt * (d.toNat : Int) ≤ a.toInt ∧
    a.toInt < ((fdivPos64 a d).toInt + 1) * (d.toNat : Int) ∧
    -(2 ^ 62 : Int) ≤ (fdivPos64 a d).toInt ∧ (fdivPos64 a d).toInt ≤ 2 ^ 62 := by
  unfold fdivPos64
  by_cases h0 : (0 : Int64) ≤ a
  · simp only [h0, ↓reduceIte]
    have ha0 : 0 ≤ a.toInt := by simpa using Int64.le_iff_toInt_le.mp h0
    have hua : (a.toUInt64.toNat : Int) = a.toInt := int64_toUInt64_toNat ha0
    have hq_le : (a.toUInt64 / d).toNat ≤ a.toUInt64.toNat := by
      rw [UInt64.toNat_div]; exact Nat.div_le_self _ _
    have hq_lt : (a.toUInt64 / d).toNat < 2 ^ 63 := by omega
    have hqI : (a.toUInt64 / d).toInt64.toInt = ((a.toUInt64.toNat / d.toNat : Nat) : Int) := by
      rw [uint64_toInt64_toInt hq_lt, UInt64.toNat_div]
    rw [hqI]
    have hq_le' : a.toUInt64.toNat / d.toNat ≤ a.toUInt64.toNat := Nat.div_le_self _ _
    have hdm : ((a.toUInt64.toNat / d.toNat : Nat) : Int) * (d.toNat : Int) + ((a.toUInt64.toNat % d.toNat : Nat) : Int) =
        (a.toUInt64.toNat : Int) := by
      have := Nat.div_add_mod a.toUInt64.toNat d.toNat
      have : (a.toUInt64.toNat / d.toNat) * d.toNat + a.toUInt64.toNat % d.toNat = a.toUInt64.toNat := by linarith
      exact_mod_cast this
    have hmlt : ((a.toUInt64.toNat % d.toNat : Nat) : Int) < (d.toNat : Int) := by
      exact_mod_cast Nat.mod_lt a.toUInt64.toNat hd
    have hq_nn : (0 : Int) ≤ ((a.toUInt64.toNat / d.toNat : Nat) : Int) := Nat.cast_nonneg _
    have hq_leI : ((a.toUInt64.toNat / d.toNat : Nat) : Int) ≤ (a.toUInt64.toNat : Int) := by
      exact_mod_cast hq_le'
    refine ⟨by nlinarith, by nlinarith, by omega, by omega⟩
  · simp only [h0, ↓reduceIte]
    have ha0 : a.toInt < 0 := int64_not_nonneg h0
    have hneg : (-a).toInt = -a.toInt := int64_toInt_neg (by omega)
    have hua : ((-a).toUInt64.toNat : Int) = -a.toInt := by
      rw [int64_toUInt64_toNat (by omega), hneg]
    set ua := (-a).toUInt64
    set q := ua / d
    set r := ua % d
    have hq : q.toNat = ua.toNat / d.toNat := UInt64.toNat_div ua d
    have hr : r.toNat = ua.toNat % d.toNat := UInt64.toNat_mod ua d
    have hdm : ((ua.toNat / d.toNat : Nat) : Int) * (d.toNat : Int) + ((ua.toNat % d.toNat : Nat) : Int) = (ua.toNat : Int) := by
      have := Nat.div_add_mod ua.toNat d.toNat
      have : (ua.toNat / d.toNat) * d.toNat + ua.toNat % d.toNat = ua.toNat := by linarith
      exact_mod_cast this
    have hmlt : ((ua.toNat % d.toNat : Nat) : Int) < (d.toNat : Int) := by exact_mod_cast Nat.mod_lt ua.toNat hd
    have hq_le : q.toNat ≤ ua.toNat := by rw [hq]; exact Nat.div_le_self _ _
    by_cases hr0 : (r == (0 : UInt64)) = true
    · simp only [hr0, ↓reduceIte]
      have hr0' : ua.toNat % d.toNat = 0 := by
        have := beq_iff_eq.mp hr0; rw [← hr, this]; rfl
      have hqI : q.toInt64.toInt = (q.toNat : Int) := uint64_toInt64_toInt (by omega)
      have hsub : ((0 : Int64) - q.toInt64).toInt = -(q.toNat : Int) := by
        rw [int64_toInt_sub (by simp [hqI]; omega) (by simp [hqI]; omega), int64_toInt_zero, hqI]; omega
      rw [hsub, hq]
      have hmod0 : ((ua.toNat % d.toNat : Nat) : Int) = 0 := by exact_mod_cast hr0'
      refine ⟨by nlinarith, by nlinarith, by omega, by omega⟩
    · simp only [hr0, Bool.false_eq_true, ↓reduceIte]
      have hr_pos : 0 < ua.toNat % d.toNat := by
        by_contra h
        have h' : r.toNat = 0 := by omega
        exact hr0 (beq_iff_eq.mpr (uint64_ext h'))
      have hq1_nat : (q + (1 : UInt64)).toNat = q.toNat + 1 := by
        rw [UInt64.toNat_add, uint64_toNat_one, Nat.mod_eq_of_lt]; omega
      have hq1_le : q.toNat + 1 ≤ ua.toNat := by
        by_cases hd1 : d.toNat = 1
        · omega
        · have : q.toNat * 2 ≤ ua.toNat := by
            rw [hq]
            have h1 := Nat.div_add_mod ua.toNat d.toNat
            have h2 : 2 * (ua.toNat / d.toNat) ≤ d.toNat * (ua.toNat / d.toNat) := Nat.mul_le_mul_right _ (by omega)
            omega
          omega
      have hq1I : (q + (1 : UInt64)).toInt64.toInt = ((q.toNat + 1 : Nat) : Int) := by
        rw [uint64_toInt64_toInt (by omega), hq1_nat]
      have hsub : ((0 : Int64) - (q + (1 : UInt64)).toInt64).toInt = -((q.toNat + 1 : Nat) : Int) := by
        rw [int64_toInt_sub (by rw [int64_toInt_zero, hq1I]; omega) (by rw [int64_toInt_zero, hq1I]; omega),
            int64_toInt_zero, hq1I]; omega
      have hsub' : ((0 : Int64) - (q + (1 : UInt64)).toInt64).toInt = -((ua.toNat / d.toNat : Nat) : Int) - 1 := by
        rw [hsub, hq]; push_cast; omega
      have hr_posI : (0 : Int) < ((ua.toNat % d.toNat : Nat) : Int) := by exact_mod_cast hr_pos
      have hq_leI : ((ua.toNat / d.toNat : Nat) : Int) ≤ (ua.toNat : Int) := by exact_mod_cast (by rw [← hq]; exact hq_le)
      rw [hsub']
      refine ⟨by nlinarith, by nlinarith, by omega, by omega⟩

theorem cdivPos64_spec {a : Int64} {d : UInt64}
    (ha : -(2 ^ 62 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 62) (hd : 0 < d.toNat) :
    a.toInt ≤ (cdivPos64 a d).toInt * (d.toNat : Int) ∧
    ((cdivPos64 a d).toInt - 1) * (d.toNat : Int) < a.toInt ∧
    -(2 ^ 62 : Int) ≤ (cdivPos64 a d).toInt ∧ (cdivPos64 a d).toInt ≤ 2 ^ 62 := by
  unfold cdivPos64
  have hna : ((0 : Int64) - a).toInt = -a.toInt := by
    rw [int64_toInt_sub (by rw [int64_toInt_zero]; omega) (by rw [int64_toInt_zero]; omega), int64_toInt_zero]; omega
  have hf := fdivPos64_spec (a := (0 : Int64) - a) (d := d) (by omega) hd
  rw [hna] at hf
  have hc : ((0 : Int64) - fdivPos64 ((0 : Int64) - a) d).toInt = -(fdivPos64 ((0 : Int64) - a) d).toInt := by
    rw [int64_toInt_sub (by rw [int64_toInt_zero]; omega) (by rw [int64_toInt_zero]; omega), int64_toInt_zero]; omega
  rw [hc]
  refine ⟨by nlinarith, by nlinarith, by omega, by omega⟩

private theorem mul48_decomp (a b : Int64) (ha : -(2 ^ 62 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 62)
    (hb : -(2 ^ 62 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 62) :
    let ua := absU64 a; let ub := absU64 b
    let (hi, lo) := mul128U ua ub
    (hi.toNat < MAX_HI_MUL.toNat →
      let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
      let rem := lo &&& MASK48
      q.toNat * 2 ^ 48 + rem.toNat = a.toInt.natAbs * b.toInt.natAbs ∧ rem.toNat < 2 ^ 48) := by
  intro ua ub
  have hspec := mul128U_spec ua ub
  rcases hmul : mul128U ua ub with ⟨hi, lo⟩
  rw [hmul] at hspec
  dsimp only [val128U] at hspec
  intro hhi
  have hmax : MAX_HI_MUL.toNat = 2 ^ 45 := by decide
  have hmask48 : MASK48.toNat = 2 ^ 48 - 1 := by decide
  have hlo_lt : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hrem : (lo &&& MASK48).toNat = lo.toNat % 2 ^ 48 := by
    rw [UInt64.toNat_and, hmask48]; exact Nat.and_two_pow_sub_one_eq_mod _ 48
  have hlo_sh : (lo >>> (48 : UInt64)).toNat = lo.toNat / 2 ^ 48 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hhi_sh : (hi <<< (16 : UInt64)).toNat = hi.toNat <<< 16 := by
    rw [UInt64.toNat_shiftLeft]
    have h16 : (16 : UInt64).toNat % 64 = 16 := by decide
    rw [h16, Nat.mod_eq_of_lt]
    rw [Nat.shiftLeft_eq]; omega
  have hq : ((hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))).toNat =
      hi.toNat * 2 ^ 16 + lo.toNat / 2 ^ 48 := by
    rw [UInt64.toNat_or, hhi_sh, hlo_sh]
    exact nat_lor_shiftLeft_eq_add (by omega)
  have hua : ua.toNat = a.toInt.natAbs := absU64_spec (by omega)
  have hub : ub.toNat = b.toInt.natAbs := absU64_spec (by omega)
  dsimp only; rw [hq, hrem, ← hua, ← hub]
  refine ⟨?_, Nat.mod_lt _ (by omega)⟩
  have hlo_eq : lo.toNat = (lo.toNat / 2 ^ 48) * 2 ^ 48 + lo.toNat % 2 ^ 48 := by omega
  calc (hi.toNat * 2 ^ 16 + lo.toNat / 2 ^ 48) * 2 ^ 48 + lo.toNat % 2 ^ 48
      = hi.toNat * 2 ^ 64 + ((lo.toNat / 2 ^ 48) * 2 ^ 48 + lo.toNat % 2 ^ 48) := by ring
    _ = hi.toNat * 2 ^ 64 + lo.toNat := by rw [← hlo_eq]
    _ = ua.toNat * ub.toNat := hspec

theorem mul48Floor_spec {a b : Int64}
    (ha : -(2 ^ 62 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 62)
    (hb : -(2 ^ 62 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 62)
    (hok : mul48Floor a b ≠ OVERFLOW48) :
    NEG_LIM48.toInt ≤ (mul48Floor a b).toInt ∧ (mul48Floor a b).toInt ≤ LIM48.toInt ∧
    (mul48Floor a b).toInt * (2 ^ 48 : Int) ≤ a.toInt * b.toInt ∧
    a.toInt * b.toInt - (2 ^ 48 : Int) < (mul48Floor a b).toInt * (2 ^ 48 : Int) := by
  have hdef : mul48Floor a b =
      let neg := (a < (0 : Int64)) != (b < (0 : Int64))
      let (hi, lo) := mul128U (absU64 a) (absU64 b)
      if MAX_HI_MUL ≤ hi then OVERFLOW48
      else
        let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
        let hasRem := (lo &&& MASK48) != (0 : UInt64)
        if neg then
          let qHi := if hasRem then q + (1 : UInt64) else q
          if LIM48U < qHi then OVERFLOW48 else 0 - qHi.toInt64
        else
          if LIM48U < q then OVERFLOW48 else q.toInt64 := rfl
  rw [hdef] at hok ⊢
  have hdec := mul48_decomp a b ha hb; dsimp only at hdec
  rcases hmul : mul128U (absU64 a) (absU64 b) with ⟨hi, lo⟩
  rw [hmul] at hdec hok
  dsimp only at hdec hok ⊢
  have hhi_lt : ¬(MAX_HI_MUL ≤ hi) := fun h => hok (by simp [h])
  simp only [hhi_lt, ↓reduceIte] at hok ⊢
  have hhi_nat : hi.toNat < MAX_HI_MUL.toNat := by
    have := mt UInt64.le_iff_toNat_le.mpr hhi_lt; omega
  obtain ⟨hqr, hrem_lt⟩ := hdec hhi_nat
  set q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
  set rem := lo &&& MASK48
  have hlimU : LIM48U.toNat = 2305843009213693952 := by decide
  have hlimI := LIM48_toInt_eq
  have hnegLimI := NEG_LIM48_toInt_eq
  have hprod_abs : ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) = |a.toInt * b.toInt| := by
    push_cast; rw [← abs_mul]
  by_cases hneg : ((a < (0 : Int64)) != (b < (0 : Int64))) = true
  · simp only [hneg, ↓reduceIte] at hok ⊢
    have hab_neg : a.toInt * b.toInt ≤ 0 := by
      simp only [bne_iff_ne, ne_eq, decide_eq_decide, Int64.lt_iff_toInt_lt] at hneg
      have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0] at hneg
      by_cases h1 : a.toInt < 0 <;> by_cases h2 : b.toInt < 0
      · exfalso; exact hneg ⟨fun _ => h2, fun _ => h1⟩
      · nlinarith
      · nlinarith
      · exfalso; exact hneg ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have hab_eq : -(a.toInt * b.toInt) = (q.toNat : Int) * 2 ^ 48 + (rem.toNat : Int) := by
      have h1 : |a.toInt * b.toInt| = -(a.toInt * b.toInt) := abs_of_nonpos hab_neg
      have h2 : (q.toNat : Int) * 2 ^ 48 + (rem.toNat : Int) = ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) := by
        exact_mod_cast hqr
      linarith [hprod_abs, h1, h2]
    set hasRem := rem != (0 : UInt64)
    set qHi := if hasRem then q + (1 : UInt64) else q
    have hqHi_le : ¬(LIM48U < qHi) := fun h => hok (by simp [h])
    simp only [hqHi_le, ↓reduceIte]
    have hqHi_nat : qHi.toNat ≤ 2305843009213693952 := by
      have := mt UInt64.lt_iff_toNat_lt.mpr hqHi_le; omega
    have hqHiI : qHi.toInt64.toInt = (qHi.toNat : Int) := uint64_toInt64_toInt (by omega)
    have hres : ((0 : Int64) - qHi.toInt64).toInt = -(qHi.toNat : Int) := by
      rw [int64_toInt_sub (by rw [int64_toInt_zero, hqHiI]; omega) (by rw [int64_toInt_zero, hqHiI]; omega),
        int64_toInt_zero, hqHiI]; omega
    rw [hres]
    refine ⟨by omega, by omega, ?_, ?_⟩
    all_goals
      by_cases hr : hasRem = true
      · have hrem_pos : 0 < rem.toNat := by
          have hne : rem ≠ (0 : UInt64) := bne_iff_ne.mp hr
          by_contra h0; exact hne (uint64_ext (by rw [uint64_toNat_zero]; omega))
        have hqHi_val : qHi.toNat = q.toNat + 1 := by
          have hqHi_eq : qHi = q + (1 : UInt64) := by simp [qHi, hr]
          have hlo_lt : lo.toNat < 2 ^ 64 := by rw [← UInt64.toNat_toBitVec]; exact lo.toBitVec.isLt
          have hq_lt : q.toNat < 2 ^ 61 := by
            have hmax : MAX_HI_MUL.toNat = 2 ^ 45 := by decide
            have : hi.toNat < 2 ^ 45 := by omega
            have hq_eq : q.toNat = hi.toNat * 2 ^ 16 + lo.toNat / 2 ^ 48 := by
              have hlo_sh : (lo >>> (48 : UInt64)).toNat = lo.toNat / 2 ^ 48 := by
                rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
              have hhi_sh : (hi <<< (16 : UInt64)).toNat = hi.toNat <<< 16 := by
                rw [UInt64.toNat_shiftLeft]; have h16 : (16 : UInt64).toNat % 64 = 16 := by decide
                rw [h16, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq]; omega
              rw [UInt64.toNat_or, hhi_sh, hlo_sh]
              exact nat_lor_shiftLeft_eq_add (by omega)
            omega
          rw [hqHi_eq, UInt64.toNat_add, uint64_toNat_one, Nat.mod_eq_of_lt (by omega)]
        rw [hqHi_val]; push_cast; omega
      · have hrem0 : rem.toNat = 0 := by
          have h1 : rem = (0 : UInt64) := by by_contra hne; exact hr (bne_iff_ne.mpr hne)
          rw [h1]; rfl
        have hqHi_val : qHi.toNat = q.toNat := by simp [qHi, hr]
        rw [hqHi_val]; omega
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hab_nonneg : 0 ≤ a.toInt * b.toInt := by
      simp only [bne_iff_ne, ne_eq, decide_eq_decide, Int64.lt_iff_toInt_lt, not_not] at hneg
      have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0] at hneg
      by_cases h1 : a.toInt < 0
      · have h2 : b.toInt < 0 := hneg.mp h1; nlinarith
      · have h2 : ¬(b.toInt < 0) := fun h => h1 (hneg.mpr h); nlinarith
    have hab_eq : a.toInt * b.toInt = (q.toNat : Int) * 2 ^ 48 + (rem.toNat : Int) := by
      have h1 : |a.toInt * b.toInt| = a.toInt * b.toInt := abs_of_nonneg hab_nonneg
      have h2 : (q.toNat : Int) * 2 ^ 48 + (rem.toNat : Int) = ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) := by
        exact_mod_cast hqr
      linarith [hprod_abs, h1, h2]
    have hq_le : ¬(LIM48U < q) := fun h => hok (by simp [h])
    simp only [hq_le, ↓reduceIte]
    have hq_nat : q.toNat ≤ 2305843009213693952 := by
      have := mt UInt64.lt_iff_toNat_lt.mpr hq_le; omega
    have hqI : q.toInt64.toInt = (q.toNat : Int) := uint64_toInt64_toInt (by omega)
    rw [hqI]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem mul48Ceil_spec {a b : Int64}
    (ha : -(2 ^ 62 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 62)
    (hb : -(2 ^ 62 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 62)
    (hok : mul48Ceil a b ≠ OVERFLOW48) :
    NEG_LIM48.toInt ≤ (mul48Ceil a b).toInt ∧ (mul48Ceil a b).toInt ≤ LIM48.toInt ∧
    a.toInt * b.toInt ≤ (mul48Ceil a b).toInt * (2 ^ 48 : Int) ∧
    (mul48Ceil a b).toInt * (2 ^ 48 : Int) < a.toInt * b.toInt + (2 ^ 48 : Int) := by
  have hdef : mul48Ceil a b =
      let neg := (a < (0 : Int64)) != (b < (0 : Int64))
      let (hi, lo) := mul128U (absU64 a) (absU64 b)
      if MAX_HI_MUL ≤ hi then OVERFLOW48
      else
        let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
        let hasRem := (lo &&& MASK48) != (0 : UInt64)
        if neg then
          if LIM48U < q then OVERFLOW48 else 0 - q.toInt64
        else
          let qHi := if hasRem then q + (1 : UInt64) else q
          if LIM48U < qHi then OVERFLOW48 else qHi.toInt64 := rfl
  rw [hdef] at hok ⊢
  have hdec := mul48_decomp a b ha hb; dsimp only at hdec
  rcases hmul : mul128U (absU64 a) (absU64 b) with ⟨hi, lo⟩
  rw [hmul] at hdec hok
  dsimp only at hdec hok ⊢
  have hhi_lt : ¬(MAX_HI_MUL ≤ hi) := fun h => hok (by simp [h])
  simp only [hhi_lt, ↓reduceIte] at hok ⊢
  have hhi_nat : hi.toNat < MAX_HI_MUL.toNat := by
    have := mt UInt64.le_iff_toNat_le.mpr hhi_lt; omega
  obtain ⟨hqr, hrem_lt⟩ := hdec hhi_nat
  set q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
  set rem := lo &&& MASK48
  have hlimU : LIM48U.toNat = 2305843009213693952 := by decide
  have hlimI := LIM48_toInt_eq
  have hnegLimI := NEG_LIM48_toInt_eq
  have hprod_abs : ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) = |a.toInt * b.toInt| := by
    push_cast; rw [← abs_mul]
  by_cases hneg : ((a < (0 : Int64)) != (b < (0 : Int64))) = true
  · simp only [hneg, ↓reduceIte] at hok ⊢
    have hab_neg : a.toInt * b.toInt ≤ 0 := by
      simp only [bne_iff_ne, ne_eq, decide_eq_decide, Int64.lt_iff_toInt_lt] at hneg
      have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0] at hneg
      by_cases h1 : a.toInt < 0 <;> by_cases h2 : b.toInt < 0
      · exfalso; exact hneg ⟨fun _ => h2, fun _ => h1⟩
      · nlinarith
      · nlinarith
      · exfalso; exact hneg ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have hab_eq : -(a.toInt * b.toInt) = (q.toNat : Int) * 2 ^ 48 + (rem.toNat : Int) := by
      have h1 : |a.toInt * b.toInt| = -(a.toInt * b.toInt) := abs_of_nonpos hab_neg
      have h2 : (q.toNat : Int) * 2 ^ 48 + (rem.toNat : Int) = ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) := by
        exact_mod_cast hqr
      linarith [hprod_abs, h1, h2]
    have hq_le : ¬(LIM48U < q) := fun h => hok (by simp [h])
    simp only [hq_le, ↓reduceIte]
    have hq_nat : q.toNat ≤ 2305843009213693952 := by
      have := mt UInt64.lt_iff_toNat_lt.mpr hq_le; omega
    have hqI : q.toInt64.toInt = (q.toNat : Int) := uint64_toInt64_toInt (by omega)
    have hres : ((0 : Int64) - q.toInt64).toInt = -(q.toNat : Int) := by
      rw [int64_toInt_sub (by rw [int64_toInt_zero, hqI]; omega) (by rw [int64_toInt_zero, hqI]; omega),
        int64_toInt_zero, hqI]; omega
    rw [hres]; refine ⟨by omega, by omega, by omega, by omega⟩
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hab_nonneg : 0 ≤ a.toInt * b.toInt := by
      simp only [bne_iff_ne, ne_eq, decide_eq_decide, Int64.lt_iff_toInt_lt, not_not] at hneg
      have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0] at hneg
      by_cases h1 : a.toInt < 0
      · have h2 : b.toInt < 0 := hneg.mp h1; nlinarith
      · have h2 : ¬(b.toInt < 0) := fun h => h1 (hneg.mpr h); nlinarith
    have hab_eq : a.toInt * b.toInt = (q.toNat : Int) * 2 ^ 48 + (rem.toNat : Int) := by
      have h1 : |a.toInt * b.toInt| = a.toInt * b.toInt := abs_of_nonneg hab_nonneg
      have h2 : (q.toNat : Int) * 2 ^ 48 + (rem.toNat : Int) = ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) := by
        exact_mod_cast hqr
      linarith [hprod_abs, h1, h2]
    set hasRem := rem != (0 : UInt64)
    set qHi := if hasRem then q + (1 : UInt64) else q
    have hqHi_le : ¬(LIM48U < qHi) := fun h => hok (by simp [h])
    simp only [hqHi_le, ↓reduceIte]
    have hqHi_nat : qHi.toNat ≤ 2305843009213693952 := by
      have := mt UInt64.lt_iff_toNat_lt.mpr hqHi_le; omega
    have hqHiI : qHi.toInt64.toInt = (qHi.toNat : Int) := uint64_toInt64_toInt (by omega)
    rw [hqHiI]
    refine ⟨by omega, by omega, ?_, ?_⟩
    all_goals
      by_cases hr : hasRem = true
      · have hrem_pos : 0 < rem.toNat := by
          have hne : rem ≠ (0 : UInt64) := bne_iff_ne.mp hr
          by_contra h0; exact hne (uint64_ext (by rw [uint64_toNat_zero]; omega))
        have hqHi_val : qHi.toNat = q.toNat + 1 := by
          have hqHi_eq : qHi = q + (1 : UInt64) := by simp [qHi, hr]
          have hlo_lt : lo.toNat < 2 ^ 64 := by rw [← UInt64.toNat_toBitVec]; exact lo.toBitVec.isLt
          have hq_lt : q.toNat < 2 ^ 61 := by
            have hmax : MAX_HI_MUL.toNat = 2 ^ 45 := by decide
            have : hi.toNat < 2 ^ 45 := by omega
            have hq_eq : q.toNat = hi.toNat * 2 ^ 16 + lo.toNat / 2 ^ 48 := by
              have hlo_sh : (lo >>> (48 : UInt64)).toNat = lo.toNat / 2 ^ 48 := by
                rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
              have hhi_sh : (hi <<< (16 : UInt64)).toNat = hi.toNat <<< 16 := by
                rw [UInt64.toNat_shiftLeft]; have h16 : (16 : UInt64).toNat % 64 = 16 := by decide
                rw [h16, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq]; omega
              rw [UInt64.toNat_or, hhi_sh, hlo_sh]
              exact nat_lor_shiftLeft_eq_add (by omega)
            omega
          rw [hqHi_eq, UInt64.toNat_add, uint64_toNat_one, Nat.mod_eq_of_lt (by omega)]
        rw [hqHi_val]; push_cast; omega
      · have hrem0 : rem.toNat = 0 := by
          have h1 : rem = (0 : UInt64) := by by_contra hne; exact hr (bne_iff_ne.mpr hne)
          rw [h1]; rfl
        have hqHi_val : qHi.toNat = q.toNat := by simp [qHi, hr]
        rw [hqHi_val]; omega

theorem mul48Floor_no_overflow {a b : Int64}
    (ha : -(2 ^ 54 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 54)
    (hb : -(2 ^ 54 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 54) :
    mul48Floor a b ≠ OVERFLOW48 := by
  have hdef : mul48Floor a b =
      let neg := (a < (0 : Int64)) != (b < (0 : Int64))
      let (hi, lo) := mul128U (absU64 a) (absU64 b)
      if MAX_HI_MUL ≤ hi then OVERFLOW48
      else
        let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
        let hasRem := (lo &&& MASK48) != (0 : UInt64)
        if neg then
          let qHi := if hasRem then q + (1 : UInt64) else q
          if LIM48U < qHi then OVERFLOW48 else 0 - qHi.toInt64
        else
          if LIM48U < q then OVERFLOW48 else q.toInt64 := rfl
  rw [hdef]
  have hspec := mul128U_spec (absU64 a) (absU64 b)
  have hdec := mul48_decomp a b (by omega) (by omega); dsimp only at hdec
  rcases hmul : mul128U (absU64 a) (absU64 b) with ⟨hi, lo⟩
  rw [hmul] at hspec hdec; dsimp only [val128U] at hspec hdec ⊢
  have hua : (absU64 a).toNat ≤ 2 ^ 54 := by rw [absU64_spec (by omega)]; omega
  have hub : (absU64 b).toNat ≤ 2 ^ 54 := by rw [absU64_spec (by omega)]; omega
  have hprod_le : hi.toNat * 2 ^ 64 + lo.toNat ≤ 2 ^ 108 := by
    calc hi.toNat * 2 ^ 64 + lo.toNat = (absU64 a).toNat * (absU64 b).toNat := hspec
      _ ≤ 2 ^ 54 * 2 ^ 54 := Nat.mul_le_mul hua hub
      _ = 2 ^ 108 := by norm_num
  have hmax : MAX_HI_MUL.toNat = 2 ^ 45 := by decide
  have hhi_lt : hi.toNat < MAX_HI_MUL.toNat := by omega
  have hhi_not : ¬(MAX_HI_MUL ≤ hi) := fun h => by
    have := UInt64.le_iff_toNat_le.mp h; omega
  simp only [hhi_not, ↓reduceIte]
  obtain ⟨hqr, _⟩ := hdec hhi_lt
  set q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
  have hq_le : q.toNat ≤ 2 ^ 60 := by
    have : a.toInt.natAbs * b.toInt.natAbs ≤ 2 ^ 108 := by
      calc a.toInt.natAbs * b.toInt.natAbs ≤ 2 ^ 54 * 2 ^ 54 := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ 108 := by norm_num
    omega
  have hlimU : LIM48U.toNat = 2 ^ 61 := by decide
  have hq1_nat : (q + (1 : UInt64)).toNat = q.toNat + 1 := by
    rw [UInt64.toNat_add, uint64_toNat_one, Nat.mod_eq_of_lt]; omega
  have hnot_lim_q : ¬(LIM48U < q) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
  have hnot_lim_q1 : ¬(LIM48U < q + (1 : UInt64)) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
  by_cases hneg : ((a < (0 : Int64)) != (b < (0 : Int64))) = true
  · simp only [hneg, ↓reduceIte]
    by_cases hrem : ((lo &&& MASK48) != (0 : UInt64)) = true
    · simp only [hrem, ↓reduceIte, hnot_lim_q1]
      intro heq; have hI := congrArg Int64.toInt heq
      have hqI : (q + (1 : UInt64)).toInt64.toInt = ((q.toNat + 1 : Nat) : Int) := by
        rw [uint64_toInt64_toInt (by omega), hq1_nat]
      rw [int64_toInt_sub (by rw [int64_toInt_zero, hqI]; omega) (by rw [int64_toInt_zero, hqI]; omega),
        int64_toInt_zero, hqI, OVERFLOW48_toInt_eq] at hI
      omega
    · simp only [hrem, Bool.false_eq_true, ↓reduceIte, hnot_lim_q]
      intro heq; have hI := congrArg Int64.toInt heq
      have hqI : q.toInt64.toInt = (q.toNat : Int) := uint64_toInt64_toInt (by omega)
      rw [int64_toInt_sub (by rw [int64_toInt_zero, hqI]; omega) (by rw [int64_toInt_zero, hqI]; omega),
        int64_toInt_zero, hqI, OVERFLOW48_toInt_eq] at hI
      omega
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte, hnot_lim_q]
    intro heq; have hI := congrArg Int64.toInt heq
    rw [uint64_toInt64_toInt (by omega), OVERFLOW48_toInt_eq] at hI; omega

theorem mul48Ceil_no_overflow {a b : Int64}
    (ha : -(2 ^ 54 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 54)
    (hb : -(2 ^ 54 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 54) :
    mul48Ceil a b ≠ OVERFLOW48 := by
  have hdef : mul48Ceil a b =
      let neg := (a < (0 : Int64)) != (b < (0 : Int64))
      let (hi, lo) := mul128U (absU64 a) (absU64 b)
      if MAX_HI_MUL ≤ hi then OVERFLOW48
      else
        let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
        let hasRem := (lo &&& MASK48) != (0 : UInt64)
        if neg then
          if LIM48U < q then OVERFLOW48 else 0 - q.toInt64
        else
          let qHi := if hasRem then q + (1 : UInt64) else q
          if LIM48U < qHi then OVERFLOW48 else qHi.toInt64 := rfl
  rw [hdef]
  have hspec := mul128U_spec (absU64 a) (absU64 b)
  have hdec := mul48_decomp a b (by omega) (by omega); dsimp only at hdec
  rcases hmul : mul128U (absU64 a) (absU64 b) with ⟨hi, lo⟩
  rw [hmul] at hspec hdec; dsimp only [val128U] at hspec hdec ⊢
  have hua : (absU64 a).toNat ≤ 2 ^ 54 := by rw [absU64_spec (by omega)]; omega
  have hub : (absU64 b).toNat ≤ 2 ^ 54 := by rw [absU64_spec (by omega)]; omega
  have hprod_le : hi.toNat * 2 ^ 64 + lo.toNat ≤ 2 ^ 108 := by
    calc hi.toNat * 2 ^ 64 + lo.toNat = (absU64 a).toNat * (absU64 b).toNat := hspec
      _ ≤ 2 ^ 54 * 2 ^ 54 := Nat.mul_le_mul hua hub
      _ = 2 ^ 108 := by norm_num
  have hmax : MAX_HI_MUL.toNat = 2 ^ 45 := by decide
  have hhi_lt : hi.toNat < MAX_HI_MUL.toNat := by omega
  have hhi_not : ¬(MAX_HI_MUL ≤ hi) := fun h => by
    have := UInt64.le_iff_toNat_le.mp h; omega
  simp only [hhi_not, ↓reduceIte]
  obtain ⟨hqr, _⟩ := hdec hhi_lt
  set q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
  have hq_le : q.toNat ≤ 2 ^ 60 := by
    have : a.toInt.natAbs * b.toInt.natAbs ≤ 2 ^ 108 := by
      calc a.toInt.natAbs * b.toInt.natAbs ≤ 2 ^ 54 * 2 ^ 54 := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ 108 := by norm_num
    omega
  have hlimU : LIM48U.toNat = 2 ^ 61 := by decide
  have hq1_nat : (q + (1 : UInt64)).toNat = q.toNat + 1 := by
    rw [UInt64.toNat_add, uint64_toNat_one, Nat.mod_eq_of_lt]; omega
  have hnot_lim_q : ¬(LIM48U < q) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
  have hnot_lim_q1 : ¬(LIM48U < q + (1 : UInt64)) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
  by_cases hneg : ((a < (0 : Int64)) != (b < (0 : Int64))) = true
  · simp only [hneg, ↓reduceIte, hnot_lim_q]
    intro heq; have hI := congrArg Int64.toInt heq
    have hqI : q.toInt64.toInt = (q.toNat : Int) := uint64_toInt64_toInt (by omega)
    rw [int64_toInt_sub (by rw [int64_toInt_zero, hqI]; omega) (by rw [int64_toInt_zero, hqI]; omega),
      int64_toInt_zero, hqI, OVERFLOW48_toInt_eq] at hI
    omega
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
    by_cases hrem : ((lo &&& MASK48) != (0 : UInt64)) = true
    · simp only [hrem, ↓reduceIte, hnot_lim_q1]
      intro heq; have hI := congrArg Int64.toInt heq
      rw [uint64_toInt64_toInt (by omega), hq1_nat, OVERFLOW48_toInt_eq] at hI; omega
    · simp only [hrem, Bool.false_eq_true, ↓reduceIte, hnot_lim_q]
      intro heq; have hI := congrArg Int64.toInt heq
      rw [uint64_toInt64_toInt (by omega), OVERFLOW48_toInt_eq] at hI; omega

/-! ### `Iv48` Structure, Membership, Enclosure & Core Arithmetic -/

/-- Outward-rounded `Int64` interval at scale `2^48`. Invalid/overflow represented by `lo > hi`. -/
structure Iv48 where
  lo : Int64
  hi : Int64
  deriving DecidableEq, Inhabited

namespace Iv48

def bad : Iv48 := ⟨1, 0⟩
def zero : Iv48 := ⟨0, 0⟩
def one : Iv48 := ⟨S48, S48⟩
def pi : Iv48 := ⟨piLo48, piHi48⟩
def halfPi : Iv48 := ⟨halfPiLo48, halfPiHi48⟩
def unit01 : Iv48 := ⟨0, S48⟩

@[inline] def isValid (a : Iv48) : Bool :=
  NEG_LIM48 ≤ a.lo && a.lo ≤ a.hi && a.hi ≤ LIM48

/-- Real interval containment at scale `2^48`. -/
def Contains (a : Iv48) (x : ℝ) : Prop :=
  (a.lo.toInt : ℝ) / S48R ≤ x ∧ x ≤ (a.hi.toInt : ℝ) / S48R

/-- Outward `Iv48` membership (`isValid = true` and `Contains`). -/
def mem (x : ℝ) (a : Iv48) : Prop :=
  a.isValid = true ∧ a.Contains x

/-- Conditional enclosure: whenever `a.isValid = true`, `a.Contains x`. -/
def Encloses (a : Iv48) (x : ℝ) : Prop :=
  a.isValid = true → a.Contains x

theorem isValid_iff (a : Iv48) :
    a.isValid = true ↔
      NEG_LIM48.toInt ≤ a.lo.toInt ∧ a.lo.toInt ≤ a.hi.toInt ∧ a.hi.toInt ≤ LIM48.toInt := by
  unfold isValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, and_assoc]

theorem isValid_bounds {a : Iv48} (h : a.isValid = true) :
    -(2305843009213693952 : Int) ≤ a.lo.toInt ∧ a.lo.toInt ≤ a.hi.toInt ∧
    a.hi.toInt ≤ 2305843009213693952 := by
  have hb := (isValid_iff a).mp h
  rw [NEG_LIM48_toInt_eq, LIM48_toInt_eq] at hb; exact hb

theorem bad_not_valid : bad.isValid = false := by decide
theorem bad_encloses (x : ℝ) : bad.Encloses x := fun h => by rw [bad_not_valid] at h; cases h

theorem Encloses.of_mem {a : Iv48} {x : ℝ} (h : mem x a) : a.Encloses x := fun _ => h.2
theorem Encloses.to_mem {a : Iv48} {x : ℝ} (h : a.Encloses x) (hv : a.isValid = true) : mem x a := ⟨hv, h hv⟩
theorem Encloses.of_eq {a : Iv48} {x y : ℝ} (h : a.Encloses x) (heq : x = y) : a.Encloses y := heq ▸ h

@[inline] def mkChecked (lo hi : Int64) : Iv48 :=
  if NEG_LIM48 ≤ lo && lo ≤ hi && hi ≤ LIM48 then ⟨lo, hi⟩ else bad

@[inline] def point (r : Int64) : Iv48 :=
  if NEG_LIM48 ≤ r && r ≤ LIM48 then ⟨r, r⟩ else bad

def ofFixedIv (a : FixedIv) : Iv48 :=
  let loI := fdivPos a.lo 65536
  let hiI := cdivPos a.hi 65536
  if -2305843009213693952 ≤ loI && loI ≤ hiI && hiI ≤ 2305843009213693952 then
    ⟨Int64.ofInt loI, Int64.ofInt hiI⟩
  else bad

def ofRat (q : Rat) : Iv48 := ofFixedIv (FixedIv.ofRat q)
def mulRatPi (q : Rat) : Iv48 := ofFixedIv (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi q)

@[inline] def add (a b : Iv48) : Iv48 :=
  if a.isValid && b.isValid then mkChecked (a.lo + b.lo) (a.hi + b.hi) else bad

@[inline] def neg (a : Iv48) : Iv48 :=
  if a.isValid then ⟨-a.hi, -a.lo⟩ else bad

@[inline] def sub (a b : Iv48) : Iv48 :=
  if a.isValid && b.isValid then mkChecked (a.lo - b.hi) (a.hi - b.lo) else bad

@[inline] def scale2 (a : Iv48) : Iv48 :=
  if a.isValid then mkChecked (a.lo + a.lo) (a.hi + a.hi) else bad

@[inline] def scaleNeg2 (a : Iv48) : Iv48 :=
  if a.isValid then mkChecked (-(a.hi + a.hi)) (-(a.lo + a.lo)) else bad

@[inline] def scale4 (a : Iv48) : Iv48 := scale2 (scale2 a)

@[inline] def divPosU64 (a : Iv48) (d : UInt64) : Iv48 :=
  if a.isValid && (0 : UInt64) < d then ⟨fdivPos64 a.lo d, cdivPos64 a.hi d⟩ else bad

@[inline] def half (a : Iv48) : Iv48 := divPosU64 a 2
@[inline] def quarter (a : Iv48) : Iv48 := divPosU64 a 4

def scaleInt (k : Int64) (a : Iv48) : Iv48 :=
  if !a.isValid then bad
  else if k == (0 : Int64) then zero
  else if k == (1 : Int64) then a
  else if k == (-1 : Int64) then neg a
  else if k == (2 : Int64) then scale2 a
  else if k == (-2 : Int64) then scaleNeg2 a
  else if k == (4 : Int64) then scale4 a
  else
    let ku := absU64 k
    let (h1, l1) := mul128U ku (absU64 a.lo)
    let (h2, l2) := mul128U ku (absU64 a.hi)
    if h1 != (0 : UInt64) || h2 != (0 : UInt64) || LIM48U < l1 || LIM48U < l2 then bad
    else
      let v1 : Int64 := if (k < (0 : Int64)) != (a.lo < (0 : Int64)) then -(l1.toInt64) else l1.toInt64
      let v2 : Int64 := if (k < (0 : Int64)) != (a.hi < (0 : Int64)) then -(l2.toInt64) else l2.toInt64
      if (0 : Int64) ≤ k then mkChecked v1 v2 else mkChecked v2 v1

def mul (a b : Iv48) : Iv48 :=
  if !(a.isValid && b.isValid) then bad
  else if (0 : Int64) ≤ a.lo then
    let mn := mul48Floor (if (0 : Int64) ≤ b.lo then a.lo else a.hi) b.lo
    let mx := mul48Ceil (if (0 : Int64) ≤ b.hi then a.hi else a.lo) b.hi
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else if a.hi ≤ (0 : Int64) then
    let mn := mul48Floor (if (0 : Int64) ≤ b.hi then a.lo else a.hi) b.hi
    let mx := mul48Ceil (if (0 : Int64) ≤ b.lo then a.hi else a.lo) b.lo
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else if (0 : Int64) ≤ b.lo then
    let mn := mul48Floor a.lo b.hi
    let mx := mul48Ceil a.hi b.hi
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else if b.hi ≤ (0 : Int64) then
    let mn := mul48Floor a.hi b.lo
    let mx := mul48Ceil a.lo b.lo
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else
    let f2 := mul48Floor a.lo b.hi
    let f3 := mul48Floor a.hi b.lo
    let c1 := mul48Ceil a.lo b.lo
    let c4 := mul48Ceil a.hi b.hi
    if f2 == OVERFLOW48 || f3 == OVERFLOW48 || c1 == OVERFLOW48 || c4 == OVERFLOW48 then bad
    else mkChecked (min f2 f3) (max c1 c4)

def sq (a : Iv48) : Iv48 :=
  if !a.isValid then bad
  else if (0 : Int64) ≤ a.lo then
    let mn := mul48Floor a.lo a.lo
    let mx := mul48Ceil a.hi a.hi
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else if a.hi ≤ (0 : Int64) then
    let mn := mul48Floor a.hi a.hi
    let mx := mul48Ceil a.lo a.lo
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else
    let m := max (0 - a.lo) a.hi
    let mx := mul48Ceil m m
    if mx == OVERFLOW48 then bad else mkChecked 0 mx

@[inline] def absMaxU (a : Iv48) : UInt64 :=
  max (absU64 a.lo) (absU64 a.hi)

@[inline] def hull (a b : Iv48) : Iv48 :=
  if a.isValid && b.isValid then ⟨min a.lo b.lo, max a.hi b.hi⟩ else bad

@[inline] def inter (a b : Iv48) : Iv48 :=
  if !a.isValid then b
  else if !b.isValid then a
  else
    let nl := max a.lo b.lo
    let nh := min a.hi b.hi
    if nl ≤ nh then ⟨nl, nh⟩ else a

@[inline] def clamp (a : Iv48) (lo hi : Int64) : Iv48 :=
  if a.isValid then mkChecked (max lo a.lo) (min hi a.hi) else bad

@[inline] def clampNonneg (a : Iv48) : Iv48 :=
  if a.isValid then mkChecked (max (0 : Int64) a.lo) (max (0 : Int64) a.hi) else bad

@[inline] def clampUnit (a : Iv48) : Iv48 := clamp a (-S48) S48

@[inline] def midpoint (a : Iv48) : Int64 := fdivPos64 (a.lo + a.hi) 2

@[inline] def split (a : Iv48) : Iv48 × Iv48 :=
  let m := a.midpoint
  (⟨a.lo, m⟩, ⟨m, a.hi⟩)

theorem mkChecked_encloses {lo hi : Int64} {x : ℝ}
    (h : (lo.toInt : ℝ) / S48R ≤ x ∧ x ≤ (hi.toInt : ℝ) / S48R) :
    (mkChecked lo hi).Encloses x := by
  unfold mkChecked Encloses
  split_ifs
  · intro _; exact h
  · exact bad_encloses x

theorem zero_mem : mem 0 zero := ⟨by decide, by unfold Contains zero; simp⟩
theorem one_mem : mem 1 one := ⟨by decide, by unfold Contains one S48R; rw [S48_toInt_eq]; norm_num⟩
theorem pi_mem : mem Real.pi pi := ⟨by decide, pi48_bounds⟩
theorem halfPi_mem : mem (Real.pi / 2) halfPi := ⟨by decide, halfPi48_bounds⟩
theorem unit01_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : mem x unit01 :=
  ⟨by decide, by unfold Contains unit01 S48R; rw [S48_toInt_eq]; constructor <;> norm_num <;> linarith⟩

theorem zero_encloses : zero.Encloses 0 := Encloses.of_mem zero_mem
theorem one_encloses : one.Encloses 1 := Encloses.of_mem one_mem
theorem pi_encloses : pi.Encloses Real.pi := Encloses.of_mem pi_mem
theorem halfPi_encloses : halfPi.Encloses (Real.pi / 2) := Encloses.of_mem halfPi_mem
theorem unit01_encloses {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : unit01.Encloses x := Encloses.of_mem (unit01_mem h0 h1)

theorem point_contains (r : Int64) : (⟨r, r⟩ : Iv48).Contains ((r.toInt : ℝ) / S48R) := ⟨le_rfl, le_rfl⟩
theorem point_encloses (r : Int64) : (point r).Encloses ((r.toInt : ℝ) / S48R) := by
  unfold point Encloses; split_ifs; · exact fun _ => ⟨le_rfl, le_rfl⟩
  · exact bad_encloses _

theorem ofFixedIv_encloses {a : FixedIv} {x : ℝ} (h : a.Contains x) :
    (ofFixedIv a).Encloses x := by
  unfold ofFixedIv Encloses; dsimp only
  split_ifs with hok
  · intro _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨h1b, h12⟩, h2b⟩
    have h1 := int64_toInt_ofInt (x := fdivPos a.lo 65536) (by omega) (by omega)
    have h2 := int64_toInt_ofInt (x := cdivPos a.hi 65536) (by omega) (by omega)
    have hf := fdivPos_mul_le a.lo 65536 (by norm_num)
    have hc := le_cdivPos_mul a.hi 65536 (by norm_num)
    unfold Contains; dsimp only; rw [h1, h2]
    have hS : (S : ℝ) = S48R * 65536 := S_eq_S48R_mul
    have hpos : (0 : ℝ) < S48R := S48R_pos
    constructor
    · have h1 : ((fdivPos a.lo 65536 : Int) : ℝ) * 65536 ≤ (a.lo : ℝ) := by exact_mod_cast hf
      have h2 : ((fdivPos a.lo 65536 : Int) : ℝ) / S48R ≤ (a.lo : ℝ) / (S : ℝ) := by
        rw [hS, div_le_div_iff₀ hpos (by positivity)]; nlinarith
      exact h2.trans h.1
    · have h1 : (a.hi : ℝ) ≤ ((cdivPos a.hi 65536 : Int) : ℝ) * 65536 := by exact_mod_cast hc
      have h2 : (a.hi : ℝ) / (S : ℝ) ≤ ((cdivPos a.hi 65536 : Int) : ℝ) / S48R := by
        rw [hS, div_le_div_iff₀ (by positivity) hpos]; nlinarith
      exact h.2.trans h2
  · exact bad_encloses x

theorem ofRat_encloses (q : Rat) : (ofRat q).Encloses (q : ℝ) :=
  ofFixedIv_encloses (FixedIv.ofRat_contains q)

theorem mulRatPi_encloses (q : Rat) : (mulRatPi q).Encloses ((q : ℝ) * Real.pi) :=
  ofFixedIv_encloses (mulRatPi_contains q)

theorem add_encloses {a b : Iv48} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (add a b).Encloses (x + y) := by
  unfold add; split_ifs with hv
  · simp only [Bool.and_eq_true] at hv
    have ha := isValid_bounds hv.1; have hb := isValid_bounds hv.2
    have hcx := hx hv.1; have hcy := hy hv.2
    refine mkChecked_encloses ⟨?_, ?_⟩
    · rw [int64_toInt_add (by omega) (by omega)]; push_cast; rw [add_div]; linarith [hcx.1, hcy.1]
    · rw [int64_toInt_add (by omega) (by omega)]; push_cast; rw [add_div]; linarith [hcx.2, hcy.2]
  · exact bad_encloses _

theorem neg_encloses {a : Iv48} {x : ℝ} (hx : a.Encloses x) : (neg a).Encloses (-x) := by
  unfold neg; split_ifs with hv
  · intro _
    have ha := isValid_bounds hv; have hcx := hx hv
    unfold Contains; dsimp only
    rw [int64_toInt_neg (by omega), int64_toInt_neg (by omega)]
    push_cast; rw [neg_div, neg_div]; constructor <;> linarith [hcx.1, hcx.2]
  · exact bad_encloses _

theorem sub_encloses {a b : Iv48} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (sub a b).Encloses (x - y) := by
  unfold sub; split_ifs with hv
  · simp only [Bool.and_eq_true] at hv
    have ha := isValid_bounds hv.1; have hb := isValid_bounds hv.2
    have hcx := hx hv.1; have hcy := hy hv.2
    refine mkChecked_encloses ⟨?_, ?_⟩
    · rw [int64_toInt_sub (by omega) (by omega)]; push_cast; rw [sub_div]; linarith [hcx.1, hcy.2]
    · rw [int64_toInt_sub (by omega) (by omega)]; push_cast; rw [sub_div]; linarith [hcx.2, hcy.1]
  · exact bad_encloses _

theorem scale2_encloses {a : Iv48} {x : ℝ} (hx : a.Encloses x) : (scale2 a).Encloses (2 * x) := by
  unfold scale2; split_ifs with hv
  · have ha := isValid_bounds hv; have hcx := hx hv
    refine mkChecked_encloses ⟨?_, ?_⟩
    · rw [int64_toInt_add (by omega) (by omega)]; push_cast; rw [add_div]; linarith [hcx.1]
    · rw [int64_toInt_add (by omega) (by omega)]; push_cast; rw [add_div]; linarith [hcx.2]
  · exact bad_encloses _

theorem scaleNeg2_encloses {a : Iv48} {x : ℝ} (hx : a.Encloses x) : (scaleNeg2 a).Encloses (-2 * x) := by
  unfold scaleNeg2; split_ifs with hv
  · have ha := isValid_bounds hv; have hcx := hx hv
    refine mkChecked_encloses ⟨?_, ?_⟩
    · rw [int64_toInt_neg (by rw [int64_toInt_add (by omega) (by omega)]; omega),
          int64_toInt_add (by omega) (by omega)]
      push_cast; rw [neg_div, add_div]; linarith [hcx.2]
    · rw [int64_toInt_neg (by rw [int64_toInt_add (by omega) (by omega)]; omega),
          int64_toInt_add (by omega) (by omega)]
      push_cast; rw [neg_div, add_div]; linarith [hcx.1]
  · exact bad_encloses _

theorem scale4_encloses {a : Iv48} {x : ℝ} (hx : a.Encloses x) : (scale4 a).Encloses (4 * x) :=
  (scale2_encloses (scale2_encloses hx)).of_eq (by ring)

theorem divPosU64_encloses {a : Iv48} {d : UInt64} {x : ℝ} (hx : a.Encloses x) :
    (divPosU64 a d).Encloses (x / (d.toNat : ℝ)) := by
  unfold divPosU64; split_ifs with hv
  · intro _
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, uint64_toNat_zero] at hv
    have hd : 0 < d.toNat := hv.2
    have ha := isValid_bounds hv.1; have hcx := hx hv.1
    have hf := fdivPos64_spec (a := a.lo) (d := d) (by omega) hd
    have hc := cdivPos64_spec (a := a.hi) (d := d) (by omega) hd
    have hdR : (0 : ℝ) < (d.toNat : ℝ) := by exact_mod_cast hd
    have hS : (0 : ℝ) < S48R := S48R_pos
    unfold Contains; dsimp only; constructor
    · have h1 : ((fdivPos64 a.lo d).toInt : ℝ) * (d.toNat : ℝ) ≤ (a.lo.toInt : ℝ) := by exact_mod_cast hf.1
      have h2 : ((fdivPos64 a.lo d).toInt : ℝ) / S48R ≤ ((a.lo.toInt : ℝ) / S48R) / (d.toNat : ℝ) := by
        rw [div_div, div_le_div_iff₀ hS (by positivity)]; nlinarith
      exact h2.trans (div_le_div_of_nonneg_right hcx.1 hdR.le)
    · have h1 : (a.hi.toInt : ℝ) ≤ ((cdivPos64 a.hi d).toInt : ℝ) * (d.toNat : ℝ) := by exact_mod_cast hc.1
      have h2 : ((a.hi.toInt : ℝ) / S48R) / (d.toNat : ℝ) ≤ ((cdivPos64 a.hi d).toInt : ℝ) / S48R := by
        rw [div_div, div_le_div_iff₀ (by positivity) hS]; nlinarith
      exact (div_le_div_of_nonneg_right hcx.2 hdR.le).trans h2
  · exact bad_encloses _

theorem half_encloses {a : Iv48} {x : ℝ} (hx : a.Encloses x) : (half a).Encloses (x / 2) := by
  simpa [half] using divPosU64_encloses (d := 2) hx

theorem quarter_encloses {a : Iv48} {x : ℝ} (hx : a.Encloses x) : (quarter a).Encloses (x / 4) := by
  simpa [quarter] using divPosU64_encloses (d := 4) hx

theorem scaleInt_encloses {k : Int64} {a : Iv48} {x : ℝ}
    (hk : -(2 ^ 63 : Int) < k.toInt) (hx : a.Encloses x) :
    (scaleInt k a).Encloses ((k.toInt : ℝ) * x) := by
  unfold scaleInt
  by_cases hv : a.isValid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ha := isValid_bounds hv; have hcx := hx hv
    by_cases h0 : (k == (0 : Int64)) = true
    · simp only [h0, ↓reduceIte]; have : k.toInt = 0 := by rw [beq_iff_eq.mp h0]; rfl
      rw [this]; simpa using zero_encloses
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (k == (1 : Int64)) = true
      · simp only [h1, ↓reduceIte]; have : k.toInt = 1 := by rw [beq_iff_eq.mp h1]; rfl
        rw [this]; simpa using hx
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases hm1 : (k == (-1 : Int64)) = true
        · simp only [hm1, ↓reduceIte]; have : k.toInt = -1 := by rw [beq_iff_eq.mp hm1]; rfl
          rw [this]; simpa using neg_encloses hx
        · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (k == (2 : Int64)) = true
          · simp only [h2, ↓reduceIte]; have : k.toInt = 2 := by rw [beq_iff_eq.mp h2]; rfl
            rw [this]; simpa using scale2_encloses hx
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            by_cases hm2 : (k == (-2 : Int64)) = true
            · simp only [hm2, ↓reduceIte]; have : k.toInt = -2 := by rw [beq_iff_eq.mp hm2]; rfl
              rw [this]; simpa using scaleNeg2_encloses hx
            · simp only [hm2, Bool.false_eq_true, ↓reduceIte]
              by_cases h4 : (k == (4 : Int64)) = true
              · simp only [h4, ↓reduceIte]; have : k.toInt = 4 := by rw [beq_iff_eq.mp h4]; rfl
                rw [this]; simpa using scale4_encloses hx
              · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                have hspec1 := mul128U_spec (absU64 k) (absU64 a.lo)
                have hspec2 := mul128U_spec (absU64 k) (absU64 a.hi)
                rcases hmul1 : mul128U (absU64 k) (absU64 a.lo) with ⟨h1u, l1⟩
                rcases hmul2 : mul128U (absU64 k) (absU64 a.hi) with ⟨h2u, l2⟩
                rw [hmul1] at hspec1; rw [hmul2] at hspec2
                dsimp only [val128U] at hspec1 hspec2 ⊢
                by_cases hbad : (h1u != (0 : UInt64) || h2u != (0 : UInt64) || LIM48U < l1 || LIM48U < l2) = true
                · simp only [hbad, ↓reduceIte]; exact bad_encloses _
                · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
                  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_not,
                    UInt64.lt_iff_toNat_lt, not_lt] at hbad
                  rcases hbad with ⟨⟨⟨hh1, hh2⟩, hl1⟩, hl2⟩
                  have hlimU : LIM48U.toNat = 2305843009213693952 := by decide
                  rw [hh1] at hspec1; rw [hh2] at hspec2
                  simp only [uint64_toNat_zero, zero_mul, zero_add] at hspec1 hspec2
                  rw [absU64_spec hk, absU64_spec (by omega)] at hspec1
                  rw [absU64_spec hk, absU64_spec (by omega)] at hspec2
                  have hsigned : ∀ (u : Int64) (lu : UInt64),
                      -(2 ^ 63 : Int) < u.toInt → lu.toNat ≤ 2305843009213693952 →
                      lu.toNat = k.toInt.natAbs * u.toInt.natAbs →
                      (if ((k < (0 : Int64)) != (u < (0 : Int64))) = true then -lu.toInt64 else lu.toInt64).toInt =
                      k.toInt * u.toInt := by
                    intro u lu hu hlu hsp
                    have hluI : lu.toInt64.toInt = (lu.toNat : Int) := uint64_toInt64_toInt (by omega)
                    have hspI : (lu.toNat : Int) = (k.toInt.natAbs : Int) * (u.toInt.natAbs : Int) := by exact_mod_cast hsp
                    by_cases hklt : k < (0 : Int64)
                    · have hklt' : k.toInt < 0 := int64_neg hklt
                      have hka : (k.toInt.natAbs : Int) = -k.toInt := by omega
                      by_cases hult : u < (0 : Int64)
                      · have hult' : u.toInt < 0 := int64_neg hult
                        simp only [hklt, hult, decide_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                        have hua : (u.toInt.natAbs : Int) = -u.toInt := by omega
                        rw [hluI, hspI, hka, hua]; ring
                      · have hult' : 0 ≤ u.toInt := int64_not_neg hult
                        simp only [hklt, hult, decide_true, decide_false, Bool.bne_false, ↓reduceIte]
                        have hua : (u.toInt.natAbs : Int) = u.toInt := Int.natAbs_of_nonneg hult'
                        rw [int64_toInt_neg (by rw [hluI]; omega), hluI, hspI, hka, hua]; ring
                    · have hklt' : 0 ≤ k.toInt := int64_not_neg hklt
                      have hka : (k.toInt.natAbs : Int) = k.toInt := Int.natAbs_of_nonneg hklt'
                      by_cases hult : u < (0 : Int64)
                      · have hult' : u.toInt < 0 := int64_neg hult
                        simp only [hklt, hult, decide_false, decide_true, Bool.bne_true, Bool.not_false, ↓reduceIte]
                        have hua : (u.toInt.natAbs : Int) = -u.toInt := by omega
                        rw [int64_toInt_neg (by rw [hluI]; omega), hluI, hspI, hka, hua]; ring
                      · have hult' : 0 ≤ u.toInt := int64_not_neg hult
                        simp only [hklt, hult, decide_false, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
                        have hua : (u.toInt.natAbs : Int) = u.toInt := Int.natAbs_of_nonneg hult'
                        rw [hluI, hspI, hka, hua]
                  have hv1 := hsigned a.lo l1 (by omega) (by omega) hspec1
                  have hv2 := hsigned a.hi l2 (by omega) (by omega) hspec2
                  by_cases hpos : (0 : Int64) ≤ k
                  · simp only [hpos, ↓reduceIte]
                    have hkR : (0 : ℝ) ≤ (k.toInt : ℝ) := by exact_mod_cast int64_nonneg hpos
                    refine mkChecked_encloses ⟨?_, ?_⟩
                    · rw [hv1]; push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hcx.1 hkR
                    · rw [hv2]; push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hcx.2 hkR
                  · simp only [hpos, ↓reduceIte]
                    have hkR : (k.toInt : ℝ) ≤ 0 := by exact_mod_cast (int64_not_nonneg hpos).le
                    refine mkChecked_encloses ⟨?_, ?_⟩
                    · rw [hv2]; push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hcx.2 hkR
                    · rw [hv1]; push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hcx.1 hkR
  · simp only [hv, Bool.not_false, ↓reduceIte]; exact bad_encloses _

private theorem mul48Floor_div_le {a b : Int64}
    (ha : -(2 ^ 62 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 62)
    (hb : -(2 ^ 62 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 62)
    (hok : mul48Floor a b ≠ OVERFLOW48) :
    ((mul48Floor a b).toInt : ℝ) / S48R ≤ ((a.toInt : ℝ) / S48R) * ((b.toInt : ℝ) / S48R) := by
  have hm := (mul48Floor_spec ha hb hok).2.2.1
  have h1 : ((mul48Floor a b).toInt : ℝ) * S48R ≤ (a.toInt : ℝ) * (b.toInt : ℝ) := by
    have : ((2 ^ 48 : Int) : ℝ) = S48R := by unfold S48R; norm_num
    rw [← this]; exact_mod_cast hm
  have hS := S48R_pos
  rw [div_mul_div_comm, div_le_div_iff₀ hS (by positivity)]
  nlinarith

private theorem le_mul48Ceil_div {a b : Int64}
    (ha : -(2 ^ 62 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 62)
    (hb : -(2 ^ 62 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 62)
    (hok : mul48Ceil a b ≠ OVERFLOW48) :
    ((a.toInt : ℝ) / S48R) * ((b.toInt : ℝ) / S48R) ≤ ((mul48Ceil a b).toInt : ℝ) / S48R := by
  have hm := (mul48Ceil_spec ha hb hok).2.2.1
  have h1 : (a.toInt : ℝ) * (b.toInt : ℝ) ≤ ((mul48Ceil a b).toInt : ℝ) * S48R := by
    have : ((2 ^ 48 : Int) : ℝ) = S48R := by unfold S48R; norm_num
    rw [← this]; exact_mod_cast hm
  have hS := S48R_pos
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]
  nlinarith

theorem mul_encloses {a b : Iv48} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (mul a b).Encloses (x * y) := by
  unfold mul
  by_cases hv : (a.isValid && b.isValid) = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases Bool.and_eq_true_iff.mp hv with ⟨hva, hvb⟩
    have ha := isValid_bounds hva; have hb := isValid_bounds hvb
    have hcx := hx hva; have hcy := hy hvb
    have hS := S48R_pos
    by_cases ha0 : (0 : Int64) ≤ a.lo
    · simp only [ha0, ↓reduceIte]
      have ha0' : 0 ≤ (a.lo.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast int64_nonneg ha0) hS.le
      by_cases hov1 : (mul48Floor (if (0 : Int64) ≤ b.lo then a.lo else a.hi) b.lo == OVERFLOW48 ||
                       mul48Ceil (if (0 : Int64) ≤ b.hi then a.hi else a.lo) b.hi == OVERFLOW48) = true
      · simp only [hov1, ↓reduceIte]; exact bad_encloses _
      · simp only [hov1, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hov1
        refine mkChecked_encloses ⟨?_, ?_⟩
        · by_cases hbl : (0 : Int64) ≤ b.lo
          · simp only [hbl, ↓reduceIte] at hov1 ⊢
            have hbl' : 0 ≤ (b.lo.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast int64_nonneg hbl) hS.le
            exact (mul48Floor_div_le (by omega) (by omega) hov1.1).trans (by nlinarith [hcx.1, hcy.1])
          · simp only [hbl, ↓reduceIte] at hov1 ⊢
            have hbl' : (b.lo.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (int64_not_nonneg hbl).le) hS.le
            exact (mul48Floor_div_le (by omega) (by omega) hov1.1).trans (by nlinarith [hcx.1, hcx.2, hcy.1])
        · by_cases hbh : (0 : Int64) ≤ b.hi
          · simp only [hbh, ↓reduceIte] at hov1 ⊢
            have hbh' : 0 ≤ (b.hi.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast int64_nonneg hbh) hS.le
            exact (by nlinarith [hcx.1, hcx.2, hcy.2] : x * y ≤ _).trans (le_mul48Ceil_div (by omega) (by omega) hov1.2)
          · simp only [hbh, ↓reduceIte] at hov1 ⊢
            have hbh' : (b.hi.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (int64_not_nonneg hbh).le) hS.le
            exact (by nlinarith [hcx.1, hcy.2] : x * y ≤ _).trans (le_mul48Ceil_div (by omega) (by omega) hov1.2)
    · simp only [ha0, ↓reduceIte]
      by_cases ha1 : a.hi ≤ (0 : Int64)
      · simp only [ha1, ↓reduceIte]
        have ha1' : (a.hi.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast int64_nonpos ha1) hS.le
        by_cases hov2 : (mul48Floor (if (0 : Int64) ≤ b.hi then a.lo else a.hi) b.hi == OVERFLOW48 ||
                         mul48Ceil (if (0 : Int64) ≤ b.lo then a.hi else a.lo) b.lo == OVERFLOW48) = true
        · simp only [hov2, ↓reduceIte]; exact bad_encloses _
        · simp only [hov2, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hov2
          refine mkChecked_encloses ⟨?_, ?_⟩
          · by_cases hbh : (0 : Int64) ≤ b.hi
            · simp only [hbh, ↓reduceIte] at hov2 ⊢
              have hbh' : 0 ≤ (b.hi.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast int64_nonneg hbh) hS.le
              exact (mul48Floor_div_le (by omega) (by omega) hov2.1).trans (by nlinarith [hcx.1, hcx.2, hcy.2])
            · simp only [hbh, ↓reduceIte] at hov2 ⊢
              have hbh' : (b.hi.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (int64_not_nonneg hbh).le) hS.le
              exact (mul48Floor_div_le (by omega) (by omega) hov2.1).trans (by nlinarith [hcx.2, hcy.2])
          · by_cases hbl : (0 : Int64) ≤ b.lo
            · simp only [hbl, ↓reduceIte] at hov2 ⊢
              have hbl' : 0 ≤ (b.lo.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast int64_nonneg hbl) hS.le
              exact (by nlinarith [hcx.2, hcy.1] : x * y ≤ _).trans (le_mul48Ceil_div (by omega) (by omega) hov2.2)
            · simp only [hbl, ↓reduceIte] at hov2 ⊢
              have hbl' : (b.lo.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (int64_not_nonneg hbl).le) hS.le
              exact (by nlinarith [hcx.1, hcx.2, hcy.1] : x * y ≤ _).trans (le_mul48Ceil_div (by omega) (by omega) hov2.2)
      · simp only [ha1, ↓reduceIte]
        have ha0' : (a.lo.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (int64_not_nonneg ha0).le) hS.le
        have ha1' : 0 ≤ (a.hi.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast (int64_not_nonpos ha1).le) hS.le
        by_cases hb0 : (0 : Int64) ≤ b.lo
        · simp only [hb0, ↓reduceIte]
          have hb0' : 0 ≤ (b.lo.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast int64_nonneg hb0) hS.le
          by_cases hov3 : (mul48Floor a.lo b.hi == OVERFLOW48 || mul48Ceil a.hi b.hi == OVERFLOW48) = true
          · simp only [hov3, ↓reduceIte]; exact bad_encloses _
          · simp only [hov3, Bool.false_eq_true, ↓reduceIte]
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hov3
            refine mkChecked_encloses ⟨?_, ?_⟩
            · exact (mul48Floor_div_le (by omega) (by omega) hov3.1).trans (by nlinarith [hcx.1, hcy.1, hcy.2])
            · exact (by nlinarith [hcx.2, hcy.1, hcy.2] : x * y ≤ _).trans (le_mul48Ceil_div (by omega) (by omega) hov3.2)
        · simp only [hb0, ↓reduceIte]
          by_cases hb1 : b.hi ≤ (0 : Int64)
          · simp only [hb1, ↓reduceIte]
            have hb1' : (b.hi.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast int64_nonpos hb1) hS.le
            by_cases hov4 : (mul48Floor a.hi b.lo == OVERFLOW48 || mul48Ceil a.lo b.lo == OVERFLOW48) = true
            · simp only [hov4, ↓reduceIte]; exact bad_encloses _
            · simp only [hov4, Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hov4
              refine mkChecked_encloses ⟨?_, ?_⟩
              · exact (mul48Floor_div_le (by omega) (by omega) hov4.1).trans (by nlinarith [hcx.2, hcy.1, hcy.2])
              · exact (by nlinarith [hcx.1, hcy.1, hcy.2] : x * y ≤ _).trans (le_mul48Ceil_div (by omega) (by omega) hov4.2)
          · simp only [hb1, ↓reduceIte]
            have hb0' : (b.lo.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (int64_not_nonneg hb0).le) hS.le
            have hb1' : 0 ≤ (b.hi.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast (int64_not_nonpos hb1).le) hS.le
            by_cases hov5 : (mul48Floor a.lo b.hi == OVERFLOW48 || mul48Floor a.hi b.lo == OVERFLOW48 ||
                             mul48Ceil a.lo b.lo == OVERFLOW48 || mul48Ceil a.hi b.hi == OVERFLOW48) = true
            · simp only [hov5, ↓reduceIte]; exact bad_encloses _
            · simp only [hov5, Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hov5
              rcases hov5 with ⟨⟨⟨hf2, hf3⟩, hc1⟩, hc4⟩
              have h2 := mul48Floor_div_le (a := a.lo) (b := b.hi) (by omega) (by omega) hf2
              have h3 := mul48Floor_div_le (a := a.hi) (b := b.lo) (by omega) (by omega) hf3
              have h1 := le_mul48Ceil_div (a := a.lo) (b := b.lo) (by omega) (by omega) hc1
              have h4 := le_mul48Ceil_div (a := a.hi) (b := b.hi) (by omega) (by omega) hc4
              have hmin_toInt := int64_toInt_min (mul48Floor a.lo b.hi) (mul48Floor a.hi b.lo)
              have hmax_toInt := int64_toInt_max (mul48Ceil a.lo b.lo) (mul48Ceil a.hi b.hi)
              refine mkChecked_encloses ⟨?_, ?_⟩
              · rw [hmin_toInt, Int.cast_min, min_div_of_nonneg _ _ hS.le]
                by_cases hx0 : 0 ≤ x
                · have hmul : ((a.hi.toInt : ℝ) / S48R) * ((b.lo.toInt : ℝ) / S48R) ≤ x * y := by
                    have h1 : ((a.hi.toInt : ℝ) / S48R) * ((b.lo.toInt : ℝ) / S48R) ≤ x * ((b.lo.toInt : ℝ) / S48R) :=
                      mul_le_mul_of_nonpos_right hcx.2 hb0'
                    have h2 : x * ((b.lo.toInt : ℝ) / S48R) ≤ x * y := mul_le_mul_of_nonneg_left hcy.1 hx0
                    exact h1.trans h2
                  exact (min_le_right _ _).trans (h3.trans hmul)
                · have hx_le : x ≤ 0 := le_of_not_ge hx0
                  have hmul : ((a.lo.toInt : ℝ) / S48R) * ((b.hi.toInt : ℝ) / S48R) ≤ x * y := by
                    have h1 : ((a.lo.toInt : ℝ) / S48R) * ((b.hi.toInt : ℝ) / S48R) ≤ x * ((b.hi.toInt : ℝ) / S48R) :=
                      mul_le_mul_of_nonneg_right hcx.1 hb1'
                    have h2 : x * ((b.hi.toInt : ℝ) / S48R) ≤ x * y := mul_le_mul_of_nonpos_left hcy.2 hx_le
                    exact h1.trans h2
                  exact (min_le_left _ _).trans (h2.trans hmul)
              · rw [hmax_toInt, Int.cast_max, max_div_of_nonneg _ _ hS.le]
                by_cases hx0 : 0 ≤ x
                · by_cases hy0 : 0 ≤ y
                  · have hmul : x * y ≤ ((a.hi.toInt : ℝ) / S48R) * ((b.hi.toInt : ℝ) / S48R) :=
                      mul_le_mul hcx.2 hcy.2 hy0 ha1'
                    exact hmul.trans (h4.trans (le_max_right _ _))
                  · have hmul : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 (le_of_not_ge hy0)
                    have h0le : 0 ≤ ((a.hi.toInt : ℝ) / S48R) * ((b.hi.toInt : ℝ) / S48R) := mul_nonneg ha1' hb1'
                    exact (hmul.trans h0le).trans (h4.trans (le_max_right _ _))
                · have hx_le : x ≤ 0 := le_of_not_ge hx0
                  by_cases hy0 : y ≤ 0
                  · have hmul : x * y ≤ ((a.lo.toInt : ℝ) / S48R) * ((b.lo.toInt : ℝ) / S48R) := by
                      have h1 : x * y ≤ x * ((b.lo.toInt : ℝ) / S48R) := mul_le_mul_of_nonpos_left hcy.1 hx_le
                      have h2 : x * ((b.lo.toInt : ℝ) / S48R) ≤ ((a.lo.toInt : ℝ) / S48R) * ((b.lo.toInt : ℝ) / S48R) :=
                        mul_le_mul_of_nonpos_right hcx.1 hb0'
                      exact h1.trans h2
                    exact hmul.trans (h1.trans (le_max_left _ _))
                  · have hmul : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx_le (le_of_not_ge hy0)
                    have h0le : 0 ≤ ((a.lo.toInt : ℝ) / S48R) * ((b.lo.toInt : ℝ) / S48R) := mul_nonneg_of_nonpos_of_nonpos ha0' hb0'
                    exact (hmul.trans h0le).trans (h1.trans (le_max_left _ _))
  · simp only [hv, Bool.not_false, ↓reduceIte]; exact bad_encloses _

theorem sq_encloses {a : Iv48} {x : ℝ} (hx : a.Encloses x) : (sq a).Encloses (x ^ 2) := by
  unfold sq
  by_cases hv : a.isValid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ha := isValid_bounds hv; have hcx := hx hv; have hS := S48R_pos
    split_ifs with ha0 hov1 ha1 hov2 hov3
    · exact bad_encloses _
    · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hov1
      have ha0' : 0 ≤ (a.lo.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast int64_nonneg ha0) hS.le
      refine mkChecked_encloses ⟨?_, ?_⟩
      · exact (mul48Floor_div_le (by omega) (by omega) hov1.1).trans (by nlinarith [hcx.1])
      · exact (by nlinarith [hcx.1, hcx.2] : x ^ 2 ≤ _).trans (le_mul48Ceil_div (by omega) (by omega) hov1.2)
    · exact bad_encloses _
    · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hov2
      have ha1' : (a.hi.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast int64_nonpos ha1) hS.le
      refine mkChecked_encloses ⟨?_, ?_⟩
      · exact (mul48Floor_div_le (by omega) (by omega) hov2.1).trans (by nlinarith [hcx.2])
      · exact (by nlinarith [hcx.1, hcx.2] : x ^ 2 ≤ _).trans (le_mul48Ceil_div (by omega) (by omega) hov2.2)
    · exact bad_encloses _
    · simp only [beq_iff_eq] at hov3
      set m := max ((0 : Int64) - a.lo) a.hi
      have hna : ((0 : Int64) - a.lo).toInt = -a.lo.toInt := by
        rw [int64_toInt_sub (by simp; omega) (by simp; omega), int64_toInt_zero]; omega
      have hm_toInt : m.toInt = max (-a.lo.toInt) a.hi.toInt := by
        rw [int64_toInt_max, hna]
      have hm_bnd : -(2 ^ 62 : Int) ≤ m.toInt ∧ m.toInt ≤ 2 ^ 62 := by omega
      have hmx_le : |x| ≤ (m.toInt : ℝ) / S48R := by
        rw [hm_toInt, Int.cast_max, max_div_of_nonneg _ _ hS.le, abs_le]
        push_cast
        have h1 : (-(a.lo.toInt : ℝ)) / S48R ≤ max ((-(a.lo.toInt : ℝ)) / S48R) ((a.hi.toInt : ℝ) / S48R) := le_max_left _ _
        have h2 : (a.hi.toInt : ℝ) / S48R ≤ max ((-(a.lo.toInt : ℝ)) / S48R) ((a.hi.toInt : ℝ) / S48R) := le_max_right _ _
        have hnd : (-(a.lo.toInt : ℝ)) / S48R = -((a.lo.toInt : ℝ) / S48R) := neg_div _ _
        exact ⟨by linarith [hcx.1, h1, hnd], hcx.2.trans h2⟩
      refine mkChecked_encloses ⟨by simp [sq_nonneg], ?_⟩
      have hx2 : x ^ 2 ≤ ((m.toInt : ℝ) / S48R) * ((m.toInt : ℝ) / S48R) := by
        rw [← sq_abs]; nlinarith [abs_nonneg x]
      exact hx2.trans (le_mul48Ceil_div hm_bnd hm_bnd hov3)
  · simp only [hv, Bool.not_false, ↓reduceIte]; exact bad_encloses _

theorem hull_encloses_left {a b : Iv48} {x : ℝ} (hx : a.Encloses x) : (hull a b).Encloses x := by
  unfold hull; split_ifs with hv
  · intro _
    rcases Bool.and_eq_true_iff.mp hv with ⟨hva, _⟩
    have hcx := hx hva; have hS := S48R_pos
    unfold Contains; dsimp only; constructor
    · exact (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (int64_min_le_left a.lo b.lo)) hS.le).trans hcx.1
    · exact hcx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (int64_le_max_left a.hi b.hi)) hS.le)
  · exact bad_encloses _

theorem hull_encloses_right {a b : Iv48} {x : ℝ} (hx : b.Encloses x) : (hull a b).Encloses x := by
  unfold hull; split_ifs with hv
  · intro _
    rcases Bool.and_eq_true_iff.mp hv with ⟨_, hvb⟩
    have hcx := hx hvb; have hS := S48R_pos
    unfold Contains; dsimp only; constructor
    · exact (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (int64_min_le_right a.lo b.lo)) hS.le).trans hcx.1
    · exact hcx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (int64_le_max_right a.hi b.hi)) hS.le)
  · exact bad_encloses _

theorem inter_encloses {a b : Iv48} {x : ℝ} (ha : a.Encloses x) (hb : b.Encloses x) :
    (inter a b).Encloses x := by
  unfold inter
  by_cases hva : a.isValid = true
  · simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hvb : b.isValid = true
    · simp only [hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hca := ha hva; have hcb := hb hvb; have hS := S48R_pos
      split_ifs with hle
      · intro _; unfold Contains; dsimp only; constructor
        · by_cases h : a.lo ≤ b.lo
          · rw [int64_max_eq_right h]; exact hcb.1
          · rw [int64_max_eq_left (int64_le_of_not_ge h)]; exact hca.1
        · by_cases h : a.hi ≤ b.hi
          · rw [int64_min_eq_left h]; exact hca.2
          · rw [int64_min_eq_right (int64_le_of_not_ge h)]; exact hcb.2
      · exact ha
    · simp only [hvb, Bool.not_false, ↓reduceIte]; exact ha
  · simp only [hva, Bool.not_false, ↓reduceIte]; exact hb

theorem clamp_encloses {a : Iv48} {lo hi : Int64} {x : ℝ}
    (ha : a.Encloses x) (hlo : (lo.toInt : ℝ) / S48R ≤ x) (hhi : x ≤ (hi.toInt : ℝ) / S48R) :
    (clamp a lo hi).Encloses x := by
  unfold clamp; split_ifs with hv
  · have hca := ha hv
    refine mkChecked_encloses ⟨?_, ?_⟩
    · by_cases h : lo ≤ a.lo
      · rw [int64_max_eq_right h]; exact hca.1
      · rw [int64_max_eq_left (int64_le_of_not_ge h)]; exact hlo
    · by_cases h : hi ≤ a.hi
      · rw [int64_min_eq_left h]; exact hhi
      · rw [int64_min_eq_right (int64_le_of_not_ge h)]; exact hca.2
  · exact bad_encloses _

theorem clampNonneg_encloses {a : Iv48} {x : ℝ} (ha : a.Encloses x) (hx0 : 0 ≤ x) :
    (clampNonneg a).Encloses x := by
  unfold clampNonneg; split_ifs with hv
  · have hca := ha hv
    refine mkChecked_encloses ⟨?_, ?_⟩
    · by_cases h : (0 : Int64) ≤ a.lo
      · rw [int64_max_eq_right h]; exact hca.1
      · rw [int64_max_eq_left (int64_le_of_not_ge h)]; simpa using hx0
    · by_cases h : (0 : Int64) ≤ a.hi
      · rw [int64_max_eq_right h]; exact hca.2
      · rw [int64_max_eq_left (int64_le_of_not_ge h)]
        have hhi0 : (a.hi.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (int64_not_nonneg h).le) S48R_pos.le
        simp; linarith [hca.2, hhi0]
  · exact bad_encloses _

theorem clampUnit_encloses {a : Iv48} {x : ℝ} (ha : a.Encloses x) (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    (clampUnit a).Encloses x := by
  refine clamp_encloses ha ?_ ?_
  · rw [int64_toInt_neg (by rw [S48_toInt_eq]; omega), S48_toInt_eq]
    unfold S48R; norm_num; linarith
  · rw [S48_toInt_eq]; unfold S48R; norm_num; linarith

theorem split_cover48 {a : Iv48} {x : ℝ} (h : a.Contains x) :
    a.split.1.Contains x ∨ a.split.2.Contains x := by
  unfold split Contains at *
  rcases le_total x ((a.midpoint.toInt : ℝ) / S48R) with hle | hge
  · exact Or.inl ⟨h.1, hle⟩
  · exact Or.inr ⟨hge, h.2⟩

/-! ### Exact Postcondition-Certified `invPos48`, `inv`, `div`, `sqrtPos48`, `sqrt`, `quadRange`, `QuadCoeff48` -/

def isqrt64Loop (n : UInt64) : Nat → UInt64 → UInt64
  | 0, x => x
  | k + 1, x =>
    if x == (0 : UInt64) then (0 : UInt64)
    else
      let y := (x + n / x) >>> (1 : UInt64)
      if y ≥ x then x else isqrt64Loop n k y

def isqrt64 (n : UInt64) : UInt64 :=
  if n == (0 : UInt64) then (0 : UInt64)
  else
    let sh := (bitLen64 n + (1 : UInt64)) >>> (1 : UInt64)
    isqrt64Loop n 12 ((1 : UInt64) <<< sh)

def inv48Newton (a : UInt64) (s : UInt64) (denom : UInt64) : Nat → UInt64 → UInt64
  | 0, q => q
  | k + 1, q =>
    let tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
    let prod := mul128U q a
    if prod == tgt then q
    else if lt128U prod tgt then
      let d := sub128U tgt prod
      if d.1 == (0 : UInt64) && d.2 < a then q
      else
        let dq := max (1 : UInt64) (shr128ToU64 d s / denom)
        inv48Newton a s denom k (q + dq)
    else
      let d := sub128U prod tgt
      let dq := max (1 : UInt64) (shr128ToU64 d s / denom)
      inv48Newton a s denom k (if dq < q then q - dq else (1 : UInt64))

def inv48Adjust (a : UInt64) : Nat → UInt64 → UInt64
  | 0, q => q
  | k + 1, q =>
    let tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
    if lt128U tgt (mul128U q a) then inv48Adjust a k (q - (1 : UInt64))
    else if le128U (mul128U (q + (1 : UInt64)) a) tgt then inv48Adjust a k (q + (1 : UInt64))
    else q

def invPos48 (a : UInt64) : Option (UInt64 × UInt64) :=
  if a ≤ ((1 : UInt64) <<< (35 : UInt64)) || LIM48U < a then none
  else
    let bits := bitLen64 a
    let top31 := a >>> (bits - (31 : UInt64))
    let q0 := ((1 : UInt64) <<< (61 : UInt64)) / top31
    let qInit :=
      if bits ≤ (66 : UInt64) then q0 <<< ((66 : UInt64) - bits)
      else q0 >>> (bits - (66 : UInt64))
    let s := max (8 : UInt64) (bits - (28 : UInt64))
    let denom := max (1 : UInt64) (a >>> s)
    let q1 := inv48Newton a s denom 2 qInit
    let q := inv48Adjust a 8 q1
    let tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
    let pLo := mul128U q a
    let qHi := if pLo == tgt then q else q + (1 : UInt64)
    if qHi ≤ LIM48U && le128U pLo tgt && le128U tgt (mul128U qHi a) then
      some (q, qHi)
    else none

def inv (a : Iv48) : Option Iv48 :=
  if !a.isValid then none
  else if (0 : Int64) < a.lo then
    match invPos48 a.hi.toUInt64, invPos48 a.lo.toUInt64 with
    | some (lo, _), some (_, hi) => some (mkChecked lo.toInt64 hi.toInt64)
    | _, _ => none
  else if a.hi < (0 : Int64) then
    match invPos48 (-a.hi).toUInt64, invPos48 (-a.lo).toUInt64 with
    | some (_, hi), some (lo, _) => some (mkChecked (-(hi.toInt64)) (-(lo.toInt64)))
    | _, _ => none
  else none

def div (a b : Iv48) : Option Iv48 :=
  if !(a.isValid && b.isValid) then none
  else if (0 : Int64) < b.lo || b.hi < (0 : Int64) then
    let scaleUp (x y : Iv48) : Iv48 × Iv48 :=
      if y.absMaxU < ((1 : UInt64) <<< (37 : UInt64)) && x.absMaxU < ((1 : UInt64) <<< (44 : UInt64)) then
        let c : Int64 := 65536
        (⟨x.lo * c, x.hi * c⟩, ⟨y.lo * c, y.hi * c⟩)
      else (x, y)
    let (a1, b1) := scaleUp a b
    let (a2, b2) := scaleUp a1 b1
    match inv b2 with
    | some bi =>
      let r := mul a2 bi
      if r.isValid then some r else none
    | none => none
  else none

def sqrt48Newton (x : UInt64 × UInt64) : Nat → UInt64 → UInt64
  | 0, r => r
  | k + 1, r =>
    let prod := mul128U r r
    if prod == x then r
    else
      let rbits := bitLen64 r
      let s := max (18 : UInt64) (if rbits > (28 : UInt64) then rbits - (28 : UInt64) else (0 : UInt64))
      let denom := max (1 : UInt64) ((r + r) >>> s)
      if lt128U prod x then
        let d := sub128U x prod
        if d.1 == (0 : UInt64) && d.2 < r + r + (1 : UInt64) then r
        else
          let step := max (1 : UInt64) (shr128ToU64 d s / denom)
          sqrt48Newton x k (r + step)
      else
        let d := sub128U prod x
        let step := max (1 : UInt64) (shr128ToU64 d s / denom)
        sqrt48Newton x k (if step < r then r - step else (1 : UInt64))

def sqrt48Adjust (x : UInt64 × UInt64) : Nat → UInt64 → UInt64
  | 0, r => r
  | k + 1, r =>
    if lt128U x (mul128U r r) then sqrt48Adjust x k (r - (1 : UInt64))
    else if le128U (mul128U (r + (1 : UInt64)) (r + (1 : UInt64))) x then sqrt48Adjust x k (r + (1 : UInt64))
    else r

def sqrtPos48 (a : UInt64) : Option (UInt64 × UInt64) :=
  if a == (0 : UInt64) then some (0, 0)
  else if LIM48U < a then none
  else
    let bits := bitLen64 a
    let e0 : Int64 := (60 : Int64) - bits.toInt64
    let e : Int64 := if (e0.toUInt64 &&& (1 : UInt64)) != (0 : UInt64) then e0 - (1 : Int64) else e0
    let aSc : UInt64 := if (0 : Int64) ≤ e then a <<< e.toUInt64 else a >>> (-e).toUInt64
    let g := isqrt64 aSc
    let sh : Int64 := fdivPos64 ((48 : Int64) - e) 2
    let rInit : UInt64 := if (0 : Int64) ≤ sh then g <<< sh.toUInt64 else g >>> (-sh).toUInt64
    let x : UInt64 × UInt64 := (a >>> (16 : UInt64), a <<< (48 : UInt64))
    let r1 := sqrt48Newton x 2 (max (1 : UInt64) rInit)
    let r := sqrt48Adjust x 8 r1
    let pLo := mul128U r r
    let rHi := if pLo == x then r else r + (1 : UInt64)
    if rHi ≤ LIM48U && le128U pLo x && le128U x (mul128U rHi rHi) then
      some (r, rHi)
    else none

def sqrt (a : Iv48) : Option Iv48 :=
  if !a.isValid || a.lo < (0 : Int64) then none
  else if a.lo == a.hi then
    match sqrtPos48 a.lo.toUInt64 with
    | some (lo, hi) => some (mkChecked lo.toInt64 hi.toInt64)
    | none => none
  else
    match sqrtPos48 a.lo.toUInt64, sqrtPos48 a.hi.toUInt64 with
    | some (lo, _), some (_, hi) => some (mkChecked lo.toInt64 hi.toInt64)
    | _, _ => none

def quadRange (aIv bIv xIv : Iv48) : Iv48 :=
  let naive := add (mul aIv (sq xIv)) (mul bIv xIv)
  if !naive.isValid then bad
  else if (0 : Int64) < aIv.lo || aIv.hi < (0 : Int64) then
    match div bIv (scale2 aIv), div (sq bIv) (scale4 aIv) with
    | some shift, some vert =>
      let compSq := sub (mul aIv (sq (add xIv shift))) vert
      inter naive compSq
    | _, _ => naive
  else naive

private theorem invPos48_post {a q0 q qHi : UInt64} (ha_pos : 0 < a.toNat)
    (h : (let tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
          let pLo := mul128U q0 a
          let qHi0 := if pLo == tgt then q0 else q0 + (1 : UInt64)
          if qHi0 ≤ LIM48U && le128U pLo tgt && le128U tgt (mul128U qHi0 a) then some (q0, qHi0) else none) = some (q, qHi)) :
    0 < a.toNat ∧ q.toNat ≤ LIM48U.toNat ∧ qHi.toNat ≤ LIM48U.toNat ∧
    (q.toNat : ℝ) / S48R ≤ 1 / ((a.toNat : ℝ) / S48R) ∧
    1 / ((a.toNat : ℝ) / S48R) ≤ (qHi.toNat : ℝ) / S48R := by
  dsimp only at h
  set tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
  set pLo := mul128U q0 a
  set qHi0 := if pLo == tgt then q0 else q0 + (1 : UInt64)
  by_cases hok : (qHi0 ≤ LIM48U && le128U pLo tgt && le128U tgt (mul128U qHi0 a)) = true
  · simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, le128U_iff] at hok
    rcases hok with ⟨⟨hqHi_le, hlo_mul⟩, hhi_mul⟩
    rw [mul128U_spec] at hlo_mul hhi_mul
    have htgt : val128U tgt = 2 ^ 96 := by decide
    rw [htgt] at hlo_mul hhi_mul
    have hq_le : q0.toNat ≤ LIM48U.toNat := by
      by_cases heq : (pLo == tgt) = true
      · have : qHi0 = q0 := by simp [qHi0, heq]
        rwa [this] at hqHi_le
      · have hqHi_inc : qHi0 = q0 + (1 : UInt64) := by simp [qHi0, heq]
        have hno_wrap : q0.toNat + 1 < 2 ^ 64 := by
          by_contra hge
          have hqmax : q0.toNat = 2 ^ 64 - 1 := by
            have : q0.toNat < 2 ^ 64 := by rw [← UInt64.toNat_toBitVec]; exact q0.toBitVec.isLt
            omega
          have hq0 : qHi0.toNat = 0 := by rw [hqHi_inc, UInt64.toNat_add, hqmax]; decide
          rw [hq0, zero_mul] at hhi_mul; omega
        have hnat : qHi0.toNat = q0.toNat + 1 := by
          rw [hqHi_inc, UInt64.toNat_add, uint64_toNat_one, Nat.mod_eq_of_lt hno_wrap]
        omega
    have haR : (0 : ℝ) < (a.toNat : ℝ) := by exact_mod_cast ha_pos
    have hS := S48R_pos
    have hS2 : S48R * S48R = ((2 ^ 96 : Nat) : ℝ) := by unfold S48R; norm_num
    refine ⟨ha_pos, hq_le, hqHi_le, ?_, ?_⟩
    · have h1 : (q0.toNat : ℝ) * (a.toNat : ℝ) ≤ S48R * S48R := by rw [hS2]; exact_mod_cast hlo_mul
      rw [one_div_div, div_le_div_iff₀ hS haR]; linarith
    · have h1 : S48R * S48R ≤ (qHi0.toNat : ℝ) * (a.toNat : ℝ) := by rw [hS2]; exact_mod_cast hhi_mul
      rw [one_div_div, div_le_div_iff₀ haR hS]; linarith
  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem invPos48_sound {a q qHi : UInt64} (h : invPos48 a = some (q, qHi)) :
    0 < a.toNat ∧ q.toNat ≤ LIM48U.toNat ∧ qHi.toNat ≤ LIM48U.toNat ∧
    (q.toNat : ℝ) / S48R ≤ 1 / ((a.toNat : ℝ) / S48R) ∧
    1 / ((a.toNat : ℝ) / S48R) ≤ (qHi.toNat : ℝ) / S48R := by
  unfold invPos48 at h
  by_cases hbad : (a ≤ ((1 : UInt64) <<< (35 : UInt64)) || LIM48U < a) = true
  · simp only [hbad, ↓reduceIte] at h; cases h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, not_le, not_lt] at hbad
    exact invPos48_post (by omega) h

theorem inv_sound {a r : Iv48} {x : ℝ} (hx : a.Encloses x) (h : inv a = some r) :
    x ≠ 0 ∧ r.Encloses x⁻¹ := by
  unfold inv at h
  by_cases hv : a.isValid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have ha := isValid_bounds hv; have hcx := hx hv; have hS := S48R_pos
    have hlimU : LIM48U.toNat = 2305843009213693952 := by decide
    by_cases hpos : (0 : Int64) < a.lo
    · simp only [hpos, ↓reduceIte] at h
      have hlo_pos : 0 < a.lo.toInt := Int64.lt_iff_toInt_lt.mp hpos
      have hx_pos : 0 < x := lt_of_lt_of_le (div_pos (by exact_mod_cast hlo_pos) hS) hcx.1
      generalize ho1 : invPos48 a.hi.toUInt64 = o1 at h
      generalize ho2 : invPos48 a.lo.toUInt64 = o2 at h
      cases o1 with
      | none => dsimp only at h; cases h
      | some p1 =>
        cases o2 with
        | none => dsimp only at h; cases h
        | some p2 =>
          dsimp only at h; cases h
          have hp1 := invPos48_sound ho1; have hp2 := invPos48_sound ho2
          have hau_hi : (a.hi.toUInt64.toNat : ℝ) = (a.hi.toInt : ℝ) := by
            exact_mod_cast int64_toUInt64_toNat (by omega)
          have hau_lo : (a.lo.toUInt64.toNat : ℝ) = (a.lo.toInt : ℝ) := by
            exact_mod_cast int64_toUInt64_toNat (by omega)
          refine ⟨hx_pos.ne', mkChecked_encloses ⟨?_, ?_⟩⟩
          · rw [uint64_toInt64_toInt (by omega)]
            have h1 : (p1.1.toNat : ℝ) / S48R ≤ ((a.hi.toInt : ℝ) / S48R)⁻¹ := by
              rw [← hau_hi, ← one_div]; exact hp1.2.2.2.1
            have hhi_pos : 0 < (a.hi.toInt : ℝ) / S48R := div_pos (by exact_mod_cast (by omega : 0 < a.hi.toInt)) hS
            exact h1.trans ((inv_le_inv₀ hhi_pos hx_pos).mpr hcx.2)
          · rw [uint64_toInt64_toInt (by omega)]
            have h1 : ((a.lo.toInt : ℝ) / S48R)⁻¹ ≤ (p2.2.toNat : ℝ) / S48R := by
              rw [← hau_lo, ← one_div]; exact hp2.2.2.2.2
            exact ((inv_le_inv₀ hx_pos (div_pos (by exact_mod_cast hlo_pos) hS)).mpr hcx.1).trans h1
    · simp only [hpos, ↓reduceIte] at h
      by_cases hneg : a.hi < (0 : Int64)
      · simp only [hneg, ↓reduceIte] at h
        have hhi_neg : a.hi.toInt < 0 := Int64.lt_iff_toInt_lt.mp hneg
        have hx_neg : x < 0 := lt_of_le_of_lt hcx.2 (div_neg_of_neg_of_pos (by exact_mod_cast hhi_neg) hS)
        generalize ho1 : invPos48 (-a.hi).toUInt64 = o1 at h
        generalize ho2 : invPos48 (-a.lo).toUInt64 = o2 at h
        cases o1 with
        | none => dsimp only at h; cases h
        | some p1 =>
          cases o2 with
          | none => dsimp only at h; cases h
          | some p2 =>
            dsimp only at h; cases h
            have hp1 := invPos48_sound ho1; have hp2 := invPos48_sound ho2
            have hau_hi : ((-a.hi).toUInt64.toNat : ℝ) = -(a.hi.toInt : ℝ) := by
              have h1 := int64_toUInt64_toNat (x := -a.hi) (by rw [int64_toInt_neg (by omega)]; omega)
              rw [int64_toInt_neg (by omega)] at h1; exact_mod_cast h1
            have hau_lo : ((-a.lo).toUInt64.toNat : ℝ) = -(a.lo.toInt : ℝ) := by
              have h1 := int64_toUInt64_toNat (x := -a.lo) (by rw [int64_toInt_neg (by omega)]; omega)
              rw [int64_toInt_neg (by omega)] at h1; exact_mod_cast h1
            have hp1I : (-p1.2.toInt64).toInt = -(p1.2.toNat : Int) := by
              have h1 := uint64_toInt64_toInt (u := p1.2) (by omega)
              rw [int64_toInt_neg (by omega), h1]
            have hp2I : (-p2.1.toInt64).toInt = -(p2.1.toNat : Int) := by
              have h1 := uint64_toInt64_toInt (u := p2.1) (by omega)
              rw [int64_toInt_neg (by omega), h1]
            refine ⟨hx_neg.ne, mkChecked_encloses ⟨?_, ?_⟩⟩
            · rw [hp1I]; push_cast; rw [neg_div]
              have h1 : (-(a.hi.toInt : ℝ) / S48R)⁻¹ ≤ (p1.2.toNat : ℝ) / S48R := by
                rw [← hau_hi, ← one_div]; exact hp1.2.2.2.2
              have h2 : (-x)⁻¹ ≤ (-(a.hi.toInt : ℝ) / S48R)⁻¹ := by
                refine (inv_le_inv₀ (by linarith) (div_pos (by exact_mod_cast (show 0 < -a.hi.toInt by omega)) hS)).mpr ?_
                rw [neg_div]; linarith [hcx.2]
              have h3 : (-x)⁻¹ = -x⁻¹ := by rw [inv_neg]
              linarith
            · rw [hp2I]; push_cast; rw [neg_div]
              have h1 : (p2.1.toNat : ℝ) / S48R ≤ (-(a.lo.toInt : ℝ) / S48R)⁻¹ := by
                rw [← hau_lo, ← one_div]; exact hp2.2.2.2.1
              have h2 : (-(a.lo.toInt : ℝ) / S48R)⁻¹ ≤ (-x)⁻¹ := by
                have hlo_pos : 0 < -(a.lo.toInt : ℝ) / S48R := div_pos (by exact_mod_cast (by omega : 0 < -a.lo.toInt)) hS
                refine (inv_le_inv₀ hlo_pos (by linarith)).mpr ?_
                rw [neg_div]; linarith [hcx.1]
              have h3 : (-x)⁻¹ = -x⁻¹ := by rw [inv_neg]
              linarith
      · simp only [hneg, ↓reduceIte] at h; cases h
  · simp only [hv, Bool.not_false, ↓reduceIte] at h; cases h

private def divScaleUp (x y : Iv48) : Iv48 × Iv48 :=
  if y.absMaxU < ((1 : UInt64) <<< (37 : UInt64)) && x.absMaxU < ((1 : UInt64) <<< (44 : UInt64)) then
    let c : Int64 := 65536
    (⟨x.lo * c, x.hi * c⟩, ⟨y.lo * c, y.hi * c⟩)
  else (x, y)

private theorem divScaleUp_sound (u v : Iv48) (p q : ℝ)
    (hvu : u.isValid = true) (hvv : v.isValid = true) (hcu : u.Contains p) (hcv : v.Contains q) :
    ∃ (c : ℝ), 0 < c ∧ (divScaleUp u v).1.isValid = true ∧ (divScaleUp u v).2.isValid = true ∧
      (divScaleUp u v).1.Contains (c * p) ∧ (divScaleUp u v).2.Contains (c * q) := by
  unfold divScaleUp
  by_cases hsc : (v.absMaxU < ((1 : UInt64) <<< (37 : UInt64)) && u.absMaxU < ((1 : UInt64) <<< (44 : UInt64))) = true
  · simp only [hsc, ↓reduceIte]
    rcases Bool.and_eq_true_iff.mp hsc with ⟨hsv, hsu⟩
    have hv_lt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hsv)
    have hu_lt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hsu)
    have h37 : ((1 : UInt64) <<< (37 : UInt64)).toNat = 2 ^ 37 := by decide
    have h44 : ((1 : UInt64) <<< (44 : UInt64)).toNat = 2 ^ 44 := by decide
    have hub := isValid_bounds hvu; have hvb' := isValid_bounds hvv
    have hu_lo_abs : u.lo.toInt.natAbs < 2 ^ 44 := by
      have h1 : (absU64 u.lo).toNat ≤ u.absMaxU.toNat := UInt64.le_iff_toNat_le.mp (uint64_le_max_left _ _)
      rw [absU64_spec (by omega)] at h1; omega
    have hu_hi_abs : u.hi.toInt.natAbs < 2 ^ 44 := by
      have h1 : (absU64 u.hi).toNat ≤ u.absMaxU.toNat := UInt64.le_iff_toNat_le.mp (uint64_le_max_right _ _)
      rw [absU64_spec (by omega)] at h1; omega
    have hv_lo_abs : v.lo.toInt.natAbs < 2 ^ 37 := by
      have h1 : (absU64 v.lo).toNat ≤ v.absMaxU.toNat := UInt64.le_iff_toNat_le.mp (uint64_le_max_left _ _)
      rw [absU64_spec (by omega)] at h1; omega
    have hv_hi_abs : v.hi.toInt.natAbs < 2 ^ 37 := by
      have h1 : (absU64 v.hi).toNat ≤ v.absMaxU.toNat := UInt64.le_iff_toNat_le.mp (uint64_le_max_right _ _)
      rw [absU64_spec (by omega)] at h1; omega
    have hcI : (65536 : Int64).toInt = 65536 := by decide
    have hul : (u.lo * 65536).toInt = u.lo.toInt * 65536 := by
      rw [int64_toInt_mul (by rw [hcI]; omega) (by rw [hcI]; omega), hcI]
    have huh : (u.hi * 65536).toInt = u.hi.toInt * 65536 := by
      rw [int64_toInt_mul (by rw [hcI]; omega) (by rw [hcI]; omega), hcI]
    have hvl : (v.lo * 65536).toInt = v.lo.toInt * 65536 := by
      rw [int64_toInt_mul (by rw [hcI]; omega) (by rw [hcI]; omega), hcI]
    have hvh : (v.hi * 65536).toInt = v.hi.toInt * 65536 := by
      rw [int64_toInt_mul (by rw [hcI]; omega) (by rw [hcI]; omega), hcI]
    refine ⟨65536, by norm_num, ?_, ?_, ?_, ?_⟩
    · rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq, hul, huh]; omega
    · rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq, hvl, hvh]; omega
    · unfold Contains; dsimp only; rw [hul, huh]; push_cast
      constructor <;> [linarith [hcu.1, show (u.lo.toInt : ℝ) * 65536 / S48R = 65536 * ((u.lo.toInt : ℝ) / S48R) by ring];
                       linarith [hcu.2, show (u.hi.toInt : ℝ) * 65536 / S48R = 65536 * ((u.hi.toInt : ℝ) / S48R) by ring]]
    · unfold Contains; dsimp only; rw [hvl, hvh]; push_cast
      constructor <;> [linarith [hcv.1, show (v.lo.toInt : ℝ) * 65536 / S48R = 65536 * ((v.lo.toInt : ℝ) / S48R) by ring];
                       linarith [hcv.2, show (v.hi.toInt : ℝ) * 65536 / S48R = 65536 * ((v.hi.toInt : ℝ) / S48R) by ring]]
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨1, by norm_num, hvu, hvv, by simpa using hcu, by simpa using hcv⟩

theorem div_sound {a b r : Iv48} {x y : ℝ}
    (hx : a.Encloses x) (hy : b.Encloses y) (h : div a b = some r) :
    y ≠ 0 ∧ r.isValid = true ∧ r.Contains (x / y) := by
  have hdef : div a b =
      if !(a.isValid && b.isValid) then none
      else if (0 : Int64) < b.lo || b.hi < (0 : Int64) then
        let (a1, b1) := divScaleUp a b
        let (a2, b2) := divScaleUp a1 b1
        match inv b2 with
        | some bi => let r := mul a2 bi; if r.isValid then some r else none
        | none => none
      else none := by unfold div divScaleUp; dsimp only
  rw [hdef] at h
  by_cases hv : (a.isValid && b.isValid) = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rcases Bool.and_eq_true_iff.mp hv with ⟨hva, hvb⟩
    by_cases hnz : ((0 : Int64) < b.lo || b.hi < (0 : Int64)) = true
    · simp only [hnz, ↓reduceIte] at h
      obtain ⟨c1, hc1_pos, hv1a, hv1b, hc1a, hc1b⟩ := divScaleUp_sound a b x y hva hvb (hx hva) (hy hvb)
      rcases hp1 : divScaleUp a b with ⟨a1, b1⟩
      rw [hp1] at h hv1a hv1b hc1a hc1b; dsimp only at h hv1a hv1b hc1a hc1b
      obtain ⟨c2, hc2_pos, hv2a, hv2b, hc2a, hc2b⟩ := divScaleUp_sound a1 b1 (c1 * x) (c1 * y) hv1a hv1b hc1a hc1b
      rcases hp2 : divScaleUp a1 b1 with ⟨a2, b2⟩
      rw [hp2] at h hv2a hv2b hc2a hc2b; dsimp only at h hv2a hv2b hc2a hc2b
      generalize hbi : inv b2 = obi at h
      cases obi with
      | none => dsimp only at h; cases h
      | some bi =>
        dsimp only at h
        by_cases hvr : (mul a2 bi).isValid = true
        · simp only [hvr, ↓reduceIte, Option.some.injEq] at h; subst h
          obtain ⟨hcy_ne, hbi_enc⟩ := inv_sound (fun _ => hc2b) hbi
          have hy_ne : y ≠ 0 := fun hy0 => hcy_ne (by simp [hy0])
          have hmul_enc := mul_encloses (fun _ => hc2a) hbi_enc
          have heq : (c2 * (c1 * x)) * (c2 * (c1 * y))⁻¹ = x / y := by
            field_simp [hc1_pos.ne', hc2_pos.ne', hy_ne]
          exact ⟨hy_ne, hvr, (hmul_enc.of_eq heq) hvr⟩
        · simp only [hvr, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hv, Bool.not_false, ↓reduceIte] at h; cases h

private theorem sqrtPos48_post {a r0 r rHi : UInt64} (ha_pos : 0 < a.toNat)
    (h : (let x : UInt64 × UInt64 := (a >>> (16 : UInt64), a <<< (48 : UInt64))
          let pLo := mul128U r0 r0
          let rHi0 := if pLo == x then r0 else r0 + (1 : UInt64)
          if rHi0 ≤ LIM48U && le128U pLo x && le128U x (mul128U rHi0 rHi0) then some (r0, rHi0) else none) = some (r, rHi)) :
    r.toNat ≤ LIM48U.toNat ∧ rHi.toNat ≤ LIM48U.toNat ∧
    (r.toNat : ℝ) / S48R ≤ Real.sqrt ((a.toNat : ℝ) / S48R) ∧
    Real.sqrt ((a.toNat : ℝ) / S48R) ≤ (rHi.toNat : ℝ) / S48R := by
  dsimp only at h
  set x : UInt64 × UInt64 := (a >>> (16 : UInt64), a <<< (48 : UInt64))
  set pLo := mul128U r0 r0
  set rHi0 := if pLo == x then r0 else r0 + (1 : UInt64)
  by_cases hok : (rHi0 ≤ LIM48U && le128U pLo x && le128U x (mul128U rHi0 rHi0)) = true
  · simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, le128U_iff] at hok
    rcases hok with ⟨⟨hrHi_le, hlo_mul⟩, hhi_mul⟩
    rw [mul128U_spec] at hlo_mul hhi_mul
    have hx_val : val128U x = a.toNat * 2 ^ 48 := by
      unfold val128U; dsimp only [x]
      rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
      have h16 : (16 : UInt64).toNat % 64 = 16 := by decide
      have h48 : (48 : UInt64).toNat % 64 = 48 := by decide
      rw [h16, h48, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have ha_d : a.toNat = (a.toNat / 2 ^ 16) * 2 ^ 16 + a.toNat % 2 ^ 16 := by omega
      have hmul : a.toNat * 2 ^ 48 = (a.toNat / 2 ^ 16) * 2 ^ 64 + (a.toNat % 2 ^ 16) * 2 ^ 48 := by
        calc a.toNat * 2 ^ 48 = ((a.toNat / 2 ^ 16) * 2 ^ 16 + a.toNat % 2 ^ 16) * 2 ^ 48 := by rw [← ha_d]
          _ = (a.toNat / 2 ^ 16) * 2 ^ 64 + (a.toNat % 2 ^ 16) * 2 ^ 48 := by ring
      rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hx_val] at hlo_mul hhi_mul
    have hr_le : r0.toNat ≤ LIM48U.toNat := by
      by_cases heq : (pLo == x) = true
      · have : rHi0 = r0 := by simp [rHi0, heq]
        rwa [this] at hrHi_le
      · have hrHi_inc : rHi0 = r0 + (1 : UInt64) := by simp [rHi0, heq]
        have hno_wrap : r0.toNat + 1 < 2 ^ 64 := by
          by_contra hge
          have hrmax : r0.toNat = 2 ^ 64 - 1 := by
            have : r0.toNat < 2 ^ 64 := by rw [← UInt64.toNat_toBitVec]; exact r0.toBitVec.isLt
            omega
          have hr0 : rHi0.toNat = 0 := by rw [hrHi_inc, UInt64.toNat_add, hrmax]; decide
          rw [hr0, zero_mul] at hhi_mul; omega
        have hnat : rHi0.toNat = r0.toNat + 1 := by
          rw [hrHi_inc, UInt64.toNat_add, uint64_toNat_one, Nat.mod_eq_of_lt hno_wrap]
        omega
    have hS := S48R_pos
    have hS_nat : ((2 ^ 48 : Nat) : ℝ) = S48R := by unfold S48R; norm_num
    refine ⟨hr_le, hrHi_le, ?_, ?_⟩
    · have h1 : ((r0.toNat : ℝ) / S48R) ^ 2 ≤ (a.toNat : ℝ) / S48R := by
        rw [div_pow, div_le_div_iff₀ (by positivity) hS, pow_two, pow_two]
        have hmul : (r0.toNat : ℝ) * (r0.toNat : ℝ) ≤ (a.toNat : ℝ) * S48R := by
          rw [← hS_nat]; exact_mod_cast hlo_mul
        calc (r0.toNat : ℝ) * (r0.toNat : ℝ) * S48R ≤ (a.toNat : ℝ) * S48R * S48R :=
              mul_le_mul_of_nonneg_right hmul hS.le
          _ = (a.toNat : ℝ) * (S48R * S48R) := by ring
      exact (Real.le_sqrt (div_nonneg (Nat.cast_nonneg _) hS.le) (div_nonneg (Nat.cast_nonneg _) hS.le)).mpr h1
    · have h1 : (a.toNat : ℝ) / S48R ≤ ((rHi0.toNat : ℝ) / S48R) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hS (by positivity), pow_two, pow_two]
        have hmul : (a.toNat : ℝ) * S48R ≤ (rHi0.toNat : ℝ) * (rHi0.toNat : ℝ) := by
          rw [← hS_nat]; exact_mod_cast hhi_mul
        calc (a.toNat : ℝ) * (S48R * S48R) = (a.toNat : ℝ) * S48R * S48R := by ring
          _ ≤ (rHi0.toNat : ℝ) * (rHi0.toNat : ℝ) * S48R := mul_le_mul_of_nonneg_right hmul hS.le
      exact Real.sqrt_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) hS.le, h1⟩
  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem sqrtPos48_sound {a r rHi : UInt64} (h : sqrtPos48 a = some (r, rHi)) :
    r.toNat ≤ LIM48U.toNat ∧ rHi.toNat ≤ LIM48U.toNat ∧
    (r.toNat : ℝ) / S48R ≤ Real.sqrt ((a.toNat : ℝ) / S48R) ∧
    Real.sqrt ((a.toNat : ℝ) / S48R) ≤ (rHi.toNat : ℝ) / S48R := by
  unfold sqrtPos48 at h
  by_cases ha0 : (a == (0 : UInt64)) = true
  · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have ha0' : a = 0 := beq_iff_eq.mp ha0; subst ha0'; simp
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlim : LIM48U < a
    · simp only [hlim, ↓reduceIte] at h; cases h
    · simp only [hlim, ↓reduceIte] at h
      have ha_pos : 0 < a.toNat := by
        by_contra h0; exact ha0 (beq_iff_eq.mpr (uint64_ext (by rw [uint64_toNat_zero]; omega)))
      exact sqrtPos48_post ha_pos h

theorem sqrt_sound {a r : Iv48} {x : ℝ} (hx : a.Encloses x) (h : sqrt a = some r) :
    0 ≤ x ∧ r.Encloses (Real.sqrt x) := by
  unfold sqrt at h
  by_cases hbad : (!a.isValid || a.lo < (0 : Int64)) = true
  · simp only [hbad, ↓reduceIte] at h; cases h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq,
      not_or, not_not, Int64.lt_iff_toInt_lt, not_lt] at hbad
    have hva : a.isValid = true := by
      cases h' : a.isValid <;> simp [h'] at hbad ⊢
    have hlo0 : 0 ≤ a.lo.toInt := by simpa using hbad.2
    have ha := isValid_bounds hva; have hcx := hx hva; have hS := S48R_pos
    have hlimU : LIM48U.toNat = 2305843009213693952 := by decide
    have hx0 : 0 ≤ x := (div_nonneg (by exact_mod_cast hlo0) hS.le).trans hcx.1
    by_cases heq : (a.lo == a.hi) = true
    · simp only [heq, ↓reduceIte] at h
      have hlo_hi : a.lo = a.hi := beq_iff_eq.mp heq
      generalize ho : sqrtPos48 a.lo.toUInt64 = o at h
      cases o with
      | none => dsimp only at h; cases h
      | some p =>
        dsimp only at h; cases h
        have hp := sqrtPos48_sound ho
        have hx_eq : x = (a.lo.toUInt64.toNat : ℝ) / S48R := by
          have hu : (a.lo.toUInt64.toNat : ℝ) = (a.lo.toInt : ℝ) := by exact_mod_cast int64_toUInt64_toNat hlo0
          rw [hu]; unfold Contains at hcx; rw [← hlo_hi] at hcx; linarith [hcx.1, hcx.2]
        refine ⟨hx0, mkChecked_encloses ⟨?_, ?_⟩⟩
        · rw [uint64_toInt64_toInt (by omega), hx_eq]; exact hp.2.2.1
        · rw [uint64_toInt64_toInt (by omega), hx_eq]; exact hp.2.2.2
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      generalize ho1 : sqrtPos48 a.lo.toUInt64 = o1 at h
      generalize ho2 : sqrtPos48 a.hi.toUInt64 = o2 at h
      cases o1 with
      | none => dsimp only at h; cases h
      | some p1 =>
        cases o2 with
        | none => dsimp only at h; cases h
        | some p2 =>
          dsimp only at h; cases h
          have hp1 := sqrtPos48_sound ho1; have hp2 := sqrtPos48_sound ho2
          have hu1 : (a.lo.toUInt64.toNat : ℝ) = (a.lo.toInt : ℝ) := by exact_mod_cast int64_toUInt64_toNat hlo0
          have hu2 : (a.hi.toUInt64.toNat : ℝ) = (a.hi.toInt : ℝ) := by exact_mod_cast int64_toUInt64_toNat (by omega)
          refine ⟨hx0, mkChecked_encloses ⟨?_, ?_⟩⟩
          · rw [uint64_toInt64_toInt (by omega)]
            exact hp1.2.2.1.trans (Real.sqrt_le_sqrt (by rw [hu1]; exact hcx.1))
          · rw [uint64_toInt64_toInt (by omega)]
            exact (Real.sqrt_le_sqrt (by rw [hu2]; exact hcx.2)).trans hp2.2.2.2

theorem quadRange_encloses {aIv bIv xIv : Iv48} {a b x : ℝ}
    (ha : aIv.Encloses a) (hb : bIv.Encloses b) (hx : xIv.Encloses x) :
    (quadRange aIv bIv xIv).Encloses (a * x ^ 2 + b * x) := by
  unfold quadRange; dsimp only
  set naive := add (mul aIv (sq xIv)) (mul bIv xIv)
  have hnaive : naive.Encloses (a * x ^ 2 + b * x) :=
    add_encloses (mul_encloses ha (sq_encloses hx)) (mul_encloses hb hx)
  by_cases hnv : naive.isValid = true
  · simp only [hnv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hnz : ((0 : Int64) < aIv.lo || aIv.hi < (0 : Int64)) = true
    · simp only [hnz, ↓reduceIte]
      generalize hsh : div bIv (scale2 aIv) = osh
      generalize hvt : div (sq bIv) (scale4 aIv) = ovt
      cases osh with
      | none => exact hnaive
      | some shift =>
        cases ovt with
        | none => exact hnaive
        | some vert =>
          dsimp only
          obtain ⟨h2a_ne, _, hsh_c⟩ := div_sound hb (scale2_encloses ha) hsh
          obtain ⟨_, _, hvt_c⟩ := div_sound (sq_encloses hb) (scale4_encloses ha) hvt
          have ha_ne : a ≠ 0 := fun h0 => h2a_ne (by simp [h0])
          have hcomp := sub_encloses (mul_encloses ha (sq_encloses (add_encloses hx (fun _ => hsh_c)))) (fun _ => hvt_c)
          exact inter_encloses hnaive (hcomp.of_eq (quad_compSq_eq ha_ne).symm)
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte]; exact hnaive
  · have hnvF : naive.isValid = false := by cases h' : naive.isValid <;> simp [h'] at hnv ⊢
    simp only [hnvF, Bool.not_false, ↓reduceIte]; exact bad_encloses _

end Iv48

/-- Precomputed completed-square quadratic coefficients `a x² + b x = a (x + shift)² - vert`. -/
structure QuadCoeff48 where
  a : Iv48
  b : Iv48
  hasComp : Bool
  shift : Iv48
  vert : Iv48

def mkQuadCoeff48 (a b : Iv48) : QuadCoeff48 :=
  if a.isValid && b.isValid && ((0 : Int64) < a.lo || a.hi < (0 : Int64)) then
    match Iv48.div b (Iv48.scale2 a), Iv48.div (Iv48.sq b) (Iv48.scale4 a) with
    | some sh, some vt => ⟨a, b, true, sh, vt⟩
    | _, _ => ⟨a, b, false, Iv48.zero, Iv48.zero⟩
  else ⟨a, b, false, Iv48.zero, Iv48.zero⟩

@[inline] def QuadCoeff48.eval (q : QuadCoeff48) (x : Iv48) : Iv48 :=
  let naive := Iv48.add (Iv48.mul q.a (Iv48.sq x)) (Iv48.mul q.b x)
  if !naive.isValid then Iv48.bad
  else if q.hasComp then
    Iv48.inter naive (Iv48.sub (Iv48.mul q.a (Iv48.sq (Iv48.add x q.shift))) q.vert)
  else naive

@[inline] def QuadCoeff48.evalPt (q : QuadCoeff48) (x : Iv48) : Iv48 :=
  Iv48.add (Iv48.mul q.a (Iv48.sq x)) (Iv48.mul q.b x)

def QuadCoeff48.Valid (q : QuadCoeff48) (aR bR : ℝ) : Prop :=
  q.a.Encloses aR ∧ q.b.Encloses bR ∧
  (q.hasComp = true → aR ≠ 0 ∧ q.shift.Encloses (bR / (2 * aR)) ∧ q.vert.Encloses (bR ^ 2 / (4 * aR)))

theorem mkQuadCoeff48_valid {aIv bIv : Iv48} {aR bR : ℝ}
    (ha : aIv.Encloses aR) (hb : bIv.Encloses bR) :
    (mkQuadCoeff48 aIv bIv).Valid aR bR := by
  unfold mkQuadCoeff48
  split_ifs with hok
  · generalize hsh : Iv48.div bIv (Iv48.scale2 aIv) = osh
    generalize hvt : Iv48.div (Iv48.sq bIv) (Iv48.scale4 aIv) = ovt
    cases osh with
    | none => exact ⟨ha, hb, fun h => by cases h⟩
    | some sh =>
      cases ovt with
      | none => exact ⟨ha, hb, fun h => by cases h⟩
      | some vt =>
        dsimp only
        obtain ⟨h2a, _, hsh_c⟩ := Iv48.div_sound hb (Iv48.scale2_encloses ha) hsh
        obtain ⟨_, _, hvt_c⟩ := Iv48.div_sound (Iv48.sq_encloses hb) (Iv48.scale4_encloses ha) hvt
        exact ⟨ha, hb, fun _ => ⟨fun h0 => h2a (by simp [h0]), fun _ => hsh_c, fun _ => hvt_c⟩⟩
  · exact ⟨ha, hb, fun h => by cases h⟩

theorem QuadCoeff48.eval_encloses {q : QuadCoeff48} {xIv : Iv48} {aR bR x : ℝ}
    (hq : q.Valid aR bR) (hx : xIv.Encloses x) :
    (q.eval xIv).Encloses (aR * x ^ 2 + bR * x) := by
  unfold QuadCoeff48.eval; dsimp only
  set naive := Iv48.add (Iv48.mul q.a (Iv48.sq xIv)) (Iv48.mul q.b xIv)
  have hnaive : naive.Encloses (aR * x ^ 2 + bR * x) :=
    Iv48.add_encloses (Iv48.mul_encloses hq.1 (Iv48.sq_encloses hx)) (Iv48.mul_encloses hq.2.1 hx)
  by_cases hnv : naive.isValid = true
  · simp only [hnv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hcomp : q.hasComp = true
    · simp only [hcomp, ↓reduceIte]
      obtain ⟨ha_ne, hsh, hvt⟩ := hq.2.2 hcomp
      have hc := Iv48.sub_encloses (Iv48.mul_encloses hq.1 (Iv48.sq_encloses (Iv48.add_encloses hx hsh))) hvt
      exact Iv48.inter_encloses hnaive (hc.of_eq (quad_compSq_eq ha_ne).symm)
    · simp only [hcomp, Bool.false_eq_true, ↓reduceIte]; exact hnaive
  · have hnvF : naive.isValid = false := by cases h' : naive.isValid <;> simp [h'] at hnv ⊢
    simp only [hnvF, Bool.not_false, ↓reduceIte]; exact Iv48.bad_encloses _

theorem QuadCoeff48.evalPt_encloses {q : QuadCoeff48} {xIv : Iv48} {aR bR x : ℝ}
    (hq : q.Valid aR bR) (hx : xIv.Encloses x) :
    (q.evalPt xIv).Encloses (aR * x ^ 2 + bR * x) :=
  Iv48.add_encloses (Iv48.mul_encloses hq.1 (Iv48.sq_encloses hx)) (Iv48.mul_encloses hq.2.1 hx)

/-! ### `Iv48` Certified Trigonometry (`sinCosPt`, `sinCosIv`, `sinCosWithDoubleIv`, `atan`, `acos`, `sinc`) -/

namespace Iv48

def trigStep48 : Int64 := fdivPos64 (piHi48 + piHi48) 512

def buildTrigTab48Aux : Nat → Nat → Array (Iv48 × Iv48) → Array (Iv48 × Iv48)
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let sc :=
      if k == 0 then (Iv48.zero, Iv48.one)
      else
        let r48 : Int := Int.ofNat k * trigStep48.toInt
        let r64 : Int := r48 * 65536
        (ofFixedIv (FixedIv.sinPtRaw r64), ofFixedIv (FixedIv.cosPtRaw r64))
    buildTrigTab48Aux rem (k + 1) (acc.push sc)

def trigTab48 : Array (Iv48 × Iv48) :=
  buildTrigTab48Aux 514 0 (Array.emptyWithCapacity 514)

private theorem trigStep48_toInt_eq : trigStep48.toInt = 3454217652357 := by decide

private theorem fixed_sinPtRaw_bounds (r : Int) :
    -S ≤ (FixedIv.sinPtRaw r).lo ∧ (FixedIv.sinPtRaw r).hi ≤ S := by
  unfold FixedIv.sinPtRaw; split_ifs <;> simp

private theorem fixed_cosPtRaw_bounds (r : Int) :
    -S ≤ (FixedIv.cosPtRaw r).lo ∧ (FixedIv.cosPtRaw r).hi ≤ S := by
  unfold FixedIv.cosPtRaw; split_ifs <;> simp

private theorem fdivPos_ge_of_ge {a b d : Int} (hd : 0 < d) (h : b * d ≤ a) : b ≤ fdivPos a d := by
  unfold fdivPos; exact (Int.le_ediv_iff_mul_le hd).mpr h

private theorem cdivPos_le_of_le {a b d : Int} (hd : 0 < d) (h : a ≤ b * d) : cdivPos a d ≤ b := by
  unfold cdivPos
  have := fdivPos_ge_of_ge (a := -a) (b := -b) hd (by linarith)
  unfold fdivPos at this; linarith

private theorem ofFixedIv_sinPtRaw_mem (r : Int) :
    mem (Real.sin ((r : ℝ) / S48R)) (ofFixedIv (FixedIv.sinPtRaw (r * 65536))) ∧
    -(2 ^ 50 : Int) ≤ (ofFixedIv (FixedIv.sinPtRaw (r * 65536))).lo.toInt ∧
    (ofFixedIv (FixedIv.sinPtRaw (r * 65536))).hi.toInt ≤ 2 ^ 50 := by
  have h64 := FixedIv.sinPtRaw_contains (r * 65536)
  have harg : ((r * 65536 : Int) : ℝ) / (S : ℝ) = (r : ℝ) / S48R := by
    rw [S_eq_S48R_mul]; push_cast; field_simp [S48R_pos.ne']
  rw [harg] at h64
  have hbd := fixed_sinPtRaw_bounds (r * 65536)
  have hf := fdivPos_mul_le (FixedIv.sinPtRaw (r * 65536)).lo 65536 (by norm_num)
  have hf_ge := fdivPos_ge_of_ge (a := (FixedIv.sinPtRaw (r * 65536)).lo) (b := -(2 ^ 48)) (d := 65536)
    (by norm_num) (by unfold S at hbd; omega)
  have hc := le_cdivPos_mul (FixedIv.sinPtRaw (r * 65536)).hi 65536 (by norm_num)
  have hc_le := cdivPos_le_of_le (a := (FixedIv.sinPtRaw (r * 65536)).hi) (b := 2 ^ 48) (d := 65536)
    (by norm_num) (by unfold S at hbd; omega)
  have hlo_hi : (FixedIv.sinPtRaw (r * 65536)).lo ≤ (FixedIv.sinPtRaw (r * 65536)).hi := by
    have h1 : ((FixedIv.sinPtRaw (r * 65536)).lo : ℝ) ≤ ((FixedIv.sinPtRaw (r * 65536)).hi : ℝ) :=
      (div_le_div_iff_of_pos_right S_pos_real).mp (h64.1.trans h64.2)
    exact_mod_cast h1
  have hcond : (-2305843009213693952 ≤ fdivPos (FixedIv.sinPtRaw (r * 65536)).lo 65536 &&
                fdivPos (FixedIv.sinPtRaw (r * 65536)).lo 65536 ≤ cdivPos (FixedIv.sinPtRaw (r * 65536)).hi 65536 &&
                cdivPos (FixedIv.sinPtRaw (r * 65536)).hi 65536 ≤ 2305843009213693952) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have heq : ofFixedIv (FixedIv.sinPtRaw (r * 65536)) =
      ⟨Int64.ofInt (fdivPos (FixedIv.sinPtRaw (r * 65536)).lo 65536),
       Int64.ofInt (cdivPos (FixedIv.sinPtRaw (r * 65536)).hi 65536)⟩ := by
    unfold ofFixedIv; simp [hcond]
  have hloI : (ofFixedIv (FixedIv.sinPtRaw (r * 65536))).lo.toInt = fdivPos (FixedIv.sinPtRaw (r * 65536)).lo 65536 := by
    rw [heq]; exact int64_toInt_ofInt (by omega) (by omega)
  have hhiI : (ofFixedIv (FixedIv.sinPtRaw (r * 65536))).hi.toInt = cdivPos (FixedIv.sinPtRaw (r * 65536)).hi 65536 := by
    rw [heq]; exact int64_toInt_ofInt (by omega) (by omega)
  have hv : (ofFixedIv (FixedIv.sinPtRaw (r * 65536))).isValid = true := by
    rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq, hloI, hhiI]; omega
  exact ⟨⟨hv, ofFixedIv_encloses h64 hv⟩, by omega, by omega⟩

private theorem ofFixedIv_cosPtRaw_mem (r : Int) :
    mem (Real.cos ((r : ℝ) / S48R)) (ofFixedIv (FixedIv.cosPtRaw (r * 65536))) ∧
    -(2 ^ 50 : Int) ≤ (ofFixedIv (FixedIv.cosPtRaw (r * 65536))).lo.toInt ∧
    (ofFixedIv (FixedIv.cosPtRaw (r * 65536))).hi.toInt ≤ 2 ^ 50 := by
  have h64 := FixedIv.cosPtRaw_contains (r * 65536)
  have harg : ((r * 65536 : Int) : ℝ) / (S : ℝ) = (r : ℝ) / S48R := by
    rw [S_eq_S48R_mul]; push_cast; field_simp [S48R_pos.ne']
  rw [harg] at h64
  have hbd := fixed_cosPtRaw_bounds (r * 65536)
  have hf := fdivPos_mul_le (FixedIv.cosPtRaw (r * 65536)).lo 65536 (by norm_num)
  have hf_ge := fdivPos_ge_of_ge (a := (FixedIv.cosPtRaw (r * 65536)).lo) (b := -(2 ^ 48)) (d := 65536)
    (by norm_num) (by unfold S at hbd; omega)
  have hc := le_cdivPos_mul (FixedIv.cosPtRaw (r * 65536)).hi 65536 (by norm_num)
  have hc_le := cdivPos_le_of_le (a := (FixedIv.cosPtRaw (r * 65536)).hi) (b := 2 ^ 48) (d := 65536)
    (by norm_num) (by unfold S at hbd; omega)
  have hlo_hi : (FixedIv.cosPtRaw (r * 65536)).lo ≤ (FixedIv.cosPtRaw (r * 65536)).hi := by
    have h1 : ((FixedIv.cosPtRaw (r * 65536)).lo : ℝ) ≤ ((FixedIv.cosPtRaw (r * 65536)).hi : ℝ) :=
      (div_le_div_iff_of_pos_right S_pos_real).mp (h64.1.trans h64.2)
    exact_mod_cast h1
  have hcond : (-2305843009213693952 ≤ fdivPos (FixedIv.cosPtRaw (r * 65536)).lo 65536 &&
                fdivPos (FixedIv.cosPtRaw (r * 65536)).lo 65536 ≤ cdivPos (FixedIv.cosPtRaw (r * 65536)).hi 65536 &&
                cdivPos (FixedIv.cosPtRaw (r * 65536)).hi 65536 ≤ 2305843009213693952) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have heq : ofFixedIv (FixedIv.cosPtRaw (r * 65536)) =
      ⟨Int64.ofInt (fdivPos (FixedIv.cosPtRaw (r * 65536)).lo 65536),
       Int64.ofInt (cdivPos (FixedIv.cosPtRaw (r * 65536)).hi 65536)⟩ := by
    unfold ofFixedIv; simp [hcond]
  have hloI : (ofFixedIv (FixedIv.cosPtRaw (r * 65536))).lo.toInt = fdivPos (FixedIv.cosPtRaw (r * 65536)).lo 65536 := by
    rw [heq]; exact int64_toInt_ofInt (by omega) (by omega)
  have hhiI : (ofFixedIv (FixedIv.cosPtRaw (r * 65536))).hi.toInt = cdivPos (FixedIv.cosPtRaw (r * 65536)).hi 65536 := by
    rw [heq]; exact int64_toInt_ofInt (by omega) (by omega)
  have hv : (ofFixedIv (FixedIv.cosPtRaw (r * 65536))).isValid = true := by
    rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq, hloI, hhiI]; omega
  exact ⟨⟨hv, ofFixedIv_encloses h64 hv⟩, by omega, by omega⟩

private theorem buildTrigTab48Aux_sound (rem k : Nat) (acc : Array (Iv48 × Iv48))
    (hsz : acc.size = k)
    (hinv : ∀ i (hi : i < acc.size),
      mem (Real.sin (((Int.ofNat i * trigStep48.toInt : Int) : ℝ) / S48R)) (acc[i]).1 ∧
      mem (Real.cos (((Int.ofNat i * trigStep48.toInt : Int) : ℝ) / S48R)) (acc[i]).2 ∧
      -(2 ^ 50 : Int) ≤ (acc[i]).1.lo.toInt ∧ (acc[i]).1.hi.toInt ≤ 2 ^ 50 ∧
      -(2 ^ 50 : Int) ≤ (acc[i]).2.lo.toInt ∧ (acc[i]).2.hi.toInt ≤ 2 ^ 50) :
    ∀ i (hi : i < (buildTrigTab48Aux rem k acc).size),
      mem (Real.sin (((Int.ofNat i * trigStep48.toInt : Int) : ℝ) / S48R))
          ((buildTrigTab48Aux rem k acc)[i]).1 ∧
      mem (Real.cos (((Int.ofNat i * trigStep48.toInt : Int) : ℝ) / S48R))
          ((buildTrigTab48Aux rem k acc)[i]).2 ∧
      -(2 ^ 50 : Int) ≤ ((buildTrigTab48Aux rem k acc)[i]).1.lo.toInt ∧
      ((buildTrigTab48Aux rem k acc)[i]).1.hi.toInt ≤ 2 ^ 50 ∧
      -(2 ^ 50 : Int) ≤ ((buildTrigTab48Aux rem k acc)[i]).2.lo.toInt ∧
      ((buildTrigTab48Aux rem k acc)[i]).2.hi.toInt ≤ 2 ^ 50 := by
  induction rem generalizing k acc with
  | zero => exact hinv
  | succ rem ih =>
    unfold buildTrigTab48Aux
    apply ih (k + 1) _ (by simp [hsz])
    intro j hj
    rw [Array.size_push] at hj
    by_cases hlt : j < acc.size
    · rw [Array.getElem_push_lt hlt]; exact hinv j hlt
    · have hjeq : j = acc.size := by omega
      subst hjeq
      rw [Array.getElem_push_eq, hsz]
      by_cases hk0 : k = 0
      · subst hk0; simp only [beq_self_eq_true, ↓reduceIte]
        have hz : (((Int.ofNat 0 * trigStep48.toInt : Int) : ℝ) / S48R) = 0 := by simp
        rw [hz, Real.sin_zero, Real.cos_zero]
        exact ⟨zero_mem, one_mem, by decide, by decide, by decide, by decide⟩
      · simp only [beq_iff_eq, hk0, ↓reduceIte]
        have hs := ofFixedIv_sinPtRaw_mem (Int.ofNat k * trigStep48.toInt)
        have hc := ofFixedIv_cosPtRaw_mem (Int.ofNat k * trigStep48.toInt)
        exact ⟨hs.1, hc.1, hs.2.1, hs.2.2, hc.2.1, hc.2.2⟩

theorem trigTab48_sound (k : Nat) (hk : k < trigTab48.size) :
    mem (Real.sin (((Int.ofNat k * trigStep48.toInt : Int) : ℝ) / S48R)) (trigTab48[k]).1 ∧
    mem (Real.cos (((Int.ofNat k * trigStep48.toInt : Int) : ℝ) / S48R)) (trigTab48[k]).2 ∧
    -(2 ^ 50 : Int) ≤ (trigTab48[k]).1.lo.toInt ∧ (trigTab48[k]).1.hi.toInt ≤ 2 ^ 50 ∧
    -(2 ^ 50 : Int) ≤ (trigTab48[k]).2.lo.toInt ∧ (trigTab48[k]).2.hi.toInt ≤ 2 ^ 50 := by
  unfold trigTab48
  exact buildTrigTab48Aux_sound 514 0 _ (by simp) (fun _ h => by simp at h) k hk

theorem trigTab48_size_eq : trigTab48.size = 514 := by
  have haux : ∀ rem k acc, (buildTrigTab48Aux rem k acc).size = acc.size + rem := by
    intro rem; induction rem with
    | zero => intro _ _; simp [buildTrigTab48Aux]
    | succ r ih => intro k acc; simp [buildTrigTab48Aux, ih]; omega
  rw [trigTab48, haux]; simp

def sinCosPtPosStep (r : Int64) (k : Nat) (sk ck : Iv48) : Iv48 × Iv48 :=
  let h := r - Int64.ofInt (Int.ofNat k) * trigStep48
  if h == (0 : Int64) then (sk, ck)
  else if -trigStep48 ≤ h && h ≤ trigStep48 then
    let h2Lo := mul48Floor h h
    let h2Hi := mul48Ceil h h
    let h4Lo := mul48Floor h2Lo h2Lo
    let h4Hi := mul48Ceil h2Hi h2Hi
    let chLo := S48 - cdivPos64 h2Hi 2 + fdivPos64 h4Lo 24 - (2 : Int64)
    let chHi := min S48 (S48 - fdivPos64 h2Lo 2 + cdivPos64 h4Hi 24 + (1 : Int64))
    let ch : Iv48 := ⟨max (-S48) chLo, chHi⟩
    let fLo := S48 - cdivPos64 h2Hi 6 + fdivPos64 h4Lo 120 - (1 : Int64)
    let fHi := S48 - fdivPos64 h2Lo 6 + cdivPos64 h4Hi 120 + (1 : Int64)
    let shLo := if (0 : Int64) ≤ h then mul48Floor h fLo - (1 : Int64) else mul48Floor h fHi - (1 : Int64)
    let shHi := if (0 : Int64) ≤ h then mul48Ceil h fHi + (1 : Int64) else mul48Ceil h fLo + (1 : Int64)
    let sh : Iv48 := ⟨max (-S48) shLo, min S48 shHi⟩
    let sRes := add (mul sk ch) (mul ck sh)
    let cRes := sub (mul ck ch) (mul sk sh)
    (⟨max (-S48) sRes.lo, min S48 sRes.hi⟩, ⟨max (-S48) cRes.lo, min S48 cRes.hi⟩)
  else
    (ofFixedIv (FixedIv.sinPtRaw (r.toInt * 65536)), ofFixedIv (FixedIv.cosPtRaw (r.toInt * 65536)))

def sinCosPtPos (r : Int64) : Iv48 × Iv48 :=
  let halfStep := fdivPos64 trigStep48 2
  let k := ((r + halfStep).toUInt64 / trigStep48.toUInt64).toNat
  if hk : k < trigTab48.size then
    let sc := trigTab48[k]
    sinCosPtPosStep r k sc.1 sc.2
  else
    (ofFixedIv (FixedIv.sinPtRaw (r.toInt * 65536)), ofFixedIv (FixedIv.cosPtRaw (r.toInt * 65536)))

def negSin48 (p : Iv48 × Iv48) : Iv48 × Iv48 := (neg p.1, p.2)

def sinCosPt (r : Int64) : Iv48 × Iv48 :=
  let twoPiHi := piHi48 + piHi48
  if (0 : Int64) ≤ r && r ≤ twoPiHi then sinCosPtPos r
  else if -twoPiHi ≤ r && r < (0 : Int64) then negSin48 (sinCosPtPos (-r))
  else
    (ofFixedIv (FixedIv.sinPtRaw (r.toInt * 65536)), ofFixedIv (FixedIv.cosPtRaw (r.toInt * 65536)))

private theorem mul_small_valid {u v : Iv48} (hvu : u.isValid = true) (hvv : v.isValid = true)
    (hub : -(2 ^ 50 : Int) ≤ u.lo.toInt ∧ u.hi.toInt ≤ 2 ^ 50)
    (hvb : -(2 ^ 50 : Int) ≤ v.lo.toInt ∧ v.hi.toInt ≤ 2 ^ 50) :
    (mul u v).isValid = true ∧ -(2 ^ 54 : Int) ≤ (mul u v).lo.toInt ∧ (mul u v).hi.toInt ≤ 2 ^ 54 := by
  have hub' := isValid_bounds hvu; have hvb' := isValid_bounds hvv
  have hfl : ∀ (a b : Int64), -(2 ^ 50 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 50 →
      -(2 ^ 50 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 50 →
      mul48Floor a b ≠ OVERFLOW48 ∧ -(2 ^ 53 : Int) ≤ (mul48Floor a b).toInt ∧ (mul48Floor a b).toInt ≤ 2 ^ 53 := by
    intro a b ha' hb'
    have hok := mul48Floor_no_overflow (a := a) (b := b) (by omega) (by omega)
    have hsp := mul48Floor_spec (a := a) (b := b) (by omega) (by omega) hok
    have hp1 : -(2 ^ 100 : Int) ≤ a.toInt * b.toInt := by nlinarith
    have hp2 : a.toInt * b.toInt ≤ 2 ^ 100 := by nlinarith
    exact ⟨hok, by omega, by omega⟩
  have hcl : ∀ (a b : Int64), -(2 ^ 50 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 50 →
      -(2 ^ 50 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 50 →
      mul48Ceil a b ≠ OVERFLOW48 ∧ -(2 ^ 53 : Int) ≤ (mul48Ceil a b).toInt ∧ (mul48Ceil a b).toInt ≤ 2 ^ 53 := by
    intro a b ha' hb'
    have hok := mul48Ceil_no_overflow (a := a) (b := b) (by omega) (by omega)
    have hsp := mul48Ceil_spec (a := a) (b := b) (by omega) (by omega) hok
    have hp1 : -(2 ^ 100 : Int) ≤ a.toInt * b.toInt := by nlinarith
    have hp2 : a.toInt * b.toInt ≤ 2 ^ 100 := by nlinarith
    exact ⟨hok, by omega, by omega⟩
  have hord : ∀ (a b c d : Int64), -(2 ^ 50 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 50 →
      -(2 ^ 50 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 50 →
      -(2 ^ 50 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 50 →
      -(2 ^ 50 : Int) ≤ d.toInt ∧ d.toInt ≤ 2 ^ 50 →
      a.toInt * b.toInt ≤ c.toInt * d.toInt →
      (mul48Floor a b).toInt ≤ (mul48Ceil c d).toInt := by
    intro a b c d ha' hb' hc' hd' hle
    have h1 := (mul48Floor_spec (a := a) (b := b) (by omega) (by omega) (mul48Floor_no_overflow (a := a) (b := b) (by omega) (by omega))).2.2.1
    have h2 := (mul48Ceil_spec (a := c) (b := d) (by omega) (by omega) (mul48Ceil_no_overflow (a := c) (b := d) (by omega) (by omega))).2.2.1
    omega
  have hmk : ∀ (lo hi : Int64), -(2 ^ 53 : Int) ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ 2 ^ 53 →
      (mkChecked lo hi).isValid = true ∧ -(2 ^ 54 : Int) ≤ (mkChecked lo hi).lo.toInt ∧ (mkChecked lo hi).hi.toInt ≤ 2 ^ 54 := by
    intro lo hi h
    have hc : (NEG_LIM48 ≤ lo && lo ≤ hi && hi ≤ LIM48) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; omega
    unfold mkChecked; simp only [hc, ↓reduceIte]
    exact ⟨by rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only; omega, by omega, by omega⟩
  unfold mul; simp only [hvu, hvv, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases ha0 : (0 : Int64) ≤ u.lo
  · simp only [ha0, ↓reduceIte]
    have ha0' := int64_nonneg ha0
    have hno : ¬((mul48Floor (if (0 : Int64) ≤ v.lo then u.lo else u.hi) v.lo == OVERFLOW48 ||
                  mul48Ceil (if (0 : Int64) ≤ v.hi then u.hi else u.lo) v.hi == OVERFLOW48) = true) := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or]
      exact ⟨by split_ifs <;> exact (hfl _ _ (by omega) (by omega)).1, by split_ifs <;> exact (hcl _ _ (by omega) (by omega)).1⟩
    simp only [hno]
    refine hmk _ _ ⟨by split_ifs <;> exact (hfl _ _ (by omega) (by omega)).2.1, ?_,
      by split_ifs <;> exact (hcl _ _ (by omega) (by omega)).2.2⟩
    by_cases h1 : (0 : Int64) ≤ v.lo <;> by_cases h2 : (0 : Int64) ≤ v.hi <;> simp only [h1, h2, ↓reduceIte] <;>
      refine hord _ _ _ _ (by omega) (by omega) (by omega) (by omega) ?_
    · have := int64_nonneg h1; have := int64_nonneg h2; nlinarith [ha0', hub'.2.1, hvb'.2.1]
    · have := int64_nonneg h1; have := int64_not_nonneg h2; omega
    · have := int64_not_nonneg h1; have := int64_nonneg h2; nlinarith [ha0', hub'.2.1, hvb'.2.1]
    · have := int64_not_nonneg h1; have := int64_not_nonneg h2; nlinarith [ha0', hub'.2.1, hvb'.2.1]
  · simp only [ha0, ↓reduceIte]
    by_cases ha1 : u.hi ≤ (0 : Int64)
    · simp only [ha1, ↓reduceIte]
      have ha1' := int64_nonpos ha1
      have hno : ¬((mul48Floor (if (0 : Int64) ≤ v.hi then u.lo else u.hi) v.hi == OVERFLOW48 ||
                    mul48Ceil (if (0 : Int64) ≤ v.lo then u.hi else u.lo) v.lo == OVERFLOW48) = true) := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or]
        exact ⟨by split_ifs <;> exact (hfl _ _ (by omega) (by omega)).1, by split_ifs <;> exact (hcl _ _ (by omega) (by omega)).1⟩
      simp only [hno]
      refine hmk _ _ ⟨by split_ifs <;> exact (hfl _ _ (by omega) (by omega)).2.1, ?_,
        by split_ifs <;> exact (hcl _ _ (by omega) (by omega)).2.2⟩
      by_cases h1 : (0 : Int64) ≤ v.hi <;> by_cases h2 : (0 : Int64) ≤ v.lo <;> simp only [h1, h2, ↓reduceIte] <;>
        refine hord _ _ _ _ (by omega) (by omega) (by omega) (by omega) ?_
      · have := int64_nonneg h1; have := int64_nonneg h2; nlinarith [ha1', hub'.2.1, hvb'.2.1]
      · have := int64_nonneg h1; have := int64_not_nonneg h2; nlinarith [ha1', hub'.2.1, hvb'.2.1]
      · have := int64_not_nonneg h1; have := int64_nonneg h2; omega
      · have := int64_not_nonneg h1; have := int64_not_nonneg h2; nlinarith [ha1', hub'.2.1, hvb'.2.1]
    · simp only [ha1, ↓reduceIte]
      have ha0' := int64_not_nonneg ha0; have ha1' := int64_not_nonpos ha1
      by_cases hb0 : (0 : Int64) ≤ v.lo
      · simp only [hb0, ↓reduceIte]
        have hb0' := int64_nonneg hb0
        have hno : ¬((mul48Floor u.lo v.hi == OVERFLOW48 || mul48Ceil u.hi v.hi == OVERFLOW48) = true) := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or]
          exact ⟨(hfl _ _ (by omega) (by omega)).1, (hcl _ _ (by omega) (by omega)).1⟩
        simp only [hno]
        exact hmk _ _ ⟨(hfl _ _ (by omega) (by omega)).2.1,
          hord _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by nlinarith [ha0', ha1', hb0', hvb'.2.1]),
          (hcl _ _ (by omega) (by omega)).2.2⟩
      · simp only [hb0, ↓reduceIte]
        by_cases hb1 : v.hi ≤ (0 : Int64)
        · simp only [hb1, ↓reduceIte]
          have hb1' := int64_nonpos hb1
          have hno : ¬((mul48Floor u.hi v.lo == OVERFLOW48 || mul48Ceil u.lo v.lo == OVERFLOW48) = true) := by
            simp only [Bool.or_eq_true, beq_iff_eq, not_or]
            exact ⟨(hfl _ _ (by omega) (by omega)).1, (hcl _ _ (by omega) (by omega)).1⟩
          simp only [hno]
          exact hmk _ _ ⟨(hfl _ _ (by omega) (by omega)).2.1,
            hord _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by nlinarith [ha0', ha1', hb1', hvb'.2.1]),
            (hcl _ _ (by omega) (by omega)).2.2⟩
        · simp only [hb1, ↓reduceIte]
          have hb0' := int64_not_nonneg hb0; have hb1' := int64_not_nonpos hb1
          have h1 := hfl u.lo v.hi (by omega) (by omega); have h2 := hfl u.hi v.lo (by omega) (by omega)
          have h3 := hcl u.lo v.lo (by omega) (by omega); have h4 := hcl u.hi v.hi (by omega) (by omega)
          have hno : ¬((mul48Floor u.lo v.hi == OVERFLOW48 || mul48Floor u.hi v.lo == OVERFLOW48 ||
                        mul48Ceil u.lo v.lo == OVERFLOW48 || mul48Ceil u.hi v.hi == OVERFLOW48) = true) := by
            simp only [Bool.or_eq_true, beq_iff_eq, not_or]; exact ⟨⟨⟨h1.1, h2.1⟩, h3.1⟩, h4.1⟩
          simp only [hno]
          have hord1 := hord u.lo v.hi u.hi v.hi (by omega) (by omega) (by omega) (by omega) (by nlinarith [ha0', ha1', hb1'])
          have hminI := int64_toInt_min (mul48Floor u.lo v.hi) (mul48Floor u.hi v.lo)
          have hmaxI := int64_toInt_max (mul48Ceil u.lo v.lo) (mul48Ceil u.hi v.hi)
          exact hmk _ _ ⟨by rw [hminI]; omega, by rw [hminI, hmaxI]; omega, by rw [hmaxI]; omega⟩

private theorem div_div_le_of_mul_le {a b c : ℝ} (hc : 0 < c) (h : a ≤ b * c) :
    a / S48R / c ≤ b / S48R := by
  have hS := S48R_pos
  rw [div_div, div_le_div_iff₀ (mul_pos hS hc) hS]
  calc a * S48R ≤ (b * c) * S48R := mul_le_mul_of_nonneg_right h hS.le
    _ = b * (S48R * c) := by ring

private theorem le_div_div_of_mul_le {a b c : ℝ} (hc : 0 < c) (h : a * c ≤ b) :
    a / S48R ≤ b / S48R / c := by
  have hS := S48R_pos
  rw [div_div, div_le_div_iff₀ hS (mul_pos hS hc)]
  calc a * (S48R * c) = (a * c) * S48R := by ring
    _ ≤ b * S48R := mul_le_mul_of_nonneg_right h hS.le

private theorem int_sq_le_of_abs_le {x B : Int} (h1 : -B ≤ x) (h2 : x ≤ B) :
    0 ≤ x * x ∧ x * x ≤ B * B := by
  refine ⟨mul_self_nonneg x, ?_⟩
  have hB : 0 ≤ B := by omega
  by_cases hx : 0 ≤ x
  · exact mul_le_mul h2 h2 hx hB
  · have hnx : 0 ≤ -x := by omega
    have hnxB : -x ≤ B := by omega
    have := mul_le_mul hnxB hnxB hnx hB
    linarith

private def SinCosMem (x : ℝ) (p : Iv48 × Iv48) : Prop :=
  mem (Real.sin x) p.1 ∧ mem (Real.cos x) p.2

private theorem sinCosSmallPow_spec {h : Int64}
    (hh1 : -trigStep48.toInt ≤ h.toInt) (hh2 : h.toInt ≤ trigStep48.toInt) :
    let h2Lo := mul48Floor h h
    let h2Hi := mul48Ceil h h
    let h4Lo := mul48Floor h2Lo h2Lo
    let h4Hi := mul48Ceil h2Hi h2Hi
    let t : ℝ := (h.toInt : ℝ) / S48R
    |t| ≤ (13 : ℝ) / 1000 ∧ t ^ 8 ≤ t ^ 6 ∧
    (0 ≤ h2Lo.toInt ∧ h2Lo.toInt ≤ 2 ^ 36) ∧ (0 ≤ h2Hi.toInt ∧ h2Hi.toInt ≤ 2 ^ 36) ∧
    (0 ≤ h4Lo.toInt ∧ h4Lo.toInt ≤ 2 ^ 25) ∧ (0 ≤ h4Hi.toInt ∧ h4Hi.toInt ≤ 2 ^ 25) ∧
    (h2Lo.toInt : ℝ) / S48R ≤ t ^ 2 ∧ t ^ 2 ≤ (h2Hi.toInt : ℝ) / S48R ∧
    (h4Lo.toInt : ℝ) / S48R ≤ t ^ 4 ∧ t ^ 4 ≤ (h4Hi.toInt : ℝ) / S48R := by
  intro h2Lo h2Hi h4Lo h4Hi t
  have hts := trigStep48_toInt_eq; have hS := S48R_pos
  have ht_abs : |t| ≤ (13 : ℝ) / 1000 := by
    rw [abs_le]; constructor
    · have h1 : (-(3454217652357 : ℝ)) / S48R ≤ t :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show -(3454217652357 : Int) ≤ h.toInt by omega)) hS.le
      have h2 : -(13 : ℝ) / 1000 ≤ -(3454217652357 : ℝ) / S48R := by unfold S48R; norm_num
      linarith
    · have h1 : t ≤ (3454217652357 : ℝ) / S48R :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show h.toInt ≤ 3454217652357 by omega)) hS.le
      have h2 : (3454217652357 : ℝ) / S48R ≤ (13 : ℝ) / 1000 := by unfold S48R; norm_num
      linarith
  have ht2_le1 : t ^ 2 ≤ 1 := by
    have h2 : |t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) (ht_abs.trans (by norm_num)) 2
    rw [sq_abs] at h2; linarith
  have ht8_le_t6 : t ^ 8 ≤ t ^ 6 := by
    have h1 : t ^ 6 * t ^ 2 ≤ t ^ 6 * 1 := mul_le_mul_of_nonneg_left ht2_le1 (by positivity)
    linarith [show t ^ 8 = t ^ 6 * t ^ 2 by ring]
  have hh2Lo_ok : mul48Floor h h ≠ OVERFLOW48 := mul48Floor_no_overflow (a := h) (b := h) (by omega) (by omega)
  have hh2Hi_ok : mul48Ceil h h ≠ OVERFLOW48 := mul48Ceil_no_overflow (a := h) (b := h) (by omega) (by omega)
  have hh2Lo_sp := mul48Floor_spec (a := h) (b := h) (by omega) (by omega) hh2Lo_ok
  have hh2Hi_sp := mul48Ceil_spec (a := h) (b := h) (by omega) (by omega) hh2Hi_ok
  have hh2_prod := int_sq_le_of_abs_le (x := h.toInt) (B := 3454217652357) (by omega) (by omega)
  have hh2Lo_bnd : 0 ≤ h2Lo.toInt ∧ h2Lo.toInt ≤ 2 ^ 36 := by
    change 0 ≤ (mul48Floor h h).toInt ∧ (mul48Floor h h).toInt ≤ 2 ^ 36; exact ⟨by omega, by omega⟩
  have hh2Hi_bnd : 0 ≤ h2Hi.toInt ∧ h2Hi.toInt ≤ 2 ^ 36 := by
    change 0 ≤ (mul48Ceil h h).toInt ∧ (mul48Ceil h h).toInt ≤ 2 ^ 36; exact ⟨by omega, by omega⟩
  have hh4Lo_ok : mul48Floor h2Lo h2Lo ≠ OVERFLOW48 := mul48Floor_no_overflow (a := h2Lo) (b := h2Lo) (by omega) (by omega)
  have hh4Hi_ok : mul48Ceil h2Hi h2Hi ≠ OVERFLOW48 := mul48Ceil_no_overflow (a := h2Hi) (b := h2Hi) (by omega) (by omega)
  have hh4Lo_sp := mul48Floor_spec (a := h2Lo) (b := h2Lo) (by omega) (by omega) hh4Lo_ok
  have hh4Hi_sp := mul48Ceil_spec (a := h2Hi) (b := h2Hi) (by omega) (by omega) hh4Hi_ok
  have hh4Lo_bnd : 0 ≤ h4Lo.toInt ∧ h4Lo.toInt ≤ 2 ^ 25 := by
    have := int_sq_le_of_abs_le (x := h2Lo.toInt) (B := 2 ^ 36) (by omega) (by omega)
    change 0 ≤ (mul48Floor h2Lo h2Lo).toInt ∧ (mul48Floor h2Lo h2Lo).toInt ≤ 2 ^ 25; exact ⟨by omega, by omega⟩
  have hh4Hi_bnd : 0 ≤ h4Hi.toInt ∧ h4Hi.toInt ≤ 2 ^ 25 := by
    have := int_sq_le_of_abs_le (x := h2Hi.toInt) (B := 2 ^ 36) (by omega) (by omega)
    change 0 ≤ (mul48Ceil h2Hi h2Hi).toInt ∧ (mul48Ceil h2Hi h2Hi).toInt ≤ 2 ^ 25; exact ⟨by omega, by omega⟩
  have ht2_lo : (h2Lo.toInt : ℝ) / S48R ≤ t ^ 2 := by
    simpa only [pow_two] using mul48Floor_div_le (a := h) (b := h) (by omega) (by omega) hh2Lo_ok
  have ht2_hi : t ^ 2 ≤ (h2Hi.toInt : ℝ) / S48R := by
    simpa only [pow_two] using le_mul48Ceil_div (a := h) (b := h) (by omega) (by omega) hh2Hi_ok
  have ht4_lo : (h4Lo.toInt : ℝ) / S48R ≤ t ^ 4 := by
    have h1 := mul48Floor_div_le (a := h2Lo) (b := h2Lo) (by omega) (by omega) hh4Lo_ok
    have h2 := mul_le_mul ht2_lo ht2_lo (div_nonneg (by exact_mod_cast hh2Lo_bnd.1) hS.le) (sq_nonneg t)
    linarith [show t ^ 2 * t ^ 2 = t ^ 4 by ring]
  have ht4_hi : t ^ 4 ≤ (h4Hi.toInt : ℝ) / S48R := by
    have h1 := le_mul48Ceil_div (a := h2Hi) (b := h2Hi) (by omega) (by omega) hh4Hi_ok
    have h2 := mul_le_mul ht2_hi ht2_hi (sq_nonneg t) (div_nonneg (by exact_mod_cast hh2Hi_bnd.1) hS.le)
    linarith [show t ^ 2 * t ^ 2 = t ^ 4 by ring]
  exact ⟨ht_abs, ht8_le_t6, hh2Lo_bnd, hh2Hi_bnd, hh4Lo_bnd, hh4Hi_bnd, ht2_lo, ht2_hi, ht4_lo, ht4_hi⟩

private theorem int64_add_sub_toInt {a b c d : Int64}
    (ha : -(2 ^ 50 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 50)
    (hb : -(2 ^ 50 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 50)
    (hc : -(2 ^ 50 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 50)
    (hd : -(2 ^ 50 : Int) ≤ d.toInt ∧ d.toInt ≤ 2 ^ 50) :
    (a - b + c - d).toInt = a.toInt - b.toInt + c.toInt - d.toInt ∧
    (a - b + c + d).toInt = a.toInt - b.toInt + c.toInt + d.toInt := by
  have h1 := int64_toInt_sub (a := a) (b := b) (by omega) (by omega)
  have h2 := int64_toInt_add (a := a - b) (b := c) (by rw [h1]; omega) (by rw [h1]; omega)
  exact ⟨by rw [int64_toInt_sub (by rw [h2, h1]; omega) (by rw [h2, h1]; omega), h2, h1],
         by rw [int64_toInt_add (by rw [h2, h1]; omega) (by rw [h2, h1]; omega), h2, h1]⟩

private theorem unit_iv_mem_bounds {lo hi : Int64} {y : ℝ}
    (hlo : (-S48).toInt ≤ lo.toInt) (hhi : hi.toInt ≤ S48.toInt)
    (hc : (⟨lo, hi⟩ : Iv48).Contains y) :
    mem y ⟨lo, hi⟩ ∧ -(2 ^ 50 : Int) ≤ lo.toInt ∧ hi.toInt ≤ 2 ^ 50 := by
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  have h4 : lo.toInt ≤ hi.toInt := by exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (hc.1.trans hc.2)
  rw [int64_toInt_neg (by omega)] at hlo
  exact ⟨⟨by rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only; omega, hc⟩, by omega, by omega⟩

private theorem sinCosSmallCos_aux {h2Lo h2Hi h4Lo h4Hi c2 f2 f24 c24 : Int64} {t : ℝ}
    (ht_abs : |t| ≤ (13 : ℝ) / 1000) (ht8_le_t6 : t ^ 8 ≤ t ^ 6)
    (hh2Lo_bnd : 0 ≤ h2Lo.toInt ∧ h2Lo.toInt ≤ 2 ^ 36) (hh2Hi_bnd : 0 ≤ h2Hi.toInt ∧ h2Hi.toInt ≤ 2 ^ 36)
    (hh4Lo_bnd : 0 ≤ h4Lo.toInt ∧ h4Lo.toInt ≤ 2 ^ 25) (hh4Hi_bnd : 0 ≤ h4Hi.toInt ∧ h4Hi.toInt ≤ 2 ^ 25)
    (ht2_lo : (h2Lo.toInt : ℝ) / S48R ≤ t ^ 2) (ht2_hi : t ^ 2 ≤ (h2Hi.toInt : ℝ) / S48R)
    (ht4_lo : (h4Lo.toInt : ℝ) / S48R ≤ t ^ 4) (ht4_hi : t ^ 4 ≤ (h4Hi.toInt : ℝ) / S48R)
    (hc2 : h2Hi.toInt ≤ c2.toInt * 2 ∧ (c2.toInt - 1) * 2 < h2Hi.toInt)
    (hf2 : f2.toInt * 2 ≤ h2Lo.toInt ∧ h2Lo.toInt < (f2.toInt + 1) * 2)
    (hf24 : f24.toInt * 24 ≤ h4Lo.toInt ∧ h4Lo.toInt < (f24.toInt + 1) * 24)
    (hc24 : h4Hi.toInt ≤ c24.toInt * 24 ∧ (c24.toInt - 1) * 24 < h4Hi.toInt) :
    let chLo := S48 - c2 + f24 - (2 : Int64)
    let chHi := min S48 (S48 - f2 + c24 + (1 : Int64))
    let ch : Iv48 := ⟨max (-S48) chLo, chHi⟩
    mem (Real.cos t) ch ∧ -(2 ^ 50 : Int) ≤ ch.lo.toInt ∧ ch.hi.toInt ≤ 2 ^ 50 := by
  intro chLo chHi ch
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  have hS1 : (S48.toInt : ℝ) / S48R = 1 := by rw [hS48I]; unfold S48R; norm_num
  have hS_bnd : -(2 ^ 50 : Int) ≤ S48.toInt ∧ S48.toInt ≤ 2 ^ 50 := by omega
  have hc2_bnd : -(2 ^ 50 : Int) ≤ c2.toInt ∧ c2.toInt ≤ 2 ^ 50 := by omega
  have hf2_bnd : -(2 ^ 50 : Int) ≤ f2.toInt ∧ f2.toInt ≤ 2 ^ 50 := by omega
  have hf24_bnd : -(2 ^ 50 : Int) ≤ f24.toInt ∧ f24.toInt ≤ 2 ^ 50 := by omega
  have hc24_bnd : -(2 ^ 50 : Int) ≤ c24.toInt ∧ c24.toInt ≤ 2 ^ 50 := by omega
  have hchLoI : chLo.toInt = S48.toInt - c2.toInt + f24.toInt - 2 :=
    (int64_add_sub_toInt hS_bnd hc2_bnd hf24_bnd ⟨by decide, by decide⟩).1
  have hchHi_rawI : (S48 - f2 + c24 + (1 : Int64)).toInt = S48.toInt - f2.toInt + c24.toInt + 1 :=
    (int64_add_sub_toInt hS_bnd hf2_bnd hc24_bnd ⟨by decide, by decide⟩).2
  have hcos_lo : 1 - t ^ 2 / 2 + t ^ 4 / 24 - 2 / S48R ≤ Real.cos t := by
    have h6 := cos_ge_deg6 t
    have ht6 : t ^ 6 / 720 ≤ 2 / S48R := by
      have h1 : |t| ^ 6 ≤ ((13 : ℝ) / 1000) ^ 6 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 6
      have h2 : |t| ^ 6 = t ^ 6 := by rw [show (6 : Nat) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
      have h3 : ((13 : ℝ) / 1000) ^ 6 / 720 ≤ 2 / S48R := by unfold S48R; norm_num
      linarith only [h1, h2, h3]
    linarith only [h6, ht6]
  have hcos_hi : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    have h8 := cos_le_deg8 t
    have ht6_nn : 0 ≤ t ^ 6 := by positivity
    linarith only [h8, ht8_le_t6, ht6_nn]
  have hch_c : ch.Contains (Real.cos t) := by
    change ((max (-S48) chLo).toInt : ℝ) / S48R ≤ Real.cos t ∧
      Real.cos t ≤ ((min S48 (S48 - f2 + c24 + (1 : Int64))).toInt : ℝ) / S48R
    constructor
    · by_cases hm : -S48 ≤ chLo
      · rw [int64_max_eq_right hm, hchLoI]; push_cast
        have hc2I : (h2Hi.toInt : ℝ) ≤ (c2.toInt : ℝ) * 2 := by exact_mod_cast hc2.1
        have hf24I : (f24.toInt : ℝ) * 24 ≤ (h4Lo.toInt : ℝ) := by exact_mod_cast hf24.1
        have hc2R := div_div_le_of_mul_le (by norm_num : (0 : ℝ) < 2) hc2I
        have hf24R := le_div_div_of_mul_le (by norm_num : (0 : ℝ) < 24) hf24I
        have hdiv : ((S48.toInt : ℝ) - (c2.toInt : ℝ) + (f24.toInt : ℝ) - 2) / S48R =
            (S48.toInt : ℝ) / S48R - (c2.toInt : ℝ) / S48R + (f24.toInt : ℝ) / S48R - 2 / S48R := by ring
        rw [hdiv, hS1]; linarith only [hcos_lo, ht2_hi, hc2R, ht4_lo, hf24R]
      · rw [int64_max_eq_left (int64_le_of_not_ge hm), int64_toInt_neg (by omega), hS48I]
        rw [show ((-281474976710656 : Int) : ℝ) / S48R = -1 by unfold S48R; norm_num]
        exact Real.neg_one_le_cos t
    · by_cases hm : S48 ≤ S48 - f2 + c24 + (1 : Int64)
      · rw [int64_min_eq_left hm, hS1]
        exact Real.cos_le_one t
      · rw [int64_min_eq_right (int64_le_of_not_ge hm), hchHi_rawI]; push_cast
        have hf2I : (f2.toInt : ℝ) * 2 ≤ (h2Lo.toInt : ℝ) := by exact_mod_cast hf2.1
        have hc24I : (h4Hi.toInt : ℝ) ≤ (c24.toInt : ℝ) * 24 := by exact_mod_cast hc24.1
        have hf2R := le_div_div_of_mul_le (by norm_num : (0 : ℝ) < 2) hf2I
        have hc24R := div_div_le_of_mul_le (by norm_num : (0 : ℝ) < 24) hc24I
        have hdiv : ((S48.toInt : ℝ) - (f2.toInt : ℝ) + (c24.toInt : ℝ) + 1) / S48R =
            (S48.toInt : ℝ) / S48R - (f2.toInt : ℝ) / S48R + (c24.toInt : ℝ) / S48R + 1 / S48R := by ring
        rw [hdiv, hS1]; linarith only [hcos_hi, ht2_lo, hf2R, ht4_hi, hc24R, div_pos one_pos hS]
  exact unit_iv_mem_bounds (Int64.le_iff_toInt_le.mp (int64_le_max_left _ _))
    (Int64.le_iff_toInt_le.mp (int64_min_le_left _ _)) hch_c

private theorem sinCosSmallCos_mem {h : Int64}
    (hh1 : -trigStep48.toInt ≤ h.toInt) (hh2 : h.toInt ≤ trigStep48.toInt) :
    let h2Lo := mul48Floor h h
    let h2Hi := mul48Ceil h h
    let h4Lo := mul48Floor h2Lo h2Lo
    let h4Hi := mul48Ceil h2Hi h2Hi
    let chLo := S48 - cdivPos64 h2Hi 2 + fdivPos64 h4Lo 24 - (2 : Int64)
    let chHi := min S48 (S48 - fdivPos64 h2Lo 2 + cdivPos64 h4Hi 24 + (1 : Int64))
    let ch : Iv48 := ⟨max (-S48) chLo, chHi⟩
    mem (Real.cos ((h.toInt : ℝ) / S48R)) ch ∧ -(2 ^ 50 : Int) ≤ ch.lo.toInt ∧ ch.hi.toInt ≤ 2 ^ 50 := by
  intro h2Lo h2Hi h4Lo h4Hi chLo chHi ch
  obtain ⟨ht_abs, ht8_le_t6, hh2Lo_b0, hh2Hi_b0, hh4Lo_b0, hh4Hi_b0, ht2_lo0, ht2_hi0, ht4_lo0, ht4_hi0⟩ :=
    sinCosSmallPow_spec hh1 hh2
  have hh2Lo_b : 0 ≤ h2Lo.toInt ∧ h2Lo.toInt ≤ 2 ^ 36 := hh2Lo_b0
  have hh2Hi_b : 0 ≤ h2Hi.toInt ∧ h2Hi.toInt ≤ 2 ^ 36 := hh2Hi_b0
  have hh4Lo_b : 0 ≤ h4Lo.toInt ∧ h4Lo.toInt ≤ 2 ^ 25 := hh4Lo_b0
  have hh4Hi_b : 0 ≤ h4Hi.toInt ∧ h4Hi.toInt ≤ 2 ^ 25 := hh4Hi_b0
  have hc2 := cdivPos64_spec (a := h2Hi) (d := 2) ⟨by omega, by omega⟩ (by decide)
  have hf2 := fdivPos64_spec (a := h2Lo) (d := 2) ⟨by omega, by omega⟩ (by decide)
  have hf24 := fdivPos64_spec (a := h4Lo) (d := 24) ⟨by omega, by omega⟩ (by decide)
  have hc24 := cdivPos64_spec (a := h4Hi) (d := 24) ⟨by omega, by omega⟩ (by decide)
  exact sinCosSmallCos_aux ht_abs ht8_le_t6 hh2Lo_b hh2Hi_b hh4Lo_b hh4Hi_b
    ht2_lo0 ht2_hi0 ht4_lo0 ht4_hi0 ⟨hc2.1, hc2.2.1⟩ ⟨hf2.1, hf2.2.1⟩ ⟨hf24.1, hf24.2.1⟩ ⟨hc24.1, hc24.2.1⟩

private theorem sinCosSmall_mul_fl {h f : Int64} {y : ℝ}
    (hh : -trigStep48.toInt ≤ h.toInt ∧ h.toInt ≤ trigStep48.toInt)
    (hf : 0 ≤ f.toInt ∧ f.toInt ≤ 2 ^ 50)
    (hmf : ((h.toInt : ℝ) / S48R) * ((f.toInt : ℝ) / S48R) ≤ y) :
    ((mul48Floor h f - (1 : Int64)).toInt : ℝ) / S48R ≤ y := by
  have hts := trigStep48_toInt_eq; have hS := S48R_pos
  have hok := mul48Floor_no_overflow (a := h) (b := f) (by omega) (by omega)
  have hsp := mul48Floor_spec (a := h) (b := f) (by omega) (by omega) hok
  have hdiv := mul48Floor_div_le (a := h) (b := f) (by omega) (by omega) hok
  have hsub := int64_toInt_sub (a := mul48Floor h f) (b := 1)
    (by have := NEG_LIM48_toInt_eq; have := LIM48_toInt_eq; rw [int64_toInt_one]; omega)
    (by have := NEG_LIM48_toInt_eq; have := LIM48_toInt_eq; rw [int64_toInt_one]; omega)
  rw [hsub, int64_toInt_one]; push_cast; rw [sub_div]
  linarith only [hdiv, hmf, div_pos one_pos hS]

private theorem sinCosSmall_mul_cl {h f : Int64} {y : ℝ}
    (hh : -trigStep48.toInt ≤ h.toInt ∧ h.toInt ≤ trigStep48.toInt)
    (hf : 0 ≤ f.toInt ∧ f.toInt ≤ 2 ^ 50)
    (hmf : y ≤ ((h.toInt : ℝ) / S48R) * ((f.toInt : ℝ) / S48R)) :
    y ≤ ((mul48Ceil h f + (1 : Int64)).toInt : ℝ) / S48R := by
  have hts := trigStep48_toInt_eq; have hS := S48R_pos
  have hok := mul48Ceil_no_overflow (a := h) (b := f) (by omega) (by omega)
  have hsp := mul48Ceil_spec (a := h) (b := f) (by omega) (by omega) hok
  have hdiv := le_mul48Ceil_div (a := h) (b := f) (by omega) (by omega) hok
  have hadd := int64_toInt_add (a := mul48Ceil h f) (b := 1)
    (by have := NEG_LIM48_toInt_eq; have := LIM48_toInt_eq; rw [int64_toInt_one]; omega)
    (by have := NEG_LIM48_toInt_eq; have := LIM48_toInt_eq; rw [int64_toInt_one]; omega)
  rw [hadd, int64_toInt_one]; push_cast; rw [add_div]
  linarith only [hdiv, hmf, div_pos one_pos hS]

private theorem sinCosSmall_fLoHi_int {h2Lo h2Hi h4Lo h4Hi c6 f6 f120 c120 : Int64}
    (hh2Lo_bnd : 0 ≤ h2Lo.toInt ∧ h2Lo.toInt ≤ 2 ^ 36) (hh2Hi_bnd : 0 ≤ h2Hi.toInt ∧ h2Hi.toInt ≤ 2 ^ 36)
    (hh4Lo_bnd : 0 ≤ h4Lo.toInt ∧ h4Lo.toInt ≤ 2 ^ 25) (hh4Hi_bnd : 0 ≤ h4Hi.toInt ∧ h4Hi.toInt ≤ 2 ^ 25)
    (hc6 : h2Hi.toInt ≤ c6.toInt * 6 ∧ (c6.toInt - 1) * 6 < h2Hi.toInt)
    (hf6 : f6.toInt * 6 ≤ h2Lo.toInt ∧ h2Lo.toInt < (f6.toInt + 1) * 6)
    (hf120 : f120.toInt * 120 ≤ h4Lo.toInt ∧ h4Lo.toInt < (f120.toInt + 1) * 120)
    (hc120 : h4Hi.toInt ≤ c120.toInt * 120 ∧ (c120.toInt - 1) * 120 < h4Hi.toInt) :
    let fLo := S48 - c6 + f120 - (1 : Int64)
    let fHi := S48 - f6 + c120 + (1 : Int64)
    fLo.toInt = S48.toInt - c6.toInt + f120.toInt - 1 ∧
    fHi.toInt = S48.toInt - f6.toInt + c120.toInt + 1 ∧
    (0 ≤ fLo.toInt ∧ fLo.toInt ≤ 2 ^ 50) ∧
    (0 ≤ fHi.toInt ∧ fHi.toInt ≤ 2 ^ 50) := by
  intro fLo fHi
  have hS48I := S48_toInt_eq
  have hS_b : -(2 ^ 50 : Int) ≤ S48.toInt ∧ S48.toInt ≤ 2 ^ 50 := by omega
  have hc6_b : 0 ≤ c6.toInt ∧ c6.toInt ≤ 2 ^ 36 := by omega
  have hf6_b : 0 ≤ f6.toInt ∧ f6.toInt ≤ 2 ^ 36 := by omega
  have hf120_b : 0 ≤ f120.toInt ∧ f120.toInt ≤ 2 ^ 25 := by omega
  have hc120_b : 0 ≤ c120.toInt ∧ c120.toInt ≤ 2 ^ 25 := by omega
  clear hh2Lo_bnd hh2Hi_bnd hh4Lo_bnd hh4Hi_bnd hc6 hf6 hf120 hc120
  have hfLoI : fLo.toInt = S48.toInt - c6.toInt + f120.toInt - 1 :=
    (int64_add_sub_toInt hS_b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).1
  have hfHiI : fHi.toInt = S48.toInt - f6.toInt + c120.toInt + 1 :=
    (int64_add_sub_toInt hS_b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).2
  exact ⟨hfLoI, hfHiI, ⟨by rw [hfLoI]; omega, by rw [hfLoI]; omega⟩,
    ⟨by rw [hfHiI]; omega, by rw [hfHiI]; omega⟩⟩

private theorem sinCosSmallSin_aux {h h2Lo h2Hi h4Lo h4Hi c6 f6 f120 c120 : Int64}
    (hh1 : -trigStep48.toInt ≤ h.toInt) (hh2 : h.toInt ≤ trigStep48.toInt)
    (ht_abs : |(h.toInt : ℝ) / S48R| ≤ (13 : ℝ) / 1000)
    (ht8_le_t6 : ((h.toInt : ℝ) / S48R) ^ 8 ≤ ((h.toInt : ℝ) / S48R) ^ 6)
    (hh2Lo_bnd : 0 ≤ h2Lo.toInt ∧ h2Lo.toInt ≤ 2 ^ 36) (hh2Hi_bnd : 0 ≤ h2Hi.toInt ∧ h2Hi.toInt ≤ 2 ^ 36)
    (hh4Lo_bnd : 0 ≤ h4Lo.toInt ∧ h4Lo.toInt ≤ 2 ^ 25) (hh4Hi_bnd : 0 ≤ h4Hi.toInt ∧ h4Hi.toInt ≤ 2 ^ 25)
    (ht2_lo : (h2Lo.toInt : ℝ) / S48R ≤ ((h.toInt : ℝ) / S48R) ^ 2)
    (ht2_hi : ((h.toInt : ℝ) / S48R) ^ 2 ≤ (h2Hi.toInt : ℝ) / S48R)
    (ht4_lo : (h4Lo.toInt : ℝ) / S48R ≤ ((h.toInt : ℝ) / S48R) ^ 4)
    (ht4_hi : ((h.toInt : ℝ) / S48R) ^ 4 ≤ (h4Hi.toInt : ℝ) / S48R)
    (hc6 : h2Hi.toInt ≤ c6.toInt * 6 ∧ (c6.toInt - 1) * 6 < h2Hi.toInt)
    (hf6 : f6.toInt * 6 ≤ h2Lo.toInt ∧ h2Lo.toInt < (f6.toInt + 1) * 6)
    (hf120 : f120.toInt * 120 ≤ h4Lo.toInt ∧ h4Lo.toInt < (f120.toInt + 1) * 120)
    (hc120 : h4Hi.toInt ≤ c120.toInt * 120 ∧ (c120.toInt - 1) * 120 < h4Hi.toInt) :
    let fLo := S48 - c6 + f120 - (1 : Int64)
    let fHi := S48 - f6 + c120 + (1 : Int64)
    let shLo := if (0 : Int64) ≤ h then mul48Floor h fLo - (1 : Int64) else mul48Floor h fHi - (1 : Int64)
    let shHi := if (0 : Int64) ≤ h then mul48Ceil h fHi + (1 : Int64) else mul48Ceil h fLo + (1 : Int64)
    let sh : Iv48 := ⟨max (-S48) shLo, min S48 shHi⟩
    mem (Real.sin ((h.toInt : ℝ) / S48R)) sh ∧ -(2 ^ 50 : Int) ≤ sh.lo.toInt ∧ sh.hi.toInt ≤ 2 ^ 50 := by
  intro fLo fHi shLo shHi sh
  obtain ⟨hfLoI, hfHiI, hfLo_bnd, hfHi_bnd⟩ :=
    sinCosSmall_fLoHi_int hh2Lo_bnd hh2Hi_bnd hh4Lo_bnd hh4Hi_bnd hc6 hf6 hf120 hc120
  set t : ℝ := (h.toInt : ℝ) / S48R
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  have hS1 : (S48.toInt : ℝ) / S48R = 1 := by rw [hS48I]; unfold S48R; norm_num
  have hnegS1 : ((-S48).toInt : ℝ) / S48R = -1 := by
    rw [int64_toInt_neg (by rw [hS48I]; decide), hS48I]; unfold S48R; norm_num
  have hf_sinc : (fLo.toInt : ℝ) / S48R ≤ sincReal t ∧ sincReal t ≤ (fHi.toInt : ℝ) / S48R := by
    have hsinc_lo : 1 - t ^ 2 / 6 + t ^ 4 / 120 - 1 / S48R ≤ sincReal t := by
      have ht6 : t ^ 6 / 5040 ≤ 1 / S48R := by
        have h1 : |t| ^ 6 ≤ ((13 : ℝ) / 1000) ^ 6 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 6
        have h2 : |t| ^ 6 = t ^ 6 := by rw [show (6 : Nat) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
        have h3 : ((13 : ℝ) / 1000) ^ 6 / 5040 ≤ 1 / S48R := by unfold S48R; norm_num
        linarith only [h1, h2, h3]
      by_cases ht0 : t = 0
      · rw [ht0]; simp [sincReal]; positivity
      · unfold sincReal; simp only [ht0, ↓reduceIte]
        rcases lt_or_gt_of_ne ht0 with hneg | hpos
        · have hnt : 0 < -t := by linarith only [hneg]
          have h7 := sin_ge_deg7 hnt.le; rw [Real.sin_neg] at h7
          have hmul : (1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040) * (-t) =
              (-t) - (-t) ^ 3 / 6 + (-t) ^ 5 / 120 - (-t) ^ 7 / 5040 := by ring
          have hdiv0 : 1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 ≤ (-Real.sin t) / (-t) :=
            (le_div_iff₀ hnt).mpr (by linarith only [h7, hmul])
          rw [neg_div_neg_eq] at hdiv0; linarith only [hdiv0, ht6]
        · have h7 := sin_ge_deg7 hpos.le
          have hmul : (1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040) * t =
              t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 := by ring
          have hdiv0 : 1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 ≤ Real.sin t / t :=
            (le_div_iff₀ hpos).mpr (by linarith only [h7, hmul])
          linarith only [hdiv0, ht6]
    have hsinc_hi : sincReal t ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 := by
      by_cases ht0 : t = 0
      · rw [ht0]; simp [sincReal]
      · unfold sincReal; simp only [ht0, ↓reduceIte]
        have ht6_nn : 0 ≤ t ^ 6 := by positivity
        have ht8 : t ^ 8 / 362880 ≤ t ^ 6 / 5040 := by linarith only [ht8_le_t6, ht6_nn]
        rcases lt_or_gt_of_ne ht0 with hneg | hpos
        · have hnt : 0 < -t := by linarith only [hneg]
          have h9 := sin_le_deg9 hnt.le; rw [Real.sin_neg] at h9
          have h1 : (-t) ^ 7 / 5040 - (-t) ^ 9 / 362880 = (t ^ 6 / 5040 - t ^ 8 / 362880) * (-t) := by ring
          have h2 : 0 ≤ (t ^ 6 / 5040 - t ^ 8 / 362880) * (-t) := mul_nonneg (by linarith only [ht8]) hnt.le
          have hmul : (1 - t ^ 2 / 6 + t ^ 4 / 120) * (-t) = (-t) - (-t) ^ 3 / 6 + (-t) ^ 5 / 120 := by ring
          have hdiv0 : (-Real.sin t) / (-t) ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 :=
            (div_le_iff₀ hnt).mpr (by linarith only [h9, h1, h2, hmul])
          rwa [neg_div_neg_eq] at hdiv0
        · have h9 := sin_le_deg9 hpos.le
          have h1 : t ^ 7 / 5040 - t ^ 9 / 362880 = (t ^ 6 / 5040 - t ^ 8 / 362880) * t := by ring
          have h2 : 0 ≤ (t ^ 6 / 5040 - t ^ 8 / 362880) * t := mul_nonneg (by linarith only [ht8]) hpos.le
          have hmul : (1 - t ^ 2 / 6 + t ^ 4 / 120) * t = t - t ^ 3 / 6 + t ^ 5 / 120 := by ring
          exact (div_le_iff₀ hpos).mpr (by linarith only [h9, h1, h2, hmul])
    constructor
    · rw [hfLoI]; push_cast
      have hc6I : (h2Hi.toInt : ℝ) ≤ (c6.toInt : ℝ) * 6 := by exact_mod_cast hc6.1
      have hf120I : (f120.toInt : ℝ) * 120 ≤ (h4Lo.toInt : ℝ) := by exact_mod_cast hf120.1
      have hc6R := div_div_le_of_mul_le (by norm_num : (0 : ℝ) < 6) hc6I
      have hf120R := le_div_div_of_mul_le (by norm_num : (0 : ℝ) < 120) hf120I
      have hdiv : ((S48.toInt : ℝ) - (c6.toInt : ℝ) + (f120.toInt : ℝ) - 1) / S48R =
          (S48.toInt : ℝ) / S48R - (c6.toInt : ℝ) / S48R + (f120.toInt : ℝ) / S48R - 1 / S48R := by ring
      rw [hdiv, hS1]; linarith only [hsinc_lo, ht2_hi, hc6R, ht4_lo, hf120R]
    · rw [hfHiI]; push_cast
      have hf6I : (f6.toInt : ℝ) * 6 ≤ (h2Lo.toInt : ℝ) := by exact_mod_cast hf6.1
      have hc120I : (h4Hi.toInt : ℝ) ≤ (c120.toInt : ℝ) * 120 := by exact_mod_cast hc120.1
      have hf6R := le_div_div_of_mul_le (by norm_num : (0 : ℝ) < 6) hf6I
      have hc120R := div_div_le_of_mul_le (by norm_num : (0 : ℝ) < 120) hc120I
      have hdiv : ((S48.toInt : ℝ) - (f6.toInt : ℝ) + (c120.toInt : ℝ) + 1) / S48R =
          (S48.toInt : ℝ) / S48R - (f6.toInt : ℝ) / S48R + (c120.toInt : ℝ) / S48R + 1 / S48R := by ring
      rw [hdiv, hS1]; linarith only [hsinc_hi, ht2_lo, hf6R, ht4_hi, hc120R, div_pos one_pos hS]
  have hsin_eq : Real.sin t = t * sincReal t := by rw [sin_eq_sincReal_mul, mul_comm]
  have hsh_c : sh.Contains (Real.sin t) := by
    change ((max (-S48) shLo).toInt : ℝ) / S48R ≤ Real.sin t ∧
      Real.sin t ≤ ((min S48 shHi).toInt : ℝ) / S48R
    constructor
    · by_cases hm : -S48 ≤ shLo
      · rw [int64_max_eq_right hm]
        change ((if (0 : Int64) ≤ h then mul48Floor h fLo - (1 : Int64) else mul48Floor h fHi - (1 : Int64)).toInt : ℝ) / S48R ≤ Real.sin t
        by_cases hh0 : (0 : Int64) ≤ h
        · simp only [hh0, ↓reduceIte]
          exact sinCosSmall_mul_fl ⟨hh1, hh2⟩ hfLo_bnd (hsin_eq ▸ mul_le_mul_of_nonneg_left hf_sinc.1 (div_nonneg (by exact_mod_cast int64_nonneg hh0) hS.le))
        · simp only [hh0, ↓reduceIte]
          exact sinCosSmall_mul_fl ⟨hh1, hh2⟩ hfHi_bnd (hsin_eq ▸ mul_le_mul_of_nonpos_left hf_sinc.2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (int64_not_nonneg hh0).le) hS.le))
      · rw [int64_max_eq_left (int64_le_of_not_ge hm), hnegS1]; exact Real.neg_one_le_sin t
    · by_cases hm : S48 ≤ shHi
      · rw [int64_min_eq_left hm, hS1]; exact Real.sin_le_one t
      · rw [int64_min_eq_right (int64_le_of_not_ge hm)]
        change Real.sin t ≤ ((if (0 : Int64) ≤ h then mul48Ceil h fHi + (1 : Int64) else mul48Ceil h fLo + (1 : Int64)).toInt : ℝ) / S48R
        by_cases hh0 : (0 : Int64) ≤ h
        · simp only [hh0, ↓reduceIte]
          exact sinCosSmall_mul_cl ⟨hh1, hh2⟩ hfHi_bnd (hsin_eq ▸ mul_le_mul_of_nonneg_left hf_sinc.2 (div_nonneg (by exact_mod_cast int64_nonneg hh0) hS.le))
        · simp only [hh0, ↓reduceIte]
          exact sinCosSmall_mul_cl ⟨hh1, hh2⟩ hfLo_bnd (hsin_eq ▸ mul_le_mul_of_nonpos_left hf_sinc.1 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (int64_not_nonneg hh0).le) hS.le))
  exact unit_iv_mem_bounds (Int64.le_iff_toInt_le.mp (int64_le_max_left _ _))
    (Int64.le_iff_toInt_le.mp (int64_min_le_left _ _)) hsh_c

private theorem sinCosSmallSin_mem {h : Int64}
    (hh1 : -trigStep48.toInt ≤ h.toInt) (hh2 : h.toInt ≤ trigStep48.toInt) :
    let h2Lo := mul48Floor h h
    let h2Hi := mul48Ceil h h
    let h4Lo := mul48Floor h2Lo h2Lo
    let h4Hi := mul48Ceil h2Hi h2Hi
    let fLo := S48 - cdivPos64 h2Hi 6 + fdivPos64 h4Lo 120 - (1 : Int64)
    let fHi := S48 - fdivPos64 h2Lo 6 + cdivPos64 h4Hi 120 + (1 : Int64)
    let shLo := if (0 : Int64) ≤ h then mul48Floor h fLo - (1 : Int64) else mul48Floor h fHi - (1 : Int64)
    let shHi := if (0 : Int64) ≤ h then mul48Ceil h fHi + (1 : Int64) else mul48Ceil h fLo + (1 : Int64)
    let sh : Iv48 := ⟨max (-S48) shLo, min S48 shHi⟩
    mem (Real.sin ((h.toInt : ℝ) / S48R)) sh ∧ -(2 ^ 50 : Int) ≤ sh.lo.toInt ∧ sh.hi.toInt ≤ 2 ^ 50 := by
  intro h2Lo h2Hi h4Lo h4Hi fLo fHi shLo shHi sh
  obtain ⟨ht_abs, ht8_le_t6, hh2Lo_b0, hh2Hi_b0, hh4Lo_b0, hh4Hi_b0, ht2_lo0, ht2_hi0, ht4_lo0, ht4_hi0⟩ :=
    sinCosSmallPow_spec hh1 hh2
  have hh2Lo_b : 0 ≤ h2Lo.toInt ∧ h2Lo.toInt ≤ 2 ^ 36 := hh2Lo_b0
  have hh2Hi_b : 0 ≤ h2Hi.toInt ∧ h2Hi.toInt ≤ 2 ^ 36 := hh2Hi_b0
  have hh4Lo_b : 0 ≤ h4Lo.toInt ∧ h4Lo.toInt ≤ 2 ^ 25 := hh4Lo_b0
  have hh4Hi_b : 0 ≤ h4Hi.toInt ∧ h4Hi.toInt ≤ 2 ^ 25 := hh4Hi_b0
  have hc6 := cdivPos64_spec (a := h2Hi) (d := 6) ⟨by omega, by omega⟩ (by decide)
  have hf6 := fdivPos64_spec (a := h2Lo) (d := 6) ⟨by omega, by omega⟩ (by decide)
  have hf120 := fdivPos64_spec (a := h4Lo) (d := 120) ⟨by omega, by omega⟩ (by decide)
  have hc120 := cdivPos64_spec (a := h4Hi) (d := 120) ⟨by omega, by omega⟩ (by decide)
  exact sinCosSmallSin_aux hh1 hh2 ht_abs ht8_le_t6 hh2Lo_b hh2Hi_b hh4Lo_b hh4Hi_b
    ht2_lo0 ht2_hi0 ht4_lo0 ht4_hi0 ⟨hc6.1, hc6.2.1⟩ ⟨hf6.1, hf6.2.1⟩ ⟨hf120.1, hf120.2.1⟩ ⟨hc120.1, hc120.2.1⟩

private theorem sinCosCombine_mem {sk ck ch sh : Iv48} {xk t : ℝ}
    (hsk : mem (Real.sin xk) sk) (hck : mem (Real.cos xk) ck)
    (hch : mem (Real.cos t) ch) (hsh : mem (Real.sin t) sh)
    (hsk_b : -(2 ^ 50 : Int) ≤ sk.lo.toInt ∧ sk.hi.toInt ≤ 2 ^ 50)
    (hck_b : -(2 ^ 50 : Int) ≤ ck.lo.toInt ∧ ck.hi.toInt ≤ 2 ^ 50)
    (hch_b : -(2 ^ 50 : Int) ≤ ch.lo.toInt ∧ ch.hi.toInt ≤ 2 ^ 50)
    (hsh_b : -(2 ^ 50 : Int) ≤ sh.lo.toInt ∧ sh.hi.toInt ≤ 2 ^ 50) :
    let sRes := add (mul sk ch) (mul ck sh)
    let cRes := sub (mul ck ch) (mul sk sh)
    SinCosMem (xk + t) (⟨max (-S48) sRes.lo, min S48 sRes.hi⟩, ⟨max (-S48) cRes.lo, min S48 cRes.hi⟩) := by
  intro sRes cRes
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  have hm1 := mul_small_valid hsk.1 hch.1 hsk_b hch_b
  have hm2 := mul_small_valid hck.1 hsh.1 hck_b hsh_b
  have hm3 := mul_small_valid hck.1 hch.1 hck_b hch_b
  have hm4 := mul_small_valid hsk.1 hsh.1 hsk_b hsh_b
  have hadd_v : ∀ (u v : Iv48), u.isValid = true → v.isValid = true →
      -(2 ^ 54 : Int) ≤ u.lo.toInt ∧ u.hi.toInt ≤ 2 ^ 54 →
      -(2 ^ 54 : Int) ≤ v.lo.toInt ∧ v.hi.toInt ≤ 2 ^ 54 → (add u v).isValid = true := by
    intro u v hvu hvv hub hvb
    have hub' := isValid_bounds hvu; have hvb' := isValid_bounds hvv
    unfold add mkChecked; simp only [hvu, hvv, Bool.and_self, ↓reduceIte]
    have hc : (NEG_LIM48 ≤ u.lo + v.lo && u.lo + v.lo ≤ u.hi + v.hi && u.hi + v.hi ≤ LIM48) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq]
      rw [int64_toInt_add (by omega) (by omega), int64_toInt_add (by omega) (by omega)]; omega
    simp only [hc, ↓reduceIte]; rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]
    rw [int64_toInt_add (by omega) (by omega), int64_toInt_add (by omega) (by omega)]; omega
  have hsub_v : ∀ (u v : Iv48), u.isValid = true → v.isValid = true →
      -(2 ^ 54 : Int) ≤ u.lo.toInt ∧ u.hi.toInt ≤ 2 ^ 54 →
      -(2 ^ 54 : Int) ≤ v.lo.toInt ∧ v.hi.toInt ≤ 2 ^ 54 → (sub u v).isValid = true := by
    intro u v hvu hvv hub hvb
    have hub' := isValid_bounds hvu; have hvb' := isValid_bounds hvv
    unfold sub mkChecked; simp only [hvu, hvv, Bool.and_self, ↓reduceIte]
    have hc : (NEG_LIM48 ≤ u.lo - v.hi && u.lo - v.hi ≤ u.hi - v.lo && u.hi - v.lo ≤ LIM48) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq]
      rw [int64_toInt_sub (by omega) (by omega), int64_toInt_sub (by omega) (by omega)]; omega
    simp only [hc, ↓reduceIte]; rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]
    rw [int64_toInt_sub (by omega) (by omega), int64_toInt_sub (by omega) (by omega)]; omega
  have hsRes_c : sRes.Contains (Real.sin (xk + t)) := by
    rw [Real.sin_add]
    exact add_encloses (mul_encloses (Encloses.of_mem hsk) (Encloses.of_mem hch))
      (mul_encloses (Encloses.of_mem hck) (Encloses.of_mem hsh)) (hadd_v _ _ hm1.1 hm2.1 hm1.2 hm2.2)
  have hcRes_c : cRes.Contains (Real.cos (xk + t)) := by
    rw [Real.cos_add]
    exact sub_encloses (mul_encloses (Encloses.of_mem hck) (Encloses.of_mem hch))
      (mul_encloses (Encloses.of_mem hsk) (Encloses.of_mem hsh)) (hsub_v _ _ hm3.1 hm4.1 hm3.2 hm4.2)
  have hS1 : (S48.toInt : ℝ) / S48R = 1 := by rw [hS48I]; unfold S48R; norm_num
  have hclamp_mem : ∀ (u : Iv48) (y : ℝ), u.Contains y → -1 ≤ y → y ≤ 1 →
      mem y ⟨max (-S48) u.lo, min S48 u.hi⟩ := by
    intro u y hu hy1 hy2
    have hc : (⟨max (-S48) u.lo, min S48 u.hi⟩ : Iv48).Contains y := by
      unfold Contains; dsimp only; constructor
      · by_cases hm : -S48 ≤ u.lo
        · rw [int64_max_eq_right hm]; exact hu.1
        · rw [int64_max_eq_left (int64_le_of_not_ge hm), int64_toInt_neg (by omega), hS48I]
          rw [show ((-281474976710656 : Int) : ℝ) / S48R = -1 by unfold S48R; norm_num]; exact hy1
      · by_cases hm : S48 ≤ u.hi
        · rw [int64_min_eq_left hm, hS1]; exact hy2
        · rw [int64_min_eq_right (int64_le_of_not_ge hm)]; exact hu.2
    exact (unit_iv_mem_bounds (Int64.le_iff_toInt_le.mp (int64_le_max_left _ _))
      (Int64.le_iff_toInt_le.mp (int64_min_le_left _ _)) hc).1
  exact ⟨hclamp_mem sRes _ hsRes_c (Real.neg_one_le_sin _) (Real.sin_le_one _),
         hclamp_mem cRes _ hcRes_c (Real.neg_one_le_cos _) (Real.cos_le_one _)⟩

private theorem neg_isValid_of_isValid {a : Iv48} (hv : a.isValid = true) : (neg a).isValid = true := by
  have hb := isValid_bounds hv
  unfold neg; simp only [hv, ↓reduceIte]
  rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only
  rw [int64_toInt_neg (by omega), int64_toInt_neg (by omega)]
  omega

private theorem sinCosPtPos_h_toInt {r : Int64} {k : Nat}
    (hr : -(2 ^ 60 : Int) ≤ r.toInt ∧ r.toInt ≤ 2 ^ 60) (hk : k < 514) :
    (r - Int64.ofInt (Int.ofNat k) * trigStep48).toInt = r.toInt - Int.ofNat k * trigStep48.toInt := by
  have hts := trigStep48_toInt_eq
  have hko : Int.ofNat k = (k : Int) := rfl
  have hkI : (Int64.ofInt (Int.ofNat k)).toInt = (k : Int) :=
    int64_toInt_ofInt (by rw [hko]; omega) (by rw [hko]; omega)
  have hkts : (Int64.ofInt (Int.ofNat k) * trigStep48).toInt = (k : Int) * trigStep48.toInt := by
    rw [int64_toInt_mul (by rw [hkI, hts]; omega) (by rw [hkI, hts]; omega), hkI]
  rw [int64_toInt_sub (by rw [hkts, hts]; omega) (by rw [hkts, hts]; omega), hkts, hko]

private theorem sinCosPtPosStep_mem {r : Int64} {k : Nat} {sk ck : Iv48}
    (hr : -(2 ^ 60 : Int) ≤ r.toInt ∧ r.toInt ≤ 2 ^ 60) (hk_lt : k < 514)
    (htab : mem (Real.sin (((Int.ofNat k * trigStep48.toInt : Int) : ℝ) / S48R)) sk ∧
            mem (Real.cos (((Int.ofNat k * trigStep48.toInt : Int) : ℝ) / S48R)) ck ∧
            -(2 ^ 50 : Int) ≤ sk.lo.toInt ∧ sk.hi.toInt ≤ 2 ^ 50 ∧
            -(2 ^ 50 : Int) ≤ ck.lo.toInt ∧ ck.hi.toInt ≤ 2 ^ 50) :
    SinCosMem ((r.toInt : ℝ) / S48R) (sinCosPtPosStep r k sk ck) := by
  unfold sinCosPtPosStep
  extract_lets h h2Lo h2Hi h4Lo h4Hi chLo chHi ch fLo fHi shLo shHi sh
  have hhI : h.toInt = r.toInt - Int.ofNat k * trigStep48.toInt := sinCosPtPos_h_toInt hr hk_lt
  by_cases h0 : (h == (0 : Int64)) = true
  · simp only [h0, ↓reduceIte]
    have h0' : h.toInt = 0 := by rw [beq_iff_eq.mp h0]; rfl
    have hr_eq : r.toInt = Int.ofNat k * trigStep48.toInt := by linarith only [h0', hhI]
    rw [hr_eq]; exact ⟨htab.1, htab.2.1⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hst : (-trigStep48 ≤ h && h ≤ trigStep48) = true
    · simp only [hst, ↓reduceIte]
      rcases Bool.and_eq_true_iff.mp hst with ⟨hst1, hst2⟩
      have hh1 : -trigStep48.toInt ≤ h.toInt := by
        have := Int64.le_iff_toInt_le.mp (of_decide_eq_true hst1)
        rwa [int64_toInt_neg (by rw [trigStep48_toInt_eq]; decide)] at this
      have hh2 : h.toInt ≤ trigStep48.toInt := Int64.le_iff_toInt_le.mp (of_decide_eq_true hst2)
      have hch : mem (Real.cos ((h.toInt : ℝ) / S48R)) ch ∧ -(2 ^ 50 : Int) ≤ ch.lo.toInt ∧ ch.hi.toInt ≤ 2 ^ 50 :=
        sinCosSmallCos_mem hh1 hh2
      have hsh : mem (Real.sin ((h.toInt : ℝ) / S48R)) sh ∧ -(2 ^ 50 : Int) ≤ sh.lo.toInt ∧ sh.hi.toInt ≤ 2 ^ 50 :=
        sinCosSmallSin_mem hh1 hh2
      have hsplit : (r.toInt : ℝ) / S48R = ((Int.ofNat k * trigStep48.toInt : Int) : ℝ) / S48R + (h.toInt : ℝ) / S48R := by
        rw [hhI]; push_cast; ring
      rw [hsplit]
      exact sinCosCombine_mem htab.1 htab.2.1 hch.1 hsh.1
        ⟨htab.2.2.1, htab.2.2.2.1⟩ ⟨htab.2.2.2.2.1, htab.2.2.2.2.2⟩ hch.2 hsh.2
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(ofFixedIv_sinPtRaw_mem r.toInt).1, (ofFixedIv_cosPtRaw_mem r.toInt).1⟩

theorem sinCosPtPos_mem {r : Int64} (hr : -(2 ^ 60 : Int) ≤ r.toInt ∧ r.toInt ≤ 2 ^ 60) :
    mem (Real.sin ((r.toInt : ℝ) / S48R)) (sinCosPtPos r).1 ∧
    mem (Real.cos ((r.toInt : ℝ) / S48R)) (sinCosPtPos r).2 := by
  change SinCosMem ((r.toInt : ℝ) / S48R) (sinCosPtPos r)
  unfold sinCosPtPos; dsimp only
  split_ifs with hk
  · exact sinCosPtPosStep_mem hr (by rw [trigTab48_size_eq] at hk; exact hk) (trigTab48_sound _ hk)
  · exact ⟨(ofFixedIv_sinPtRaw_mem r.toInt).1, (ofFixedIv_cosPtRaw_mem r.toInt).1⟩

private def SinCosInBound (p : Iv48 × Iv48) : Prop :=
  -(2 ^ 50 : Int) ≤ p.1.lo.toInt ∧ p.1.hi.toInt ≤ 2 ^ 50 ∧
  -(2 ^ 50 : Int) ≤ p.2.lo.toInt ∧ p.2.hi.toInt ≤ 2 ^ 50

private theorem sinCosPtPosStep_bounds (r : Int64) (k : Nat) (sk ck : Iv48)
    (htab : -(2 ^ 50 : Int) ≤ sk.lo.toInt ∧ sk.hi.toInt ≤ 2 ^ 50 ∧
            -(2 ^ 50 : Int) ≤ ck.lo.toInt ∧ ck.hi.toInt ≤ 2 ^ 50) :
    SinCosInBound (sinCosPtPosStep r k sk ck) := by
  unfold sinCosPtPosStep
  extract_lets h
  by_cases h0 : (h == (0 : Int64)) = true
  · simp only [h0, ↓reduceIte]; exact htab
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hst : (-trigStep48 ≤ h && h ≤ trigStep48) = true
    · simp only [hst, ↓reduceIte]
      have hlo : -(2 ^ 50 : Int) ≤ (-S48).toInt := by decide
      have hhi : S48.toInt ≤ 2 ^ 50 := by decide
      exact ⟨hlo.trans (Int64.le_iff_toInt_le.mp (int64_le_max_left _ _)),
             (Int64.le_iff_toInt_le.mp (int64_min_le_left _ _)).trans hhi,
             hlo.trans (Int64.le_iff_toInt_le.mp (int64_le_max_left _ _)),
             (Int64.le_iff_toInt_le.mp (int64_min_le_left _ _)).trans hhi⟩
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(ofFixedIv_sinPtRaw_mem r.toInt).2.1, (ofFixedIv_sinPtRaw_mem r.toInt).2.2,
             (ofFixedIv_cosPtRaw_mem r.toInt).2.1, (ofFixedIv_cosPtRaw_mem r.toInt).2.2⟩

private theorem sinCosPtPos_bounds (r : Int64) :
    -(2 ^ 50 : Int) ≤ (sinCosPtPos r).1.lo.toInt ∧ (sinCosPtPos r).1.hi.toInt ≤ 2 ^ 50 ∧
    -(2 ^ 50 : Int) ≤ (sinCosPtPos r).2.lo.toInt ∧ (sinCosPtPos r).2.hi.toInt ≤ 2 ^ 50 := by
  change SinCosInBound (sinCosPtPos r)
  unfold sinCosPtPos; dsimp only
  split_ifs with hk
  · have ht := trigTab48_sound _ hk
    exact sinCosPtPosStep_bounds r _ _ _ ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩
  · exact ⟨(ofFixedIv_sinPtRaw_mem r.toInt).2.1, (ofFixedIv_sinPtRaw_mem r.toInt).2.2,
           (ofFixedIv_cosPtRaw_mem r.toInt).2.1, (ofFixedIv_cosPtRaw_mem r.toInt).2.2⟩

private theorem negSin48_mem {p : Iv48 × Iv48} {x : ℝ}
    (hp : mem (Real.sin (-x)) p.1 ∧ mem (Real.cos (-x)) p.2) :
    SinCosMem x (negSin48 p) := by
  rw [Real.sin_neg, Real.cos_neg] at hp
  have hneg_v := neg_isValid_of_isValid hp.1.1
  exact ⟨⟨hneg_v, ((neg_encloses (Encloses.of_mem hp.1)).of_eq (neg_neg _)) hneg_v⟩, hp.2⟩

private theorem negSin48_bounds {p : Iv48 × Iv48}
    (hvp : p.1.isValid = true)
    (hb : -(2 ^ 50 : Int) ≤ p.1.lo.toInt ∧ p.1.hi.toInt ≤ 2 ^ 50 ∧
          -(2 ^ 50 : Int) ≤ p.2.lo.toInt ∧ p.2.hi.toInt ≤ 2 ^ 50) :
    SinCosInBound (negSin48 p) := by
  have hvb := isValid_bounds hvp
  unfold SinCosInBound negSin48 neg; simp only [hvp, ↓reduceIte]
  rw [int64_toInt_neg (by omega), int64_toInt_neg (by omega)]
  exact ⟨by omega, by omega, hb.2.2.1, hb.2.2.2⟩

theorem sinCosPt_mem (r : Int64) :
    mem (Real.sin ((r.toInt : ℝ) / S48R)) (sinCosPt r).1 ∧
    mem (Real.cos ((r.toInt : ℝ) / S48R)) (sinCosPt r).2 := by
  change SinCosMem ((r.toInt : ℝ) / S48R) (sinCosPt r)
  unfold sinCosPt; extract_lets twoPiHi
  have h2pi : twoPiHi.toInt = 1768559438007112 := by
    rw [show twoPiHi = piHi48 + piHi48 from rfl,
      int64_toInt_add (by rw [piHi48_toInt_eq]; omega) (by rw [piHi48_toInt_eq]; omega), piHi48_toInt_eq]; rfl
  by_cases h1 : ((0 : Int64) ≤ r && r ≤ twoPiHi) = true
  · simp only [h1, ↓reduceIte]
    rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, hb⟩
    have hlo := Int64.le_iff_toInt_le.mp (of_decide_eq_true ha)
    have hhi := Int64.le_iff_toInt_le.mp (of_decide_eq_true hb)
    exact sinCosPtPos_mem (by change 0 ≤ r.toInt at hlo; omega)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (-twoPiHi ≤ r && r < (0 : Int64)) = true
    · simp only [h2, ↓reduceIte]
      rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hb⟩
      have hlo := Int64.le_iff_toInt_le.mp (of_decide_eq_true ha)
      have hhi := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hb)
      rw [int64_toInt_neg (by omega)] at hlo
      have hnr : (-r).toInt = -r.toInt := int64_toInt_neg (by change r.toInt < 0 at hhi; omega)
      have hp := sinCosPtPos_mem (r := -r) (by change r.toInt < 0 at hhi; omega)
      have harg : (((-r).toInt : ℝ) / S48R) = -((r.toInt : ℝ) / S48R) := by rw [hnr]; push_cast; rw [neg_div]
      rw [harg] at hp
      exact negSin48_mem hp
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(ofFixedIv_sinPtRaw_mem r.toInt).1, (ofFixedIv_cosPtRaw_mem r.toInt).1⟩

private theorem sinCosPt_bounds (r : Int64) :
    -(2 ^ 50 : Int) ≤ (sinCosPt r).1.lo.toInt ∧ (sinCosPt r).1.hi.toInt ≤ 2 ^ 50 ∧
    -(2 ^ 50 : Int) ≤ (sinCosPt r).2.lo.toInt ∧ (sinCosPt r).2.hi.toInt ≤ 2 ^ 50 := by
  change SinCosInBound (sinCosPt r)
  unfold sinCosPt; extract_lets twoPiHi
  by_cases h1 : ((0 : Int64) ≤ r && r ≤ twoPiHi) = true
  · simp only [h1, ↓reduceIte]; exact sinCosPtPos_bounds r
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (-twoPiHi ≤ r && r < (0 : Int64)) = true
    · simp only [h2, ↓reduceIte]
      have hvp : (sinCosPtPos (-r)).1.isValid = true := by
        have h2pi : twoPiHi.toInt = 1768559438007112 := by
          rw [show twoPiHi = piHi48 + piHi48 from rfl,
            int64_toInt_add (by rw [piHi48_toInt_eq]; omega) (by rw [piHi48_toInt_eq]; omega), piHi48_toInt_eq]; rfl
        rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hbl⟩
        have hlo := Int64.le_iff_toInt_le.mp (of_decide_eq_true ha); rw [int64_toInt_neg (by omega)] at hlo
        have hhi := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hbl)
        have hnr : (-r).toInt = -r.toInt := int64_toInt_neg (by change r.toInt < 0 at hhi; omega)
        exact (sinCosPtPos_mem (r := -r) (by change r.toInt < 0 at hhi; omega)).1.1
      exact negSin48_bounds hvp (sinCosPtPos_bounds (-r))
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(ofFixedIv_sinPtRaw_mem r.toInt).2.1, (ofFixedIv_sinPtRaw_mem r.toInt).2.2,
             (ofFixedIv_cosPtRaw_mem r.toInt).2.1, (ofFixedIv_cosPtRaw_mem r.toInt).2.2⟩

def sinCosIv (a : Iv48) : Iv48 × Iv48 :=
  let sevenS : Int64 := (7 : Int64) * S48
  if !a.isValid || a.lo < -sevenS || sevenS < a.hi then (⟨-S48, S48⟩, ⟨-S48, S48⟩)
  else if a.lo == a.hi then sinCosPt a.lo
  else if a.hi - a.lo ≤ (1024 : Int64) then
    let m := fdivPos64 (a.lo + a.hi) 2
    let rad := max (m - a.lo) (a.hi - m)
    let (sm, cm) := sinCosPt m
    (⟨max (-S48) (sm.lo - rad), min S48 (sm.hi + rad)⟩,
     ⟨max (-S48) (cm.lo - rad), min S48 (cm.hi + rad)⟩)
  else
    let (sa, ca) := sinCosPt a.lo
    let (sb, cb) := sinCosPt a.hi
    let sLo0 := min sa.lo sb.lo
    let sHi0 := max sa.hi sb.hi
    let threeHLo := halfPiLo48 + halfPiLo48 + halfPiLo48
    let threeHHi := halfPiHi48 + halfPiHi48 + halfPiHi48
    let sHitMax := (a.lo ≤ -threeHLo && -threeHHi ≤ a.hi) || (a.lo ≤ halfPiHi48 && halfPiLo48 ≤ a.hi)
    let sHitMin := (a.lo ≤ -halfPiLo48 && -halfPiHi48 ≤ a.hi) || (a.lo ≤ threeHHi && threeHLo ≤ a.hi)
    let sIv : Iv48 := ⟨max (-S48) (if sHitMin then -S48 else sLo0), min S48 (if sHitMax then S48 else sHi0)⟩
    let cLo0 := min ca.lo cb.lo
    let cHi0 := max ca.hi cb.hi
    let twoPiLo := piLo48 + piLo48
    let twoPiHi := piHi48 + piHi48
    let cHitMax := (a.lo ≤ -twoPiLo && -twoPiHi ≤ a.hi) || (a.lo ≤ (0 : Int64) && (0 : Int64) ≤ a.hi) ||
                   (a.lo ≤ twoPiHi && twoPiLo ≤ a.hi)
    let cHitMin := (a.lo ≤ -piLo48 && -piHi48 ≤ a.hi) || (a.lo ≤ piHi48 && piLo48 ≤ a.hi)
    let cIv : Iv48 := ⟨max (-S48) (if cHitMin then -S48 else cLo0), min S48 (if cHitMax then S48 else cHi0)⟩
    (sIv, cIv)

private theorem trig_range48_mem {lo hi : Int64} {sa sb ca cb : Iv48} {x : ℝ}
    (hlo7 : -(7 * S48.toInt) ≤ lo.toInt) (hhi7 : hi.toInt ≤ 7 * S48.toInt)
    (hx : (lo.toInt : ℝ) / S48R ≤ x ∧ x ≤ (hi.toInt : ℝ) / S48R)
    (hsa : sa.Contains (Real.sin ((lo.toInt : ℝ) / S48R)))
    (hsb : sb.Contains (Real.sin ((hi.toInt : ℝ) / S48R)))
    (hca : ca.Contains (Real.cos ((lo.toInt : ℝ) / S48R)))
    (hcb : cb.Contains (Real.cos ((hi.toInt : ℝ) / S48R))) :
    let threeHLo := halfPiLo48 + halfPiLo48 + halfPiLo48
    let threeHHi := halfPiHi48 + halfPiHi48 + halfPiHi48
    let sHitMax := (lo ≤ -threeHLo && -threeHHi ≤ hi) || (lo ≤ halfPiHi48 && halfPiLo48 ≤ hi)
    let sHitMin := (lo ≤ -halfPiLo48 && -halfPiHi48 ≤ hi) || (lo ≤ threeHHi && threeHLo ≤ hi)
    let twoPiLo := piLo48 + piLo48
    let twoPiHi := piHi48 + piHi48
    let cHitMax := (lo ≤ -twoPiLo && -twoPiHi ≤ hi) || (lo ≤ (0 : Int64) && (0 : Int64) ≤ hi) ||
                   (lo ≤ twoPiHi && twoPiLo ≤ hi)
    let cHitMin := (lo ≤ -piLo48 && -piHi48 ≤ hi) || (lo ≤ piHi48 && piLo48 ≤ hi)
    mem (Real.sin x) ⟨max (-S48) (if sHitMin then -S48 else min sa.lo sb.lo),
                      min S48 (if sHitMax then S48 else max sa.hi sb.hi)⟩ ∧
    mem (Real.cos x) ⟨max (-S48) (if cHitMin then -S48 else min ca.lo cb.lo),
                      min S48 (if cHitMax then S48 else max ca.hi cb.hi)⟩ := by
  intro threeHLo threeHHi sHitMax sHitMin twoPiLo twoPiHi cHitMax cHitMin
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  have h7lo : (-7 : ℝ) ≤ (lo.toInt : ℝ) / S48R := by
    rw [le_div_iff₀ hS]; have : (-7 : ℝ) * S48R = ((-(7 * S48.toInt) : Int) : ℝ) := by rw [hS48I]; unfold S48R; norm_num
    rw [this]; exact_mod_cast hlo7
  have h7hi : (hi.toInt : ℝ) / S48R ≤ 7 := by
    rw [div_le_iff₀ hS]; have : (7 : ℝ) * S48R = ((7 * S48.toInt : Int) : ℝ) := by rw [hS48I]; unfold S48R; norm_num
    rw [this]; exact_mod_cast hhi7
  have hsm := sin_mem_of_endpoints h7lo h7hi hx.1 hx.2
  have hcm := cos_mem_of_endpoints h7lo h7hi hx.1 hx.2
  have hp := pi48_bounds; have hhp := halfPi48_bounds
  have hpiLoI := piLo48_toInt_eq; have hpiHiI := piHi48_toInt_eq
  have hhpLoI := halfPiLo48_toInt_eq; have hhpHiI := halfPiHi48_toInt_eq
  have h3LoI : threeHLo.toInt = 3 * halfPiLo48.toInt := by
    have h1 := int64_toInt_add (a := halfPiLo48) (b := halfPiLo48) (by omega) (by omega)
    rw [show threeHLo = halfPiLo48 + halfPiLo48 + halfPiLo48 from rfl,
      int64_toInt_add (by rw [h1]; omega) (by rw [h1]; omega), h1]; omega
  have h3HiI : threeHHi.toInt = 3 * halfPiHi48.toInt := by
    have h1 := int64_toInt_add (a := halfPiHi48) (b := halfPiHi48) (by omega) (by omega)
    rw [show threeHHi = halfPiHi48 + halfPiHi48 + halfPiHi48 from rfl,
      int64_toInt_add (by rw [h1]; omega) (by rw [h1]; omega), h1]; omega
  have h2LoI : twoPiLo.toInt = 2 * piLo48.toInt := by
    rw [show twoPiLo = piLo48 + piLo48 from rfl, int64_toInt_add (by omega) (by omega)]; omega
  have h2HiI : twoPiHi.toInt = 2 * piHi48.toInt := by
    rw [show twoPiHi = piHi48 + piHi48 from rfl, int64_toInt_add (by omega) (by omega)]; omega
  have hle_of_div : ∀ (a b : Int64), (a.toInt : ℝ) / S48R ≤ (b.toInt : ℝ) / S48R → a ≤ b := fun a b h =>
    Int64.le_iff_toInt_le.mpr (by exact_mod_cast (div_le_div_iff_of_pos_right hS).mp h)
  have hmS : ((-S48).toInt : ℝ) / S48R = -1 := by rw [int64_toInt_neg (by omega), hS48I]; unfold S48R; norm_num
  have hpS : (S48.toInt : ℝ) / S48R = 1 := by rw [hS48I]; unfold S48R; norm_num
  have hcl_mem : ∀ (l h : Int64) (y : ℝ),
      (l.toInt : ℝ) / S48R ≤ y → y ≤ (h.toInt : ℝ) / S48R → -1 ≤ y → y ≤ 1 →
      mem y ⟨max (-S48) l, min S48 h⟩ := by
    intro l h y hyl hyh hy1 hy2
    have hc : (⟨max (-S48) l, min S48 h⟩ : Iv48).Contains y := by
      unfold Contains; dsimp only; constructor
      · by_cases hm : -S48 ≤ l
        · rw [int64_max_eq_right hm]; exact hyl
        · rw [int64_max_eq_left (int64_le_of_not_ge hm), hmS]; exact hy1
      · by_cases hm : S48 ≤ h
        · rw [int64_min_eq_left hm, hpS]; exact hy2
        · rw [int64_min_eq_right (int64_le_of_not_ge hm)]; exact hyh
    exact (unit_iv_mem_bounds (Int64.le_iff_toInt_le.mp (int64_le_max_left (-S48) l))
      (Int64.le_iff_toInt_le.mp (int64_min_le_left S48 h)) hc).1
  have hmin_le : ∀ (u v : Int64) (a b y : ℝ), (u.toInt : ℝ) / S48R ≤ a → (v.toInt : ℝ) / S48R ≤ b →
      min a b ≤ y → ((min u v).toInt : ℝ) / S48R ≤ y := by
    intro u v a b y hu hv hm
    by_cases hle : u ≤ v
    · rw [int64_min_eq_left hle]; exact (le_min hu ((div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp hle) hS.le).trans hv)).trans hm
    · rw [int64_min_eq_right (int64_le_of_not_ge hle)]
      have hvu : v ≤ u := int64_le_of_not_ge hle
      exact (le_min ((div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp hvu) hS.le).trans hu) hv).trans hm
  have hle_max : ∀ (u v : Int64) (a b y : ℝ), a ≤ (u.toInt : ℝ) / S48R → b ≤ (v.toInt : ℝ) / S48R →
      y ≤ max a b → y ≤ ((max u v).toInt : ℝ) / S48R := by
    intro u v a b y hu hv hm
    by_cases hle : u ≤ v
    · rw [int64_max_eq_right hle]
      exact hm.trans (max_le (hu.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp hle) hS.le)) hv)
    · rw [int64_max_eq_left (int64_le_of_not_ge hle)]
      have hvu : v ≤ u := int64_le_of_not_ge hle
      exact hm.trans (max_le hu (hv.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp hvu) hS.le)))
  constructor
  · refine hcl_mem _ _ _ ?_ ?_ (Real.neg_one_le_sin x) (Real.sin_le_one x)
    · rcases hsm.1 with h1 | ⟨hl, hr⟩ | ⟨hl, hr⟩
      · by_cases hs : sHitMin = true
        · simp only [hs, ↓reduceIte, hmS]; exact Real.neg_one_le_sin x
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hmin_le sa.lo sb.lo _ _ _ hsa.1 hsb.1 h1
      · have hs : sHitMin = true := by
          dsimp only [sHitMin]; rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (hle_of_div lo (-halfPiLo48) (by rw [int64_toInt_neg (by omega)]; push_cast; rw [neg_div]; linarith [hhp.1])),
                 decide_eq_true (hle_of_div (-halfPiHi48) hi (by rw [int64_toInt_neg (by omega)]; push_cast; rw [neg_div]; linarith [hhp.2]))⟩
        simp only [hs, ↓reduceIte, hmS]; exact Real.neg_one_le_sin x
      · have hs : sHitMin = true := by
          dsimp only [sHitMin]; rw [Bool.or_eq_true]; right; rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (hle_of_div lo threeHHi (by rw [h3HiI]; push_cast; linarith [hhp.2, show (3 * (halfPiHi48.toInt : ℝ)) / S48R = 3 * ((halfPiHi48.toInt : ℝ) / S48R) by ring])),
                 decide_eq_true (hle_of_div threeHLo hi (by rw [h3LoI]; push_cast; linarith [hhp.1, show (3 * (halfPiLo48.toInt : ℝ)) / S48R = 3 * ((halfPiLo48.toInt : ℝ) / S48R) by ring]))⟩
        simp only [hs, ↓reduceIte, hmS]; exact Real.neg_one_le_sin x
    · rcases hsm.2 with h1 | ⟨hl, hr⟩ | ⟨hl, hr⟩
      · by_cases hs : sHitMax = true
        · simp only [hs, ↓reduceIte, hpS]; exact Real.sin_le_one x
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hle_max sa.hi sb.hi _ _ _ hsa.2 hsb.2 h1
      · have hs : sHitMax = true := by
          dsimp only [sHitMax]; rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (hle_of_div lo (-threeHLo) (by rw [int64_toInt_neg (by omega), h3LoI]; push_cast; linarith [hhp.1, show (-(3 * (halfPiLo48.toInt : ℝ))) / S48R = -3 * ((halfPiLo48.toInt : ℝ) / S48R) by ring])),
                 decide_eq_true (hle_of_div (-threeHHi) hi (by rw [int64_toInt_neg (by omega), h3HiI]; push_cast; linarith [hhp.2, show (-(3 * (halfPiHi48.toInt : ℝ))) / S48R = -3 * ((halfPiHi48.toInt : ℝ) / S48R) by ring]))⟩
        simp only [hs, ↓reduceIte, hpS]; exact Real.sin_le_one x
      · have hs : sHitMax = true := by
          dsimp only [sHitMax]; rw [Bool.or_eq_true]; right; rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (hle_of_div lo halfPiHi48 (by linarith [hhp.2])),
                 decide_eq_true (hle_of_div halfPiLo48 hi (by linarith [hhp.1]))⟩
        simp only [hs, ↓reduceIte, hpS]; exact Real.sin_le_one x
  · refine hcl_mem _ _ _ ?_ ?_ (Real.neg_one_le_cos x) (Real.cos_le_one x)
    · rcases hcm.1 with h1 | ⟨hl, hr⟩ | ⟨hl, hr⟩
      · by_cases hc : cHitMin = true
        · simp only [hc, ↓reduceIte, hmS]; exact Real.neg_one_le_cos x
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hmin_le ca.lo cb.lo _ _ _ hca.1 hcb.1 h1
      · have hc : cHitMin = true := by
          dsimp only [cHitMin]; rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (hle_of_div lo (-piLo48) (by rw [int64_toInt_neg (by omega)]; push_cast; rw [neg_div]; linarith [hp.1])),
                 decide_eq_true (hle_of_div (-piHi48) hi (by rw [int64_toInt_neg (by omega)]; push_cast; rw [neg_div]; linarith [hp.2]))⟩
        simp only [hc, ↓reduceIte, hmS]; exact Real.neg_one_le_cos x
      · have hc : cHitMin = true := by
          dsimp only [cHitMin]; rw [Bool.or_eq_true]; right; rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (hle_of_div lo piHi48 (by linarith [hp.2])),
                 decide_eq_true (hle_of_div piLo48 hi (by linarith [hp.1]))⟩
        simp only [hc, ↓reduceIte, hmS]; exact Real.neg_one_le_cos x
    · rcases hcm.2 with h1 | ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
      · by_cases hc : cHitMax = true
        · simp only [hc, ↓reduceIte, hpS]; exact Real.cos_le_one x
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hle_max ca.hi cb.hi _ _ _ hca.2 hcb.2 h1
      · have hc : cHitMax = true := by
          dsimp only [cHitMax]; rw [Bool.or_eq_true]; left; rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (hle_of_div lo (-twoPiLo) (by rw [int64_toInt_neg (by omega), h2LoI]; push_cast; linarith [hp.1, show (-(2 * (piLo48.toInt : ℝ))) / S48R = -2 * ((piLo48.toInt : ℝ) / S48R) by ring])),
                 decide_eq_true (hle_of_div (-twoPiHi) hi (by rw [int64_toInt_neg (by omega), h2HiI]; push_cast; linarith [hp.2, show (-(2 * (piHi48.toInt : ℝ))) / S48R = -2 * ((piHi48.toInt : ℝ) / S48R) by ring]))⟩
        simp only [hc, ↓reduceIte, hpS]; exact Real.cos_le_one x
      · have hc : cHitMax = true := by
          dsimp only [cHitMax]; rw [Bool.or_eq_true]; left; rw [Bool.or_eq_true]; right; rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (hle_of_div lo 0 (by simpa using hl)),
                 decide_eq_true (hle_of_div 0 hi (by simpa using hr))⟩
        simp only [hc, ↓reduceIte, hpS]; exact Real.cos_le_one x
      · have hc : cHitMax = true := by
          dsimp only [cHitMax]; rw [Bool.or_eq_true]; right; rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (hle_of_div lo twoPiHi (by rw [h2HiI]; push_cast; linarith [hp.2, show (2 * (piHi48.toInt : ℝ)) / S48R = 2 * ((piHi48.toInt : ℝ) / S48R) by ring])),
                 decide_eq_true (hle_of_div twoPiLo hi (by rw [h2LoI]; push_cast; linarith [hp.1, show (2 * (piLo48.toInt : ℝ)) / S48R = 2 * ((piLo48.toInt : ℝ) / S48R) by ring]))⟩
        simp only [hc, ↓reduceIte, hpS]; exact Real.cos_le_one x

theorem sinCosIv_mem {a : Iv48} {x : ℝ} (hx : a.Encloses x) :
    mem (Real.sin x) (sinCosIv a).1 ∧ mem (Real.cos x) (sinCosIv a).2 := by
  change SinCosMem x (sinCosIv a)
  unfold sinCosIv; dsimp only
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  have h7S : ((7 : Int64) * S48).toInt = 7 * S48.toInt := by
    rw [int64_toInt_mul (by rw [hS48I]; change -(2 ^ 63 : Int) ≤ 7 * 281474976710656; omega)
        (by rw [hS48I]; change 7 * 281474976710656 < 2 ^ 63; omega)]; rfl
  have hmS : ((-S48).toInt : ℝ) / S48R = -1 := by rw [int64_toInt_neg (by omega), hS48I]; unfold S48R; norm_num
  have hpS : (S48.toInt : ℝ) / S48R = 1 := by rw [hS48I]; unfold S48R; norm_num
  have hwide : SinCosMem x (⟨-S48, S48⟩, ⟨-S48, S48⟩) := by
    have hv : (⟨-S48, S48⟩ : Iv48).isValid = true := by decide
    exact ⟨⟨hv, by unfold Contains; dsimp only; rw [hmS, hpS]; exact ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩⟩,
           ⟨hv, by unfold Contains; dsimp only; rw [hmS, hpS]; exact ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩⟩⟩
  by_cases hbad : (!a.isValid || a.lo < -((7 : Int64) * S48) || (7 : Int64) * S48 < a.hi) = true
  · simp only [hbad, ↓reduceIte]; exact hwide
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : (a.lo == a.hi) = true
    · simp only [heq, ↓reduceIte]
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hbad
      have hva : a.isValid = true := by cases h' : a.isValid <;> simp [h'] at hbad ⊢
      have hcx := hx hva
      have hlo_hi : a.lo = a.hi := beq_iff_eq.mp heq
      unfold Contains at hcx; rw [← hlo_hi] at hcx
      have hxeq : x = (a.lo.toInt : ℝ) / S48R := le_antisymm hcx.2 hcx.1
      rw [hxeq]; exact sinCosPt_mem a.lo
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlip : a.hi - a.lo ≤ (1024 : Int64)
      · simp only [hlip, ↓reduceIte]
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
          Int64.lt_iff_toInt_lt, not_lt] at hbad
        have hva : a.isValid = true := by cases h' : a.isValid <;> simp [h'] at hbad ⊢
        have hab := isValid_bounds hva; have hcx := hx hva
        have h7lo : -(7 * S48.toInt) ≤ a.lo.toInt := by
          have := hbad.1.2; rwa [int64_toInt_neg (by rw [h7S]; omega), h7S] at this
        have h7hi : a.hi.toInt ≤ 7 * S48.toInt := by have := hbad.2; rwa [h7S] at this
        have hsub : (a.hi - a.lo).toInt = a.hi.toInt - a.lo.toInt := int64_toInt_sub (by omega) (by omega)
        have hwid : a.hi.toInt - a.lo.toInt ≤ 1024 := by
          have := Int64.le_iff_toInt_le.mp hlip; rw [hsub] at this; exact this
        have hsum : (a.lo + a.hi).toInt = a.lo.toInt + a.hi.toInt := int64_toInt_add (by omega) (by omega)
        set m := fdivPos64 (a.lo + a.hi) 2
        have hmf := fdivPos64_spec (a := a.lo + a.hi) (d := 2) (by omega) (by decide)
        have h2U : ((2 : UInt64).toNat : Int) = 2 := by decide
        rw [hsum, h2U] at hmf
        change m.toInt * 2 ≤ a.lo.toInt + a.hi.toInt ∧ a.lo.toInt + a.hi.toInt < (m.toInt + 1) * 2 ∧ _ at hmf
        have hmlo : a.lo.toInt ≤ m.toInt ∧ m.toInt ≤ a.hi.toInt := by omega
        have hma1 : (m - a.lo).toInt = m.toInt - a.lo.toInt := int64_toInt_sub (by omega) (by omega)
        have hma2 : (a.hi - m).toInt = a.hi.toInt - m.toInt := int64_toInt_sub (by omega) (by omega)
        set rad := max (m - a.lo) (a.hi - m)
        have hradI : rad.toInt = max (m.toInt - a.lo.toInt) (a.hi.toInt - m.toInt) := by
          rw [int64_toInt_max, hma1, hma2]
        have hrad_bnd : 0 ≤ rad.toInt ∧ rad.toInt ≤ 1024 := by omega
        have hxm : |x - (m.toInt : ℝ) / S48R| ≤ (rad.toInt : ℝ) / S48R := by
          rw [abs_le, hradI, Int.cast_max, max_div_of_nonneg _ _ hS.le]
          push_cast; rw [sub_div, sub_div]
          constructor
          · have := le_max_left ((m.toInt : ℝ) / S48R - (a.lo.toInt : ℝ) / S48R) ((a.hi.toInt : ℝ) / S48R - (m.toInt : ℝ) / S48R)
            linarith [hcx.1]
          · have := le_max_right ((m.toInt : ℝ) / S48R - (a.lo.toInt : ℝ) / S48R) ((a.hi.toInt : ℝ) / S48R - (m.toInt : ℝ) / S48R)
            linarith [hcx.2]
        have hpm := sinCosPt_mem m; have hpb := sinCosPt_bounds m
        rcases hsc : sinCosPt m with ⟨sm, cm⟩
        rw [hsc] at hpm hpb; dsimp only at hpm hpb ⊢
        have hmk_lip : ∀ (u : Iv48) (y ym : ℝ), u.Contains ym → |y - ym| ≤ (rad.toInt : ℝ) / S48R →
            -(2 ^ 50 : Int) ≤ u.lo.toInt ∧ u.hi.toInt ≤ 2 ^ 50 → -1 ≤ y → y ≤ 1 →
            mem y ⟨max (-S48) (u.lo - rad), min S48 (u.hi + rad)⟩ := by
          intro u y ym hu hdiff hub hy1 hy2
          have huord : u.lo.toInt ≤ u.hi.toInt := by
            exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (hu.1.trans hu.2)
          have hloI : (u.lo - rad).toInt = u.lo.toInt - rad.toInt := int64_toInt_sub (by omega) (by omega)
          have hhiI : (u.hi + rad).toInt = u.hi.toInt + rad.toInt := int64_toInt_add (by omega) (by omega)
          have hc : (⟨max (-S48) (u.lo - rad), min S48 (u.hi + rad)⟩ : Iv48).Contains y := by
            unfold Contains; dsimp only; constructor
            · by_cases hm : -S48 ≤ u.lo - rad
              · rw [int64_max_eq_right hm, hloI]; push_cast; rw [sub_div]; linarith [hu.1, (abs_le.mp hdiff).1]
              · rw [int64_max_eq_left (int64_le_of_not_ge hm), hmS]; exact hy1
            · by_cases hm : S48 ≤ u.hi + rad
              · rw [int64_min_eq_left hm, hpS]; exact hy2
              · rw [int64_min_eq_right (int64_le_of_not_ge hm), hhiI]; push_cast; rw [add_div]; linarith [hu.2, (abs_le.mp hdiff).2]
          exact (unit_iv_mem_bounds (Int64.le_iff_toInt_le.mp (int64_le_max_left (-S48) (u.lo - rad)))
            (Int64.le_iff_toInt_le.mp (int64_min_le_left S48 (u.hi + rad))) hc).1
        exact ⟨hmk_lip sm _ _ hpm.1.2 ((Real.abs_sin_sub_sin_le x _).trans hxm) ⟨hpb.1, hpb.2.1⟩ (Real.neg_one_le_sin x) (Real.sin_le_one x),
               hmk_lip cm _ _ hpm.2.2 ((Real.abs_cos_sub_cos_le x _).trans hxm) ⟨hpb.2.2.1, hpb.2.2.2⟩ (Real.neg_one_le_cos x) (Real.cos_le_one x)⟩
      · simp only [hlip, ↓reduceIte]
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
          Int64.lt_iff_toInt_lt, not_lt] at hbad
        have hva : a.isValid = true := by cases h' : a.isValid <;> simp [h'] at hbad ⊢
        have h7lo : -(7 * S48.toInt) ≤ a.lo.toInt := by
          have := hbad.1.2; rwa [int64_toInt_neg (by rw [h7S]; omega), h7S] at this
        have h7hi : a.hi.toInt ≤ 7 * S48.toInt := by have := hbad.2; rwa [h7S] at this
        have hpm_lo := sinCosPt_mem a.lo; have hpm_hi := sinCosPt_mem a.hi
        rcases hsc1 : sinCosPt a.lo with ⟨sa, ca⟩
        rcases hsc2 : sinCosPt a.hi with ⟨sb, cb⟩
        rw [hsc1] at hpm_lo; rw [hsc2] at hpm_hi; dsimp only at hpm_lo hpm_hi ⊢
        exact trig_range48_mem h7lo h7hi (hx hva) hpm_lo.1.2 hpm_hi.1.2 hpm_lo.2.2 hpm_hi.2.2

/-- Compute `(sin a, cos a, sin(2a), cos(2a))` with ONLY 2 `sinCosPt` calls.
    Uses `threeS = 7 * (S48 >>> 1) = 3.5 * 2^48` so `2a ∈ [-7, 7] ⊂ (-5π/2, 5π/2)`. -/
def sinCosWithDoubleIv (a : Iv48) : Iv48 × Iv48 × Iv48 × Iv48 :=
  let threeS : Int64 := (7 : Int64) * (S48 >>> (1 : Int64))
  if !a.isValid || a.lo < -threeS || threeS < a.hi then
    let (s1, c1) := sinCosIv a
    let (s2, c2) := sinCosIv (scale2 a)
    (s1, c1, s2, c2)
  else
    let (sa, ca) := sinCosPt a.lo
    let (sb, cb) := if a.lo == a.hi then (sa, ca) else sinCosPt a.hi
    let threeHLo := halfPiLo48 + halfPiLo48 + halfPiLo48
    let threeHHi := halfPiHi48 + halfPiHi48 + halfPiHi48
    let twoPiLo := piLo48 + piLo48
    let twoPiHi := piHi48 + piHi48
    let s1 : Iv48 :=
      if a.lo == a.hi then sa
      else
        let sHitMax := (a.lo ≤ -threeHLo && -threeHHi ≤ a.hi) || (a.lo ≤ halfPiHi48 && halfPiLo48 ≤ a.hi)
        let sHitMin := (a.lo ≤ -halfPiLo48 && -halfPiHi48 ≤ a.hi) || (a.lo ≤ threeHHi && threeHLo ≤ a.hi)
        ⟨max (-S48) (if sHitMin then -S48 else min sa.lo sb.lo),
         min S48 (if sHitMax then S48 else max sa.hi sb.hi)⟩
    let c1 : Iv48 :=
      if a.lo == a.hi then ca
      else
        let cHitMax := (a.lo ≤ -twoPiLo && -twoPiHi ≤ a.hi) || (a.lo ≤ (0 : Int64) && (0 : Int64) ≤ a.hi) ||
                       (a.lo ≤ twoPiHi && twoPiLo ≤ a.hi)
        let cHitMin := (a.lo ≤ -piLo48 && -piHi48 ≤ a.hi) || (a.lo ≤ piHi48 && piLo48 ≤ a.hi)
        ⟨max (-S48) (if cHitMin then -S48 else min ca.lo cb.lo),
         min S48 (if cHitMax then S48 else max ca.hi cb.hi)⟩
    let s2a := scale2 (mul sa ca)
    let c2a := sub (scale2 (sq ca)) one
    let (s2b, c2b) := if a.lo == a.hi then (s2a, c2a) else (scale2 (mul sb cb), sub (scale2 (sq cb)) one)
    let dLo := a.lo + a.lo
    let dHi := a.hi + a.hi
    let s2 : Iv48 :=
      if a.lo == a.hi then ⟨max (-S48) s2a.lo, min S48 s2a.hi⟩
      else
        let sHitMax := (dLo ≤ -threeHLo && -threeHHi ≤ dHi) || (dLo ≤ halfPiHi48 && halfPiLo48 ≤ dHi)
        let sHitMin := (dLo ≤ -halfPiLo48 && -halfPiHi48 ≤ dHi) || (dLo ≤ threeHHi && threeHLo ≤ dHi)
        ⟨max (-S48) (if sHitMin then -S48 else min s2a.lo s2b.lo),
         min S48 (if sHitMax then S48 else max s2a.hi s2b.hi)⟩
    let c2 : Iv48 :=
      if a.lo == a.hi then ⟨max (-S48) c2a.lo, min S48 c2a.hi⟩
      else
        let cHitMax := (dLo ≤ -twoPiLo && -twoPiHi ≤ dHi) || (dLo ≤ (0 : Int64) && (0 : Int64) ≤ dHi) ||
                       (dLo ≤ twoPiHi && twoPiLo ≤ dHi)
        let cHitMin := (dLo ≤ -piLo48 && -piHi48 ≤ dHi) || (dLo ≤ piHi48 && piLo48 ≤ dHi)
        ⟨max (-S48) (if cHitMin then -S48 else min c2a.lo c2b.lo),
         min S48 (if cHitMax then S48 else max c2a.hi c2b.hi)⟩
    (s1, c1, s2, c2)

private theorem sq_small_valid {a : Iv48} (hv : a.isValid = true)
    (hb : -(2 ^ 50 : Int) ≤ a.lo.toInt ∧ a.hi.toInt ≤ 2 ^ 50) :
    (sq a).isValid = true ∧ -(2 ^ 54 : Int) ≤ (sq a).lo.toInt ∧ (sq a).hi.toInt ≤ 2 ^ 54 := by
  have hcb := isValid_bounds hv
  have hmk : ∀ (lo hi : Int64), -(2 ^ 53 : Int) ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ 2 ^ 53 →
      (mkChecked lo hi).isValid = true ∧ -(2 ^ 54 : Int) ≤ (mkChecked lo hi).lo.toInt ∧ (mkChecked lo hi).hi.toInt ≤ 2 ^ 54 := by
    intro lo hi h
    have hc : (NEG_LIM48 ≤ lo && lo ≤ hi && hi ≤ LIM48) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; omega
    unfold mkChecked; simp only [hc, ↓reduceIte]
    exact ⟨by rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only; omega, by omega, by omega⟩
  unfold sq; simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (0 : Int64) ≤ a.lo
  · simp only [h1, ↓reduceIte]
    have hfl_ok := mul48Floor_no_overflow (a := a.lo) (b := a.lo) (by omega) (by omega)
    have hcl_ok := mul48Ceil_no_overflow (a := a.hi) (b := a.hi) (by omega) (by omega)
    have hnot : (mul48Floor a.lo a.lo == OVERFLOW48 || mul48Ceil a.hi a.hi == OVERFLOW48) = false := by
      rw [Bool.or_eq_false_iff]; exact ⟨beq_false_of_ne hfl_ok, beq_false_of_ne hcl_ok⟩
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    have hf := mul48Floor_spec (a := a.lo) (b := a.lo) (by omega) (by omega) hfl_ok
    have hc := mul48Ceil_spec (a := a.hi) (b := a.hi) (by omega) (by omega) hcl_ok
    have h1' := int64_nonneg h1
    have hp1 : 0 ≤ a.lo.toInt * a.lo.toInt := mul_self_nonneg _
    have hp2 : a.lo.toInt * a.lo.toInt ≤ a.hi.toInt * a.hi.toInt :=
      mul_le_mul hcb.2.1 hcb.2.1 h1' (h1'.trans hcb.2.1)
    have hp3 : a.hi.toInt * a.hi.toInt ≤ (2 ^ 50 : Int) * (2 ^ 50 : Int) :=
      (int_sq_le_of_abs_le (by omega) (by omega)).2
    exact hmk _ _ ⟨by omega, by omega, by omega⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a.hi ≤ (0 : Int64)
    · simp only [h2, ↓reduceIte]
      have hfl_ok := mul48Floor_no_overflow (a := a.hi) (b := a.hi) (by omega) (by omega)
      have hcl_ok := mul48Ceil_no_overflow (a := a.lo) (b := a.lo) (by omega) (by omega)
      have hnot : (mul48Floor a.hi a.hi == OVERFLOW48 || mul48Ceil a.lo a.lo == OVERFLOW48) = false := by
        rw [Bool.or_eq_false_iff]; exact ⟨beq_false_of_ne hfl_ok, beq_false_of_ne hcl_ok⟩
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      have hf := mul48Floor_spec (a := a.hi) (b := a.hi) (by omega) (by omega) hfl_ok
      have hc := mul48Ceil_spec (a := a.lo) (b := a.lo) (by omega) (by omega) hcl_ok
      have h2' := int64_nonpos h2
      have hp1 : 0 ≤ a.hi.toInt * a.hi.toInt := mul_self_nonneg _
      have hp2 : a.hi.toInt * a.hi.toInt ≤ a.lo.toInt * a.lo.toInt := by
        have hneg : (-a.hi.toInt) * (-a.hi.toInt) ≤ (-a.lo.toInt) * (-a.lo.toInt) :=
          mul_le_mul (by omega) (by omega) (by omega) (by omega)
        linarith
      have hp3 : a.lo.toInt * a.lo.toInt ≤ (2 ^ 50 : Int) * (2 ^ 50 : Int) :=
        (int_sq_le_of_abs_le (by omega) (by omega)).2
      exact hmk _ _ ⟨by omega, by omega, by omega⟩
    · simp only [h2, ↓reduceIte]
      have hna : ((0 : Int64) - a.lo).toInt = -a.lo.toInt := by
        rw [int64_toInt_sub (by rw [int64_toInt_zero]; omega) (by rw [int64_toInt_zero]; omega), int64_toInt_zero]; omega
      set m := max ((0 : Int64) - a.lo) a.hi
      have hm_b : -(2 ^ 50 : Int) ≤ m.toInt ∧ m.toInt ≤ 2 ^ 50 := by
        rw [show m.toInt = max (-a.lo.toInt) a.hi.toInt by rw [int64_toInt_max, hna]]; omega
      have hcl_ok := mul48Ceil_no_overflow (a := m) (b := m) (by omega) (by omega)
      have hnot : (mul48Ceil m m == OVERFLOW48) = false := beq_false_of_ne hcl_ok
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      have hc := mul48Ceil_spec (a := m) (b := m) (by omega) (by omega) hcl_ok
      have hp1 : 0 ≤ m.toInt * m.toInt := mul_self_nonneg _
      have hp3 : m.toInt * m.toInt ≤ (2 ^ 50 : Int) * (2 ^ 50 : Int) :=
        (int_sq_le_of_abs_le (by omega) (by omega)).2
      exact hmk 0 _ ⟨by rw [int64_toInt_zero]; omega, by rw [int64_toInt_zero]; omega, by omega⟩

private theorem dbl_trig_valid (r : Int64) :
    (scale2 (mul (sinCosPt r).1 (sinCosPt r).2)).Contains (Real.sin (2 * ((r.toInt : ℝ) / S48R))) ∧
    (sub (scale2 (sq (sinCosPt r).2)) one).Contains (Real.cos (2 * ((r.toInt : ℝ) / S48R))) := by
  have hpm := sinCosPt_mem r; have hpb := sinCosPt_bounds r
  have hm := mul_small_valid hpm.1.1 hpm.2.1 ⟨hpb.1, hpb.2.1⟩ ⟨hpb.2.2.1, hpb.2.2.2⟩
  have hS48I := S48_toInt_eq
  have hsc_v : (scale2 (mul (sinCosPt r).1 (sinCosPt r).2)).isValid = true := by
    have hmb := isValid_bounds hm.1
    unfold scale2 mkChecked; simp only [hm.1, ↓reduceIte]
    have hc : (NEG_LIM48 ≤ (mul (sinCosPt r).1 (sinCosPt r).2).lo + (mul (sinCosPt r).1 (sinCosPt r).2).lo &&
        (mul (sinCosPt r).1 (sinCosPt r).2).lo + (mul (sinCosPt r).1 (sinCosPt r).2).lo ≤
        (mul (sinCosPt r).1 (sinCosPt r).2).hi + (mul (sinCosPt r).1 (sinCosPt r).2).hi &&
        (mul (sinCosPt r).1 (sinCosPt r).2).hi + (mul (sinCosPt r).1 (sinCosPt r).2).hi ≤ LIM48) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq]
      rw [int64_toInt_add (by omega) (by omega), int64_toInt_add (by omega) (by omega)]; omega
    simp only [hc, ↓reduceIte]; rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]
    rw [int64_toInt_add (by omega) (by omega), int64_toInt_add (by omega) (by omega)]; omega
  have hsq_v := sq_small_valid hpm.2.1 ⟨hpb.2.2.1, hpb.2.2.2⟩
  have hs2_v : (scale2 (sq (sinCosPt r).2)).isValid = true ∧
      -(2 ^ 55 : Int) ≤ (scale2 (sq (sinCosPt r).2)).lo.toInt ∧
      (scale2 (sq (sinCosPt r).2)).hi.toInt ≤ 2 ^ 55 := by
    have hsqb := isValid_bounds hsq_v.1
    unfold scale2 mkChecked; simp only [hsq_v.1, ↓reduceIte]
    have hc : (NEG_LIM48 ≤ (sq (sinCosPt r).2).lo + (sq (sinCosPt r).2).lo &&
        (sq (sinCosPt r).2).lo + (sq (sinCosPt r).2).lo ≤ (sq (sinCosPt r).2).hi + (sq (sinCosPt r).2).hi &&
        (sq (sinCosPt r).2).hi + (sq (sinCosPt r).2).hi ≤ LIM48) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq]
      rw [int64_toInt_add (by omega) (by omega), int64_toInt_add (by omega) (by omega)]; omega
    simp only [hc, ↓reduceIte]
    rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only
    rw [int64_toInt_add (by omega) (by omega), int64_toInt_add (by omega) (by omega)]; omega
  have hc2_v : (sub (scale2 (sq (sinCosPt r).2)) one).isValid = true := by
    have hs2b := isValid_bounds hs2_v.1
    unfold sub; simp only [hs2_v.1, one_mem.1, Bool.and_self, ↓reduceIte]
    change (mkChecked ((scale2 (sq (sinCosPt r).2)).lo - S48) ((scale2 (sq (sinCosPt r).2)).hi - S48)).isValid = true
    unfold mkChecked
    have hc : (NEG_LIM48 ≤ (scale2 (sq (sinCosPt r).2)).lo - S48 &&
        (scale2 (sq (sinCosPt r).2)).lo - S48 ≤ (scale2 (sq (sinCosPt r).2)).hi - S48 &&
        (scale2 (sq (sinCosPt r).2)).hi - S48 ≤ LIM48) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq]
      rw [int64_toInt_sub (by omega) (by omega), int64_toInt_sub (by omega) (by omega)]; omega
    simp only [hc, ↓reduceIte]; rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only
    rw [int64_toInt_sub (by omega) (by omega), int64_toInt_sub (by omega) (by omega)]; omega
  constructor
  · exact ((scale2_encloses (mul_encloses (Encloses.of_mem hpm.1) (Encloses.of_mem hpm.2))).of_eq
      (by rw [Real.sin_two_mul]; ring)) hsc_v
  · exact ((sub_encloses (scale2_encloses (sq_encloses (Encloses.of_mem hpm.2))) one_encloses).of_eq
      (Real.cos_two_mul _).symm) hc2_v

private def SinCosDblMem (x : ℝ) (r : Iv48 × Iv48 × Iv48 × Iv48) : Prop :=
  mem (Real.sin x) r.1 ∧ mem (Real.cos x) r.2.1 ∧
  mem (Real.sin (2 * x)) r.2.2.1 ∧ mem (Real.cos (2 * x)) r.2.2.2

private theorem sinCosWithDouble_inner_mem {a : Iv48} {sa ca sb cb : Iv48} {x : ℝ}
    (hlo3 : -(985162418487296 : Int) ≤ a.lo.toInt) (hhi3 : a.hi.toInt ≤ 985162418487296)
    (hord : a.lo.toInt ≤ a.hi.toInt) (hcx : a.Contains x)
    (hpm_lo : mem (Real.sin ((a.lo.toInt : ℝ) / S48R)) sa ∧ mem (Real.cos ((a.lo.toInt : ℝ) / S48R)) ca)
    (hd_lo : (scale2 (mul sa ca)).Contains (Real.sin (2 * ((a.lo.toInt : ℝ) / S48R))) ∧
             (sub (scale2 (sq ca)) one).Contains (Real.cos (2 * ((a.lo.toInt : ℝ) / S48R))))
    (hpm_hi : a.lo ≠ a.hi → mem (Real.sin ((a.hi.toInt : ℝ) / S48R)) sb ∧ mem (Real.cos ((a.hi.toInt : ℝ) / S48R)) cb)
    (hd_hi : a.lo ≠ a.hi →
             (scale2 (mul sb cb)).Contains (Real.sin (2 * ((a.hi.toInt : ℝ) / S48R))) ∧
             (sub (scale2 (sq cb)) one).Contains (Real.cos (2 * ((a.hi.toInt : ℝ) / S48R)))) :
    let threeHLo := halfPiLo48 + halfPiLo48 + halfPiLo48
    let threeHHi := halfPiHi48 + halfPiHi48 + halfPiHi48
    let twoPiLo := piLo48 + piLo48
    let twoPiHi := piHi48 + piHi48
    let s1 : Iv48 :=
      if a.lo == a.hi then sa
      else
        let sHitMax := (a.lo ≤ -threeHLo && -threeHHi ≤ a.hi) || (a.lo ≤ halfPiHi48 && halfPiLo48 ≤ a.hi)
        let sHitMin := (a.lo ≤ -halfPiLo48 && -halfPiHi48 ≤ a.hi) || (a.lo ≤ threeHHi && threeHLo ≤ a.hi)
        ⟨max (-S48) (if sHitMin then -S48 else min sa.lo sb.lo),
         min S48 (if sHitMax then S48 else max sa.hi sb.hi)⟩
    let c1 : Iv48 :=
      if a.lo == a.hi then ca
      else
        let cHitMax := (a.lo ≤ -twoPiLo && -twoPiHi ≤ a.hi) || (a.lo ≤ (0 : Int64) && (0 : Int64) ≤ a.hi) ||
                       (a.lo ≤ twoPiHi && twoPiLo ≤ a.hi)
        let cHitMin := (a.lo ≤ -piLo48 && -piHi48 ≤ a.hi) || (a.lo ≤ piHi48 && piLo48 ≤ a.hi)
        ⟨max (-S48) (if cHitMin then -S48 else min ca.lo cb.lo),
         min S48 (if cHitMax then S48 else max ca.hi cb.hi)⟩
    let s2a := scale2 (mul sa ca)
    let c2a := sub (scale2 (sq ca)) one
    let (s2b, c2b) := if a.lo == a.hi then (s2a, c2a) else (scale2 (mul sb cb), sub (scale2 (sq cb)) one)
    let dLo := a.lo + a.lo
    let dHi := a.hi + a.hi
    let s2 : Iv48 :=
      if a.lo == a.hi then ⟨max (-S48) s2a.lo, min S48 s2a.hi⟩
      else
        let sHitMax := (dLo ≤ -threeHLo && -threeHHi ≤ dHi) || (dLo ≤ halfPiHi48 && halfPiLo48 ≤ dHi)
        let sHitMin := (dLo ≤ -halfPiLo48 && -halfPiHi48 ≤ dHi) || (dLo ≤ threeHHi && threeHLo ≤ dHi)
        ⟨max (-S48) (if sHitMin then -S48 else min s2a.lo s2b.lo),
         min S48 (if sHitMax then S48 else max s2a.hi s2b.hi)⟩
    let c2 : Iv48 :=
      if a.lo == a.hi then ⟨max (-S48) c2a.lo, min S48 c2a.hi⟩
      else
        let cHitMax := (dLo ≤ -twoPiLo && -twoPiHi ≤ dHi) || (dLo ≤ (0 : Int64) && (0 : Int64) ≤ dHi) ||
                       (dLo ≤ twoPiHi && twoPiLo ≤ dHi)
        let cHitMin := (dLo ≤ -piLo48 && -piHi48 ≤ dHi) || (dLo ≤ piHi48 && piLo48 ≤ dHi)
        ⟨max (-S48) (if cHitMin then -S48 else min c2a.lo c2b.lo),
         min S48 (if cHitMax then S48 else max c2a.hi c2b.hi)⟩
    SinCosDblMem x (s1, c1, s2, c2) := by
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  have h2a_lo : (a.lo + a.lo).toInt = 2 * a.lo.toInt := by
    rw [int64_toInt_add (by omega) (by omega)]; omega
  have h2a_hi : (a.hi + a.hi).toInt = 2 * a.hi.toInt := by
    rw [int64_toInt_add (by omega) (by omega)]; omega
  have hclamp_mem : ∀ (u : Iv48) (y : ℝ), u.Contains y → -1 ≤ y → y ≤ 1 →
      mem y ⟨max (-S48) u.lo, min S48 u.hi⟩ := by
    intro u y hu hy1 hy2
    have hmS : ((-S48).toInt : ℝ) / S48R = -1 := by rw [int64_toInt_neg (by omega), hS48I]; unfold S48R; norm_num
    have hpS : (S48.toInt : ℝ) / S48R = 1 := by rw [hS48I]; unfold S48R; norm_num
    have hc : (⟨max (-S48) u.lo, min S48 u.hi⟩ : Iv48).Contains y := by
      unfold Contains; dsimp only; constructor
      · by_cases hm : -S48 ≤ u.lo
        · rw [int64_max_eq_right hm]; exact hu.1
        · rw [int64_max_eq_left (int64_le_of_not_ge hm), hmS]; exact hy1
      · by_cases hm : S48 ≤ u.hi
        · rw [int64_min_eq_left hm, hpS]; exact hy2
        · rw [int64_min_eq_right (int64_le_of_not_ge hm)]; exact hu.2
    exact (unit_iv_mem_bounds (Int64.le_iff_toInt_le.mp (int64_le_max_left (-S48) u.lo))
      (Int64.le_iff_toInt_le.mp (int64_min_le_left S48 u.hi)) hc).1
  dsimp only
  by_cases heq : (a.lo == a.hi) = true
  · simp only [heq, ↓reduceIte]
    have hlo_hi : a.lo = a.hi := beq_iff_eq.mp heq
    unfold Contains at hcx; rw [← hlo_hi] at hcx
    have hxeq : x = (a.lo.toInt : ℝ) / S48R := le_antisymm hcx.2 hcx.1
    rw [hxeq]
    exact ⟨hpm_lo.1, hpm_lo.2, hclamp_mem _ _ hd_lo.1 (Real.neg_one_le_sin _) (Real.sin_le_one _),
           hclamp_mem _ _ hd_lo.2 (Real.neg_one_le_cos _) (Real.cos_le_one _)⟩
  · have hne : a.lo ≠ a.hi := fun h => heq (beq_iff_eq.mpr h)
    have hpm_h := hpm_hi hne; have hd_h := hd_hi hne
    simp only [heq, Bool.false_eq_true, ↓reduceIte]
    have h1 := trig_range48_mem (lo := a.lo) (hi := a.hi) (by omega) (by omega) hcx
      hpm_lo.1.2 hpm_h.1.2 hpm_lo.2.2 hpm_h.2.2
    have h2x : ((a.lo + a.lo).toInt : ℝ) / S48R ≤ 2 * x ∧ 2 * x ≤ ((a.hi + a.hi).toInt : ℝ) / S48R := by
      rw [h2a_lo, h2a_hi]; push_cast
      constructor <;> [linarith [hcx.1, show 2 * (a.lo.toInt : ℝ) / S48R = 2 * ((a.lo.toInt : ℝ) / S48R) by ring];
                       linarith [hcx.2, show 2 * (a.hi.toInt : ℝ) / S48R = 2 * ((a.hi.toInt : ℝ) / S48R) by ring]]
    have hlo2R : ((a.lo + a.lo).toInt : ℝ) / S48R = 2 * ((a.lo.toInt : ℝ) / S48R) := by rw [h2a_lo]; push_cast; ring
    have hhi2R : ((a.hi + a.hi).toInt : ℝ) / S48R = 2 * ((a.hi.toInt : ℝ) / S48R) := by rw [h2a_hi]; push_cast; ring
    have hd_lo1 : (scale2 (mul sa ca)).Contains (Real.sin (((a.lo + a.lo).toInt : ℝ) / S48R)) := by rw [hlo2R]; exact hd_lo.1
    have hd_hi1 : (scale2 (mul sb cb)).Contains (Real.sin (((a.hi + a.hi).toInt : ℝ) / S48R)) := by rw [hhi2R]; exact hd_h.1
    have hd_lo2 : (sub (scale2 (sq ca)) one).Contains (Real.cos (((a.lo + a.lo).toInt : ℝ) / S48R)) := by rw [hlo2R]; exact hd_lo.2
    have hd_hi2 : (sub (scale2 (sq cb)) one).Contains (Real.cos (((a.hi + a.hi).toInt : ℝ) / S48R)) := by rw [hhi2R]; exact hd_h.2
    have h2 := trig_range48_mem (lo := a.lo + a.lo) (hi := a.hi + a.hi) (by omega) (by omega) h2x
      hd_lo1 hd_hi1 hd_lo2 hd_hi2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩

theorem sinCosWithDoubleIv_mem {a : Iv48} {x : ℝ} (hx : a.Encloses x) :
    let r := sinCosWithDoubleIv a
    mem (Real.sin x) r.1 ∧ mem (Real.cos x) r.2.1 ∧
    mem (Real.sin (2 * x)) r.2.2.1 ∧ mem (Real.cos (2 * x)) r.2.2.2 := by
  change SinCosDblMem x (sinCosWithDoubleIv a)
  unfold sinCosWithDoubleIv; dsimp only
  have h3S : ((7 : Int64) * (S48 >>> (1 : Int64))).toInt = 985162418487296 := by decide
  set threeS : Int64 := (7 : Int64) * (S48 >>> (1 : Int64))
  have h3S' : threeS.toInt = 985162418487296 := h3S
  by_cases hbad : (!a.isValid || a.lo < -threeS || threeS < a.hi) = true
  · simp only [hbad, ↓reduceIte]
    have h1 := sinCosIv_mem hx
    have h2 := sinCosIv_mem (scale2_encloses hx)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
      Int64.lt_iff_toInt_lt, not_lt] at hbad
    have hva : a.isValid = true := by cases h' : a.isValid <;> simp [h'] at hbad ⊢
    have hab := isValid_bounds hva
    have hlo3 : -(985162418487296 : Int) ≤ a.lo.toInt := by
      have := hbad.1.2; rwa [int64_toInt_neg (by rw [h3S']; omega), h3S'] at this
    have hhi3 : a.hi.toInt ≤ 985162418487296 := by have := hbad.2; rwa [h3S'] at this
    exact sinCosWithDouble_inner_mem hlo3 hhi3 hab.2.1 (hx hva) (sinCosPt_mem a.lo) (dbl_trig_valid a.lo)
      (fun hne => by
        have hbf : (a.lo == a.hi) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact sinCosPt_mem a.hi)
      (fun hne => by
        have hbf : (a.lo == a.hi) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact dbl_trig_valid a.hi)

@[inline] def sin (a : Iv48) : Iv48 := (sinCosIv a).1
@[inline] def cos (a : Iv48) : Iv48 := (sinCosIv a).2

theorem sin_mem {a : Iv48} {x : ℝ} (hx : a.Encloses x) : mem (Real.sin x) (sin a) := (sinCosIv_mem hx).1
theorem cos_mem {a : Iv48} {x : ℝ} (hx : a.Encloses x) : mem (Real.cos x) (cos a) := (sinCosIv_mem hx).2
theorem sin_encloses {a : Iv48} {x : ℝ} (hx : a.Encloses x) : (sin a).Encloses (Real.sin x) := Encloses.of_mem (sin_mem hx)
theorem cos_encloses {a : Iv48} {x : ℝ} (hx : a.Encloses x) : (cos a).Encloses (Real.cos x) := Encloses.of_mem (cos_mem hx)

/-! ### Exact 128-Bit Signed Product Comparison, `atan`, `acos`, `sinc` -/

@[inline] def leProd128 (a b c d : Int64) : Bool :=
  let negL := (a < (0 : Int64)) != (b < (0 : Int64))
  let negR := (c < (0 : Int64)) != (d < (0 : Int64))
  let pL := mul128U (absU64 a) (absU64 b)
  let pR := mul128U (absU64 c) (absU64 d)
  let zeroL := pL.1 == (0 : UInt64) && pL.2 == (0 : UInt64)
  let zeroR := pR.1 == (0 : UInt64) && pR.2 == (0 : UInt64)
  if zeroL && zeroR then true
  else if zeroL then !negR
  else if zeroR then negL
  else if negL && !negR then true
  else if !negL && negR then false
  else if !negL then le128U pL pR
  else le128U pR pL

theorem leProd128_sound {a b c d : Int64}
    (ha : -(2 ^ 63 : Int) < a.toInt) (hb : -(2 ^ 63 : Int) < b.toInt)
    (hc : -(2 ^ 63 : Int) < c.toInt) (hd : -(2 ^ 63 : Int) < d.toInt)
    (h : leProd128 a b c d = true) :
    a.toInt * b.toInt ≤ c.toInt * d.toInt := by
  unfold leProd128 at h; dsimp only at h
  have hpL := mul128U_spec (absU64 a) (absU64 b)
  have hpR := mul128U_spec (absU64 c) (absU64 d)
  rw [absU64_spec ha, absU64_spec hb] at hpL
  rw [absU64_spec hc, absU64_spec hd] at hpR
  set pL := mul128U (absU64 a) (absU64 b); set pR := mul128U (absU64 c) (absU64 d)
  have hL_abs : (val128U pL : Int) = |a.toInt * b.toInt| := by
    rw [hpL]; push_cast; rw [← abs_mul]
  have hR_abs : (val128U pR : Int) = |c.toInt * d.toInt| := by
    rw [hpR]; push_cast; rw [← abs_mul]
  have hz_iff : ∀ p : UInt64 × UInt64, (p.1 == (0 : UInt64) && p.2 == (0 : UInt64)) = true ↔ val128U p = 0 := by
    intro p; unfold val128U
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]; rfl
    · intro h0
      have h1 : p.1.toNat = 0 := by omega
      have h2 : p.2.toNat = 0 := by omega
      exact ⟨uint64_ext h1, uint64_ext h2⟩
  have hneg_sign : ∀ (u v : Int64),
      ((u < (0 : Int64)) != (v < (0 : Int64))) = true → u.toInt * v.toInt ≤ 0 := by
    intro u v hn
    simp only [bne_iff_ne, ne_eq, decide_eq_decide, Int64.lt_iff_toInt_lt] at hn
    change ¬(u.toInt < 0 ↔ v.toInt < 0) at hn
    by_cases h1 : u.toInt < 0 <;> by_cases h2 : v.toInt < 0
    · exact absurd ⟨fun _ => h2, fun _ => h1⟩ hn
    · exact mul_nonpos_of_nonpos_of_nonneg h1.le (le_of_not_gt h2)
    · exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h1) h2.le
    · exact absurd ⟨fun x => absurd x h1, fun x => absurd x h2⟩ hn
  have hpos_sign : ∀ (u v : Int64),
      ((u < (0 : Int64)) != (v < (0 : Int64))) = false → 0 ≤ u.toInt * v.toInt := by
    intro u v hn
    have hn' : ¬(((u < (0 : Int64)) != (v < (0 : Int64))) = true) := by simp [hn]
    simp only [bne_iff_ne, ne_eq, decide_eq_decide, Int64.lt_iff_toInt_lt, not_not] at hn'
    change u.toInt < 0 ↔ v.toInt < 0 at hn'
    by_cases h1 : u.toInt < 0
    · exact mul_nonneg_of_nonpos_of_nonpos h1.le (hn'.mp h1).le
    · exact mul_nonneg (le_of_not_gt h1) (le_of_not_gt (mt hn'.mpr h1))
  have hzL_eq : (pL.1 == (0 : UInt64) && pL.2 == (0 : UInt64)) = true → a.toInt * b.toInt = 0 :=
    fun hz => abs_eq_zero.mp (by rw [← hL_abs, (hz_iff pL).mp hz]; rfl)
  have hzR_eq : (pR.1 == (0 : UInt64) && pR.2 == (0 : UInt64)) = true → c.toInt * d.toInt = 0 :=
    fun hz => abs_eq_zero.mp (by rw [← hR_abs, (hz_iff pR).mp hz]; rfl)
  cases hzL : (pL.1 == (0 : UInt64) && pL.2 == (0 : UInt64)) <;>
  cases hzR : (pR.1 == (0 : UInt64) && pR.2 == (0 : UInt64)) <;>
  cases hnL : ((a < (0 : Int64)) != (b < (0 : Int64))) <;>
  cases hnR : ((c < (0 : Int64)) != (d < (0 : Int64))) <;>
  simp only [hzL, hzR, hnL, hnR, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at h
  · have hle : (val128U pL : Int) ≤ (val128U pR : Int) := by exact_mod_cast (le128U_iff pL pR).mp h
    rw [hL_abs, hR_abs, abs_of_nonneg (hpos_sign a b hnL), abs_of_nonneg (hpos_sign c d hnR)] at hle; exact hle
  · exact (hneg_sign a b hnL).trans (hpos_sign c d hnR)
  · have hle : (val128U pR : Int) ≤ (val128U pL : Int) := by exact_mod_cast (le128U_iff pR pL).mp h
    rw [hL_abs, hR_abs, abs_of_nonpos (hneg_sign a b hnL), abs_of_nonpos (hneg_sign c d hnR)] at hle; omega
  · rw [hzR_eq hzR]; exact hneg_sign a b hnL
  · rw [hzR_eq hzR]; exact hneg_sign a b hnL
  · rw [hzL_eq hzL]; exact hpos_sign c d hnR
  · rw [hzL_eq hzL]; exact hpos_sign c d hnR
  · rw [hzL_eq hzL, hzR_eq hzR]
  · rw [hzL_eq hzL, hzR_eq hzR]
  · rw [hzL_eq hzL, hzR_eq hzR]
  · rw [hzL_eq hzL, hzR_eq hzR]

def certAtanLo (y lo : Int64) : Bool :=
  lo == -halfPiHi48 ||
    (-halfPiLo48 ≤ lo && lo ≤ halfPiLo48 &&
      let (s, c) := sinCosPt lo
      (0 : Int64) < c.lo && leProd128 s.hi S48 y c.lo && leProd128 s.hi S48 y c.hi)

def certAtanHi (y hi : Int64) : Bool :=
  hi == halfPiHi48 ||
    (-halfPiLo48 ≤ hi && hi ≤ halfPiLo48 &&
      let (s, c) := sinCosPt hi
      (0 : Int64) < c.lo && leProd128 y c.lo s.lo S48 && leProd128 y c.hi s.lo S48)

def certAcosLo (y lo : Int64) : Bool :=
  lo == (0 : Int64) || ((0 : Int64) ≤ lo && lo ≤ piLo48 && y ≤ (sinCosPt lo).2.lo)

def certAcosHi (y hi : Int64) : Bool :=
  hi == piHi48 || ((0 : Int64) ≤ hi && hi ≤ piLo48 && (sinCosPt hi).2.hi ≤ y)

def bisect48 (certLo certHi : Int64 → Bool) : Nat → Int64 → Int64 → Int64 × Int64
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi =>
    if hi - lo ≤ (1 : Int64) then (lo, hi)
    else
      let m := fdivPos64 (lo + hi) 2
      if certLo m then bisect48 certLo certHi n m hi
      else if certHi m then bisect48 certLo certHi n lo m
      else (lo, hi)

def tryMargins48 (certLo certHi : Int64 → Bool) (est loDom hiDom : Int64) :
    List Int64 → Option (Int64 × Int64)
  | [] => none
  | m :: ms =>
    let lo := max loDom (est - m)
    let hi := min hiDom (est + m)
    if certLo lo && certHi hi then some (lo, hi)
    else tryMargins48 certLo certHi est loDom hiDom ms

def newtonAtanPos48 (u : Int64) : Nat → Int64 → Int64
  | 0, t => t
  | n + 1, t =>
    let tc := max (0 : Int64) (min halfPiLo48 t)
    let (sv, cv) := sinCosPt tc
    let sm := fdivPos64 (sv.lo + sv.hi) 2
    let cm := fdivPos64 (cv.lo + cv.hi) 2
    let uc := mul48Floor u cm
    let dt := mul48Floor (uc - sm) cm
    newtonAtanPos48 u n (max (0 : Int64) (min halfPiLo48 (tc + dt)))

def guessAtanNonneg48Raw (y : Int64) : Int64 :=
  if y ≤ S48 then
    let y2 := mul48Floor y y
    let den := S48 + fdivPos64 y2 3
    let init := match invPos48 den.toUInt64 with
      | some (id, _) => mul48Floor y id.toInt64
      | none => y
    newtonAtanPos48 y 3 init
  else
    match invPos48 y.toUInt64 with
    | some (uU, _) =>
      let u := uU.toInt64
      let u2 := mul48Floor u u
      let den := S48 + fdivPos64 u2 3
      let init := match invPos48 den.toUInt64 with
        | some (id, _) => mul48Floor u id.toInt64
        | none => u
      halfPiLo48 - newtonAtanPos48 u 3 init
    | none => halfPiLo48

def buildAtanTab48Aux : Nat → Nat → Array Int64 → Array Int64
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let y : Int64 := Int64.ofInt (Int.ofNat k) * ((1 : Int64) <<< (40 : Int64))
    let g := if k == 0 then (0 : Int64) else guessAtanNonneg48Raw y
    buildAtanTab48Aux rem (k + 1) (acc.push g)

def atanTab48 : Array Int64 :=
  buildAtanTab48Aux 257 0 (Array.emptyWithCapacity 257)

@[inline] def atanGuessUnit48 (u : Int64) : Int64 :=
  let idx := (u.toUInt64 >>> (40 : UInt64)).toNat
  if h1 : idx + 1 < atanTab48.size then
    let a0 := atanTab48[idx]
    let a1 := atanTab48[idx + 1]
    let frac := (u.toUInt64 &&& ((1 : UInt64) <<< (40 : UInt64) - (1 : UInt64))) >>> (20 : UInt64)
    let da := (a1 - a0).toUInt64
    let interp := a0 + ((da * frac) >>> (20 : UInt64)).toInt64
    newtonAtanPos48 u 1 interp
  else if h0 : idx < atanTab48.size then
    newtonAtanPos48 u 1 atanTab48[idx]
  else halfPiLo48

def guessAtanNonneg48 (y : Int64) : Int64 :=
  if y ≤ S48 then atanGuessUnit48 y
  else
    match invPos48 y.toUInt64 with
    | some (uU, _) => halfPiLo48 - atanGuessUnit48 uU.toInt64
    | none => halfPiLo48

def atanPt (y : Int64) : Iv48 :=
  if y == (0 : Int64) then zero
  else
    let est := if (0 : Int64) ≤ y then guessAtanNonneg48 y else -guessAtanNonneg48 (-y)
    let (lo, hi) := match tryMargins48 (certAtanLo y) (certAtanHi y) est (-halfPiHi48) halfPiHi48 [2048, 65536] with
      | some p => p
      | none => bisect48 (certAtanLo y) (certAtanHi y) 52 (-halfPiHi48) halfPiHi48
    if certAtanLo y lo && certAtanHi y hi then ⟨lo, hi⟩
    else ⟨-halfPiHi48, halfPiHi48⟩

def atan (a : Iv48) : Iv48 :=
  if !a.isValid then ⟨-halfPiHi48, halfPiHi48⟩
  else if a.lo == a.hi then atanPt a.lo
  else ⟨(atanPt a.lo).lo, (atanPt a.hi).hi⟩

def newtonAcos48 (y : Int64) : Nat → Int64 → Int64
  | 0, t => t
  | n + 1, t =>
    let tc := max (0 : Int64) (min piLo48 t)
    let (sv, cv) := sinCosPt tc
    let sm := fdivPos64 (sv.lo + sv.hi) 2
    let cm := fdivPos64 (cv.lo + cv.hi) 2
    if sm ≤ (64 : Int64) then tc
    else
      match invPos48 sm.toUInt64 with
      | some (invS, _) =>
        let dt := mul48Floor (cm - y) invS.toInt64
        newtonAcos48 y n (max (0 : Int64) (min piLo48 (tc + dt)))
      | none => tc

def acosPt (y : Int64) : Iv48 :=
  if S48 ≤ y then zero
  else if y ≤ -S48 then pi
  else if y == (0 : Int64) then halfPi
  else
    let init :=
      if y > (0 : Int64) && S48 - y < fdivPos64 S48 10 then
        match sqrtPos48 ((S48 - y).toUInt64 * (2 : UInt64)) with
        | some (d, _) => d.toInt64
        | none => halfPiLo48 - y
      else if y < (0 : Int64) && S48 + y < fdivPos64 S48 10 then
        match sqrtPos48 ((S48 + y).toUInt64 * (2 : UInt64)) with
        | some (d, _) => piLo48 - d.toInt64
        | none => halfPiLo48 - y
      else halfPiLo48 - y
    let est := newtonAcos48 y 3 init
    let (lo, hi) := match tryMargins48 (certAcosLo y) (certAcosHi y) est 0 piHi48 [2048, 65536] with
      | some p => p
      | none => bisect48 (certAcosLo y) (certAcosHi y) 52 0 piHi48
    if certAcosLo y lo && certAcosHi y hi then ⟨lo, hi⟩ else ⟨0, piHi48⟩

def acos (a : Iv48) : Option Iv48 :=
  if !a.isValid || a.lo < -S48 || S48 < a.hi then none
  else if a.lo == a.hi then some (acosPt a.lo)
  else some ⟨(acosPt a.hi).lo, (acosPt a.lo).hi⟩

theorem certAtanLo_sound {y lo : Int64} (hy : -(2 ^ 63 : Int) < y.toInt) (h : certAtanLo y lo = true) :
    -halfPiHi48.toInt ≤ lo.toInt ∧ lo.toInt ≤ halfPiHi48.toInt ∧
    (lo.toInt : ℝ) / S48R ≤ Real.arctan ((y.toInt : ℝ) / S48R) := by
  unfold certAtanLo at h
  have hhp := halfPi48_bounds; have hhpLoI := halfPiLo48_toInt_eq; have hhpHiI := halfPiHi48_toInt_eq
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · have heq := beq_iff_eq.mp h1; subst heq
    rw [int64_toInt_neg (by omega)]; push_cast; rw [neg_div]
    exact ⟨by omega, by omega, by linarith [Real.neg_pi_div_two_lt_arctan ((y.toInt : ℝ) / S48R)]⟩
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨h12, hrest⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hl1, hl2⟩
    have hl1' := Int64.le_iff_toInt_le.mp (of_decide_eq_true hl1)
    have hl2' := Int64.le_iff_toInt_le.mp (of_decide_eq_true hl2)
    rw [int64_toInt_neg (by omega)] at hl1'
    have hpm := sinCosPt_mem lo; have hpb := sinCosPt_bounds lo
    rcases hsc : sinCosPt lo with ⟨s, c⟩
    rw [hsc] at hrest hpm hpb; dsimp only at hrest hpm hpb
    simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt] at hrest
    rcases hrest with ⟨⟨hcp, hp1⟩, hp2⟩
    have hlo_bnd : -(Real.pi / 2) < (lo.toInt : ℝ) / S48R ∧ (lo.toInt : ℝ) / S48R < Real.pi / 2 := by
      have h1 : (halfPiLo48.toInt : ℝ) / S48R < Real.pi / 2 := by
        have hpi := piLo128_lt_pi; rw [S2_eq_pow128] at hpi; unfold piLo128 at hpi
        rw [hhpLoI]; unfold S48R; norm_num at hpi ⊢; linarith
      constructor
      · have : -((halfPiLo48.toInt : ℝ) / S48R) ≤ (lo.toInt : ℝ) / S48R := by
          rw [← neg_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hl1') hS.le
        linarith
      · exact (div_le_div_of_nonneg_right (by exact_mod_cast hl2') hS.le).trans_lt h1
    have hsb := isValid_bounds hpm.1.1; have hcb := isValid_bounds hpm.2.1
    have hcos_pos : 0 < Real.cos ((lo.toInt : ℝ) / S48R) := Real.cos_pos_of_mem_Ioo hlo_bnd
    have hq1 := leProd128_sound (by omega) (by omega) hy (by omega) hp1
    have hq2 := leProd128_sound (by omega) (by omega) hy (by omega) hp2
    have hsin_le : Real.sin ((lo.toInt : ℝ) / S48R) ≤ ((y.toInt : ℝ) / S48R) * Real.cos ((lo.toInt : ℝ) / S48R) := by
      have hS1 : (S48.toInt : ℝ) = S48R := by rw [hS48I]; unfold S48R; norm_num
      have h1 : (s.hi.toInt : ℝ) / S48R ≤ ((y.toInt : ℝ) / S48R) * ((c.lo.toInt : ℝ) / S48R) := by
        have : (s.hi.toInt : ℝ) * S48R ≤ (y.toInt : ℝ) * (c.lo.toInt : ℝ) := by rw [← hS1]; exact_mod_cast hq1
        rw [div_mul_div_comm, div_le_div_iff₀ hS (by positivity)]; nlinarith
      have h2 : (s.hi.toInt : ℝ) / S48R ≤ ((y.toInt : ℝ) / S48R) * ((c.hi.toInt : ℝ) / S48R) := by
        have : (s.hi.toInt : ℝ) * S48R ≤ (y.toInt : ℝ) * (c.hi.toInt : ℝ) := by rw [← hS1]; exact_mod_cast hq2
        rw [div_mul_div_comm, div_le_div_iff₀ hS (by positivity)]; nlinarith
      by_cases hy0 : 0 ≤ (y.toInt : ℝ) / S48R
      · exact hpm.1.2.2.trans (h1.trans (mul_le_mul_of_nonneg_left hpm.2.2.1 hy0))
      · exact hpm.1.2.2.trans (h2.trans (mul_le_mul_of_nonpos_left hpm.2.2.2 (le_of_not_ge hy0)))
    have htan : Real.tan ((lo.toInt : ℝ) / S48R) ≤ (y.toInt : ℝ) / S48R := by
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]; exact hsin_le
    refine ⟨by omega, by omega, ?_⟩
    have := Real.arctan_mono htan
    rwa [Real.arctan_tan hlo_bnd.1 hlo_bnd.2] at this

theorem certAtanHi_sound {y hi : Int64} (hy : -(2 ^ 63 : Int) < y.toInt) (h : certAtanHi y hi = true) :
    -halfPiHi48.toInt ≤ hi.toInt ∧ hi.toInt ≤ halfPiHi48.toInt ∧
    Real.arctan ((y.toInt : ℝ) / S48R) ≤ (hi.toInt : ℝ) / S48R := by
  unfold certAtanHi at h
  have hhp := halfPi48_bounds; have hhpLoI := halfPiLo48_toInt_eq; have hhpHiI := halfPiHi48_toInt_eq
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · have heq := beq_iff_eq.mp h1; subst heq
    exact ⟨by omega, by omega, by linarith [Real.arctan_lt_pi_div_two ((y.toInt : ℝ) / S48R)]⟩
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨h12, hrest⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hl1, hl2⟩
    have hl1' := Int64.le_iff_toInt_le.mp (of_decide_eq_true hl1)
    have hl2' := Int64.le_iff_toInt_le.mp (of_decide_eq_true hl2)
    rw [int64_toInt_neg (by omega)] at hl1'
    have hpm := sinCosPt_mem hi; have hpb := sinCosPt_bounds hi
    rcases hsc : sinCosPt hi with ⟨s, c⟩
    rw [hsc] at hrest hpm hpb; dsimp only at hrest hpm hpb
    simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt] at hrest
    rcases hrest with ⟨⟨hcp, hp1⟩, hp2⟩
    have hhi_bnd : -(Real.pi / 2) < (hi.toInt : ℝ) / S48R ∧ (hi.toInt : ℝ) / S48R < Real.pi / 2 := by
      have h1 : (halfPiLo48.toInt : ℝ) / S48R < Real.pi / 2 := by
        have hpi := piLo128_lt_pi; rw [S2_eq_pow128] at hpi; unfold piLo128 at hpi
        rw [hhpLoI]; unfold S48R; norm_num at hpi ⊢; linarith
      constructor
      · have : -((halfPiLo48.toInt : ℝ) / S48R) ≤ (hi.toInt : ℝ) / S48R := by
          rw [← neg_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hl1') hS.le
        linarith
      · exact (div_le_div_of_nonneg_right (by exact_mod_cast hl2') hS.le).trans_lt h1
    have hsb := isValid_bounds hpm.1.1; have hcb := isValid_bounds hpm.2.1
    have hcos_pos : 0 < Real.cos ((hi.toInt : ℝ) / S48R) := Real.cos_pos_of_mem_Ioo hhi_bnd
    have hq1 := leProd128_sound hy (by omega) (by omega) (by omega) hp1
    have hq2 := leProd128_sound hy (by omega) (by omega) (by omega) hp2
    have hsin_ge : ((y.toInt : ℝ) / S48R) * Real.cos ((hi.toInt : ℝ) / S48R) ≤ Real.sin ((hi.toInt : ℝ) / S48R) := by
      have hS1 : (S48.toInt : ℝ) = S48R := by rw [hS48I]; unfold S48R; norm_num
      have h1 : ((y.toInt : ℝ) / S48R) * ((c.lo.toInt : ℝ) / S48R) ≤ (s.lo.toInt : ℝ) / S48R := by
        have : (y.toInt : ℝ) * (c.lo.toInt : ℝ) ≤ (s.lo.toInt : ℝ) * S48R := by rw [← hS1]; exact_mod_cast hq1
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]; nlinarith
      have h2 : ((y.toInt : ℝ) / S48R) * ((c.hi.toInt : ℝ) / S48R) ≤ (s.lo.toInt : ℝ) / S48R := by
        have : (y.toInt : ℝ) * (c.hi.toInt : ℝ) ≤ (s.lo.toInt : ℝ) * S48R := by rw [← hS1]; exact_mod_cast hq2
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]; nlinarith
      by_cases hy0 : 0 ≤ (y.toInt : ℝ) / S48R
      · exact ((mul_le_mul_of_nonneg_left hpm.2.2.2 hy0).trans h2).trans hpm.1.2.1
      · exact ((mul_le_mul_of_nonpos_left hpm.2.2.1 (le_of_not_ge hy0)).trans h1).trans hpm.1.2.1
    have htan : (y.toInt : ℝ) / S48R ≤ Real.tan ((hi.toInt : ℝ) / S48R) := by
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]; exact hsin_ge
    refine ⟨by omega, by omega, ?_⟩
    have := Real.arctan_mono htan
    rwa [Real.arctan_tan hhi_bnd.1 hhi_bnd.2] at this

theorem atanPt_mem {y : Int64} (hy : -(2 ^ 63 : Int) < y.toInt) :
    mem (Real.arctan ((y.toInt : ℝ) / S48R)) (atanPt y) := by
  unfold atanPt
  have hhp := halfPi48_bounds; have hhpHiI := halfPiHi48_toInt_eq
  have hS := S48R_pos
  have hwide : mem (Real.arctan ((y.toInt : ℝ) / S48R)) ⟨-halfPiHi48, halfPiHi48⟩ := by
    refine ⟨by decide, ?_, ?_⟩
    · rw [int64_toInt_neg (by omega)]; push_cast; rw [neg_div]
      linarith [Real.neg_pi_div_two_lt_arctan ((y.toInt : ℝ) / S48R)]
    · linarith [Real.arctan_lt_pi_div_two ((y.toInt : ℝ) / S48R)]
  by_cases h0 : (y == (0 : Int64)) = true
  · simp only [h0, ↓reduceIte]
    have hy0 : y.toInt = 0 := by rw [beq_iff_eq.mp h0]; rfl
    rw [hy0]; simpa using zero_mem
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    generalize hp : (match tryMargins48 (certAtanLo y) (certAtanHi y)
      (if (0 : Int64) ≤ y then guessAtanNonneg48 y else -guessAtanNonneg48 (-y))
      (-halfPiHi48) halfPiHi48 [2048, 65536] with
      | some p => p | none => bisect48 (certAtanLo y) (certAtanHi y) 52 (-halfPiHi48) halfPiHi48) = p
    rcases p with ⟨lo, hi⟩; dsimp only
    by_cases hcert : (certAtanLo y lo && certAtanHi y hi) = true
    · simp only [hcert, ↓reduceIte]
      rcases Bool.and_eq_true_iff.mp hcert with ⟨hlo, hhi⟩
      have h1 := certAtanLo_sound hy hlo; have h2 := certAtanHi_sound hy hhi
      have hord : lo.toInt ≤ hi.toInt := by
        exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (h1.2.2.trans h2.2.2)
      refine ⟨?_, h1.2.2, h2.2.2⟩
      rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only; omega
    · simp only [hcert, Bool.false_eq_true, ↓reduceIte]; exact hwide

theorem atan_mem {a : Iv48} {x : ℝ} (hx : a.Encloses x) : mem (Real.arctan x) (atan a) := by
  unfold atan
  have hhp := halfPi48_bounds; have hhpHiI := halfPiHi48_toInt_eq; have hS := S48R_pos
  have hwide : mem (Real.arctan x) ⟨-halfPiHi48, halfPiHi48⟩ := by
    refine ⟨by decide, ?_, ?_⟩
    · rw [int64_toInt_neg (by omega)]; push_cast; rw [neg_div]; linarith [Real.neg_pi_div_two_lt_arctan x]
    · linarith [Real.arctan_lt_pi_div_two x]
  by_cases hv : a.isValid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hab := isValid_bounds hv; have hcx := hx hv
    by_cases heq : (a.lo == a.hi) = true
    · simp only [heq, ↓reduceIte]
      have hlo_hi := beq_iff_eq.mp heq; unfold Contains at hcx; rw [← hlo_hi] at hcx
      rw [le_antisymm hcx.2 hcx.1]; exact atanPt_mem (by omega)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have h1 := atanPt_mem (y := a.lo) (by omega)
      have h2 := atanPt_mem (y := a.hi) (by omega)
      have hlo : ((atanPt a.lo).lo.toInt : ℝ) / S48R ≤ Real.arctan x := h1.2.1.trans (Real.arctan_mono hcx.1)
      have hhi : Real.arctan x ≤ ((atanPt a.hi).hi.toInt : ℝ) / S48R := (Real.arctan_mono hcx.2).trans h2.2.2
      have h1b := isValid_bounds h1.1; have h2b := isValid_bounds h2.1
      have hord : (atanPt a.lo).lo.toInt ≤ (atanPt a.hi).hi.toInt := by
        exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (hlo.trans hhi)
      refine ⟨by rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only; omega, hlo, hhi⟩
  · simp only [hv, Bool.not_false, ↓reduceIte]; exact hwide

theorem atan_encloses {a : Iv48} {x : ℝ} (hx : a.Encloses x) : (atan a).Encloses (Real.arctan x) :=
  Encloses.of_mem (atan_mem hx)

theorem certAcosLo_sound {y lo : Int64} (h : certAcosLo y lo = true) :
    0 ≤ lo.toInt ∧ lo.toInt ≤ piHi48.toInt ∧
    (lo.toInt : ℝ) / S48R ≤ Real.arccos ((y.toInt : ℝ) / S48R) := by
  unfold certAcosLo at h
  have hp := pi48_bounds; have hpiLoI := piLo48_toInt_eq; have hpiHiI := piHi48_toInt_eq; have hS := S48R_pos
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · have heq := beq_iff_eq.mp h1; subst heq
    exact ⟨by decide, by rw [int64_toInt_zero]; omega, by simp [Real.arccos_nonneg]⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le] at h2
    rcases h2 with ⟨⟨hl0, hlpi⟩, hcy⟩
    rw [int64_toInt_zero] at hl0
    have hpm := sinCosPt_mem lo
    have hle : (y.toInt : ℝ) / S48R ≤ Real.cos ((lo.toInt : ℝ) / S48R) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hcy) hS.le).trans hpm.2.2.1
    have hlo0 : 0 ≤ (lo.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast hl0) hS.le
    have hlopi : (lo.toInt : ℝ) / S48R ≤ Real.pi :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hlpi) hS.le).trans hp.1
    have harc := Real.arccos_le_arccos hle
    rw [Real.arccos_cos hlo0 hlopi] at harc
    exact ⟨hl0, by omega, harc⟩

theorem certAcosHi_sound {y hi : Int64} (h : certAcosHi y hi = true) :
    0 ≤ hi.toInt ∧ hi.toInt ≤ piHi48.toInt ∧
    Real.arccos ((y.toInt : ℝ) / S48R) ≤ (hi.toInt : ℝ) / S48R := by
  unfold certAcosHi at h
  have hp := pi48_bounds; have hpiLoI := piLo48_toInt_eq; have hpiHiI := piHi48_toInt_eq; have hS := S48R_pos
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · have heq := beq_iff_eq.mp h1; subst heq
    exact ⟨by omega, by omega, (Real.arccos_le_pi _).trans hp.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le] at h2
    rcases h2 with ⟨⟨hl0, hlpi⟩, hcy⟩
    rw [int64_toInt_zero] at hl0
    have hpm := sinCosPt_mem hi
    have hle : Real.cos ((hi.toInt : ℝ) / S48R) ≤ (y.toInt : ℝ) / S48R :=
      hpm.2.2.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcy) hS.le)
    have hhi0 : 0 ≤ (hi.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast hl0) hS.le
    have hhipi : (hi.toInt : ℝ) / S48R ≤ Real.pi :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hlpi) hS.le).trans hp.1
    have harc := Real.arccos_le_arccos hle
    rw [Real.arccos_cos hhi0 hhipi] at harc
    exact ⟨hl0, by omega, harc⟩

theorem acosPt_mem {y : Int64} (hy : -(S48.toInt) ≤ y.toInt ∧ y.toInt ≤ S48.toInt) :
    mem (Real.arccos ((y.toInt : ℝ) / S48R)) (acosPt y) := by
  unfold acosPt
  have hp := pi48_bounds; have hpiHiI := piHi48_toInt_eq; have hS := S48R_pos; have hS48I := S48_toInt_eq
  have hwide : mem (Real.arccos ((y.toInt : ℝ) / S48R)) ⟨0, piHi48⟩ :=
    ⟨by decide, by simp [Real.arccos_nonneg], (Real.arccos_le_pi _).trans hp.2⟩
  by_cases h1 : S48 ≤ y
  · simp only [h1, ↓reduceIte]
    have hge := Int64.le_iff_toInt_le.mp h1
    have hy1 : (y.toInt : ℝ) / S48R = 1 := by rw [show y.toInt = S48.toInt by omega, hS48I]; unfold S48R; norm_num
    rw [hy1, Real.arccos_one]; exact zero_mem
  · simp only [h1, ↓reduceIte]
    by_cases h2 : y ≤ -S48
    · simp only [h2, ↓reduceIte]
      have hle := Int64.le_iff_toInt_le.mp h2; rw [int64_toInt_neg (by omega)] at hle
      have hym1 : (y.toInt : ℝ) / S48R = -1 := by rw [show y.toInt = -S48.toInt by omega, hS48I]; unfold S48R; norm_num
      rw [hym1, Real.arccos_neg_one]; exact pi_mem
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (y == (0 : Int64)) = true
      · simp only [h3, ↓reduceIte]
        have hy0 : y.toInt = 0 := by rw [beq_iff_eq.mp h3]; rfl
        rw [hy0]; simpa [Real.arccos_zero] using halfPi_mem
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        generalize hp : (match tryMargins48 (certAcosLo y) (certAcosHi y) _ 0 piHi48 [2048, 65536] with
          | some p => p | none => bisect48 (certAcosLo y) (certAcosHi y) 52 0 piHi48) = p
        rcases p with ⟨lo, hi⟩; dsimp only
        by_cases hcert : (certAcosLo y lo && certAcosHi y hi) = true
        · simp only [hcert, ↓reduceIte]
          rcases Bool.and_eq_true_iff.mp hcert with ⟨hlo, hhi⟩
          have hc1 := certAcosLo_sound hlo; have hc2 := certAcosHi_sound hhi
          have hord : lo.toInt ≤ hi.toInt := by
            exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (hc1.2.2.trans hc2.2.2)
          refine ⟨?_, hc1.2.2, hc2.2.2⟩
          rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only; omega
        · simp only [hcert, Bool.false_eq_true, ↓reduceIte]; exact hwide

theorem acos_sound {a r : Iv48} {x : ℝ} (hx : a.Encloses x) (h : acos a = some r) :
    -1 ≤ x ∧ x ≤ 1 ∧ mem (Real.arccos x) r := by
  unfold acos at h
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  by_cases hbad : (!a.isValid || a.lo < -S48 || S48 < a.hi) = true
  · simp only [hbad, ↓reduceIte] at h; cases h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
      Int64.lt_iff_toInt_lt, not_lt] at hbad
    have hva : a.isValid = true := by cases h' : a.isValid <;> simp [h'] at hbad ⊢
    have hab := isValid_bounds hva; have hcx := hx hva
    have hloS : -S48.toInt ≤ a.lo.toInt := by have := hbad.1.2; rwa [int64_toInt_neg (by omega)] at this
    have hhiS : a.hi.toInt ≤ S48.toInt := hbad.2
    have hx_lo : -1 ≤ x := by
      have : (-1 : ℝ) ≤ (a.lo.toInt : ℝ) / S48R := by
        rw [le_div_iff₀ hS]; have : (-1 : ℝ) * S48R = ((-S48.toInt : Int) : ℝ) := by rw [hS48I]; unfold S48R; norm_num
        rw [this]; exact_mod_cast hloS
      exact this.trans hcx.1
    have hx_hi : x ≤ 1 := by
      have : (a.hi.toInt : ℝ) / S48R ≤ 1 := by
        rw [div_le_iff₀ hS]; have : (1 : ℝ) * S48R = (S48.toInt : ℝ) := by rw [hS48I]; unfold S48R; norm_num
        rw [this]; exact_mod_cast hhiS
      exact hcx.2.trans this
    by_cases heq : (a.lo == a.hi) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h; rw [← h]
      have hlo_hi := beq_iff_eq.mp heq; unfold Contains at hcx; rw [← hlo_hi] at hcx
      rw [le_antisymm hcx.2 hcx.1]
      exact ⟨by linarith, by linarith, acosPt_mem ⟨hloS, by omega⟩⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; rw [← h]
      have h1 := acosPt_mem (y := a.hi) ⟨by omega, hhiS⟩
      have h2 := acosPt_mem (y := a.lo) ⟨hloS, by omega⟩
      have hlo : ((acosPt a.hi).lo.toInt : ℝ) / S48R ≤ Real.arccos x := h1.2.1.trans (Real.arccos_le_arccos hcx.2)
      have hhi : Real.arccos x ≤ ((acosPt a.lo).hi.toInt : ℝ) / S48R := (Real.arccos_le_arccos hcx.1).trans h2.2.2
      have h1b := isValid_bounds h1.1; have h2b := isValid_bounds h2.1
      have hord : (acosPt a.hi).lo.toInt ≤ (acosPt a.lo).hi.toInt := by
        exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (hlo.trans hhi)
      exact ⟨hx_lo, hx_hi, ⟨by rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only; omega, hlo, hhi⟩⟩

@[inline] def sincLo (hi : Int64) : Int64 :=
  if hi ≤ (0 : Int64) then S48
  else if hi ≤ (S48 >>> (4 : Int64)) then
    let h2Hi := mul48Ceil hi hi
    max (0 : Int64) (S48 - cdivPos64 h2Hi 6 - (1 : Int64))
  else if hi ≤ piLo48 then
    match div (sinCosPt hi).1 ⟨hi, hi⟩ with
    | some q => max (0 : Int64) (min S48 q.lo)
    | none => 0
  else 0

@[inline] def sincHi (lo : Int64) : Int64 :=
  if lo ≤ (0 : Int64) then S48
  else if lo ≤ (S48 >>> (4 : Int64)) then
    let h2Lo := mul48Floor lo lo
    let h2Hi := mul48Ceil lo lo
    let h4Hi := mul48Ceil h2Hi h2Hi
    min S48 (S48 - fdivPos64 h2Lo 6 + cdivPos64 h4Hi 120 + (1 : Int64))
  else if lo ≤ piLo48 then
    match div (sinCosPt lo).1 ⟨lo, lo⟩ with
    | some q => max (0 : Int64) (min S48 q.hi)
    | none => S48
  else S48

@[inline] def sincIv (dIv : Iv48) : Iv48 :=
  let lo := sincLo dIv.hi
  let hi := sincHi dIv.lo
  ⟨min lo hi, max lo hi⟩

private theorem sincLo_small_aux {hi h2Hi c6 : Int64} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hhi : d ≤ (hi.toInt : ℝ) / S48R)
    (hhi_b : 0 < hi.toInt ∧ hi.toInt ≤ 17592186044416)
    (hh2_b : 0 ≤ h2Hi.toInt ∧ h2Hi.toInt ≤ 2 ^ 41)
    (hc6_b : h2Hi.toInt ≤ c6.toInt * 6 ∧ c6.toInt * 6 < h2Hi.toInt + 6)
    (ht2 : ((hi.toInt : ℝ) / S48R) ^ 2 ≤ (h2Hi.toInt : ℝ) / S48R) :
    0 ≤ (max (0 : Int64) (S48 - c6 - (1 : Int64))).toInt ∧
    (max (0 : Int64) (S48 - c6 - (1 : Int64))).toInt ≤ S48.toInt ∧
    ((max (0 : Int64) (S48 - c6 - (1 : Int64))).toInt : ℝ) / S48R ≤ sincReal d := by
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  have hS1 : (S48.toInt : ℝ) / S48R = 1 := by rw [hS48I]; unfold S48R; norm_num
  have hsub2 : (S48 - c6 - (1 : Int64)).toInt = S48.toInt - c6.toInt - 1 := by
    have h1I : (1 : Int64).toInt = 1 := by decide
    have h1 := int64_toInt_sub (a := S48) (b := c6) (by omega) (by omega)
    rw [int64_toInt_sub (by rw [h1, h1I]; omega) (by rw [h1, h1I]; omega), h1, h1I]
  have hlo_ge0 : 0 ≤ (max (0 : Int64) (S48 - c6 - (1 : Int64))).toInt :=
    int64_nonneg (int64_le_max_left _ _)
  have hlo_leS : (max (0 : Int64) (S48 - c6 - (1 : Int64))).toInt ≤ S48.toInt := by
    rw [int64_toInt_max, int64_toInt_zero, hsub2]; omega
  refine ⟨hlo_ge0, hlo_leS, ?_⟩
  by_cases hm : (0 : Int64) ≤ S48 - c6 - (1 : Int64)
  · rw [int64_max_eq_right hm, hsub2]; push_cast
    have hdiv_hi : (hi.toInt : ℝ) / S48R ≤ Real.pi := by
      have : (hi.toInt : ℝ) / S48R ≤ 1 := by
        rw [div_le_iff₀ hS]; unfold S48R; exact_mod_cast (by omega : hi.toInt ≤ 281474976710656)
      linarith [Real.pi_gt_three]
    have hhi0 : 0 ≤ (hi.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast hhi_b.1.le) hS.le
    have hanti : sincReal ((hi.toInt : ℝ) / S48R) ≤ sincReal d :=
      sincReal_antitoneOn ⟨hd0, hd1⟩ ⟨hhi0, hdiv_hi⟩ hhi
    have htay := sincReal_taylor_lo (t := (hi.toInt : ℝ) / S48R) hhi0
    have hc6R : (h2Hi.toInt : ℝ) / S48R / 6 ≤ (c6.toInt : ℝ) / S48R := by
      have h1 : (h2Hi.toInt : ℝ) ≤ (c6.toInt : ℝ) * 6 := by exact_mod_cast hc6_b.1
      rw [div_div, div_le_div_iff₀ (by positivity) hS]; linarith [mul_le_mul_of_nonneg_right h1 hS.le]
    have hdiv : ((S48.toInt : ℝ) - (c6.toInt : ℝ) - 1) / S48R =
        (S48.toInt : ℝ) / S48R - (c6.toInt : ℝ) / S48R - 1 / S48R := by ring
    have h1pos : 0 < 1 / S48R := div_pos one_pos hS
    rw [hdiv, hS1]; linarith only [hanti, htay, ht2, hc6R, h1pos]
  · rw [int64_max_eq_left (int64_le_of_not_ge hm)]; simpa using sincReal_nonneg hd0 hd1

private theorem sincHi_small_aux {lo h2Lo h4Hi f6 c120 : Int64} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hlo : (lo.toInt : ℝ) / S48R ≤ d)
    (hlo_b : 0 < lo.toInt ∧ lo.toInt ≤ 17592186044416)
    (hh2l_b : 0 ≤ h2Lo.toInt ∧ h2Lo.toInt ≤ 2 ^ 41)
    (hh4_b : 0 ≤ h4Hi.toInt ∧ h4Hi.toInt ≤ 2 ^ 35)
    (hf6_b : f6.toInt * 6 ≤ h2Lo.toInt ∧ h2Lo.toInt < (f6.toInt + 1) * 6)
    (hc120_b : h4Hi.toInt ≤ c120.toInt * 120 ∧ c120.toInt * 120 < h4Hi.toInt + 120)
    (ht2l : (h2Lo.toInt : ℝ) / S48R ≤ ((lo.toInt : ℝ) / S48R) ^ 2)
    (ht4h : ((lo.toInt : ℝ) / S48R) ^ 4 ≤ (h4Hi.toInt : ℝ) / S48R) :
    0 ≤ (min S48 (S48 - f6 + c120 + (1 : Int64))).toInt ∧
    (min S48 (S48 - f6 + c120 + (1 : Int64))).toInt ≤ S48.toInt ∧
    sincReal d ≤ ((min S48 (S48 - f6 + c120 + (1 : Int64))).toInt : ℝ) / S48R := by
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  have hS1 : (S48.toInt : ℝ) / S48R = 1 := by rw [hS48I]; unfold S48R; norm_num
  have hrawI : (S48 - f6 + c120 + (1 : Int64)).toInt = S48.toInt - f6.toInt + c120.toInt + 1 := by
    have h1I : (1 : Int64).toInt = 1 := by decide
    have h1 := int64_toInt_sub (a := S48) (b := f6) (by omega) (by omega)
    have h2 := int64_toInt_add (a := S48 - f6) (b := c120) (by rw [h1]; omega) (by rw [h1]; omega)
    rw [int64_toInt_add (by rw [h2, h1, h1I]; omega) (by rw [h2, h1, h1I]; omega), h2, h1, h1I]
  have hhi_ge0 : 0 ≤ (min S48 (S48 - f6 + c120 + (1 : Int64))).toInt := by
    rw [int64_toInt_min, hrawI]; omega
  have hhi_leS : (min S48 (S48 - f6 + c120 + (1 : Int64))).toInt ≤ S48.toInt :=
    Int64.le_iff_toInt_le.mp (int64_min_le_left _ _)
  refine ⟨hhi_ge0, hhi_leS, ?_⟩
  by_cases hm : S48 ≤ S48 - f6 + c120 + (1 : Int64)
  · rw [int64_min_eq_left hm, hS1]; exact sincReal_le_one hd0
  · rw [int64_min_eq_right (int64_le_of_not_ge hm), hrawI]; push_cast
    have hlo_pi : (lo.toInt : ℝ) / S48R ≤ Real.pi := by
      have : (lo.toInt : ℝ) / S48R ≤ 1 := by
        rw [div_le_iff₀ hS]; unfold S48R; exact_mod_cast (by omega : lo.toInt ≤ 281474976710656)
      linarith [Real.pi_gt_three]
    have hlo0 : 0 ≤ (lo.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast hlo_b.1.le) hS.le
    have hanti := sincReal_antitoneOn ⟨hlo0, hlo_pi⟩ ⟨hd0, hd1⟩ hlo
    have htay := sincReal_taylor_hi (t := (lo.toInt : ℝ) / S48R) hlo0
    have hf6R : (f6.toInt : ℝ) / S48R ≤ (h2Lo.toInt : ℝ) / S48R / 6 := by
      have h1 : (f6.toInt : ℝ) * 6 ≤ (h2Lo.toInt : ℝ) := by exact_mod_cast hf6_b.1
      rw [div_div, div_le_div_iff₀ hS (by positivity)]; linarith [mul_le_mul_of_nonneg_right h1 hS.le]
    have hc120R : (h4Hi.toInt : ℝ) / S48R / 120 ≤ (c120.toInt : ℝ) / S48R := by
      have h1 : (h4Hi.toInt : ℝ) ≤ (c120.toInt : ℝ) * 120 := by exact_mod_cast hc120_b.1
      rw [div_div, div_le_div_iff₀ (by positivity) hS]; linarith [mul_le_mul_of_nonneg_right h1 hS.le]
    have hdiv : ((S48.toInt : ℝ) - (f6.toInt : ℝ) + (c120.toInt : ℝ) + 1) / S48R =
        (S48.toInt : ℝ) / S48R - (f6.toInt : ℝ) / S48R + (c120.toInt : ℝ) / S48R + 1 / S48R := by ring
    have h1pos : 0 < 1 / S48R := div_pos one_pos hS
    rw [hdiv, hS1]; linarith only [hanti, htay, ht2l, ht4h, hf6R, hc120R, h1pos]

theorem sincLo_sound {hi : Int64} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hhi : d ≤ (hi.toInt : ℝ) / S48R) :
    0 ≤ (sincLo hi).toInt ∧ (sincLo hi).toInt ≤ S48.toInt ∧
    ((sincLo hi).toInt : ℝ) / S48R ≤ sincReal d := by
  unfold sincLo
  have hS := S48R_pos; have hS48I := S48_toInt_eq; have hpiLoI := piLo48_toInt_eq
  have hsh4 : (S48 >>> (4 : Int64)).toInt = 17592186044416 := by decide
  have hS1 : (S48.toInt : ℝ) / S48R = 1 := by rw [hS48I]; unfold S48R; norm_num
  by_cases h0 : hi ≤ (0 : Int64)
  · simp only [h0, ↓reduceIte]
    have hhi0 : (hi.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast int64_nonpos h0) hS.le
    have hd_eq : d = 0 := le_antisymm (hhi.trans hhi0) hd0
    subst hd_eq; exact ⟨by omega, le_rfl, by rw [hS1]; simp [sincReal]⟩
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < hi.toInt := int64_not_nonpos h0
    by_cases hsm : hi ≤ (S48 >>> (4 : Int64))
    · simp only [hsm, ↓reduceIte]
      have hle : hi.toInt ≤ 17592186044416 := by have := Int64.le_iff_toInt_le.mp hsm; omega
      have hok := mul48Ceil_no_overflow (a := hi) (b := hi) (by omega) (by omega)
      have hsp := mul48Ceil_spec (a := hi) (b := hi) (by omega) (by omega) hok
      have hp2_lo : 0 ≤ hi.toInt * hi.toInt := mul_self_nonneg _
      have hp2_hi : hi.toInt * hi.toInt ≤ (17592186044416 : Int) * 17592186044416 :=
        (int_sq_le_of_abs_le (by omega) (by omega)).2
      have hh2_bnd : 0 ≤ (mul48Ceil hi hi).toInt ∧ (mul48Ceil hi hi).toInt ≤ 2 ^ 41 := ⟨by omega, by omega⟩
      have hc6 := cdivPos64_spec (a := mul48Ceil hi hi) (d := 6) (by omega) (by decide)
      have h6U : ((6 : UInt64).toNat : Int) = 6 := by decide
      rw [h6U] at hc6
      have ht2 : ((hi.toInt : ℝ) / S48R) ^ 2 ≤ ((mul48Ceil hi hi).toInt : ℝ) / S48R := by
        have := le_mul48Ceil_div (a := hi) (b := hi) (by omega) (by omega) hok; rw [pow_two]; exact this
      exact sincLo_small_aux hd0 hd1 hhi ⟨hpos, hle⟩ hh2_bnd ⟨hc6.1, by omega⟩ ht2
    · simp only [hsm, ↓reduceIte]
      by_cases hpi : hi ≤ piLo48
      · simp only [hpi, ↓reduceIte]
        have hle : hi.toInt ≤ piLo48.toInt := Int64.le_iff_toInt_le.mp hpi
        generalize hdiv : div (sinCosPt hi).1 ⟨hi, hi⟩ = oq
        cases oq with
        | none => exact ⟨by decide, by rw [int64_toInt_zero]; omega, by simpa using sincReal_nonneg hd0 hd1⟩
        | some q =>
          dsimp only
          obtain ⟨_, _, hqc⟩ := div_sound (Encloses.of_mem (sinCosPt_mem hi).1) (fun _ => point_contains hi) hdiv
          have hhi_pos : 0 < (hi.toInt : ℝ) / S48R := div_pos (by exact_mod_cast hpos) hS
          have hhi_pi : (hi.toInt : ℝ) / S48R ≤ Real.pi :=
            (div_le_div_of_nonneg_right (by exact_mod_cast hle) hS.le).trans pi48_bounds.1
          have hsinc_hi : Real.sin ((hi.toInt : ℝ) / S48R) / ((hi.toInt : ℝ) / S48R) = sincReal ((hi.toInt : ℝ) / S48R) := by
            unfold sincReal; simp [hhi_pos.ne']
          rw [hsinc_hi] at hqc
          have hanti := sincReal_antitoneOn ⟨hd0, hd1⟩ ⟨hhi_pos.le, hhi_pi⟩ hhi
          have h0le : 0 ≤ (max (0 : Int64) (min S48 q.lo)).toInt := int64_nonneg (int64_le_max_left _ _)
          have hleS : (max (0 : Int64) (min S48 q.lo)).toInt ≤ S48.toInt := by
            rw [int64_toInt_max, int64_toInt_min, int64_toInt_zero]; omega
          refine ⟨h0le, hleS, ?_⟩
          by_cases hm : (0 : Int64) ≤ min S48 q.lo
          · rw [int64_max_eq_right hm]
            have hmin_le : ((min S48 q.lo).toInt : ℝ) / S48R ≤ (q.lo.toInt : ℝ) / S48R :=
              div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (int64_min_le_right _ _)) hS.le
            exact hmin_le.trans (hqc.1.trans hanti)
          · rw [int64_max_eq_left (int64_le_of_not_ge hm)]; simpa using sincReal_nonneg hd0 hd1
      · simp only [hpi, ↓reduceIte]
        exact ⟨by decide, by rw [int64_toInt_zero]; omega, by simpa using sincReal_nonneg hd0 hd1⟩

theorem sincHi_sound {lo : Int64} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hlo : (lo.toInt : ℝ) / S48R ≤ d) :
    0 ≤ (sincHi lo).toInt ∧ (sincHi lo).toInt ≤ S48.toInt ∧
    sincReal d ≤ ((sincHi lo).toInt : ℝ) / S48R := by
  unfold sincHi
  have hS := S48R_pos; have hS48I := S48_toInt_eq; have hpiLoI := piLo48_toInt_eq
  have hsh4 : (S48 >>> (4 : Int64)).toInt = 17592186044416 := by decide
  have hS1 : (S48.toInt : ℝ) / S48R = 1 := by rw [hS48I]; unfold S48R; norm_num
  by_cases h0 : lo ≤ (0 : Int64)
  · simp only [h0, ↓reduceIte]; exact ⟨by omega, le_rfl, by rw [hS1]; exact sincReal_le_one hd0⟩
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < lo.toInt := int64_not_nonpos h0
    by_cases hsm : lo ≤ (S48 >>> (4 : Int64))
    · simp only [hsm, ↓reduceIte]
      have hle : lo.toInt ≤ 17592186044416 := by have := Int64.le_iff_toInt_le.mp hsm; omega
      have hok2l := mul48Floor_no_overflow (a := lo) (b := lo) (by omega) (by omega)
      have hok2h := mul48Ceil_no_overflow (a := lo) (b := lo) (by omega) (by omega)
      have hsp2l := mul48Floor_spec (a := lo) (b := lo) (by omega) (by omega) hok2l
      have hsp2h := mul48Ceil_spec (a := lo) (b := lo) (by omega) (by omega) hok2h
      have hp2_lo : 0 ≤ lo.toInt * lo.toInt := mul_self_nonneg _
      have hp2_hi : lo.toInt * lo.toInt ≤ (17592186044416 : Int) * 17592186044416 :=
        (int_sq_le_of_abs_le (by omega) (by omega)).2
      have hh2l_b : 0 ≤ (mul48Floor lo lo).toInt ∧ (mul48Floor lo lo).toInt ≤ 2 ^ 41 := ⟨by omega, by omega⟩
      have hh2h_b : 0 ≤ (mul48Ceil lo lo).toInt ∧ (mul48Ceil lo lo).toInt ≤ 2 ^ 41 := ⟨by omega, by omega⟩
      have hok4 := mul48Ceil_no_overflow (a := mul48Ceil lo lo) (b := mul48Ceil lo lo) (by omega) (by omega)
      have hsp4 := mul48Ceil_spec (a := mul48Ceil lo lo) (b := mul48Ceil lo lo) (by omega) (by omega) hok4
      have hp4_lo : 0 ≤ (mul48Ceil lo lo).toInt * (mul48Ceil lo lo).toInt := mul_self_nonneg _
      have hp4_hi : (mul48Ceil lo lo).toInt * (mul48Ceil lo lo).toInt ≤ (2 ^ 41 : Int) * (2 ^ 41 : Int) :=
        (int_sq_le_of_abs_le (by omega) (by omega)).2
      have hh4_b : 0 ≤ (mul48Ceil (mul48Ceil lo lo) (mul48Ceil lo lo)).toInt ∧
          (mul48Ceil (mul48Ceil lo lo) (mul48Ceil lo lo)).toInt ≤ 2 ^ 35 := ⟨by omega, by omega⟩
      have hf6 := fdivPos64_spec (a := mul48Floor lo lo) (d := 6) (by omega) (by decide)
      have hc120 := cdivPos64_spec (a := mul48Ceil (mul48Ceil lo lo) (mul48Ceil lo lo)) (d := 120) (by omega) (by decide)
      have h6U : ((6 : UInt64).toNat : Int) = 6 := by decide
      have h120U : ((120 : UInt64).toNat : Int) = 120 := by decide
      rw [h6U] at hf6; rw [h120U] at hc120
      have ht2l : ((mul48Floor lo lo).toInt : ℝ) / S48R ≤ ((lo.toInt : ℝ) / S48R) ^ 2 := by
        have := mul48Floor_div_le (a := lo) (b := lo) (by omega) (by omega) hok2l; rw [pow_two]; exact this
      have ht2h : ((lo.toInt : ℝ) / S48R) ^ 2 ≤ ((mul48Ceil lo lo).toInt : ℝ) / S48R := by
        have := le_mul48Ceil_div (a := lo) (b := lo) (by omega) (by omega) hok2h; rw [pow_two]; exact this
      have ht4h : ((lo.toInt : ℝ) / S48R) ^ 4 ≤ ((mul48Ceil (mul48Ceil lo lo) (mul48Ceil lo lo)).toInt : ℝ) / S48R := by
        have h1 := le_mul48Ceil_div (a := mul48Ceil lo lo) (b := mul48Ceil lo lo) (by omega) (by omega) hok4
        have h2 : (((lo.toInt : ℝ) / S48R) ^ 2) * (((lo.toInt : ℝ) / S48R) ^ 2) ≤
            (((mul48Ceil lo lo).toInt : ℝ) / S48R) * (((mul48Ceil lo lo).toInt : ℝ) / S48R) :=
          mul_le_mul ht2h ht2h (sq_nonneg _) ((sq_nonneg _).trans ht2h)
        have h3 : ((lo.toInt : ℝ) / S48R) ^ 4 = (((lo.toInt : ℝ) / S48R) ^ 2) * (((lo.toInt : ℝ) / S48R) ^ 2) := by ring
        rw [h3]; exact h2.trans h1
      exact sincHi_small_aux hd0 hd1 hlo ⟨hpos, hle⟩ hh2l_b hh4_b ⟨hf6.1, hf6.2.1⟩ ⟨hc120.1, by omega⟩ ht2l ht4h
    · simp only [hsm, ↓reduceIte]
      by_cases hpi : lo ≤ piLo48
      · simp only [hpi, ↓reduceIte]
        have hle : lo.toInt ≤ piLo48.toInt := Int64.le_iff_toInt_le.mp hpi
        generalize hdiv : div (sinCosPt lo).1 ⟨lo, lo⟩ = oq
        cases oq with
        | none => dsimp only; exact ⟨by omega, le_rfl, by rw [hS1]; exact sincReal_le_one hd0⟩
        | some q =>
          dsimp only
          obtain ⟨_, _, hqc⟩ := div_sound (Encloses.of_mem (sinCosPt_mem lo).1) (fun _ => point_contains lo) hdiv
          have hlo_pos : 0 < (lo.toInt : ℝ) / S48R := div_pos (by exact_mod_cast hpos) hS
          have hlo_pi : (lo.toInt : ℝ) / S48R ≤ Real.pi :=
            (div_le_div_of_nonneg_right (by exact_mod_cast hle) hS.le).trans pi48_bounds.1
          have hsinc_lo : Real.sin ((lo.toInt : ℝ) / S48R) / ((lo.toInt : ℝ) / S48R) = sincReal ((lo.toInt : ℝ) / S48R) := by
            unfold sincReal; simp [hlo_pos.ne']
          rw [hsinc_lo] at hqc
          have hanti := sincReal_antitoneOn ⟨hlo_pos.le, hlo_pi⟩ ⟨hd0, hd1⟩ hlo
          have h0le : 0 ≤ (max (0 : Int64) (min S48 q.hi)).toInt := int64_nonneg (int64_le_max_left _ _)
          have hleS : (max (0 : Int64) (min S48 q.hi)).toInt ≤ S48.toInt := by
            rw [int64_toInt_max, int64_toInt_min, int64_toInt_zero]; omega
          refine ⟨h0le, hleS, ?_⟩
          by_cases hm : S48 ≤ q.hi
          · have hmin : min S48 q.hi = S48 := int64_min_eq_left hm
            rw [hmin, int64_max_eq_right (Int64.le_iff_toInt_le.mpr (by rw [int64_toInt_zero]; omega)), hS1]
            exact sincReal_le_one hd0
          · have hmin : min S48 q.hi = q.hi := int64_min_eq_right (int64_le_of_not_ge hm)
            rw [hmin]
            have hqhi : sincReal d ≤ (q.hi.toInt : ℝ) / S48R := hanti.trans hqc.2
            have hqhi0 : 0 ≤ q.hi.toInt := by
              have hnn : (0 : ℝ) ≤ (q.hi.toInt : ℝ) / S48R := (sincReal_nonneg hd0 hd1).trans hqhi
              have hnn2 : (0 : ℝ) ≤ (q.hi.toInt : ℝ) := by
                have := mul_nonneg hnn hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
              exact_mod_cast hnn2
            rw [int64_max_eq_right (Int64.le_iff_toInt_le.mpr (by rw [int64_toInt_zero]; exact hqhi0))]; exact hqhi
      · simp only [hpi, ↓reduceIte]; exact ⟨by omega, le_rfl, by rw [hS1]; exact sincReal_le_one hd0⟩

theorem sincIv_mem {dIv : Iv48} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hd : dIv.Contains d) :
    mem (sincReal d) (sincIv dIv) := by
  unfold sincIv; dsimp only
  have h1 := sincLo_sound hd0 hd1 hd.2
  have h2 := sincHi_sound hd0 hd1 hd.1
  have hS := S48R_pos; have hS48I := S48_toInt_eq
  have hord : (sincLo dIv.hi).toInt ≤ (sincHi dIv.lo).toInt := by
    exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (h1.2.2.trans h2.2.2)
  have hmin : min (sincLo dIv.hi) (sincHi dIv.lo) = sincLo dIv.hi := int64_min_eq_left (Int64.le_iff_toInt_le.mpr hord)
  have hmax : max (sincLo dIv.hi) (sincHi dIv.lo) = sincHi dIv.lo := int64_max_eq_right (Int64.le_iff_toInt_le.mpr hord)
  rw [hmin, hmax]
  refine ⟨by rw [isValid_iff, NEG_LIM48_toInt_eq, LIM48_toInt_eq]; dsimp only; omega, h1.2.2, h2.2.2⟩

theorem sincIv_encloses {dIv : Iv48} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hd : dIv.Contains d) :
    (sincIv dIv).Encloses (sincReal d) := Encloses.of_mem (sincIv_mem hd0 hd1 hd)

/-! ### `quadMax01Upper` (with overflow guard), `mvtAnchor`, `mvtRem`, `splitScore` -/

/-- Exact `quadMax01Upper` in `Iv48`, returning `none` if intermediate bounds overflow. -/
def quadMax01Upper (aIv bIv : Iv48) : Option Int64 :=
  let sumAB := add aIv bIv
  let b2a := add bIv (scale2 aIv)
  if !(aIv.isValid && bIv.isValid && sumAB.isValid && b2a.isValid) then none
  else
    let base := max (0 : Int64) sumAB.hi
    let needInt := aIv.lo < (0 : Int64) && (0 : Int64) < bIv.hi && b2a.lo < (0 : Int64)
    if !needInt then some base
    else
      let algCap := min (-aIv.lo) (cdivPos64 bIv.hi 2)
      let intHi :=
        if aIv.hi < (0 : Int64) then
          match div (sq bIv) (scaleInt (-4) aIv) with
          | some q => min algCap q.hi
          | none => algCap
        else algCap
      some (max base intHi)

private theorem quad_peak_bounds {a b ρ : ℝ} (han : a < 0) (hbp : 0 < b) (h2n : b + 2 * a < 0) :
    a * ρ ^ 2 + b * ρ ≤ -a ∧ a * ρ ^ 2 + b * ρ ≤ b / 2 ∧ a * ρ ^ 2 + b * ρ ≤ b ^ 2 / (-4 * a) := by
  have hsq : 0 ≤ (2 * a * ρ + b) ^ 2 := sq_nonneg _
  have hid : 4 * a * (a * ρ ^ 2 + b * ρ) + b ^ 2 = (2 * a * ρ + b) ^ 2 := by ring
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < -4 * a)]; nlinarith

theorem quadMax01Upper_sound {aIv bIv : Iv48} {qMax : Int64} {a b ρ : ℝ}
    (ha : aIv.Encloses a) (hb : bIv.Encloses b)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq : quadMax01Upper aIv bIv = some qMax) :
    0 ≤ qMax.toInt ∧ qMax.toInt ≤ LIM48.toInt ∧
    a * ρ ^ 2 + b * ρ ≤ (qMax.toInt : ℝ) / S48R := by
  unfold quadMax01Upper at hq; dsimp only at hq
  set sumAB := add aIv bIv
  set b2a := add bIv (scale2 aIv)
  by_cases hv : (aIv.isValid && bIv.isValid && sumAB.isValid && b2a.isValid) = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hq
    simp only [Bool.and_eq_true] at hv
    rcases hv with ⟨⟨⟨hva, hvb⟩, hvsum⟩, hvb2a⟩
    have hab := isValid_bounds hva; have hbb := isValid_bounds hvb
    have hsb := isValid_bounds hvsum
    have hca := ha hva; have hcb := hb hvb
    have hcsum : sumAB.Contains (a + b) := add_encloses ha hb hvsum
    have hcb2a : b2a.Contains (b + 2 * a) := add_encloses hb (scale2_encloses ha) hvb2a
    have hS := S48R_pos
    set base := max (0 : Int64) sumAB.hi
    have hbase_bnd : 0 ≤ base.toInt ∧ base.toInt ≤ LIM48.toInt := by
      have h1 : 0 ≤ base.toInt := int64_nonneg (int64_le_max_left _ _)
      have h2 : base.toInt ≤ LIM48.toInt := by
        rw [LIM48_toInt_eq, show base.toInt = max 0 sumAB.hi.toInt by rw [int64_toInt_max, int64_toInt_zero]]; omega
      exact ⟨h1, h2⟩
    have hbase_ge0 : (0 : ℝ) ≤ (base.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast hbase_bnd.1) hS.le
    have hbase_ge1 : a + b ≤ (base.toInt : ℝ) / S48R :=
      hcsum.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (int64_le_max_right _ _)) hS.le)
    have hend : ∀ (hnot : ¬(a < 0 ∧ 0 < b ∧ b + 2 * a < 0)), a * ρ ^ 2 + b * ρ ≤ (base.toInt : ℝ) / S48R := by
      intro hnot
      by_cases ha0 : 0 ≤ a
      · -- Convex: max on [0, 1] at 0 or 1
        have hconv : a * ρ ^ 2 + b * ρ ≤ (a + b) * ρ := by
          have : 0 ≤ a * (ρ * (1 - ρ)) := mul_nonneg ha0 (mul_nonneg hρ0 (sub_nonneg.mpr hρ1))
          linarith
        by_cases hab0 : 0 ≤ a + b
        · linarith [hconv, hbase_ge1, mul_le_of_le_one_right hab0 hρ1]
        · linarith [hconv, hbase_ge0, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hab0) hρ0]
      · have han : a < 0 := lt_of_not_ge ha0
        by_cases hb0 : b ≤ 0
        · have h1 : a * ρ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg han.le (sq_nonneg ρ)
          have h2 : b * ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0 hρ0
          linarith [hbase_ge0]
        · have hbp : 0 < b := lt_of_not_ge hb0
          have h2ge : 0 ≤ b + 2 * a := by
            by_contra hlt; exact hnot ⟨han, hbp, lt_of_not_ge hlt⟩
          have hid : a * ρ ^ 2 + b * ρ - (a + b) = -(1 - ρ) * (a * (1 + ρ) + b) := by ring
          have hlin : 0 ≤ a * (1 + ρ) + b := by nlinarith [han, hρ1, h2ge]
          have hprod : 0 ≤ (1 - ρ) * (a * (1 + ρ) + b) := mul_nonneg (sub_nonneg.mpr hρ1) hlin
          linarith [hbase_ge1]
    by_cases hneed : (aIv.lo < (0 : Int64) && (0 : Int64) < bIv.hi && b2a.lo < (0 : Int64)) = true
    · simp only [hneed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hq
      subst hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt] at hneed
      rcases hneed with ⟨⟨hal, hbh⟩, _⟩
      have hnal : (-aIv.lo).toInt = -aIv.lo.toInt := int64_toInt_neg (by omega)
      have hc2 := cdivPos64_spec (a := bIv.hi) (d := 2) (by omega) (by decide)
      have h2U : ((2 : UInt64).toNat : Int) = 2 := by decide
      rw [h2U] at hc2
      set algCap := min (-aIv.lo) (cdivPos64 bIv.hi 2)
      have halg_le : algCap.toInt ≤ LIM48.toInt := by
        have hle1 : algCap.toInt ≤ (-aIv.lo).toInt := Int64.le_iff_toInt_le.mp (int64_min_le_left (-aIv.lo) (cdivPos64 bIv.hi 2))
        rw [hnal] at hle1; rw [LIM48_toInt_eq]; omega
      have halg_sound : ∀ (han : a < 0) (hbp : 0 < b) (h2n : b + 2 * a < 0),
          a * ρ ^ 2 + b * ρ ≤ (algCap.toInt : ℝ) / S48R := by
        intro han hbp h2n
        obtain ⟨hpeak1, hpeak2, _⟩ := quad_peak_bounds (ρ := ρ) han hbp h2n
        by_cases hm : -aIv.lo ≤ cdivPos64 bIv.hi 2
        · rw [show algCap = -aIv.lo from int64_min_eq_left hm, hnal]; push_cast; rw [neg_div]
          linarith [hca.1]
        · rw [show algCap = cdivPos64 bIv.hi 2 from int64_min_eq_right (int64_le_of_not_ge hm)]
          have hc2R : b / 2 ≤ ((cdivPos64 bIv.hi 2).toInt : ℝ) / S48R := by
            have h1 : (bIv.hi.toInt : ℝ) ≤ ((cdivPos64 bIv.hi 2).toInt : ℝ) * 2 := by exact_mod_cast hc2.1
            have h2 : (bIv.hi.toInt : ℝ) / S48R / 2 ≤ ((cdivPos64 bIv.hi 2).toInt : ℝ) / S48R := by
              rw [div_div, div_le_div_iff₀ (by positivity) hS]
              have := mul_le_mul_of_nonneg_right h1 hS.le; linarith
            linarith [hcb.2]
          linarith
      -- Now handle intHi
      set intHi :=
        if aIv.hi < (0 : Int64) then
          match div (sq bIv) (scaleInt (-4) aIv) with
          | some q => min algCap q.hi
          | none => algCap
        else algCap
      have hint_le : intHi.toInt ≤ LIM48.toInt := by
        dsimp only [intHi]; split_ifs with h1
        · generalize hdv : div (sq bIv) (scaleInt (-4) aIv) = oq
          cases oq with
          | none => exact halg_le
          | some q => exact (Int64.le_iff_toInt_le.mp (int64_min_le_left _ _)).trans halg_le
        · exact halg_le
      refine ⟨(hbase_bnd.1).trans (Int64.le_iff_toInt_le.mp (int64_le_max_left _ _)), ?_, ?_⟩
      · by_cases hm : base ≤ intHi
        · rw [int64_max_eq_right hm]; exact hint_le
        · rw [int64_max_eq_left (int64_le_of_not_ge hm)]; exact hbase_bnd.2
      · by_cases hcr : a < 0 ∧ 0 < b ∧ b + 2 * a < 0
        · rcases hcr with ⟨han, hbp, h2n⟩
          have hle_int : a * ρ ^ 2 + b * ρ ≤ (intHi.toInt : ℝ) / S48R := by
            dsimp only [intHi]; split_ifs with h1
            · generalize hdv : div (sq bIv) (scaleInt (-4) aIv) = oq
              cases oq with
              | none => exact halg_sound han hbp h2n
              | some q =>
                dsimp only
                obtain ⟨_, _, hqc⟩ := div_sound (sq_encloses hb) (scaleInt_encloses (by decide) ha) hdv
                by_cases hm : algCap ≤ q.hi
                · rw [int64_min_eq_left hm]; exact halg_sound han hbp h2n
                · rw [int64_min_eq_right (int64_le_of_not_ge hm)]
                  have hpeak : a * ρ ^ 2 + b * ρ ≤ b ^ 2 / ((-4 : Int64).toInt * a) := by
                    have hm4I : (-4 : Int64).toInt = -4 := by decide
                    rw [hm4I]; push_cast; exact (quad_peak_bounds (ρ := ρ) han hbp h2n).2.2
                  exact hpeak.trans hqc.2
            · exact halg_sound han hbp h2n
          exact hle_int.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (int64_le_max_right base intHi)) hS.le)
        · exact (hend hcr).trans (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (int64_le_max_left base intHi)) hS.le)
    · simp only [hneed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hq
      subst hq
      refine ⟨hbase_bnd.1, hbase_bnd.2, hend ?_⟩
      rintro ⟨han, hbp, h2n⟩
      have h1 : aIv.lo < (0 : Int64) := Int64.lt_iff_toInt_lt.mpr (by
        have hlt : (aIv.lo.toInt : ℝ) / S48R < 0 := lt_of_le_of_lt hca.1 han
        have hlt2 : (aIv.lo.toInt : ℝ) < 0 := by
          have := mul_neg_of_neg_of_pos hlt hS; rwa [div_mul_cancel₀ _ hS.ne'] at this
        exact_mod_cast hlt2)
      have h2 : (0 : Int64) < bIv.hi := Int64.lt_iff_toInt_lt.mpr (by
        have hlt : (0 : ℝ) < (bIv.hi.toInt : ℝ) / S48R := lt_of_lt_of_le hbp hcb.2
        have hlt2 : (0 : ℝ) < (bIv.hi.toInt : ℝ) := by
          have := mul_pos hlt hS; rwa [div_mul_cancel₀ _ hS.ne'] at this
        exact_mod_cast hlt2)
      have h3 : b2a.lo < (0 : Int64) := Int64.lt_iff_toInt_lt.mpr (by
        have hlt : (b2a.lo.toInt : ℝ) / S48R < 0 := lt_of_le_of_lt hcb2a.1 h2n
        have hlt2 : (b2a.lo.toInt : ℝ) < 0 := by
          have := mul_neg_of_neg_of_pos hlt hS; rwa [div_mul_cancel₀ _ hS.ne'] at this
        exact_mod_cast hlt2)
      exact hneed (by simp [h1, h2, h3])
  · simp only [hv, Bool.not_false, ↓reduceIte] at hq; cases hq

def mvtAnchor (iv g : Iv48) : Int64 :=
  if (0 : Int64) ≤ g.lo then iv.hi
  else if g.hi ≤ (0 : Int64) then iv.lo
  else
    let gh := g.hi.toUInt64
    let gl := (-g.lo).toUInt64
    let span := gh + gl
    let bl := bitLen64 span
    let sh : UInt64 := if bl > (30 : UInt64) then bl - (30 : UInt64) else (0 : UInt64)
    let ghS := gh >>> sh
    let spS := max (1 : UInt64) (span >>> sh)
    let w := (iv.hi - iv.lo).toUInt64
    let wHi := w >>> (31 : UInt64)
    let wLo := w &&& (0x7FFFFFFF : UInt64)
    let off := ((wHi * ghS) / spS) <<< (31 : UInt64) + (wLo * ghS) / spS
    max iv.lo (min iv.hi (iv.lo + off.toInt64))

def mvtRem (iv g : Iv48) (a : Int64) : Int64 :=
  let rHi := if (0 : Int64) < g.hi && a < iv.hi then mul48Ceil g.hi (iv.hi - a) else (0 : Int64)
  let rLo := if g.lo < (0 : Int64) && iv.lo < a then mul48Ceil (0 - g.lo) (a - iv.lo) else (0 : Int64)
  if rHi == OVERFLOW48 || rLo == OVERFLOW48 then OVERFLOW48 else max rHi rLo

@[inline] def splitScore (iv g : Iv48) : UInt64 × UInt64 :=
  mul128U (iv.hi - iv.lo).toUInt64 (g.absMaxU + S48U)

theorem mvtAnchor_mem {iv g : Iv48} (hord : iv.lo ≤ iv.hi) :
    iv.lo ≤ mvtAnchor iv g ∧ mvtAnchor iv g ≤ iv.hi := by
  unfold mvtAnchor
  split_ifs
  · exact ⟨hord, Int64.le_iff_toInt_le.mpr le_rfl⟩
  · exact ⟨Int64.le_iff_toInt_le.mpr le_rfl, hord⟩
  · exact ⟨int64_le_max_left _ _, int64_max_le hord (int64_min_le_left _ _)⟩

theorem mvtRem_sound {iv g : Iv48} {a : Int64}
    (hiv : iv.isValid = true) (hg : g.isValid = true) (ha : iv.lo ≤ a ∧ a ≤ iv.hi)
    (hok : mvtRem iv g a ≠ OVERFLOW48) :
    0 ≤ (mvtRem iv g a).toInt ∧ (mvtRem iv g a).toInt ≤ LIM48.toInt ∧
    max (max 0 ((g.hi.toInt : ℝ) / S48R) * ((iv.hi.toInt : ℝ) / S48R - (a.toInt : ℝ) / S48R))
        (max 0 (-((g.lo.toInt : ℝ) / S48R)) * ((a.toInt : ℝ) / S48R - (iv.lo.toInt : ℝ) / S48R))
      ≤ ((mvtRem iv g a).toInt : ℝ) / S48R := by
  unfold mvtRem at hok ⊢; dsimp only at hok ⊢
  have hib := isValid_bounds hiv; have hgb := isValid_bounds hg
  have ha1 := Int64.le_iff_toInt_le.mp ha.1; have ha2 := Int64.le_iff_toInt_le.mp ha.2
  have hS := S48R_pos
  set rHi := if (0 : Int64) < g.hi && a < iv.hi then mul48Ceil g.hi (iv.hi - a) else (0 : Int64)
  set rLo := if g.lo < (0 : Int64) && iv.lo < a then mul48Ceil (0 - g.lo) (a - iv.lo) else (0 : Int64)
  have hnot : (rHi == OVERFLOW48 || rLo == OVERFLOW48) = false := by
    cases h' : (rHi == OVERFLOW48 || rLo == OVERFLOW48)
    · rfl
    · exact absurd (by simp [h']) hok
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  rcases Bool.or_eq_false_iff.mp hnot with ⟨hn1, hn2⟩
  have hne1 : rHi ≠ OVERFLOW48 := ne_of_beq_false hn1
  have hne2 : rLo ≠ OVERFLOW48 := ne_of_beq_false hn2
  have hrHi_bnd : 0 ≤ rHi.toInt ∧ rHi.toInt ≤ LIM48.toInt ∧
      max 0 ((g.hi.toInt : ℝ) / S48R) * ((iv.hi.toInt : ℝ) / S48R - (a.toInt : ℝ) / S48R) ≤ (rHi.toInt : ℝ) / S48R := by
    dsimp only [rHi] at hne1 ⊢
    by_cases hc : ((0 : Int64) < g.hi && a < iv.hi) = true
    · simp only [hc, ↓reduceIte] at hne1 ⊢
      rcases Bool.and_eq_true_iff.mp hc with ⟨h1, h2⟩
      have hg_pos : 0 < g.hi.toInt := by simpa [int64_toInt_zero] using Int64.lt_iff_toInt_lt.mp (of_decide_eq_true h1)
      have ha_lt := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true h2)
      have hsub : (iv.hi - a).toInt = iv.hi.toInt - a.toInt := int64_toInt_sub (by omega) (by omega)
      have hsp := mul48Ceil_spec (a := g.hi) (b := iv.hi - a) (by omega) (by omega) hne1
      have hdiv := le_mul48Ceil_div (a := g.hi) (b := iv.hi - a) (by omega) (by omega) hne1
      have hpos_prod : 0 < g.hi.toInt * (iv.hi - a).toInt := mul_pos hg_pos (by omega)
      refine ⟨by omega, hsp.2.1, ?_⟩
      rw [max_eq_right (div_nonneg (by exact_mod_cast hg_pos.le) hS.le)]
      rw [hsub] at hdiv; push_cast at hdiv; rw [sub_div] at hdiv; exact hdiv
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by decide, by rw [LIM48_toInt_eq]; decide, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Int64.lt_iff_toInt_lt, not_lt] at hc
      by_cases h1 : 0 < g.hi.toInt
      · have h2 : iv.hi.toInt ≤ a.toInt := hc (by simpa [int64_toInt_zero] using h1)
        have h3 : iv.hi.toInt = a.toInt := by omega
        simp [h3]
      · have : (g.hi.toInt : ℝ) / S48R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show g.hi.toInt ≤ 0 by omega)) hS.le
        rw [max_eq_left this]; simp
  have hrLo_bnd : 0 ≤ rLo.toInt ∧ rLo.toInt ≤ LIM48.toInt ∧
      max 0 (-((g.lo.toInt : ℝ) / S48R)) * ((a.toInt : ℝ) / S48R - (iv.lo.toInt : ℝ) / S48R) ≤ (rLo.toInt : ℝ) / S48R := by
    dsimp only [rLo] at hne2 ⊢
    by_cases hc : (g.lo < (0 : Int64) && iv.lo < a) = true
    · simp only [hc, ↓reduceIte] at hne2 ⊢
      rcases Bool.and_eq_true_iff.mp hc with ⟨h1, h2⟩
      have hg_neg : g.lo.toInt < 0 := by simpa [int64_toInt_zero] using Int64.lt_iff_toInt_lt.mp (of_decide_eq_true h1)
      have ha_gt := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true h2)
      have hng : ((0 : Int64) - g.lo).toInt = -g.lo.toInt := by
        rw [int64_toInt_sub (by rw [int64_toInt_zero]; omega) (by rw [int64_toInt_zero]; omega), int64_toInt_zero]; omega
      have hsub : (a - iv.lo).toInt = a.toInt - iv.lo.toInt := int64_toInt_sub (by omega) (by omega)
      have hsp := mul48Ceil_spec (a := (0 : Int64) - g.lo) (b := a - iv.lo) (by omega) (by omega) hne2
      have hdiv := le_mul48Ceil_div (a := (0 : Int64) - g.lo) (b := a - iv.lo) (by omega) (by omega) hne2
      have hpos_prod : 0 < ((0 : Int64) - g.lo).toInt * (a - iv.lo).toInt := mul_pos (by omega) (by omega)
      refine ⟨by omega, hsp.2.1, ?_⟩
      have hg_pos : 0 ≤ -((g.lo.toInt : ℝ) / S48R) := by
        rw [← neg_div]; exact div_nonneg (by exact_mod_cast (show 0 ≤ -g.lo.toInt by omega)) hS.le
      rw [max_eq_right hg_pos]
      rw [hng, hsub] at hdiv; push_cast at hdiv; rw [neg_div, sub_div] at hdiv; exact hdiv
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by decide, by rw [LIM48_toInt_eq]; decide, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Int64.lt_iff_toInt_lt, not_lt] at hc
      by_cases h1 : g.lo.toInt < 0
      · have h2 : a.toInt ≤ iv.lo.toInt := hc (by simpa [int64_toInt_zero] using h1)
        have h3 : a.toInt = iv.lo.toInt := by omega
        simp [h3]
      · have : -((g.lo.toInt : ℝ) / S48R) ≤ 0 := by
          rw [← neg_div]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show -g.lo.toInt ≤ 0 by omega)) hS.le
        rw [max_eq_left this]; simp
  refine ⟨hrHi_bnd.1.trans (Int64.le_iff_toInt_le.mp (int64_le_max_left _ _)), ?_, ?_⟩
  · by_cases hm : rHi ≤ rLo
    · rw [int64_max_eq_right hm]; exact hrLo_bnd.2.1
    · rw [int64_max_eq_left (int64_le_of_not_ge hm)]; exact hrHi_bnd.2.1
  · exact max_le
      (hrHi_bnd.2.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (int64_le_max_left _ _)) hS.le))
      (hrLo_bnd.2.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (int64_le_max_right _ _)) hS.le))

theorem mvtRem_zero_hi_le_zero {iv g : Iv48} {a : Int64}
    (hiv : iv.isValid = true) (hg : g.isValid = true) (ha : iv.lo ≤ a ∧ a < iv.hi)
    (hz : mvtRem iv g a = 0) : g.hi ≤ 0 := by
  have hok : mvtRem iv g a ≠ OVERFLOW48 := by rw [hz]; decide
  have hs := mvtRem_sound hiv hg ⟨ha.1, Int64.le_iff_toInt_le.mpr (Int64.lt_iff_toInt_lt.mp ha.2).le⟩ hok
  rw [hz] at hs
  have h1 : max 0 ((g.hi.toInt : ℝ) / S48R) * ((iv.hi.toInt : ℝ) / S48R - (a.toInt : ℝ) / S48R) ≤ 0 := by
    have := le_trans (le_max_left _ _) hs.2.2; simpa using this
  have hdiff : 0 < (iv.hi.toInt : ℝ) / S48R - (a.toInt : ℝ) / S48R := by
    have := Int64.lt_iff_toInt_lt.mp ha.2
    have : (a.toInt : ℝ) / S48R < (iv.hi.toInt : ℝ) / S48R := div_lt_div_of_pos_right (by exact_mod_cast this) S48R_pos
    linarith
  have hm0 : max 0 ((g.hi.toInt : ℝ) / S48R) ≤ 0 := by nlinarith
  have hgle : (g.hi.toInt : ℝ) / S48R ≤ 0 := (le_max_right _ _).trans hm0
  have hgi : (g.hi.toInt : ℝ) ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hgle S48R_pos.le
    rwa [div_mul_cancel₀ _ S48R_pos.ne'] at this
  exact Int64.le_iff_toInt_le.mpr (by exact_mod_cast hgi)

theorem mvtRem_zero_lo_ge_zero {iv g : Iv48} {a : Int64}
    (hiv : iv.isValid = true) (hg : g.isValid = true) (ha : iv.lo < a ∧ a ≤ iv.hi)
    (hz : mvtRem iv g a = 0) : (0 : Int64) ≤ g.lo := by
  have hok : mvtRem iv g a ≠ OVERFLOW48 := by rw [hz]; decide
  have hs := mvtRem_sound hiv hg ⟨Int64.le_iff_toInt_le.mpr (Int64.lt_iff_toInt_lt.mp ha.1).le, ha.2⟩ hok
  rw [hz] at hs
  have h1 : max 0 (-((g.lo.toInt : ℝ) / S48R)) * ((a.toInt : ℝ) / S48R - (iv.lo.toInt : ℝ) / S48R) ≤ 0 := by
    have := le_trans (le_max_right _ _) hs.2.2; simpa using this
  have hdiff : 0 < (a.toInt : ℝ) / S48R - (iv.lo.toInt : ℝ) / S48R := by
    have := Int64.lt_iff_toInt_lt.mp ha.1
    have : (iv.lo.toInt : ℝ) / S48R < (a.toInt : ℝ) / S48R := div_lt_div_of_pos_right (by exact_mod_cast this) S48R_pos
    linarith
  have hm0 : max 0 (-((g.lo.toInt : ℝ) / S48R)) ≤ 0 := by nlinarith
  have hgle : -((g.lo.toInt : ℝ) / S48R) ≤ 0 := (le_max_right _ _).trans hm0
  have hgi : 0 ≤ (g.lo.toInt : ℝ) := by
    have h1 : 0 ≤ (g.lo.toInt : ℝ) / S48R := by linarith
    have := mul_nonneg h1 S48R_pos.le
    rwa [div_mul_cancel₀ _ S48R_pos.ne'] at this
  exact Int64.le_iff_toInt_le.mpr (by exact_mod_cast hgi)

end Iv48

/-! ### `Box2_48`, `Box3_48` & Tail-Recursive Worklists (`worklist2_48`, `worklist3_48`) -/

structure Box2_48 where
  x : Iv48
  y : Iv48
  deriving Inhabited

structure Box3_48 where
  x : Iv48
  y : Iv48
  z : Iv48
  deriving Inhabited

def Box2_48.Contains (b : Box2_48) (x y : ℝ) : Prop :=
  b.x.Contains x ∧ b.y.Contains y

def Box3_48.Contains (b : Box3_48) (x y z : ℝ) : Prop :=
  b.x.Contains x ∧ b.y.Contains y ∧ b.z.Contains z

/-- Returns `0` = ok, `1` = refuted, `2` = inconclusive (needs fallback). -/
def worklist2_48 (step : Box2_48 → StepRes Box2_48) : Nat → List (Nat × Box2_48) → UInt8
  | _, [] => 0
  | 0, _ => 2
  | fuel + 1, (d, b) :: rest =>
    match step b with
    | .ok => worklist2_48 step fuel rest
    | .refute => 1
    | .split ax b' =>
      if d == 0 then 2
      else
        let wx := b'.x.hi - b'.x.lo
        let wy := b'.y.hi - b'.y.lo
        if wx ≤ (1 : Int64) && wy ≤ (1 : Int64) then 2
        else
          let useX := if ax == 0 then wx > (1 : Int64) else wy ≤ (1 : Int64)
          let (b1, b2) := if useX then
            let (x1, x2) := b'.x.split; (⟨x1, b'.y⟩, ⟨x2, b'.y⟩)
          else
            let (y1, y2) := b'.y.split; (⟨b'.x, y1⟩, ⟨b'.x, y2⟩)
          worklist2_48 step fuel ((d - 1, b1) :: (d - 1, b2) :: rest)

def worklist3_48 (step : Box3_48 → StepRes Box3_48) : Nat → List (Nat × Box3_48) → UInt8
  | _, [] => 0
  | 0, _ => 2
  | fuel + 1, (d, b) :: rest =>
    match step b with
    | .ok => worklist3_48 step fuel rest
    | .refute => 1
    | .split ax b' =>
      if d == 0 then 2
      else
        let wx := b'.x.hi - b'.x.lo
        let wy := b'.y.hi - b'.y.lo
        let wz := b'.z.hi - b'.z.lo
        if wx ≤ (1 : Int64) && wy ≤ (1 : Int64) && wz ≤ (1 : Int64) then 2
        else
          let chosen :=
            if ax == 0 && wx > (1 : Int64) then 0
            else if ax == 1 && wy > (1 : Int64) then 1
            else if ax == 2 && wz > (1 : Int64) then 2
            else if wx ≥ wy && wx ≥ wz then 0
            else if wy ≥ wz then 1 else 2
          let (b1, b2) :=
            if chosen == 0 then let (x1, x2) := b'.x.split; (⟨x1, b'.y, b'.z⟩, ⟨x2, b'.y, b'.z⟩)
            else if chosen == 1 then let (y1, y2) := b'.y.split; (⟨b'.x, y1, b'.z⟩, ⟨b'.x, y2, b'.z⟩)
            else let (z1, z2) := b'.z.split; (⟨b'.x, b'.y, z1⟩, ⟨b'.x, b'.y, z2⟩)
          worklist3_48 step fuel ((d - 1, b1) :: (d - 1, b2) :: rest)

theorem worklist2_48_sound {step : Box2_48 → StepRes Box2_48} {BoxOk : Box2_48 → Prop}
    (hok : ∀ b, step b = .ok → BoxOk b)
    (hsplit : ∀ b ax b', step b = .split ax b' → BoxOk b' → BoxOk b)
    (hsplitX : ∀ b, BoxOk ⟨b.x.split.1, b.y⟩ → BoxOk ⟨b.x.split.2, b.y⟩ → BoxOk b)
    (hsplitY : ∀ b, BoxOk ⟨b.x, b.y.split.1⟩ → BoxOk ⟨b.x, b.y.split.2⟩ → BoxOk b) :
    ∀ (fuel : Nat) (wl : List (Nat × Box2_48)),
      worklist2_48 step fuel wl = 0 → ∀ p ∈ wl, BoxOk p.2 := by
  intro fuel
  induction fuel with
  | zero => intro wl h p hp; cases wl with | nil => cases hp | cons _ _ => simp [worklist2_48] at h
  | succ fuel ih =>
    intro wl h p hp
    cases wl with
    | nil => cases hp
    | cons hd rest =>
      rcases hd with ⟨d, b⟩
      dsimp only [worklist2_48] at h
      cases hst : step b with
      | ok =>
        rw [hst] at h; dsimp only at h
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hok b hst
        · exact ih rest h p hmem
      | refute => rw [hst] at h; simp at h
      | split ax b' =>
        rw [hst] at h; dsimp only at h
        by_cases hd0 : (d == 0) = true
        · simp [hd0] at h
        · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h
          set wx := b'.x.hi - b'.x.lo
          set wy := b'.y.hi - b'.y.lo
          by_cases htiny : (wx ≤ (1 : Int64) && wy ≤ (1 : Int64)) = true
          · simp [htiny] at h
          · simp only [htiny, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hu : (if ax == 0 then wx > (1 : Int64) else wy ≤ (1 : Int64))
            · simp only [hu, ↓reduceIte] at h
              have hall := ih _ h
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact hsplit b ax b' hst (hsplitX b' (hall (d - 1, _) (by simp)) (hall (d - 1, _) (by simp)))
              · exact hall p (by simp [hmem])
            · simp only [hu, ↓reduceIte] at h
              have hall := ih _ h
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact hsplit b ax b' hst (hsplitY b' (hall (d - 1, _) (by simp)) (hall (d - 1, _) (by simp)))
              · exact hall p (by simp [hmem])

theorem worklist3_48_sound {step : Box3_48 → StepRes Box3_48} {BoxOk : Box3_48 → Prop}
    (hok : ∀ b, step b = .ok → BoxOk b)
    (hsplit : ∀ b ax b', step b = .split ax b' → BoxOk b' → BoxOk b)
    (hsplitX : ∀ b, BoxOk ⟨b.x.split.1, b.y, b.z⟩ → BoxOk ⟨b.x.split.2, b.y, b.z⟩ → BoxOk b)
    (hsplitY : ∀ b, BoxOk ⟨b.x, b.y.split.1, b.z⟩ → BoxOk ⟨b.x, b.y.split.2, b.z⟩ → BoxOk b)
    (hsplitZ : ∀ b, BoxOk ⟨b.x, b.y, b.z.split.1⟩ → BoxOk ⟨b.x, b.y, b.z.split.2⟩ → BoxOk b) :
    ∀ (fuel : Nat) (wl : List (Nat × Box3_48)),
      worklist3_48 step fuel wl = 0 → ∀ p ∈ wl, BoxOk p.2 := by
  intro fuel
  induction fuel with
  | zero => intro wl h p hp; cases wl with | nil => cases hp | cons _ _ => simp [worklist3_48] at h
  | succ fuel ih =>
    intro wl h p hp
    cases wl with
    | nil => cases hp
    | cons hd rest =>
      rcases hd with ⟨d, b⟩
      dsimp only [worklist3_48] at h
      cases hst : step b with
      | ok =>
        rw [hst] at h; dsimp only at h
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hok b hst
        · exact ih rest h p hmem
      | refute => rw [hst] at h; simp at h
      | split ax b' =>
        rw [hst] at h; dsimp only at h
        by_cases hd0 : (d == 0) = true
        · simp [hd0] at h
        · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h
          set wx := b'.x.hi - b'.x.lo
          set wy := b'.y.hi - b'.y.lo
          set wz := b'.z.hi - b'.z.lo
          by_cases htiny : (wx ≤ (1 : Int64) && wy ≤ (1 : Int64) && wz ≤ (1 : Int64)) = true
          · simp [htiny] at h
          · simp only [htiny, Bool.false_eq_true, ↓reduceIte] at h
            set chosen : Nat :=
              if ax == 0 && wx > (1 : Int64) then 0
              else if ax == 1 && wy > (1 : Int64) then 1
              else if ax == 2 && wz > (1 : Int64) then 2
              else if wx ≥ wy && wx ≥ wz then 0
              else if wy ≥ wz then 1 else 2
            by_cases hc0 : (chosen == 0) = true
            · simp only [hc0, ↓reduceIte] at h
              have hall := ih _ h
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact hsplit b ax b' hst (hsplitX b' (hall (d - 1, _) (by simp)) (hall (d - 1, _) (by simp)))
              · exact hall p (by simp [hmem])
            · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hc1 : (chosen == 1) = true
              · simp only [hc1, ↓reduceIte] at h
                have hall := ih _ h
                rcases List.mem_cons.mp hp with rfl | hmem
                · exact hsplit b ax b' hst (hsplitY b' (hall (d - 1, _) (by simp)) (hall (d - 1, _) (by simp)))
                · exact hall p (by simp [hmem])
              · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte] at h
                have hall := ih _ h
                rcases List.mem_cons.mp hp with rfl | hmem
                · exact hsplit b ax b' hst (hsplitZ b' (hall (d - 1, _) (by simp)) (hall (d - 1, _) (by simp)))
                · exact hall p (by simp [hmem])

end Iv48Core

end DiskCovering.N30.Lower.Residual.Oracles.FastSoundness
