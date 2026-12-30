module

public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Oracles.BetaCache48Lemmas
public import DiskCovering.N30.Lower.Residual.Oracles.FastSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64
public import DiskCovering.N30.Lower.Residual.Oracles.FastBoundaryIv48Core
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
Direct kernel-checked soundness of the Boundary half of `NativeKernel.VoronoiK2`:
1. `native_autoCheckBoundaryBudget_sound` (both the fast `Iv48` path with
   `BoundaryIv48` / `n30SBetaCache48` / `dMaxCornerDomOk48` / 2D curved-surface
   chain-rule collapses and the exact `S = 2^64` fallback),
2. `evalBoundaryUpperOnline_sound` (both `solveBoundaryUpper48`,
   `solveBoundaryBisect48`, and the exact `S = 2^64` fallback bisection),
3. Direct `AtScaleU30` and `K2BoundaryCert` adapters matching the boundary
   obligations of `Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound`,
   `Bridges.NativeFlowDuality.VoronoiK2FastSound`, `Bridges.NativeSectorDP.VoronoiK2SectorSound`,
   `OneDeep.OnlineVerifier`, and `CyclicDP.RingAndTreeWiring`.

All arithmetic is exact (`Nat`, `Int`, `Int64`, `UInt64`, `ℚ`, `Bool`) with zero
floating-point values, unproven placeholders, custom axioms, unsafe code, or
`native_decide`.
-/

namespace DiskCovering.N30.Lower.Residual.Oracles.FastBoundaryIv48Steps

open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.CoordinateMVT (Box1 Box3 sinHalfSq)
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
open DiskCovering.N30.Lower.Residual.Interface (Q0)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (AtScaleU30)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (K2BoundaryCert)
open DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
  (trFIv ofFIv trBox1 trBox3 toNKBoundarySpec ofNKBoundarySpec trIv48 ofIv48 trBox3_48 trQC48)

open DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64
open DiskCovering.N30.Lower.Residual.Oracles.FastBoundaryIv48Core
open DiskCovering.N30.Lower.NativeKernel
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 hiding S BoundarySpec Box3 cdivPos fdivPos
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2.Iv48Core hiding OVERFLOW48 absU64 mul128U mul48Ceil mul48Floor LIM48U
open DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core (S48R_pos uint64_toInt64_toInt mul48Ceil int64_toInt_sub int64_toUInt64_toNat NEG_LIM48_toInt_eq LIM48_toInt_eq mul48Floor OVERFLOW48 int64_toInt_add LIM48U int64_toInt_neg absU64 pi48_bounds mul128U fdivPos64_spec)

theorem nk48_evalSBetaPt48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {x : Int64} {pt : Iv48Core.SBetaPt48}
    (hx0 : 0 ≤ x.toInt) (hx1 : x.toInt ≤ Iv48Core.piLo48.toInt)
    (he : Iv48Core.evalSBetaPt48 p48 x = some pt) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let xR := (x.toInt : ℝ) / S48R
    nk48Encloses pt.sx (Real.sin xR) ∧ nk48Encloses pt.cx (Real.cos xR) ∧
    nk48Encloses pt.s (sOfX Q xR) ∧ nk48Encloses pt.beta (betaOfX Q xR) ∧
    pt.sx.isValid = true ∧ pt.cx.isValid = true ∧ pt.s.isValid = true ∧ pt.beta.isValid = true ∧
    0 ≤ pt.beta.lo.toInt ∧ pt.beta.hi.toInt ≤ p48.alpha.hi.toInt := by
  have hxR1 : (x.toInt : ℝ) / S48R ≤ Real.pi :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hx1) S48R_pos.le).trans bnd_piLo48_lt_pi.le
  have hqLoNn : (0 : Int64) ≤ p48.Q.lo := hpV.hQLoNn
  have hraw : Iv48Core.evalSBetaPt48Raw p48.Q p48.Q2p1 p48.twoQ p48.alpha x = some pt →
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      let xR := (x.toInt : ℝ) / S48R
      nk48Encloses pt.sx (Real.sin xR) ∧ nk48Encloses pt.cx (Real.cos xR) ∧
      nk48Encloses pt.s (sOfX Q xR) ∧ nk48Encloses pt.beta (betaOfX Q xR) ∧
      pt.sx.isValid = true ∧ pt.cx.isValid = true ∧ pt.s.isValid = true ∧ pt.beta.isValid = true ∧
      0 ≤ pt.beta.lo.toInt ∧ pt.beta.hi.toInt ≤ p48.alpha.hi.toInt :=
    fun hr => nk48_evalSBetaPt48Raw_sound hpV.hQ (nk48_encloses_of_contains hpV.cQ) hpV.vQ hqLoNn
      (nk48_encloses_of_contains hpV.cQ2p1) (nk48_encloses_of_contains hpV.cTwoQ)
      (nk48_encloses_of_contains hpV.cAlpha) hpV.vAlpha hx0 hxR1 hr
  unfold Iv48Core.evalSBetaPt48 at he
  by_cases hn30 : p48.isN30Q = true
  · rw [ite_eq_left hn30] at he
    obtain ⟨sc, hsc, hQeq, hQ2eq, h2Qeq, haleq, hdMeq⟩ := hpV.hN30Eq hn30
    obtain ⟨hstep, hdGrid, hdMaxHi, hptsSz, hdMaxPt, hpts⟩ := DiskCovering.N30.Lower.Residual.Oracles.BetaCache48Lemmas.nk48_n30SBetaCache48_fields hsc
    by_cases hdm : (x == Iv48Core.n30SBetaCache48.dMaxHi) = true
    · rw [ite_eq_left hdm] at he; simp only [Option.some.injEq] at he
      have hxEq : x = (Iv48.ofFixedIv sc.dMaxIv).hi := by
        have h1 := beq_iff_eq.mp hdm; rwa [hdMaxHi] at h1
      have hdm_hi_nn : 0 ≤ (Iv48.ofFixedIv sc.dMaxIv).hi.toInt := by
        have h0 := Int64.le_iff_toInt_le.mp hpV.hDMaxLoNn
        have hb := nk48_isValid_bounds hpV.vDMax; rw [hdMeq] at h0 hb; exact h0.trans hb.2.1
      have hdm_hi_pi : ((Iv48.ofFixedIv sc.dMaxIv).hi.toInt : ℝ) / S48R ≤ Real.pi := by
        rw [← hdMeq]
        exact (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp (Int64.le_trans hpV.hDMaxHiLe hpV.hDMaxGridLe))
          S48R_pos.le).trans bnd_piLo48_lt_pi.le
      have hsome := nk48_evalSBetaPt48Raw_isSome_n30 hsc hdm_hi_nn hdm_hi_pi
      rcases hdMaxPt with heq | hnone
      · rw [he, ← hQeq, ← hQ2eq, ← h2Qeq, ← haleq, ← hxEq] at heq; exact hraw heq.symm
      · rw [hnone] at hsome; cases hsome
    · rw [ite_eq_right hdm] at he
      by_cases hgd : ((0 : Int64) ≤ x && x ≤ Iv48Core.n30SBetaCache48.dGrid &&
          (x.toUInt64 % Iv48Core.n30SBetaCache48.step.toUInt64 == (0 : UInt64))) = true
      · rw [ite_eq_left hgd] at he
        dsimp only at he
        set k := (x.toUInt64 / Iv48Core.n30SBetaCache48.step.toUInt64).toNat
        by_cases hk : k < Iv48Core.n30SBetaCache48.pts.size
        · rw [dite_eq_left hk] at he; simp only [Option.some.injEq] at he
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgd
          have hdG_eq : Iv48Core.n30SBetaCache48.dGrid = p48.dMaxGrid := by
            rw [hdGrid, hpV.hDMaxGridEq, hdMeq]
          have hdG_le_pi : Iv48Core.n30SBetaCache48.dGrid.toInt ≤ 884279719003555 := by
            rw [hdG_eq, ← nk48_piLo48_toInt]; exact Int64.le_iff_toInt_le.mp hpV.hDMaxGridLe
          have hdG_ge : 281474976710656 ≤ Iv48Core.n30SBetaCache48.dGrid.toInt := by
            have hdm_ge := (nk48_n30ScaleConsts_qBounds hsc).2.2.2.2.2.2.2.2.2.2.2.2
            have hle := Int64.le_iff_toInt_le.mp hpV.hDMaxHiLe
            rw [hdG_eq]; rw [hdMeq] at hle; linarith
          have hst_pos : 0 < Iv48Core.n30SBetaCache48.step.toInt := by
            rw [hstep, nk48_fdivPos64_eq]
            have hdG_bd : -(2 ^ 62 : Int) ≤ Iv48Core.n30SBetaCache48.dGrid.toInt ∧
                Iv48Core.n30SBetaCache48.dGrid.toInt ≤ 2 ^ 62 := ⟨by linarith [hdG_ge], by linarith [hdG_le_pi]⟩
            have hfd := fdivPos64_spec
              (a := Iv48Core.n30SBetaCache48.dGrid) (d := (2048 : UInt64)) hdG_bd (by decide)
            have h2048 : ((2048 : UInt64).toNat : Int) = 2048 := rfl
            rw [h2048, hdGrid] at hfd
            have hlo' : 281474976710656 ≤ (if (((Iv48.ofFixedIv sc.dMaxIv).hi.toUInt64 % (2048 : UInt64)).toInt64 == (0 : Int64)) = true
                then (Iv48.ofFixedIv sc.dMaxIv).hi
                else (Iv48.ofFixedIv sc.dMaxIv).hi + ((2048 : Int64) - ((Iv48.ofFixedIv sc.dMaxIv).hi.toUInt64 % (2048 : UInt64)).toInt64)).toInt := by
              rwa [← hdGrid]
            omega
          have hx_eq_k : Int64.ofInt (Int.ofNat k) * Iv48Core.n30SBetaCache48.step = x := by
            have hmod : x.toUInt64.toNat % Iv48Core.n30SBetaCache48.step.toUInt64.toNat = 0 := by
              have h1 := congrArg UInt64.toNat hgd.2; rwa [UInt64.toNat_mod] at h1
            have hdiv := Nat.div_add_mod x.toUInt64.toNat Iv48Core.n30SBetaCache48.step.toUInt64.toNat
            rw [hmod, add_zero] at hdiv
            have hk_eq : k = x.toUInt64.toNat / Iv48Core.n30SBetaCache48.step.toUInt64.toNat := by
              simp only [k, UInt64.toNat_div]
            have hx_u := int64_toUInt64_toNat hx0
            have hs_u := int64_toUInt64_toNat hst_pos.le
            have hx_hi : x.toInt ≤ 884279719003555 := nk48_piLo48_toInt ▸ hx1
            have hkl : (Int.ofNat k) * Iv48Core.n30SBetaCache48.step.toInt = x.toInt := by
              rw [hk_eq, ← hs_u, ← hx_u]
              have h1 := congrArg Int.ofNat hdiv
              simpa [Int.mul_comm] using h1
            have hk_lt : k < 2049 := hptsSz ▸ hk
            have hk_i64 : (Int64.ofInt (Int.ofNat k)).toInt = Int.ofNat k :=
              DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by change -(2 ^ 63 : Int) ≤ (k : Int); linarith [Int.natCast_nonneg k])
                (by change (k : Int) < 2 ^ 63; have : (k : Int) < 2049 := Int.ofNat_lt.mpr hk_lt; linarith)
            apply nk48_int64_ext
            rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_mul
              (by rw [hk_i64, hkl]; linarith)
              (by rw [hk_i64, hkl]; linarith), hk_i64, hkl]
          have hsome := nk48_evalSBetaPt48Raw_isSome_n30 hsc hx0 hxR1
          rcases hpts k hk with heq | hnone
          · rw [he, ← hstep, hx_eq_k, ← hQeq, ← hQ2eq, ← h2Qeq, ← haleq] at heq; exact hraw heq.symm
          · rw [← hstep, hx_eq_k] at hnone; rw [hnone] at hsome; cases hsome
        · rw [dite_eq_right hk] at he; exact hraw he
      · rw [ite_eq_right hgd] at he; exact hraw he
  · rw [ite_eq_right hn30] at he; exact hraw he

theorem nk48_sqrt_isValid {a r : Iv48Core.Iv48}
    (h : Iv48.sqrt a = some r) : r.isValid = true := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt (trIv48 a) = some (trIv48 r) := by
    rw [← trIv48_sqrt, h]; rfl
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt at h'
  rw [trIv48_isValid]
  split at h'
  · cases h'
  · split at h'
    · cases hp : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
      | none => rw [hp] at h'; cases h'
      | some pr =>
        rw [hp] at h'; simp only [Option.some.injEq] at h'; rw [← h']
        have hps := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp
        have hlim : LIM48U.toNat = 2305843009213693952 := by decide
        have h1 := uint64_toInt64_toInt (u := pr.1) (by have := hps.1; omega)
        have h2 := uint64_toInt64_toInt (u := pr.2) (by have := hps.2.1; omega)
        have hle : pr.1.toNat ≤ pr.2.toNat := by
          have : (pr.1.toNat : ℝ) ≤ (pr.2.toNat : ℝ) :=
            (div_le_div_iff_of_pos_right S48R_pos).mp (hps.2.2.1.trans hps.2.2.2)
          exact_mod_cast this
        unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked
        have hc : (decide (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48 ≤ pr.1.toInt64) && decide (pr.1.toInt64 ≤ pr.2.toInt64) &&
            decide (pr.2.toInt64 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq,
            LIM48_toInt_eq, h1, h2]; omega
        rw [ite_eq_left hc, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff, NEG_LIM48_toInt_eq,
          LIM48_toInt_eq, h1, h2]; omega
    · cases hp1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
      | none => rw [hp1] at h'; cases h'
      | some pr1 =>
        rw [hp1] at h'
        cases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
        | none => rw [hp2] at h'; cases h'
        | some pr2 =>
          rw [hp2] at h'; simp only [Option.some.injEq] at h'; rw [← h']
          have hps1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp1
          have hps2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp2
          have hlim : LIM48U.toNat = 2305843009213693952 := by decide
          have h1 := uint64_toInt64_toInt (u := pr1.1) (by have := hps1.1; omega)
          have h2 := uint64_toInt64_toInt (u := pr2.2) (by have := hps2.2.1; omega)
          have hle : pr1.1.toNat ≤ pr2.2.toNat := by
            have hbad0 : (¬(!(trIv48 a).isValid || decide ((trIv48 a).lo < (0 : Int64))) = true) := by
              assumption
            have hva : (trIv48 a).isValid = true := by
              by_cases hv' : (trIv48 a).isValid = true
              · exact hv'
              · exfalso
                exact hbad0 (by rw [Bool.eq_false_iff.mpr hv', Bool.not_false, Bool.true_or])
            have hvb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds hva
            have hlo0 : 0 ≤ (trIv48 a).lo.toInt := by
              by_contra hlt; push Not at hlt
              have hlt64 : (trIv48 a).lo < (0 : Int64) :=
                Int64.lt_iff_toInt_lt.mpr (by rw [Int64.toInt_zero]; exact hlt)
              exact hbad0 (by rw [decide_eq_true hlt64, Bool.or_true])
            have hu1 : ((trIv48 a).lo.toUInt64.toNat : ℝ) = ((trIv48 a).lo.toInt : ℝ) := by
              exact_mod_cast int64_toUInt64_toNat hlo0
            have hu2 : ((trIv48 a).hi.toUInt64.toNat : ℝ) = ((trIv48 a).hi.toInt : ℝ) := by
              exact_mod_cast int64_toUInt64_toNat (hlo0.trans hvb.2.1)
            have hsq_le : Real.sqrt (((trIv48 a).lo.toUInt64.toNat : ℝ) / S48R) ≤
                Real.sqrt (((trIv48 a).hi.toUInt64.toNat : ℝ) / S48R) := by
              apply Real.sqrt_le_sqrt
              refine div_le_div_of_nonneg_right ?_ S48R_pos.le
              rw [hu1, hu2]; exact_mod_cast hvb.2.1
            have : (pr1.1.toNat : ℝ) ≤ (pr2.2.toNat : ℝ) :=
              (div_le_div_iff_of_pos_right S48R_pos).mp (hps1.2.2.1.trans (hsq_le.trans hps2.2.2.2))
            exact_mod_cast this
          unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked
          have hc : (decide (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48 ≤ pr1.1.toInt64) && decide (pr1.1.toInt64 ≤ pr2.2.toInt64) &&
              decide (pr2.2.toInt64 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq,
              LIM48_toInt_eq, h1, h2]; omega
          rw [ite_eq_left hc, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff, NEG_LIM48_toInt_eq,
            LIM48_toInt_eq, h1, h2]; omega

theorem nk48_evalSBetaIv48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {xIv : Iv48Core.Iv48} {res : Iv48Core.SBetaIv48}
    (he : Iv48Core.evalSBetaIv48 p48 xIv = some res) :
    0 ≤ xIv.lo.toInt ∧ xIv.hi.toInt ≤ Iv48Core.piLo48.toInt ∧
    xIv.lo ≤ xIv.hi ∧ xIv.isValid = true ∧
    res.s.isValid = true ∧ res.beta.isValid = true ∧
    0 ≤ res.beta.lo.toInt ∧ res.beta.hi.toInt ≤ p48.alpha.hi.toInt ∧
    (∀ {x : ℝ}, nk48Contains xIv x →
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      nk48Encloses res.s (sOfX Q x) ∧
      nk48Encloses res.beta (betaOfX Q x) ∧
      nk48Encloses res.dsdx (Q * Real.sin x / sOfX Q x) ∧
      nk48Encloses res.dbdx ((Q * Real.cos x - 1) / sOfX Q x ^ 2)) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hQ := hpV.hQ
  unfold Iv48Core.evalSBetaIv48 at he
  by_cases hbad : (!xIv.isValid || xIv.lo < (0 : Int64) || Iv48Core.piLo48 < xIv.hi) = true
  · rw [ite_eq_left hbad] at he; cases he
  · rw [ite_eq_right hbad] at he
    simp only [Bool.or_eq_true, not_or] at hbad
    have hxv : xIv.isValid = true := by cases hv : xIv.isValid <;> simp_all
    have hxb := nk48_isValid_bounds hxv
    have hxlo0 : 0 ≤ xIv.lo.toInt := le_of_not_gt fun h => hbad.1.2 (decide_eq_true (Int64.lt_iff_toInt_lt.mpr h))
    have hxhi1 : xIv.hi.toInt ≤ Iv48Core.piLo48.toInt :=
      le_of_not_gt fun h => hbad.2 (decide_eq_true (Int64.lt_iff_toInt_lt.mpr h))
    have hxlo_pi : xIv.lo.toInt ≤ Iv48Core.piLo48.toInt := hxb.2.1.trans hxhi1
    have hxhi_nn : 0 ≤ xIv.hi.toInt := hxlo0.trans hxb.2.1
    have hxR_hi : (xIv.hi.toInt : ℝ) / S48R ≤ Real.pi :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hxhi1) S48R_pos.le).trans bnd_piLo48_lt_pi.le
    have hxR_lo0 : 0 ≤ (xIv.lo.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast hxlo0) S48R_pos.le
    have hpi_hi_le : (Iv48Core.piLo48.toInt : ℝ) / S48R ≤ Real.pi := bnd_piLo48_lt_pi.le
    by_cases heq : (xIv.lo == xIv.hi) = true
    · rw [ite_eq_left heq] at he
      cases hpt : Iv48Core.evalSBetaPt48 p48 xIv.lo with
      | none => rw [hpt] at he; cases he
      | some pt =>
        rw [hpt] at he; dsimp only at he
        cases hd1 : Iv48.div (Iv48.mul p48.Q pt.sx) pt.s with
        | none => rw [hd1] at he; cases he
        | some dsdx =>
          rw [hd1] at he
          cases hd2 : Iv48.div
              (Iv48.sub (Iv48.mul p48.Q pt.cx) Iv48.one)
              (Iv48.sq pt.s) with
          | none => rw [hd2] at he; cases he
          | some dbdx =>
            rw [hd2] at he; simp only [Option.some.injEq] at he; subst he
            have hps := nk48_evalSBetaPt48_sound hpV hxlo0 hxlo_pi hpt
            refine ⟨hxlo0, hxhi1, Int64.le_iff_toInt_le.mpr hxb.2.1, hxv, hps.2.2.2.2.2.2.1, hps.2.2.2.2.2.2.2.1,
              hps.2.2.2.2.2.2.2.2.1, hps.2.2.2.2.2.2.2.2.2, ?_⟩
            intro x hx
            have hxeq : x = (xIv.lo.toInt : ℝ) / S48R := by
              have hlh := beq_iff_eq.mp heq
              have hx1' : (xIv.lo.toInt : ℝ) / S48R ≤ x := hx.1
              have hx2' : x ≤ (xIv.hi.toInt : ℝ) / S48R := hx.2
              rw [← hlh] at hx2'
              exact le_antisymm hx2' hx1'
            rw [hxeq]
            refine ⟨hps.2.2.1, hps.2.2.2.1,
              nk48_encloses_of_mem (nk48_div (nk48_mul (nk48_encloses_of_contains hpV.cQ) hps.1) hps.2.2.1 hd1).1,
              nk48_encloses_of_mem (nk48_div (nk48_sub (nk48_mul (nk48_encloses_of_contains hpV.cQ) hps.2.1) nk48_one) (nk48_sq hps.2.2.1) hd2).1⟩
    · rw [ite_eq_right heq] at he
      cases hpa : Iv48Core.evalSBetaPt48 p48 xIv.lo with
      | none => rw [hpa] at he; cases he
      | some pa =>
        rw [hpa] at he
        cases hpb : Iv48Core.evalSBetaPt48 p48 xIv.hi with
        | none => rw [hpb] at he; cases he
        | some pb =>
          rw [hpb] at he; dsimp only at he
          have hsa := nk48_evalSBetaPt48_sound hpV hxlo0 hxlo_pi hpa
          have hsb := nk48_evalSBetaPt48_sound hpV hxhi_nn hxhi1 hpb
          have hpa_sB := nk48_isValid_bounds hsa.2.2.2.2.2.2.1
          have hpb_sB := nk48_isValid_bounds hsb.2.2.2.2.2.2.1
          have hpa_sC := nk48_contains_of_valid hsa.2.2.1 hsa.2.2.2.2.2.2.1
          have hpb_sC := nk48_contains_of_valid hsb.2.2.1 hsb.2.2.2.2.2.2.1
          have hs_mono : sOfX Q ((xIv.lo.toInt : ℝ) / S48R) ≤ sOfX Q ((xIv.hi.toInt : ℝ) / S48R) :=
            nk_boundary_sOfX_mono hQ hxR_lo0 (div_le_div_of_nonneg_right (by exact_mod_cast hxb.2.1) S48R_pos.le) hxR_hi
          have hs_lh : pa.s.lo.toInt ≤ pb.s.hi.toInt := by
            have : (pa.s.lo.toInt : ℝ) / S48R ≤ (pb.s.hi.toInt : ℝ) / S48R := (hpa_sC.1.trans hs_mono).trans hpb_sC.2
            have : (pa.s.lo.toInt : ℝ) ≤ (pb.s.hi.toInt : ℝ) := (div_le_div_iff_of_pos_right S48R_pos).mp this
            exact_mod_cast this
          have hsIvV : Iv48.isValid ⟨pa.s.lo, pb.s.hi⟩ = true :=
            nk48_isValid_mk hpa_sB.1 hs_lh hpb_sB.2.2
          have hpa_bB := nk48_isValid_bounds hsa.2.2.2.2.2.2.2.1
          have hpb_bB := nk48_isValid_bounds hsb.2.2.2.2.2.2.2.1
          have halB := nk48_isValid_bounds hpV.vAlpha
          have hblo0 : 0 ≤ (max (0 : Int64) (min pa.beta.lo pb.beta.lo)).toInt := by
            rw [nk48_int64_toInt_max]; exact le_max_left _ _
          have hbhi_le : (min p48.alpha.hi (if xIv.hi ≤ p48.dMax.lo then pb.beta.hi else p48.alpha.hi)).toInt ≤ p48.alpha.hi.toInt := by
            rw [nk48_int64_toInt_min]; exact min_le_left _ _
          have hblo_hi : (max (0 : Int64) (min pa.beta.lo pb.beta.lo)).toInt ≤
              (min p48.alpha.hi (if xIv.hi ≤ p48.dMax.lo then pb.beta.hi else p48.alpha.hi)).toInt := by
            rw [nk48_int64_toInt_max, nk48_int64_toInt_min]
            have ha0 : (0 : Int) ≤ pa.beta.lo.toInt := hsa.2.2.2.2.2.2.2.2.1
            have ha1 : pa.beta.hi.toInt ≤ p48.alpha.hi.toInt := hsa.2.2.2.2.2.2.2.2.2
            have hb0 : (0 : Int) ≤ pb.beta.lo.toInt := hsb.2.2.2.2.2.2.2.2.1
            have hal_nn : (0 : Int) ≤ p48.alpha.hi.toInt := Int.le_trans ha0 (Int.le_trans hpa_bB.2.1 ha1)
            by_cases hdm : xIv.hi ≤ p48.dMax.lo
            · rw [ite_eq_left hdm, nk48_int64_toInt_min]
              have hpa_le : min pa.beta.lo.toInt pb.beta.lo.toInt ≤ p48.alpha.hi.toInt :=
                Int.le_trans (min_le_left _ _) (Int.le_trans hpa_bB.2.1 ha1)
              have hpb_le : min pa.beta.lo.toInt pb.beta.lo.toInt ≤ pb.beta.hi.toInt :=
                Int.le_trans (min_le_right _ _) hpb_bB.2.1
              exact max_le (by rw [Int64.toInt_zero]; exact le_min hal_nn (Int.le_trans hb0 hpb_bB.2.1)) (le_min hpa_le hpb_le)
            · rw [ite_eq_right hdm, nk48_int64_toInt_min]
              have hpa_le : min pa.beta.lo.toInt pb.beta.lo.toInt ≤ p48.alpha.hi.toInt :=
                Int.le_trans (min_le_left _ _) (Int.le_trans hpa_bB.2.1 ha1)
              exact max_le (by rw [Int64.toInt_zero]; exact le_min hal_nn hal_nn) (le_min hpa_le hpa_le)
          have hbIvV : Iv48.isValid
              ⟨max (0 : Int64) (min pa.beta.lo pb.beta.lo),
               min p48.alpha.hi (if xIv.hi ≤ p48.dMax.lo then pb.beta.hi else p48.alpha.hi)⟩ = true := by
            have hlo_b : (-2305843009213693952 : Int) ≤ (max (0 : Int64) (min pa.beta.lo pb.beta.lo)).toInt :=
              Int.le_trans (by norm_num) hblo0
            have hhi_b : (min p48.alpha.hi (if xIv.hi ≤ p48.dMax.lo then pb.beta.hi else p48.alpha.hi)).toInt ≤ 2305843009213693952 :=
              Int.le_trans hbhi_le halB.2.2
            exact nk48_isValid_mk hlo_b hblo_hi hhi_b
          set sIv : Iv48Core.Iv48 := ⟨pa.s.lo, pb.s.hi⟩
          set betaIv : Iv48Core.Iv48 :=
            ⟨max (0 : Int64) (min pa.beta.lo pb.beta.lo),
             min p48.alpha.hi (if xIv.hi ≤ p48.dMax.lo then pb.beta.hi else p48.alpha.hi)⟩
          set sx : Iv48Core.Iv48 :=
            if xIv.hi ≤ Iv48Core.halfPiLo48 then ⟨pa.sx.lo, pb.sx.hi⟩ else Iv48.sin xIv
          set cx : Iv48Core.Iv48 := ⟨pb.cx.lo, pa.cx.hi⟩
          set s2 := Iv48.clampNonneg
            (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx))
          cases hd1 : Iv48.div (Iv48.mul p48.Q sx) sIv with
          | none => rw [hd1] at he; cases he
          | some dsdx =>
            rw [hd1] at he
            cases hd2 : Iv48.div
                (Iv48.sub (Iv48.mul p48.Q cx) Iv48.one) s2 with
            | none => rw [hd2] at he; cases he
            | some dbdx =>
              rw [hd2] at he; simp only [Option.some.injEq] at he; subst he
              refine ⟨hxlo0, hxhi1, Int64.le_iff_toInt_le.mpr hxb.2.1, hxv, hsIvV, hbIvV, hblo0, hbhi_le, ?_⟩
              intro x hx
              have hx0 : 0 ≤ x := hxR_lo0.trans hx.1
              have hx1 : x ≤ Real.pi := hx.2.trans hxR_hi
              have hpa_sxC := nk48_contains_of_valid hsa.1 hsa.2.2.2.2.1
              have hpb_sxC := nk48_contains_of_valid hsb.1 hsb.2.2.2.2.1
              have hpa_cxC := nk48_contains_of_valid hsa.2.1 hsa.2.2.2.2.2.1
              have hpb_cxC := nk48_contains_of_valid hsb.2.1 hsb.2.2.2.2.2.1
              have hpa_bC := nk48_contains_of_valid hsa.2.2.2.1 hsa.2.2.2.2.2.2.2.1
              have hpb_bC := nk48_contains_of_valid hsb.2.2.2.1 hsb.2.2.2.2.2.2.2.1
              have hal_hi_C : alphaMax Q ≤ (p48.alpha.hi.toInt : ℝ) / S48R := (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cAlpha) hpV.vAlpha).2
              have hsE : nk48Encloses sIv (sOfX Q x) :=
                nk48_encloses_of_contains
                  ⟨hpa_sC.1.trans (nk_boundary_sOfX_mono hQ hxR_lo0 hx.1 hx1),
                   (nk_boundary_sOfX_mono hQ hx0 hx.2 hxR_hi).trans hpb_sC.2⟩
              have hbb := nk48_betaOfX_bounds_Icc hQ hxR_lo0 hxR_hi hx
              have hbm := betaOfX_mem_Icc_pi hQ hx0 hx1
              have hbE : nk48Encloses betaIv (betaOfX Q x) := by
                apply nk48_encloses_of_contains
                constructor
                · change ((max (0 : Int64) (min pa.beta.lo pb.beta.lo)).toInt : ℝ) / S48R ≤ betaOfX Q x
                  rw [nk48_int64_toInt_max, Int.cast_max, max_div_of_nonneg S48R_pos.le,
                      nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg S48R_pos.le]
                  refine max_le (by simpa using hbm.1) ?_
                  exact (min_le_min hpa_bC.1 hpb_bC.1).trans hbb.1
                · change betaOfX Q x ≤ ((min p48.alpha.hi (if xIv.hi ≤ p48.dMax.lo then pb.beta.hi else p48.alpha.hi)).toInt : ℝ) / S48R
                  rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg S48R_pos.le]
                  refine le_min (hbm.2.trans hal_hi_C) ?_
                  split_ifs with hdm
                  · have hdmR : (xIv.hi.toInt : ℝ) / S48R ≤ xMax Q :=
                      (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp hdm) S48R_pos.le).trans
                        (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cDMax) hpV.vDMax).1
                    have hbb2 := hbb.2; rw [ite_eq_left hdmR] at hbb2
                    exact hbb2.trans hpb_bC.2
                  · exact hbm.2.trans hal_hi_C
              have hsxE : nk48Encloses sx (Real.sin x) := by
                dsimp only [sx]; split_ifs with hhp
                · have hhpR : (xIv.hi.toInt : ℝ) / S48R ≤ Real.pi / 2 :=
                    (div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp hhp) S48R_pos.le).trans
                      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPi48_bounds.1
                  have h1 : Real.sin ((xIv.lo.toInt : ℝ) / S48R) ≤ Real.sin x :=
                    Real.strictMonoOn_sin.monotoneOn ⟨le_trans (by linarith [Real.pi_pos]) hxR_lo0, hx.1.trans (hx.2.trans hhpR)⟩
                      ⟨le_trans (by linarith [Real.pi_pos]) hx0, hx.2.trans hhpR⟩ hx.1
                  have h2 : Real.sin x ≤ Real.sin ((xIv.hi.toInt : ℝ) / S48R) :=
                    Real.strictMonoOn_sin.monotoneOn ⟨le_trans (by linarith [Real.pi_pos]) hx0, hx.2.trans hhpR⟩
                      ⟨le_trans (by linarith [Real.pi_pos]) (hxR_lo0.trans (hx.1.trans hx.2)), hhpR⟩ hx.2
                  exact nk48_encloses_of_contains ⟨hpa_sxC.1.trans h1, h2.trans hpb_sxC.2⟩
                · exact nk48_sin (nk48_encloses_of_contains hx)
              have hcxE : nk48Encloses cx (Real.cos x) := by
                have h1 : Real.cos ((xIv.hi.toInt : ℝ) / S48R) ≤ Real.cos x :=
                  Real.antitoneOn_cos ⟨hx0, hx1⟩ ⟨hxR_lo0.trans (hx.1.trans hx.2), hxR_hi⟩ hx.2
                have h2 : Real.cos x ≤ Real.cos ((xIv.lo.toInt : ℝ) / S48R) :=
                  Real.antitoneOn_cos ⟨hxR_lo0, (hx.1.trans hx.2).trans hxR_hi⟩ ⟨hx0, hx1⟩ hx.1
                exact nk48_encloses_of_contains ⟨hpb_cxC.1.trans h1, h2.trans hpa_cxC.2⟩
              have hs2E : nk48Encloses s2 (sOfX Q x ^ 2) := by
                have hsq_eq : sOfX Q x ^ 2 = Q ^ 2 + 1 - 2 * Q * Real.cos x := by
                  unfold sOfX; exact Real.sq_sqrt (sOfX_sq_pos hQ).le
                rw [hsq_eq]
                exact nk48_clampNonneg (nk48_sub (nk48_encloses_of_contains hpV.cQ2p1) (nk48_mul (nk48_encloses_of_contains hpV.cTwoQ) hcxE)) (sOfX_sq_pos hQ).le
              exact ⟨hsE, hbE,
                nk48_encloses_of_mem (nk48_div (nk48_mul (nk48_encloses_of_contains hpV.cQ) hsxE) hsE hd1).1,
                nk48_encloses_of_mem (nk48_div (nk48_sub (nk48_mul (nk48_encloses_of_contains hpV.cQ) hcxE) nk48_one) hs2E hd2).1⟩

/-! ### `Iv48` Natural Upper Bound, Corner Domination, Gradient, Anchor & Surface Helpers -/

theorem nk48_edge_le_eff_pair {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {si sj d : ℝ} (hsi0 : 0 ≤ si) (hsj0 : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    {r2clIv ellIv : Iv48Core.Iv48}
    (hr2cl : nk48Encloses r2clIv (chordSq si sj d))
    (hell : nk48Encloses ellIv (halfChord si sj d)) (hellV : ellIv.isValid = true) :
    let leEff := if (0 : Int64) ≤ p48.lx.lo then p48.le
      else Iv48.add p48.le (Iv48.mul ⟨p48.lx.lo, p48.lx.lo⟩ ⟨ellIv.hi, ellIv.hi⟩)
    let edgeLx := if (0 : Int64) ≤ p48.lx.lo then Iv48.mul (Iv48.neg p48.lx) (Iv48.quarter r2clIv)
      else Iv48.zero
    leEff.isValid = true →
    ∃ edgeR : ℝ, nk48Encloses leEff ((leEff.lo.toInt : ℝ) / S48R) ∧ nk48Encloses edgeLx edgeR ∧
      -(sp.lx : ℝ) * (halfChord si sj d) ^ 2 - (sp.le : ℝ) * halfChord si sj d ≤
        edgeR - ((leEff.lo.toInt : ℝ) / S48R) * halfChord si sj d := by
  intro leEff edgeLx hleV
  have hSpos := S48R_pos
  have h_ : 0 ≤ si ∧ 0 ≤ sj := ⟨hsi0, hsj0⟩
  by_cases hlx0 : (0 : Int64) ≤ p48.lx.lo
  · have hle_eq : leEff = p48.le := ite_eq_left hlx0
    have hed_eq : edgeLx = Iv48.mul (Iv48.neg p48.lx) (Iv48.quarter r2clIv) := ite_eq_left hlx0
    refine ⟨-(sp.lx : ℝ) * (chordSq si sj d / 4), ?_, ?_, ?_⟩
    · rw [hle_eq]
      have hc := nk48_contains_of_valid (nk48_encloses_of_contains hpV.cLe) hpV.vLe
      exact nk48_encloses_of_contains ⟨le_rfl, hc.1.trans hc.2⟩
    · rw [hed_eq]; exact nk48_mul (nk48_neg (nk48_encloses_of_contains hpV.cLx)) (nk48_quarter hr2cl)
    · have hle_lo : (leEff.lo.toInt : ℝ) / S48R ≤ (sp.le : ℝ) := by
        rw [hle_eq]; exact (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cLe) hpV.vLe).1
      have hhc_sq : halfChord si sj d ^ 2 = chordSq si sj d / 4 :=
        Real.sq_sqrt (by unfold chordSq; have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith : d / 2 ≤ Real.pi); positivity)
      have hmul := mul_le_mul_of_nonneg_right hle_lo (Real.sqrt_nonneg (chordSq si sj d / 4))
      rw [hhc_sq]; unfold halfChord at hmul ⊢; linarith
  · have hle_eq : leEff = Iv48.add p48.le (Iv48.mul ⟨p48.lx.lo, p48.lx.lo⟩ ⟨ellIv.hi, ellIv.hi⟩) := ite_eq_right hlx0
    have hed_eq : edgeLx = Iv48.zero := ite_eq_right hlx0
    have hlx_neg : (p48.lx.lo.toInt : ℝ) / S48R ≤ 0 := by
      have : p48.lx.lo.toInt < 0 := by by_contra hge; exact hlx0 (Int64.le_iff_toInt_le.mpr (by simpa [Int64.toInt_zero] using le_of_not_gt hge))
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast this.le) hSpos.le
    have hell_hi : halfChord si sj d ≤ (ellIv.hi.toInt : ℝ) / S48R := (nk48_contains_of_valid hell hellV).2
    have hce_lo : (leEff.lo.toInt : ℝ) / S48R ≤ (sp.le : ℝ) + ((p48.lx.lo.toInt : ℝ) / S48R) * ((ellIv.hi.toInt : ℝ) / S48R) := by
      have hsum := nk48_add (nk48_encloses_of_contains hpV.cLe) (nk48_mul (nk48_encloses_of_contains (nk48_point p48.lx.lo)) (nk48_encloses_of_contains (nk48_point ellIv.hi)))
      have hsc := (nk48_contains_of_valid hsum (by rw [← hle_eq]; exact hleV)).1
      simpa [hle_eq, trIv48, S48R] using hsc
    refine ⟨0, ?_, by rw [hed_eq]; exact nk48_zero, ?_⟩
    · have hb := nk48_isValid_bounds hleV
      exact nk48_encloses_of_contains ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast hb.2.1) hSpos.le⟩
    · have habs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.edge_absorption_neg_lx (Real.sqrt_nonneg _) hell_hi
        (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cLx) hpV.vLx).1 hlx_neg hce_lo
      unfold halfChord at habs ⊢
      linarith

theorem nk48_boundaryNat_core {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {siIv sjIv biIv bjIv dIv r2clIv ellIv etaIv : Iv48Core.Iv48}
    {branch : Nat} {si sj bi bj d etaI : ℝ}
    (hsi0 : 0 ≤ si) (hsj0 : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hsi : nk48Encloses siIv si) (hsj : nk48Encloses sjIv sj)
    (hbi : nk48Encloses biIv bi) (hbj : nk48Encloses bjIv bj)
    (hd : nk48Contains dIv d) (hdV : dIv.isValid = true) (hr2cl : nk48Encloses r2clIv (chordSq si sj d))
    (hell : nk48Encloses ellIv (halfChord si sj d)) (hellV : ellIv.isValid = true)
    (heta : if branch = 2 then nk48Encloses etaIv (Real.pi - d - etaI) else nk48Encloses etaIv etaI) :
    let scIv := Iv48.sincIv dIv
    let halfProd := Iv48.half (Iv48.mul (Iv48.mul siIv sjIv) scIv)
    let psiI := Iv48.mul p48.wi (Iv48.sub biIv p48.alpha)
    let psiJ := Iv48.mul p48.wj (Iv48.sub bjIv p48.alpha)
    let phiPsi := Iv48.add (Iv48.sub (p48.qPhiI.eval siIv) (p48.qPhiJ.eval sjIv)) (Iv48.add psiI psiJ)
    let evalWith (dC ed : Iv48Core.Iv48) :=
      let ang := if branch == 2 then
          Iv48.add (Iv48.add
            (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pi) dC) dIv) p48.negPiPi)
            (Iv48.mul p48.dpIJ etaIv)
        else
          Iv48.add (Iv48.add
            (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pj) dC) dIv) p48.negPjPi)
            (Iv48.mul p48.dpJI etaIv)
      Iv48.add (Iv48.add ang ed) phiPsi
    ((evalWith halfProd (p48.qEdge.eval ellIv)).isValid = true →
      boundaryObj sp si sj bi bj d etaI ≤ ((evalWith halfProd (p48.qEdge.eval ellIv)).hi.toInt : ℝ) / S48R) ∧
    (∀ (_hpos : (0 : Int64) < p48.le.lo),
      let leEff := if (0 : Int64) ≤ p48.lx.lo then p48.le
        else Iv48.add p48.le (Iv48.mul ⟨p48.lx.lo, p48.lx.lo⟩ ⟨ellIv.hi, ellIv.hi⟩)
      let edgeLx := if (0 : Int64) ≤ p48.lx.lo then Iv48.mul (Iv48.neg p48.lx) (Iv48.quarter r2clIv)
        else Iv48.zero
      let sincHalf : Iv48Core.Iv48 := ⟨Iv48.sincLo (Iv48Core.cdivPos64 dIv.hi 2), Iv48Core.S48⟩
      let sqrtSiSj := match Iv48.sqrt (Iv48.mul siIv sjIv) with | some v => v | none => Iv48.zero
      let leFactor := Iv48.half (Iv48.mul leEff (Iv48.mul sqrtSiSj sincHalf))
      leEff.isValid = true → (0 : Int64) < leEff.lo →
      ((evalWith (Iv48.add halfProd leFactor) edgeLx).isValid = true →
        boundaryObj sp si sj bi bj d etaI ≤ ((evalWith (Iv48.add halfProd leFactor) edgeLx).hi.toInt : ℝ) / S48R) ∧
      (p48.symPhi = true →
        let sHull := Iv48.hull siIv sjIv
        let phi' := Iv48.add p48.p1i (Iv48.mul (Iv48.scale2 p48.p2i) sHull)
        let cap := Iv48Core.fdivPos64 ((3 : Int64) * leEff.lo) 10
        phi'.isValid = true → phi'.absMaxU ≤ cap.toUInt64 →
        let leFactor45 := Iv48.divPosU64 (Iv48.scale4 leFactor) 5
        let dCoeffSym := Iv48.add halfProd leFactor45
        let angSym := if branch == 2 then
            Iv48.add (Iv48.add
              (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pi) dCoeffSym) dIv) p48.negPiPi)
              (Iv48.mul p48.dpIJ etaIv)
          else
            Iv48.add (Iv48.add
              (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pj) dCoeffSym) dIv) p48.negPjPi)
              (Iv48.mul p48.dpJI etaIv)
        let totSym := Iv48.add (Iv48.add angSym edgeLx) (Iv48.add psiI psiJ)
        totSym.isValid = true → boundaryObj sp si sj bi bj d etaI ≤ (totSym.hi.toInt : ℝ) / S48R)) := by
  intro scIv halfProd psiI psiJ phiPsi evalWith
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hQ := hpV.hQ
  have hdE := nk48_encloses_of_contains hd
  have hscE : nk48Encloses scIv (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d) := nk48_sincIv hd0 hd1 hd
  have hhpE : nk48Encloses halfProd (si * sj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d / 2) :=
    nk48_half (nk48_mul (nk48_mul hsi hsj) hscE)
  have hhp_mul : si * sj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d / 2 * d = si * sj * Real.sin d / 2 := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sin_eq_sincReal_mul d]; ring
  have heval_le : ∀ {dCIv edIv : Iv48Core.Iv48} {dC ed : ℝ},
      nk48Encloses dCIv dC → nk48Encloses edIv ed →
      -(si * sj * Real.sin d / 2) + (-(sp.lx : ℝ) * (halfChord si sj d) ^ 2 - (sp.le : ℝ) * halfChord si sj d) ≤
        -(dC * d) + ed →
      (evalWith dCIv edIv).isValid = true →
      boundaryObj sp si sj bi bj d etaI ≤ ((evalWith dCIv edIv).hi.toInt : ℝ) / S48R := by
    intro dCIv edIv dC ed hdC hed hdom hv
    have hPhiI : nk48Encloses (p48.qPhiI.eval siIv) ((sp.p2i : ℝ) * si ^ 2 + (sp.p1i : ℝ) * si) := by
      rw [hpV.hPhiI]; exact nk48_qcEval (nk48_encloses_of_contains hpV.cP2i) (nk48_encloses_of_contains hpV.cP1i) hsi
    have hPhiJ : nk48Encloses (p48.qPhiJ.eval sjIv) ((sp.p2j : ℝ) * sj ^ 2 + (sp.p1j : ℝ) * sj) := by
      rw [hpV.hPhiJ]; exact nk48_qcEval (nk48_encloses_of_contains hpV.cP2j) (nk48_encloses_of_contains hpV.cP1j) hsj
    have hPP := nk48_add (nk48_sub hPhiI hPhiJ)
      (nk48_add (nk48_mul (nk48_encloses_of_contains hpV.cWi) (nk48_sub hbi (nk48_encloses_of_contains hpV.cAlpha)))
        (nk48_mul (nk48_encloses_of_contains hpV.cWj) (nk48_sub hbj (nk48_encloses_of_contains hpV.cAlpha))))
    have hAng : nk48Encloses
          (if branch == 2 then
            Iv48.add (Iv48.add
              (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pi) dCIv) dIv) p48.negPiPi)
              (Iv48.mul p48.dpIJ etaIv)
          else
            Iv48.add (Iv48.add
              (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pj) dCIv) dIv) p48.negPjPi)
              (Iv48.mul p48.dpJI etaIv))
          (((sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * (Real.pi - d - etaI)) - dC * d) := by
      by_cases hb2 : branch = 2
      · rw [hb2, ite_eq_left (by decide : ((2 : Nat) == 2) = true)]
        have heta2 : nk48Encloses etaIv (Real.pi - d - etaI) := by rw [ite_eq_left hb2] at heta; exact heta
        exact nk48_encloses_of_eq (nk48_add (nk48_add (nk48_mul (nk48_sub (nk48_add (nk48_encloses_of_contains hpV.cL) (nk48_encloses_of_contains hpV.cPi)) hdC) hdE) (nk48_encloses_of_contains hpV.cNegPiPi))
          (nk48_mul (nk48_encloses_of_contains hpV.cDpIJ) heta2)) (by ring)
      · rw [beq_false_of_ne hb2, ite_eq_right (by decide)]
        have heta1 : nk48Encloses etaIv etaI := by rw [ite_eq_right hb2] at heta; exact heta
        exact nk48_encloses_of_eq (nk48_add (nk48_add (nk48_mul (nk48_sub (nk48_add (nk48_encloses_of_contains hpV.cL) (nk48_encloses_of_contains hpV.cPj)) hdC) hdE) (nk48_encloses_of_contains hpV.cNegPjPi))
          (nk48_mul (nk48_encloses_of_contains hpV.cDpJI) heta1)) (by ring)
    have hTot := nk48_contains_of_valid (nk48_add (nk48_add hAng hed) hPP) hv
    have hhc_sq : halfChord si sj d ^ 2 = chordSq si sj d / 4 :=
      Real.sq_sqrt (by unfold chordSq; have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith : d / 2 ≤ Real.pi); positivity)
    have hobj : boundaryObj sp si sj bi bj d etaI =
        ((sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * (Real.pi - d - etaI)) +
        (-(si * sj * Real.sin d / 2) + (-(sp.lx : ℝ) * (halfChord si sj d) ^ 2 - (sp.le : ℝ) * halfChord si sj d)) +
        (((sp.p2i : ℝ) * si ^ 2 + (sp.p1i : ℝ) * si) - ((sp.p2j : ℝ) * sj ^ 2 + (sp.p1j : ℝ) * sj) +
          ((sp.wi : ℝ) * (bi - alphaMax Q) + (sp.wj : ℝ) * (bj - alphaMax Q))) := by
      unfold boundaryObj; rw [hhc_sq]; dsimp only [Q]; ring
    have hTot2 : (((sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * (Real.pi - d - etaI)) - dC * d + ed) +
        (((sp.p2i : ℝ) * si ^ 2 + (sp.p1i : ℝ) * si) - ((sp.p2j : ℝ) * sj ^ 2 + (sp.p1j : ℝ) * sj) +
          ((sp.wi : ℝ) * (bi - alphaMax Q) + (sp.wj : ℝ) * (bj - alphaMax Q))) ≤ ((evalWith dCIv edIv).hi.toInt : ℝ) / S48R := hTot.2
    rw [hobj]; linarith
  constructor
  · intro hv0
    have hed0 : nk48Encloses (p48.qEdge.eval ellIv) (-(sp.lx : ℝ) * (halfChord si sj d) ^ 2 - (sp.le : ℝ) * halfChord si sj d) := by
      rw [hpV.hEdge]
      exact nk48_encloses_of_eq (nk48_qcEval (nk48_neg (nk48_encloses_of_contains hpV.cLx)) (nk48_neg (nk48_encloses_of_contains hpV.cLe)) hell) (by ring)
    exact heval_le hhpE hed0 (by linarith [hhp_mul]) hv0
  · intro hpos leEff edgeLx sincHalf sqrtSiSj leFactor hleV hleP
    have hSpos := S48R_pos
    obtain ⟨edgeR, hcEffE, hedE, hEdge_ineq⟩ :=
      nk48_edge_le_eff_pair hpV hsi0 hsj0 hd0 hd1 hr2cl hell hellV hleV
    set cEff : ℝ := (leEff.lo.toInt : ℝ) / S48R
    have hcEff_eq : cEff = (leEff.lo.toInt : ℝ) / S48R := rfl
    have hcEff_pos : 0 < cEff := by rw [hcEff_eq]; exact nk48_int64_toReal_pos hleP
    have hsqrt_en : ∃ sR : ℝ, 0 ≤ sR ∧ sR ≤ Real.sqrt (si * sj) ∧ nk48Encloses sqrtSiSj sR := by
      dsimp only [sqrtSiSj]
      cases hsq : Iv48.sqrt (Iv48.mul siIv sjIv) with
      | none => exact ⟨0, le_rfl, Real.sqrt_nonneg _, nk48_zero⟩
      | some v => exact ⟨Real.sqrt (si * sj), Real.sqrt_nonneg _, le_rfl, (nk48_sqrt (nk48_mul hsi hsj) hsq).1⟩
    obtain ⟨sR, hsR0, hsR_le, hsRE⟩ := hsqrt_en
    have hhalf_hi : d / 2 ≤ ((Iv48Core.cdivPos64 dIv.hi 2).toInt : ℝ) / S48R := by
      rw [nk48_cdivPos64_eq]
      have hd_hi : d ≤ (dIv.hi.toInt : ℝ) / S48R := hd.2
      have hd_bd : -(2 ^ 62 : Int) ≤ dIv.hi.toInt ∧ dIv.hi.toInt ≤ 2 ^ 62 := by
        have hb := nk48_isValid_bounds hdV
        have h62 : (2 : Int) ^ 62 = 4611686018427387904 := by norm_num
        rw [h62]; exact ⟨by linarith, by linarith⟩
      have hcd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64_spec (a := dIv.hi) (d := (2 : UInt64)) hd_bd (by decide)
      have hcdR : (dIv.hi.toInt : ℝ) ≤ 2 * ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 dIv.hi 2).toInt : ℝ) := by
        have h1 : dIv.hi.toInt ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 dIv.hi 2).toInt * 2 := by
          simpa [show ((2 : UInt64).toNat : Int) = 2 from rfl] using hcd.1
        exact_mod_cast (by linarith : dIv.hi.toInt ≤ 2 * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 dIv.hi 2).toInt)
      have hdiv := div_le_div_of_nonneg_right hcdR hSpos.le
      rw [mul_div_assoc] at hdiv; linarith
    have hscHalf_le : ((Iv48.sincLo (Iv48Core.cdivPos64 dIv.hi 2)).toInt : ℝ) / S48R ≤
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) :=
      nk48_sincLo (by linarith) (by linarith) hhalf_hi
    have hscHalf_en : nk48Encloses sincHalf (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2)) := by
      have hsc_le1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) ≤ 1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal_le_one (by linarith)
      exact nk48_encloses_of_contains ⟨hscHalf_le, by change _ ≤ ((Iv48Core.S48.toInt : ℝ) / S48R); rw [nk48_S48_toInt, nk48_S48R_eq]; norm_num; exact hsc_le1⟩
    have hlfE : nk48Encloses leFactor (cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2) :=
      nk48_encloses_of_eq (nk48_half (nk48_mul hcEffE (nk48_mul hsRE hscHalf_en))) (by ring)
    have hsin2_nn : 0 ≤ Real.sin (d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hlf_d : cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2 * d =
        cEff * (sR * Real.sin (d / 2)) := by
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sin_eq_sincReal_mul (d / 2)]; ring
    have hcs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.edge_le_eff_cauchy_schwarz hsi0 hsj0 hd0 hd1
    have hsR_sin : sR * Real.sin (d / 2) ≤ Real.sqrt (si * sj) * Real.sin (d / 2) :=
      mul_le_mul_of_nonneg_right hsR_le hsin2_nn
    constructor
    · intro hv1
      exact heval_le (nk48_add hhpE hlfE) hedE
        (by nlinarith [hhp_mul, hlf_d, hcs.1, hsR_sin, hEdge_ineq]) hv1
    · intro hsym sHull phi' cap hphiV habs
      have ⟨hp1eq, hp2eq⟩ := hpV.hSymPhi hsym
      have hlf45E := nk48_divPosU64 (d := (5 : UInt64)) (nk48_scale4 hlfE)
      have hlf45_eq : 4 * (cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2) / ((5 : UInt64).toNat : ℝ) * d =
          (4 / 5 : ℝ) * cEff * (sR * Real.sin (d / 2)) := by
        have h5 : ((5 : UInt64).toNat : ℝ) = 5 := by change ((5 : Nat) : ℝ) = 5; norm_num
        rw [h5]; linarith [hlf_d]
      have hcap_spec : ∀ {a : Int64}, 0 ≤ a.toInt → a.toInt < 2 ^ 63 →
          (Iv48Core.fdivPos64 a 10).toInt * 10 ≤ a.toInt ∧
          0 ≤ (Iv48Core.fdivPos64 a 10).toInt := by
        intro a ha0 ha1
        unfold Iv48Core.fdivPos64
        rw [ite_eq_left (Int64.le_iff_toInt_le.mpr (by simpa [Int64.toInt_zero] using ha0))]
        have hua : (a.toUInt64.toNat : Int) = a.toInt := int64_toUInt64_toNat ha0
        have hq_le : (a.toUInt64 / (10 : UInt64)).toNat ≤ a.toUInt64.toNat := by
          rw [UInt64.toNat_div]; exact Nat.div_le_self _ _
        have hqI : (a.toUInt64 / (10 : UInt64)).toInt64.toInt = ((a.toUInt64.toNat / 10 : Nat) : Int) := by
          rw [uint64_toInt64_toInt (by omega), UInt64.toNat_div]; rfl
        rw [hqI]; refine ⟨?_, Int.natCast_nonneg _⟩
        have hdm : a.toUInt64.toNat / 10 * 10 ≤ a.toUInt64.toNat := Nat.div_mul_le_self _ _
        exact_mod_cast (by rw [← hua]; exact_mod_cast hdm)
      have hcap_le : (cap.toInt : ℝ) / S48R ≤ (3 / 10 : ℝ) * cEff := by
        have hcap_eq : cap = Iv48Core.fdivPos64 ((3 : Int64) * leEff.lo) 10 := rfl
        have hleB := nk48_isValid_bounds hleV
        have hle_nn : 0 < leEff.lo.toInt := Int64.lt_iff_toInt_lt.mp hleP
        have h3I : (3 : Int64).toInt = 3 := by decide
        have h3_m : ((3 : Int64) * leEff.lo).toInt = 3 * leEff.lo.toInt :=
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_mul (by rw [h3I]; linarith) (by rw [h3I]; linarith)
        have hfd := (hcap_spec (a := (3 : Int64) * leEff.lo) (by linarith) (by linarith)).1
        rw [h3_m] at hfd
        have hmul : (cap.toInt : ℝ) * 10 ≤ 3 * (leEff.lo.toInt : ℝ) := by
          have : cap.toInt * 10 ≤ 3 * leEff.lo.toInt := hfd
          exact_mod_cast this
        have hdiv : (cap.toInt : ℝ) * 10 / S48R ≤ 3 * (leEff.lo.toInt : ℝ) / S48R :=
          div_le_div_of_nonneg_right hmul hSpos.le
        rw [mul_div_right_comm, mul_div_assoc] at hdiv
        rw [hcEff_eq]; linarith
      have hphi'_bd : ∀ s ∈ Set.Icc (min si sj) (max si sj),
          |(sp.p1i : ℝ) + 2 * (sp.p2i : ℝ) * s| ≤ (3 / 10 : ℝ) * cEff := by
        intro s hs
        have hsH : nk48Encloses sHull s := fun hvH => by
          have h1 : nk48Contains sHull si := nk48_hull_left hsi hvH
          have h2 : nk48Contains sHull sj := nk48_hull_right hsj hvH
          exact ⟨(le_min h1.1 h2.1).trans hs.1, hs.2.trans (max_le h1.2 h2.2)⟩
        have hp'E := nk48_add (nk48_encloses_of_contains hpV.cP1i) (nk48_mul (nk48_scale2 (nk48_encloses_of_contains hpV.cP2i)) hsH)
        have h1 := nk48_absMaxU_bound hphiV (nk48_contains_of_valid hp'E hphiV)
        have hcap_nn : 0 ≤ cap.toInt := by
          have hleB := nk48_isValid_bounds hleV
          have hle_nn : 0 < leEff.lo.toInt := Int64.lt_iff_toInt_lt.mp hleP
          have h3I : (3 : Int64).toInt = 3 := by decide
          have h3_m : ((3 : Int64) * leEff.lo).toInt = 3 * leEff.lo.toInt :=
            DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_mul (by rw [h3I]; linarith) (by rw [h3I]; linarith)
          exact (hcap_spec (a := (3 : Int64) * leEff.lo) (by linarith) (by linarith)).2
        have h2 : (cap.toUInt64.toNat : ℝ) / S48R = (cap.toInt : ℝ) / S48R := by
          have huI : (cap.toUInt64.toNat : Int) = cap.toInt := int64_toUInt64_toNat hcap_nn
          congr 1; exact_mod_cast huI
        exact (h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast UInt64.le_iff_toNat_le.mp habs) hSpos.le)).trans (h2 ▸ hcap_le)
      have hsym_diff := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.symPhi_diff_le hphi'_bd
      have hphi_eq : ((sp.p2i : ℝ) * si ^ 2 + (sp.p1i : ℝ) * si) - ((sp.p2j : ℝ) * sj ^ 2 + (sp.p1j : ℝ) * sj) =
          ((sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2) - ((sp.p1i : ℝ) * sj + (sp.p2i : ℝ) * sj ^ 2) := by
        rw [← hp1eq, ← hp2eq]; ring
      intro leFactor45 dCoeffSym angSym totSym hvS
      have hPsi := nk48_add (nk48_mul (nk48_encloses_of_contains hpV.cWi) (nk48_sub hbi (nk48_encloses_of_contains hpV.cAlpha)))
        (nk48_mul (nk48_encloses_of_contains hpV.cWj) (nk48_sub hbj (nk48_encloses_of_contains hpV.cAlpha)))
      have hAng : nk48Encloses angSym (((sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * (Real.pi - d - etaI)) -
          (si * sj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d / 2 + 4 * (cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2) / ((5 : UInt64).toNat : ℝ)) * d) := by
        dsimp only [angSym]
        by_cases hb2 : branch = 2
        · rw [hb2, ite_eq_left (by decide : ((2 : Nat) == 2) = true)]
          have heta2 : nk48Encloses etaIv (Real.pi - d - etaI) := by rw [ite_eq_left hb2] at heta; exact heta
          exact nk48_encloses_of_eq (nk48_add (nk48_add (nk48_mul (nk48_sub (nk48_add (nk48_encloses_of_contains hpV.cL) (nk48_encloses_of_contains hpV.cPi)) (nk48_add hhpE hlf45E)) hdE) (nk48_encloses_of_contains hpV.cNegPiPi))
            (nk48_mul (nk48_encloses_of_contains hpV.cDpIJ) heta2)) (by ring)
        · rw [beq_false_of_ne hb2, ite_eq_right (by decide)]
          have heta1 : nk48Encloses etaIv etaI := by rw [ite_eq_right hb2] at heta; exact heta
          exact nk48_encloses_of_eq (nk48_add (nk48_add (nk48_mul (nk48_sub (nk48_add (nk48_encloses_of_contains hpV.cL) (nk48_encloses_of_contains hpV.cPj)) (nk48_add hhpE hlf45E)) hdE) (nk48_encloses_of_contains hpV.cNegPjPi))
            (nk48_mul (nk48_encloses_of_contains hpV.cDpJI) heta1)) (by ring)
      have hTot := nk48_contains_of_valid (nk48_add (nk48_add hAng hedE) hPsi) hvS
      have hhc_sq : halfChord si sj d ^ 2 = chordSq si sj d / 4 :=
        Real.sq_sqrt (by unfold chordSq; have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith : d / 2 ≤ Real.pi); positivity)
      have hobj : boundaryObj sp si sj bi bj d etaI =
          ((sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * (Real.pi - d - etaI)) -
          si * sj * Real.sin d / 2 +
          (-(sp.lx : ℝ) * (halfChord si sj d) ^ 2 - (sp.le : ℝ) * halfChord si sj d) +
          (((sp.p2i : ℝ) * si ^ 2 + (sp.p1i : ℝ) * si) - ((sp.p2j : ℝ) * sj ^ 2 + (sp.p1j : ℝ) * sj)) +
          ((sp.wi : ℝ) * (bi - alphaMax Q) + (sp.wj : ℝ) * (bj - alphaMax Q)) := by
        unfold boundaryObj; rw [hhc_sq]; dsimp only [Q]; ring
      rw [hobj]
      have hTot2 : (sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * (Real.pi - d - etaI) -
          (si * sj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d / 2 +
            4 * (cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2) / ((5 : UInt64).toNat : ℝ)) * d +
          edgeR + ((sp.wi : ℝ) * (bi - alphaMax Q) + (sp.wj : ℝ) * (bj - alphaMax Q)) ≤ (totSym.hi.toInt : ℝ) / S48R := hTot.2
      have hle_sum : 4 * (cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2) / ((5 : UInt64).toNat : ℝ) * d =
          (4 / 5 : ℝ) * cEff * (sR * Real.sin (d / 2)) := hlf45_eq
      have hcs2 : (4 / 5 : ℝ) * (Real.sqrt (si * sj) * Real.sin (d / 2)) + (3 / 10 : ℝ) * |si - sj| ≤ halfChord si sj d := by
        have := hcs.2; linarith
      have hce_cs : (4 / 5 : ℝ) * cEff * (Real.sqrt (si * sj) * Real.sin (d / 2)) + (3 / 10 : ℝ) * cEff * |si - sj| ≤
          cEff * halfChord si sj d := by
        have h1 := mul_le_mul_of_nonneg_left hcs2 hcEff_pos.le
        linarith
      have hprod1 : (4 / 5 : ℝ) * cEff * (sR * Real.sin (d / 2)) ≤ (4 / 5 : ℝ) * cEff * (Real.sqrt (si * sj) * Real.sin (d / 2)) :=
        mul_le_mul_of_nonneg_left hsR_sin (by linarith)
      have hphi_sub : ((sp.p2i : ℝ) * si ^ 2 + (sp.p1i : ℝ) * si) - ((sp.p2j : ℝ) * sj ^ 2 + (sp.p1j : ℝ) * sj) ≤
          (3 / 10 : ℝ) * cEff * |si - sj| := by rw [hphi_eq]; exact hsym_diff
      have hdist : (si * sj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d / 2 +
          4 * (cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2) / ((5 : UInt64).toNat : ℝ)) * d =
          si * sj * Real.sin d / 2 + (4 / 5 : ℝ) * cEff * (sR * Real.sin (d / 2)) := by
        rw [add_mul, hhp_mul, hle_sum]
      linarith [hTot2, hdist, hEdge_ineq, hce_cs, hprod1, hphi_sub]

theorem nk48_bool_opt_some {b : Bool} {x z : Int64}
    (h : (if b then some x else none) = some z) : b = true ∧ x = z := by
  cases b
  · cases h
  · exact ⟨rfl, Option.some.inj h⟩

theorem nk48_if_true_bool {α : Type} {b : Bool} {x y : α} (h : b = true) :
    (if b = true then x else y) = x := by rw [h]; simp

theorem nk48_if_false_bool {α : Type} {b : Bool} {x y : α} (h : b = false) :
    (if b = true then x else y) = y := by rw [h]; simp

theorem nk48_halg_45 (a b : ℝ) : 4 * (a / 2) / 5 * b = (4 / 5 : ℝ) * (a / 2 * b) := by ring

theorem nk48_boundaryNatOk48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok) {bound48 : Int64}
    {siIv sjIv biIv bjIv dIv r2clIv ellIv etaIv : Iv48Core.Iv48}
    {branch : Nat} {si sj bi bj d etaI : ℝ}
    (hsi0 : 0 ≤ si) (hsj0 : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hsi : nk48Encloses siIv si) (hsj : nk48Encloses sjIv sj)
    (hbi : nk48Encloses biIv bi) (hbj : nk48Encloses bjIv bj)
    (hd : nk48Contains dIv d) (hdV : dIv.isValid = true) (hr2cl : nk48Encloses r2clIv (chordSq si sj d))
    (hell : nk48Encloses ellIv (halfChord si sj d)) (hellV : ellIv.isValid = true)
    (heta : if branch = 2 then nk48Encloses etaIv (Real.pi - d - etaI) else nk48Encloses etaIv etaI)
    (hok : Iv48Core.boundaryNatOk48 p48 bound48 siIv sjIv biIv bjIv dIv r2clIv ellIv branch etaIv = true) :
    boundaryObj sp si sj bi bj d etaI ≤ (bound48.toInt : ℝ) / S48R := by
  have hcore := nk48_boundaryNat_core hpV hsi0 hsj0 hd0 hd1 hsi hsj hbi hbj hd hdV hr2cl hell hellV heta
  generalize hsc_g : Iv48.sincIv dIv = scG at hcore
  generalize hsh_g : (⟨Iv48.sincLo (Iv48Core.cdivPos64 dIv.hi 2), Iv48Core.S48⟩ : Iv48Core.Iv48) = shG at hcore
  rw [Iv48Core.boundaryNatOk48.eq_def] at hok
  dsimp only at hok
  rw [hsc_g, hsh_g] at hok
  have hsq_ex : ∃ sqG : Iv48Core.Iv48,
      (Iv48.sqrt (Iv48.mul siIv sjIv) = none ∧ sqG = Iv48.zero) ∨
      (∃ v, Iv48.sqrt (Iv48.mul siIv sjIv) = some v ∧ sqG = v) := by
    cases h : Iv48.sqrt (Iv48.mul siIv sjIv) with
    | none => exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    | some v => exact ⟨v, Or.inr ⟨v, rfl, rfl⟩⟩
  obtain ⟨sqG, hsq_case⟩ := hsq_ex
  have hgo : ∀ (sqX : Iv48Core.Iv48),
      (Iv48.sqrt (Iv48.mul siIv sjIv) = none ∧ sqX = Iv48.zero) ∨
      (Iv48.sqrt (Iv48.mul siIv sjIv) = some sqX) →
      boundaryObj sp si sj bi bj d etaI ≤ (bound48.toInt : ℝ) / S48R := by
    intro sqX hsqX
    rcases hsqX with ⟨hsq, rfl⟩ | hsq <;> simp only [hsq] at hcore hok
    all_goals
    set hp := Iv48.half (Iv48.mul (Iv48.mul siIv sjIv) scG)
    set pp := Iv48.add (Iv48.sub (p48.qPhiI.eval siIv) (p48.qPhiJ.eval sjIv))
      (Iv48.add (Iv48.mul p48.wi (Iv48.sub biIv p48.alpha))
        (Iv48.mul p48.wj (Iv48.sub bjIv p48.alpha)))
    by_cases hb0 : (let ang := if branch == 2 then
            Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pi) hp) dIv) p48.negPiPi) (Iv48.mul p48.dpIJ etaIv)
          else
            Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pj) hp) dIv) p48.negPjPi) (Iv48.mul p48.dpJI etaIv)
        let tot := Iv48.add (Iv48.add ang (p48.qEdge.eval ellIv)) pp
        tot.isValid && decide (tot.hi ≤ bound48)) = true
    · rcases Bool.and_eq_true_iff.mp hb0 with ⟨hv, hle⟩
      exact (hcore.1 hv).trans (nk48_int64_toReal_le (decide_eq_true_eq.mp hle))
    · rw [ite_eq_right hb0] at hok
      by_cases hlePos : (0 : Int64) < p48.le.lo
      · rw [ite_eq_left hlePos] at hok
        have h2 := hcore.2 hlePos
        have hpair : ∀ (leE edE : Iv48Core.Iv48),
            (leE = (if (0 : Int64) ≤ p48.lx.lo then p48.le else Iv48.add p48.le (Iv48.mul ⟨p48.lx.lo, p48.lx.lo⟩ ⟨ellIv.hi, ellIv.hi⟩))) →
            (edE = (if (0 : Int64) ≤ p48.lx.lo then Iv48.mul (Iv48.neg p48.lx) (Iv48.quarter r2clIv) else Iv48.zero)) →
            boundaryObj sp si sj bi bj d etaI ≤ (bound48.toInt : ℝ) / S48R := by
          intro leE edE hleE hedE
          rw [← hleE, ← hedE] at h2
          have hcond : (if (0 : Int64) ≤ p48.lx.lo then (p48.le, Iv48.mul (Iv48.neg p48.lx) (Iv48.quarter r2clIv))
            else (Iv48.add p48.le (Iv48.mul ⟨p48.lx.lo, p48.lx.lo⟩ ⟨ellIv.hi, ellIv.hi⟩), Iv48.zero)) = (leE, edE) := by
            rw [hleE, hedE]; by_cases h : (0 : Int64) ≤ p48.lx.lo <;> simp [h]
          rw [hcond] at hok; dsimp only at hok
          by_cases hleB : (leE.isValid && decide ((0 : Int64) < leE.lo)) = true
          · rw [ite_eq_left hleB] at hok
            rcases Bool.and_eq_true_iff.mp hleB with ⟨hV, hP⟩
            have h2' := h2 hV (decide_eq_true_eq.mp hP)
            generalize hlf_g : Iv48.half (Iv48.mul leE (Iv48.mul _ shG)) = lfG at h2' hok
            by_cases hb1 : ((Iv48.add (Iv48.add
                (if branch == 2 then
                  Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pi) (Iv48.add hp lfG)) dIv) p48.negPiPi) (Iv48.mul p48.dpIJ etaIv)
                else
                  Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pj) (Iv48.add hp lfG)) dIv) p48.negPjPi) (Iv48.mul p48.dpJI etaIv))
                edE) pp).isValid && decide ((Iv48.add (Iv48.add
                (if branch == 2 then
                  Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pi) (Iv48.add hp lfG)) dIv) p48.negPiPi) (Iv48.mul p48.dpIJ etaIv)
                else
                  Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p48.L p48.pj) (Iv48.add hp lfG)) dIv) p48.negPjPi) (Iv48.mul p48.dpJI etaIv))
                edE) pp).hi ≤ bound48)) = true
            · rcases Bool.and_eq_true_iff.mp hb1 with ⟨hv, hle⟩
              exact (h2'.1 hv).trans (nk48_int64_toReal_le (decide_eq_true_eq.mp hle))
            · rw [ite_eq_right hb1] at hok
              by_cases hsym : p48.symPhi = true
              · rw [ite_eq_left hsym] at hok
                have h2s := h2'.2 hsym
                set phi' := Iv48.add p48.p1i (Iv48.mul (Iv48.scale2 p48.p2i) (Iv48.hull siIv sjIv))
                set cap := Iv48Core.fdivPos64 ((3 : Int64) * leE.lo) 10
                by_cases hcp : (phi'.isValid && decide (phi'.absMaxU ≤ cap.toUInt64)) = true
                · rw [ite_eq_left hcp] at hok
                  rcases Bool.and_eq_true_iff.mp hcp with ⟨hp1, hp2⟩
                  rcases Bool.and_eq_true_iff.mp hok with ⟨hv, hle⟩
                  exact (h2s hp1 (decide_eq_true_eq.mp hp2) hv).trans (nk48_int64_toReal_le (decide_eq_true_eq.mp hle))
                · rw [ite_eq_right hcp] at hok; cases hok
              · rw [ite_eq_right hsym] at hok; cases hok
          · rw [ite_eq_right hleB] at hok; cases hok
        exact hpair _ _ rfl rfl
      · rw [ite_eq_right hlePos] at hok; cases hok
  rcases hsq_case with ⟨hsq, _⟩ | ⟨v, hsq, _⟩
  · exact hgo _ (Or.inl ⟨hsq, rfl⟩)
  · exact hgo v (Or.inr hsq)

theorem nk48_boundaryNatHi48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok) {h48 : Int64}
    {siIv sjIv biIv bjIv dIv r2clIv ellIv etaIv : Iv48Core.Iv48}
    {branch : Nat} {si sj bi bj d etaI : ℝ}
    (hsi0 : 0 ≤ si) (hsj0 : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hsi : nk48Encloses siIv si) (hsj : nk48Encloses sjIv sj)
    (hbi : nk48Encloses biIv bi) (hbj : nk48Encloses bjIv bj)
    (hd : nk48Contains dIv d) (hdV : dIv.isValid = true) (hr2cl : nk48Encloses r2clIv (chordSq si sj d))
    (hell : nk48Encloses ellIv (halfChord si sj d)) (hellV : ellIv.isValid = true)
    (heta : if branch = 2 then nk48Encloses etaIv (Real.pi - d - etaI) else nk48Encloses etaIv etaI)
    (hsome : Iv48Core.boundaryNatHi48 p48 siIv sjIv biIv bjIv dIv r2clIv ellIv branch etaIv = some h48) :
    boundaryObj sp si sj bi bj d etaI ≤ (h48.toInt : ℝ) / S48R := by
  have hcore := nk48_boundaryNat_core hpV hsi0 hsj0 hd0 hd1 hsi hsj hbi hbj hd hdV hr2cl hell hellV heta
  generalize hsc_g : Iv48.sincIv dIv = scG at hcore
  generalize hsh_g : (⟨Iv48.sincLo (Iv48Core.cdivPos64 dIv.hi 2), Iv48Core.S48⟩ : Iv48Core.Iv48) = shG at hcore
  rw [Iv48Core.boundaryNatHi48.eq_def] at hsome
  dsimp only at hsome
  rw [hsc_g, hsh_g] at hsome
  have hsq_ex : ∃ sqG : Iv48Core.Iv48,
      (Iv48.sqrt (Iv48.mul siIv sjIv) = none ∧ sqG = Iv48.zero) ∨
      (∃ v, Iv48.sqrt (Iv48.mul siIv sjIv) = some v ∧ sqG = v) := by
    cases h : Iv48.sqrt (Iv48.mul siIv sjIv) with
    | none => exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    | some v => exact ⟨v, Or.inr ⟨v, rfl, rfl⟩⟩
  obtain ⟨sqG, hsq_case⟩ := hsq_ex
  have hgo : ∀ (sqX : Iv48Core.Iv48),
      (Iv48.sqrt (Iv48.mul siIv sjIv) = none ∧ sqX = Iv48.zero) ∨
      (Iv48.sqrt (Iv48.mul siIv sjIv) = some sqX) →
      boundaryObj sp si sj bi bj d etaI ≤ (h48.toInt : ℝ) / S48R := by
    intro sqX hsqX
    rcases hsqX with ⟨hsq, rfl⟩ | hsq <;> simp only [hsq] at hcore hsome
    all_goals
    set hp := Iv48.half (Iv48.mul (Iv48.mul siIv sjIv) scG)
    set pp := Iv48.add (Iv48.sub (p48.qPhiI.eval siIv) (p48.qPhiJ.eval sjIv))
      (Iv48.add (Iv48.mul p48.wi (Iv48.sub biIv p48.alpha))
        (Iv48.mul p48.wj (Iv48.sub bjIv p48.alpha)))
    have hmin_le : ∀ {z : Int64} {a b : Option Int64},
        (∀ x, a = some x → boundaryObj sp si sj bi bj d etaI ≤ (x.toInt : ℝ) / S48R) →
        (∀ x, b = some x → boundaryObj sp si sj bi bj d etaI ≤ (x.toInt : ℝ) / S48R) →
        (match a, b with
         | some x, some y => some (min x y)
         | some x, none => some x
         | none, some y => some y
         | none, none => none) = some z →
        boundaryObj sp si sj bi bj d etaI ≤ (z.toInt : ℝ) / S48R := by
      intro z a b ha hb hm
      cases a with
      | none => cases b with | none => cases hm | some y => injection hm with hm'; subst hm'; exact hb y rfl
      | some x => cases b with
        | none => injection hm with hm'; subst hm'; exact ha x rfl
        | some y => injection hm with hm'; subst hm'; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg S48R_pos.le]; exact le_min (ha x rfl) (hb y rfl)
    refine hmin_le (fun x hx => ?_) (fun x hx => ?_) hsome
    · obtain ⟨hv, hx'⟩ := nk48_bool_opt_some hx; subst hx'; exact hcore.1 hv
    · by_cases hlePos : (0 : Int64) < p48.le.lo
      · rw [ite_eq_left hlePos] at hx
        have h2 := hcore.2 hlePos
        have hpair : ∀ (leE edE : Iv48Core.Iv48),
            (leE = (if (0 : Int64) ≤ p48.lx.lo then p48.le else Iv48.add p48.le (Iv48.mul ⟨p48.lx.lo, p48.lx.lo⟩ ⟨ellIv.hi, ellIv.hi⟩))) →
            (edE = (if (0 : Int64) ≤ p48.lx.lo then Iv48.mul (Iv48.neg p48.lx) (Iv48.quarter r2clIv) else Iv48.zero)) →
            boundaryObj sp si sj bi bj d etaI ≤ (x.toInt : ℝ) / S48R := by
          intro leE edE hleE hedE
          rw [← hleE, ← hedE] at h2
          have hcond : (if (0 : Int64) ≤ p48.lx.lo then (p48.le, Iv48.mul (Iv48.neg p48.lx) (Iv48.quarter r2clIv))
            else (Iv48.add p48.le (Iv48.mul ⟨p48.lx.lo, p48.lx.lo⟩ ⟨ellIv.hi, ellIv.hi⟩), Iv48.zero)) = (leE, edE) := by
            rw [hleE, hedE]; by_cases h : (0 : Int64) ≤ p48.lx.lo <;> simp [h]
          rw [hcond] at hx; dsimp only at hx
          by_cases hleB : (leE.isValid && decide ((0 : Int64) < leE.lo)) = true
          · rw [ite_eq_left hleB] at hx
            rcases Bool.and_eq_true_iff.mp hleB with ⟨hV, hP⟩
            have h2' := h2 hV (decide_eq_true_eq.mp hP)
            generalize hlf_g : Iv48.half (Iv48.mul leE (Iv48.mul _ shG)) = lfG at h2' hx
            refine hmin_le (fun y hy => ?_) (fun y hy => ?_) hx
            · obtain ⟨hv, hy'⟩ := nk48_bool_opt_some hy; subst hy'; exact h2'.1 hv
            · by_cases hsym : p48.symPhi = true
              · rw [ite_eq_left hsym] at hy
                have h2s := h2'.2 hsym
                set phi' := Iv48.add p48.p1i (Iv48.mul (Iv48.scale2 p48.p2i) (Iv48.hull siIv sjIv))
                set cap := Iv48Core.fdivPos64 ((3 : Int64) * leE.lo) 10
                by_cases hcp : (phi'.isValid && decide (phi'.absMaxU ≤ cap.toUInt64)) = true
                · rw [ite_eq_left hcp] at hy
                  rcases Bool.and_eq_true_iff.mp hcp with ⟨hp1, hp2⟩
                  obtain ⟨hv, hy'⟩ := nk48_bool_opt_some hy; subst hy'
                  exact h2s hp1 (decide_eq_true_eq.mp hp2) hv
                · rw [ite_eq_right hcp] at hy; cases hy
              · rw [ite_eq_right hsym] at hy; cases hy
          · rw [ite_eq_right hleB] at hx; cases hx
        exact hpair _ _ rfl rfl
      · rw [ite_eq_right hlePos] at hx; cases hx
  rcases hsq_case with ⟨hsq, _⟩ | ⟨v, hsq, _⟩
  · exact hgo _ (Or.inl ⟨hsq, rfl⟩)
  · exact hgo v (Or.inr hsq)

theorem nk48_geomEtaI_add_d_le_pi {si sj d : ℝ}
    (hsi : 0 < si) (hsj : 0 < sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) :
    d + geomEtaI si sj d ≤ Real.pi := by
  by_cases h0 : d = 0
  · subst h0; unfold geomEtaI; linarith [Real.arccos_le_pi (dxI si sj 0 / Real.sqrt (chordSq si sj 0))]
  · by_cases hpi : d = Real.pi
    · subst hpi
      have hr2 : chordSq si sj Real.pi = (si + sj) ^ 2 := by
        unfold chordSq; rw [Real.sin_pi_div_two]; ring
      have hdx : dxI si sj Real.pi = si + sj := by
        unfold dxI; rw [Real.sin_pi_div_two]; ring
      have he0 : geomEtaI si sj Real.pi = 0 := by
        unfold geomEtaI; rw [hr2, hdx, Real.sqrt_sq (by linarith), div_self (by linarith), Real.arccos_one]
      linarith
    · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0)
      have hd_lt : d < Real.pi := lt_of_le_of_ne hd1 hpi
      have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt
      have hr_pos : 0 < Real.sqrt (chordSq si sj d) :=
        Real.sqrt_pos.mpr (by
          have h1 := dxI_sq_add_dyI_sq si sj d
          have h2 : 0 < dyI sj d := mul_pos hsj hsin_pos
          nlinarith [sq_nonneg (dxI si sj d)])
      set r := Real.sqrt (chordSq si sj d)
      set η := geomEtaI si sj d
      have hη0 : 0 ≤ η := Real.arccos_nonneg _
      have hη1 : η ≤ Real.pi := Real.arccos_le_pi _
      have hr2_nn : 0 ≤ chordSq si sj d := by
        unfold chordSq; have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith : d / 2 ≤ Real.pi); positivity
      have hsq : dxI si sj d ^ 2 + dyI sj d ^ 2 = r ^ 2 :=
        (dxI_sq_add_dyI_sq si sj d).trans (Real.sq_sqrt hr2_nn).symm
      have hdx_le_r : dxI si sj d ≤ r := by nlinarith [sq_nonneg (dyI sj d)]
      have hneg_r_le_dx : -r ≤ dxI si sj d := by nlinarith [sq_nonneg (dyI sj d)]
      have hcos_η : Real.cos η = dxI si sj d / r :=
        Real.cos_arccos ((le_div_iff₀ hr_pos).mpr (by linarith)) ((div_le_iff₀ hr_pos).mpr (by linarith))
      have hsin_η : Real.sin η = dyI sj d / r := by
        unfold η geomEtaI; rw [Real.sin_arccos]
        have h1 : 1 - (dxI si sj d / r) ^ 2 = (dyI sj d / r) ^ 2 := by
          field_simp [hr_pos.ne']; linarith
        rw [h1]
        exact Real.sqrt_sq (div_nonneg (mul_nonneg hsj.le hsin_pos.le) hr_pos.le)
      have hsin_sum : Real.sin (d + η) = si * Real.sin d / r := by
        rw [Real.sin_add, hcos_η, hsin_η]
        have hdx_eq : dxI si sj d = si - sj * Real.cos d := by
          unfold dxI
          have hcos := Real.cos_two_mul (d / 2)
          have hsin2 := Real.sin_sq_add_cos_sq (d / 2)
          rw [show 2 * (d / 2) = d by ring] at hcos; nlinarith
        unfold dyI; rw [hdx_eq]; field_simp [hr_pos.ne']; ring
      have hsin_nn : 0 < Real.sin (d + η) := by rw [hsin_sum]; exact div_pos (mul_pos hsi hsin_pos) hr_pos
      by_contra hgt; push Not at hgt
      have hlt2 : d + η < 2 * Real.pi := by linarith
      have hneg : Real.sin (d + η) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (x := d + η - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      linarith

theorem nk48_fdivPos64_10_spec {a : Int64} (ha0 : 0 ≤ a.toInt) (ha1 : a.toInt < 2 ^ 63) :
    (Iv48Core.fdivPos64 a 10).toInt * 10 ≤ a.toInt ∧
    0 ≤ (Iv48Core.fdivPos64 a 10).toInt := by
  unfold Iv48Core.fdivPos64
  rw [ite_eq_left (Int64.le_iff_toInt_le.mpr (by simpa [Int64.toInt_zero] using ha0))]
  have hua : (a.toUInt64.toNat : Int) = a.toInt := int64_toUInt64_toNat ha0
  have hq_le : (a.toUInt64 / (10 : UInt64)).toNat ≤ a.toUInt64.toNat := by
    rw [UInt64.toNat_div]; exact Nat.div_le_self _ _
  have hqI : (a.toUInt64 / (10 : UInt64)).toInt64.toInt = ((a.toUInt64.toNat / 10 : Nat) : Int) := by
    rw [uint64_toInt64_toInt (by omega), UInt64.toNat_div]; rfl
  rw [hqI]; refine ⟨?_, Int.natCast_nonneg _⟩
  have hdm' : a.toUInt64.toNat / 10 * 10 ≤ a.toUInt64.toNat := Nat.div_mul_le_self _ _
  exact_mod_cast (by rw [← hua]; exact_mod_cast hdm')

theorem nk48_sub_hi_le_zero {u w : Iv48Core.Iv48} {ru rw : ℝ}
    (hu : nk48Encloses u ru) (hw : nk48Encloses w rw)
    (hv : (Iv48.sub u w).isValid = true)
    (hh : (Iv48.sub u w).hi ≤ (0 : Int64)) : ru - rw ≤ 0 :=
  (nk48_contains_of_valid (nk48_sub hu hw) hv).2.trans (nk48_int64_toReal_nonpos hh)

theorem nk48_dMax_cs_bound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {leEff halfProd leFactor phiI' negPhiJ' : Iv48Core.Iv48}
    {si sj d cEff sR : ℝ}
    (hsi1 : si ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
    (hsj1 : sj ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
    (hd0 : 0 ≤ d) (hcEff_pos : 0 < cEff) (hcEff_eq : cEff = (leEff.lo.toInt : ℝ) / S48R)
    (hleV : leEff.isValid = true) (hleP : (0 : Int64) < leEff.lo)
    (hpiV : phiI'.isValid = true) (hpjV : negPhiJ'.isValid = true)
    (hsum_nn : (0 : Int64) ≤ phiI'.lo + negPhiJ'.lo)
    (hpi_bd : ∀ s ∈ Set.Icc si (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1)), (phiI'.lo.toInt : ℝ) / S48R ≤ (sp.p1i : ℝ) + 2 * (sp.p2i : ℝ) * s)
    (hpj_bd : ∀ s ∈ Set.Icc sj (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1)), (negPhiJ'.lo.toInt : ℝ) / S48R ≤ -((sp.p1j : ℝ) + 2 * (sp.p2j : ℝ) * s))
    (hhpE : nk48Encloses halfProd (si * sj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d / 2))
    (hhp_mul : si * sj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d / 2 * d = si * sj * Real.sin d / 2)
    (hlfE : nk48Encloses leFactor (cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2))
    (hlf_d : cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2 * d = cEff * (sR * Real.sin (d / 2)))
    (hsR_sin : sR * Real.sin (d / 2) ≤ Real.sqrt (si * sj) * Real.sin (d / 2))
    (hcap1 : -Iv48Core.fdivPos64 ((3 : Int64) * leEff.lo) 10 ≤ phiI'.lo)
    (hcap2 : -Iv48Core.fdivPos64 ((3 : Int64) * leEff.lo) 10 ≤ negPhiJ'.lo)
    (hdsV : (Iv48.sub (Iv48.add p48.L p48.pMin)
      (Iv48.add halfProd (Iv48.divPosU64 (Iv48.scale4 leFactor) 5))).isValid = true)
    (hdsH : (Iv48.sub (Iv48.add p48.L p48.pMin)
      (Iv48.add halfProd (Iv48.divPosU64 (Iv48.scale4 leFactor) 5))).hi ≤ (0 : Int64)) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let sM := Real.sqrt (Q ^ 2 - 1)
    ((sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2) - ((sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2) ≤
      ((sp.p1i : ℝ) * sM + (sp.p2i : ℝ) * sM ^ 2) - ((sp.p1j : ℝ) * sM + (sp.p2j : ℝ) * sM ^ 2) +
      (3 / 10 : ℝ) * cEff * |si - sj| ∧
    ((sp.L : ℝ) + min (sp.pi : ℝ) (sp.pj : ℝ)) * d ≤
      si * sj * Real.sin d / 2 + (4 / 5 : ℝ) * cEff * (Real.sqrt (si * sj) * Real.sin (d / 2)) := by
  have hSpos := S48R_pos
  set cap := Iv48Core.fdivPos64 ((3 : Int64) * leEff.lo) 10
  have hleB := nk48_isValid_bounds hleV
  have hle_nn : 0 < leEff.lo.toInt := Int64.lt_iff_toInt_lt.mp hleP
  have h3I : (3 : Int64).toInt = 3 := by decide
  have h3_m : ((3 : Int64) * leEff.lo).toInt = 3 * leEff.lo.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_mul (by rw [h3I]; linarith) (by rw [h3I]; linarith)
  have hfd := nk48_fdivPos64_10_spec (a := (3 : Int64) * leEff.lo) (by linarith) (by linarith)
  rw [h3_m] at hfd
  have hcap_le : (cap.toInt : ℝ) / S48R ≤ (3 / 10 : ℝ) * cEff := by
    have hmul : (cap.toInt : ℝ) * 10 ≤ 3 * (leEff.lo.toInt : ℝ) := by exact_mod_cast hfd.1
    have hdiv := div_le_div_of_nonneg_right hmul hSpos.le
    rw [hcEff_eq]
    have h1 : (cap.toInt : ℝ) * 10 / S48R = 10 * ((cap.toInt : ℝ) / S48R) := by ring
    have h2 : 3 * (leEff.lo.toInt : ℝ) / S48R = 3 * ((leEff.lo.toInt : ℝ) / S48R) := by ring
    linarith
  have hncap_eq : (-cap).toInt = -cap.toInt := int64_toInt_neg (by linarith [hfd.1, hfd.2])
  have hcapI : -((3 / 10 : ℝ) * cEff) ≤ (phiI'.lo.toInt : ℝ) / S48R := by
    have h1 : -cap.toInt ≤ phiI'.lo.toInt := by rw [← hncap_eq]; exact Int64.le_iff_toInt_le.mp hcap1
    have h2 : -((cap.toInt : ℝ) / S48R) ≤ (phiI'.lo.toInt : ℝ) / S48R := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hSpos.le
    linarith
  have hcapJ : -((3 / 10 : ℝ) * cEff) ≤ (negPhiJ'.lo.toInt : ℝ) / S48R := by
    have h1 : -cap.toInt ≤ negPhiJ'.lo.toInt := by rw [← hncap_eq]; exact Int64.le_iff_toInt_le.mp hcap2
    have h2 : -((cap.toInt : ℝ) / S48R) ≤ (negPhiJ'.lo.toInt : ℝ) / S48R := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hSpos.le
    linarith
  have hsum_R : 0 ≤ (phiI'.lo.toInt : ℝ) / S48R + (negPhiJ'.lo.toInt : ℝ) / S48R := by
    have hpiB := nk48_isValid_bounds hpiV; have hpjB := nk48_isValid_bounds hpjV
    have hadd := int64_toInt_add (a := phiI'.lo) (b := negPhiJ'.lo) (by omega) (by omega)
    have h0 : 0 ≤ phiI'.lo.toInt + negPhiJ'.lo.toInt := by
      have h0' : (0 : Int64).toInt ≤ (phiI'.lo + negPhiJ'.lo).toInt := Int64.le_iff_toInt_le.mp hsum_nn
      rw [Int64.toInt_zero, hadd] at h0'; exact h0'
    have h0R : (0 : ℝ) ≤ (phiI'.lo.toInt : ℝ) + (negPhiJ'.lo.toInt : ℝ) := by
      have := Int.cast_nonneg (R := ℝ) h0; simpa only [Int.cast_add] using this
    rw [← add_div]; exact div_nonneg h0R hSpos.le
  have hphi_sh := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.dMax_linear_shift_dom hsi1 hsj1 (by linarith : 0 ≤ (3 / 10 : ℝ) * cEff)
    hpi_bd hpj_bd hsum_R hcapI hcapJ
  have hlf45E := nk48_divPosU64 (d := (5 : UInt64)) (nk48_scale4 hlfE)
  have hlf45_eq : 4 * (cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2) / ((5 : UInt64).toNat : ℝ) * d =
      (4 / 5 : ℝ) * cEff * (sR * Real.sin (d / 2)) := by
    have h5 : ((5 : UInt64).toNat : ℝ) = 5 := by change ((5 : Nat) : ℝ) = 5; norm_num
    rw [h5, nk48_halg_45, hlf_d, mul_assoc]
  have hdS := nk48_sub_hi_le_zero (nk48_add (nk48_encloses_of_contains hpV.cL) (nk48_encloses_of_contains hpV.cPMin))
    (nk48_add hhpE hlf45E) hdsV hdsH
  have hdmul : ((sp.L : ℝ) + min (sp.pi : ℝ) (sp.pj : ℝ)) * d ≤
      si * sj * Real.sin d / 2 + (4 / 5 : ℝ) * cEff * (sR * Real.sin (d / 2)) := by
    have := mul_le_mul_of_nonneg_right hdS hd0; linarith [hhp_mul, hlf45_eq]
  have hce_le : (4 / 5 : ℝ) * cEff * (sR * Real.sin (d / 2)) ≤ (4 / 5 : ℝ) * cEff * (Real.sqrt (si * sj) * Real.sin (d / 2)) :=
    mul_le_mul_of_nonneg_left hsR_sin (by linarith)
  exact ⟨by linarith [hphi_sh], hdmul.trans (by linarith [hce_le])⟩

theorem nk48_dMaxCornerDomOk48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok) {bound : ℝ}
    (hdiag_dm : ∀ etaI : ℝ, 0 ≤ etaI → etaI ≤ Real.pi →
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      let sM := sOfX Q (xMax Q)
      let α := alphaMax Q
      boundaryObj sp sM sM α α 0 etaI ≤ bound)
    {bx by_ r2cl ell zIv : Iv48Core.Iv48}
    {bi bj : Iv48Core.SBetaIv48}
    {xi xj d etaI : ℝ}
    (hQ_sM : sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) (xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ))) =
      Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
    (hsi0 : 0 ≤ sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
    (hsj0 : 0 ≤ sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
    (hsi1 : sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
    (hsj1 : sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
    (hbi0 : betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi ≤ alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
    (hbj0 : betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj ≤ alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
    (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (he0 : 0 ≤ etaI) (he1 : etaI ≤ Real.pi) (hesum : d + etaI ≤ Real.pi)
    (hsiE : nk48Encloses bi.s (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi))
    (hsjE : nk48Encloses bj.s (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj))
    (hbiE : nk48Encloses bi.beta (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi))
    (hbjE : nk48Encloses bj.beta (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj))
    (hbiV : bi.s.isValid = true) (hbjV : bj.s.isValid = true)
    (hzC : nk48Contains zIv d) (hzHiBd : zIv.hi.toInt ≤ 2 ^ 62)
    (hr2clE : nk48Encloses r2cl (chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hellE : nk48Encloses ell (halfChord (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hellV : ell.isValid = true)
    (hok : Iv48Core.dMaxCornerDomOk48 p48 bx by_ bi bj zIv r2cl ell = true) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d etaI ≤ bound := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi; set sj := sOfX Q xj
  set biR := betaOfX Q xi; set bjR := betaOfX Q xj
  set sM := Real.sqrt (Q ^ 2 - 1); set α := alphaMax Q
  have hSpos := S48R_pos
  unfold Iv48Core.dMaxCornerDomOk48 at hok; dsimp only at hok
  split at hok; · cases hok
  split at hok; · cases hok
  rename_i hpsi
  have hpsi_le : (sp.wi : ℝ) * (biR - α) ≤ 0 ∧ (sp.wj : ℝ) * (bjR - α) ≤ 0 := by
    have hpsiF : ((decide ((0 : Int64) ≤ p48.wi.lo) ||
        (Iv48.mul p48.wi (Iv48.sub bi.beta p48.alpha)).isValid &&
          decide ((Iv48.mul p48.wi (Iv48.sub bi.beta p48.alpha)).hi ≤ (0 : Int64))) &&
      (decide ((0 : Int64) ≤ p48.wj.lo) ||
        (Iv48.mul p48.wj (Iv48.sub bj.beta p48.alpha)).isValid &&
          decide ((Iv48.mul p48.wj (Iv48.sub bj.beta p48.alpha)).hi ≤ (0 : Int64)))) = true := by
      cases hc : ((decide ((0 : Int64) ≤ p48.wi.lo) ||
        (Iv48.mul p48.wi (Iv48.sub bi.beta p48.alpha)).isValid &&
          decide ((Iv48.mul p48.wi (Iv48.sub bi.beta p48.alpha)).hi ≤ (0 : Int64))) &&
      (decide ((0 : Int64) ≤ p48.wj.lo) ||
        (Iv48.mul p48.wj (Iv48.sub bj.beta p48.alpha)).isValid &&
          decide ((Iv48.mul p48.wj (Iv48.sub bj.beta p48.alpha)).hi ≤ (0 : Int64))))
      · exfalso; exact hpsi (by rw [hc]; decide)
      · rfl
    rcases Bool.and_eq_true_iff.mp hpsiF with ⟨h1_ok, h2_ok⟩
    constructor
    · rcases Bool.or_eq_true_iff.mp h1_ok with hw | hm
      · exact mul_nonpos_of_nonneg_of_nonpos ((nk48_int64_toReal_nonneg (decide_eq_true_eq.mp hw)).trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cWi) hpV.vWi).1) (by linarith)
      · rcases Bool.and_eq_true_iff.mp hm with ⟨hmv, hmh⟩
        exact (nk48_contains_of_valid (nk48_mul (nk48_encloses_of_contains hpV.cWi) (nk48_sub hbiE (nk48_encloses_of_contains hpV.cAlpha))) hmv).2.trans (nk48_int64_toReal_nonpos (decide_eq_true_eq.mp hmh))
    · rcases Bool.or_eq_true_iff.mp h2_ok with hw | hm
      · exact mul_nonpos_of_nonneg_of_nonpos ((nk48_int64_toReal_nonneg (decide_eq_true_eq.mp hw)).trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cWj) hpV.vWj).1) (by linarith)
      · rcases Bool.and_eq_true_iff.mp hm with ⟨hmv, hmh⟩
        exact (nk48_contains_of_valid (nk48_mul (nk48_encloses_of_contains hpV.cWj) (nk48_sub hbjE (nk48_encloses_of_contains hpV.cAlpha))) hmv).2.trans (nk48_int64_toReal_nonpos (decide_eq_true_eq.mp hmh))
  set sRI : Iv48Core.Iv48 := ⟨bi.s.lo, p48.sMax.hi⟩
  set sRJ : Iv48Core.Iv48 := ⟨bj.s.lo, p48.sMax.hi⟩
  set phiI' := Iv48.add p48.p1i (Iv48.mul (Iv48.scale2 p48.p2i) sRI)
  set negPhiJ' := Iv48.neg (Iv48.add p48.p1j (Iv48.mul (Iv48.scale2 p48.p2j) sRJ))
  split at hok; · cases hok
  rename_i hderOk
  have ⟨⟨hpiV, hpjV⟩, hsum_nn⟩ : (phiI'.isValid = true ∧ negPhiJ'.isValid = true) ∧ (0 : Int64) ≤ phiI'.lo + negPhiJ'.lo := by
    have hdT : (phiI'.isValid && negPhiJ'.isValid && decide ((0 : Int64) ≤ phiI'.lo + negPhiJ'.lo)) = true := by
      cases hc : (phiI'.isValid && negPhiJ'.isValid && decide ((0 : Int64) ≤ phiI'.lo + negPhiJ'.lo))
      · exfalso; exact hderOk (by rw [hc]; decide)
      · rfl
    rcases Bool.and_eq_true_iff.mp hdT with ⟨hv12, hsum⟩
    exact ⟨Bool.and_eq_true_iff.mp hv12, decide_eq_true_eq.mp hsum⟩
  have hpi_bd : ∀ s ∈ Set.Icc si sM, (phiI'.lo.toInt : ℝ) / S48R ≤ (sp.p1i : ℝ) + 2 * (sp.p2i : ℝ) * s := fun s hs => by
    have hsE : nk48Encloses sRI s := nk48_encloses_of_contains
      ⟨(nk48_contains_of_valid hsiE hbiV).1.trans hs.1, hs.2.trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cSMax) hpV.vSMax).2⟩
    exact (nk48_contains_of_valid (nk48_add (nk48_encloses_of_contains hpV.cP1i) (nk48_mul (nk48_scale2 (nk48_encloses_of_contains hpV.cP2i)) hsE)) hpiV).1
  have hpj_bd : ∀ s ∈ Set.Icc sj sM, (negPhiJ'.lo.toInt : ℝ) / S48R ≤ -((sp.p1j : ℝ) + 2 * (sp.p2j : ℝ) * s) := fun s hs => by
    have hsE : nk48Encloses sRJ s := nk48_encloses_of_contains
      ⟨(nk48_contains_of_valid hsjE hbjV).1.trans hs.1, hs.2.trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cSMax) hpV.vSMax).2⟩
    exact (nk48_contains_of_valid (nk48_neg (nk48_add (nk48_encloses_of_contains hpV.cP1j) (nk48_mul (nk48_scale2 (nk48_encloses_of_contains hpV.cP2j)) hsE))) hpjV).1
  set η0 : ℝ := if (sp.pj : ℝ) ≤ (sp.pi : ℝ) then etaI else etaI + d
  have hη0_0 : 0 ≤ η0 := by dsimp only [η0]; split_ifs <;> linarith
  have hη0_1 : η0 ≤ Real.pi := by dsimp only [η0]; split_ifs <;> linarith
  have hdiag_val : boundaryObj sp sM sM α α 0 η0 =
      -(sp.pi : ℝ) * η0 - (sp.pj : ℝ) * (Real.pi - η0) +
      (((sp.p1i : ℝ) * sM + (sp.p2i : ℝ) * sM ^ 2) - ((sp.p1j : ℝ) * sM + (sp.p2j : ℝ) * sM ^ 2)) := by
    unfold boundaryObj; simp only [chordSq, halfChord, α, Q, zero_div, Real.sin_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_self, Real.sqrt_zero, sub_zero]; ring
  have hdiag_at := hdiag_dm η0 hη0_0 hη0_1
  dsimp only at hdiag_at; rw [hQ_sM] at hdiag_at
  have hang_le : (sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * (Real.pi - d - etaI) =
      -(sp.pi : ℝ) * η0 - (sp.pj : ℝ) * (Real.pi - η0) + ((sp.L : ℝ) + min (sp.pi : ℝ) (sp.pj : ℝ)) * d := by
    dsimp only [η0]
    by_cases hpp : (sp.pj : ℝ) ≤ (sp.pi : ℝ)
    · simp only [hpp, ↓reduceIte, min_eq_right hpp]; ring
    · simp only [hpp, ↓reduceIte, min_eq_left (le_of_not_ge hpp)]; ring
  have hobj_eq : boundaryObj sp si sj biR bjR d etaI =
      ((sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * (Real.pi - d - etaI)) -
      si * sj * Real.sin d / 2 +
      (-(sp.lx : ℝ) * (halfChord si sj d) ^ 2 - (sp.le : ℝ) * halfChord si sj d) +
      (((sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2) - ((sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2)) +
      ((sp.wi : ℝ) * (biR - α) + (sp.wj : ℝ) * (bjR - α)) := by
    have hhc_sq : halfChord si sj d ^ 2 = chordSq si sj d / 4 :=
      Real.sq_sqrt (by unfold chordSq; have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith : d / 2 ≤ Real.pi); positivity)
    unfold boundaryObj; rw [hhc_sq]; dsimp only [Q, α]; ring
  have hphi_direct : (0 : Int64) ≤ phiI'.lo → (0 : Int64) ≤ negPhiJ'.lo →
      ((sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2) - ((sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2) ≤
      ((sp.p1i : ℝ) * sM + (sp.p2i : ℝ) * sM ^ 2) - ((sp.p1j : ℝ) * sM + (sp.p2j : ℝ) * sM ^ 2) := by
    intro hi hj
    have h1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.dMax_linear_shift_dom hsi1 hsj1 le_rfl
      (fun s hs => (nk48_int64_toReal_nonneg hi).trans (hpi_bd s hs))
      (fun s hs => (nk48_int64_toReal_nonneg hj).trans (hpj_bd s hs))
      (by linarith) (by linarith) (by linarith)
    simpa using h1
  set scIv := Iv48.sincIv zIv
  set halfProd := Iv48.half (Iv48.mul (Iv48.mul bi.s bj.s) scIv)
  have hhpE : nk48Encloses halfProd (si * sj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d / 2) :=
    nk48_half (nk48_mul (nk48_mul hsiE hsjE) (nk48_sincIv hd0 hd1 hzC))
  have hhp_mul : si * sj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d / 2 * d = si * sj * Real.sin d / 2 := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sin_eq_sincReal_mul d]; ring
  have hdirect_no_le : (0 : Int64) ≤ phiI'.lo ∧ (0 : Int64) ≤ negPhiJ'.lo →
      let edgeRem := p48.qEdge.eval ell
      let dSlope := Iv48.sub (Iv48.add p48.L p48.pMin) halfProd
      dSlope.isValid = true → edgeRem.isValid = true → dSlope.hi ≤ (0 : Int64) → edgeRem.hi ≤ (0 : Int64) →
      boundaryObj sp si sj biR bjR d etaI ≤ bound := by
    intro ⟨hi0, hj0⟩ edgeRem dSlope hdsV hedV hdsH hedH
    have hdS := (nk48_contains_of_valid (nk48_sub (nk48_add (nk48_encloses_of_contains hpV.cL) (nk48_encloses_of_contains hpV.cPMin)) hhpE) hdsV).2.trans (nk48_int64_toReal_nonpos hdsH)
    have hedE : nk48Encloses edgeRem (-(sp.lx : ℝ) * (halfChord si sj d) ^ 2 - (sp.le : ℝ) * halfChord si sj d) := by
      dsimp only [edgeRem]; rw [hpV.hEdge]
      exact nk48_encloses_of_eq (nk48_qcEval (nk48_neg (nk48_encloses_of_contains hpV.cLx)) (nk48_neg (nk48_encloses_of_contains hpV.cLe)) hellE) (by ring)
    have hedR := (nk48_contains_of_valid hedE hedV).2.trans (nk48_int64_toReal_nonpos hedH)
    have hphi := hphi_direct hi0 hj0
    have hdmul : ((sp.L : ℝ) + min (sp.pi : ℝ) (sp.pj : ℝ)) * d ≤ si * sj * Real.sin d / 2 := by
      have := mul_le_mul_of_nonneg_right hdS hd0; linarith [hhp_mul]
    linarith [hobj_eq, hdiag_val, hdiag_at, hpsi_le.1, hpsi_le.2, hdmul, hang_le, hedR, hphi]
  by_cases hlePos : (0 : Int64) < p48.le.lo
  · rw [ite_eq_left hlePos] at hok
    set leEff := if (0 : Int64) ≤ p48.lx.lo then p48.le
      else Iv48.add p48.le (Iv48.mul ⟨p48.lx.lo, p48.lx.lo⟩ ⟨ell.hi, ell.hi⟩)
    set edgeLx := if (0 : Int64) ≤ p48.lx.lo then Iv48.mul (Iv48.neg p48.lx) (Iv48.quarter r2cl)
      else Iv48.zero
    by_cases hleOk : (leEff.isValid && decide ((0 : Int64) < leEff.lo) && edgeLx.isValid && decide (edgeLx.hi ≤ (0 : Int64))) = true
    · have hleOk' : (leEff.isValid && decide ((0 : Int64) < leEff.lo) && edgeLx.isValid && decide (edgeLx.hi ≤ (0 : Int64))) = true := hleOk
      have hite : (if (0 : Int64) ≤ p48.lx.lo then (p48.le, Iv48.mul (Iv48.neg p48.lx) (Iv48.quarter r2cl))
          else (Iv48.add p48.le (Iv48.mul ⟨p48.lx.lo, p48.lx.lo⟩ ⟨ell.hi, ell.hi⟩), Iv48.zero)) = (leEff, edgeLx) := by
        by_cases h : (0 : Int64) ≤ p48.lx.lo <;> simp [leEff, edgeLx, h]
      rw [hite] at hok; dsimp only at hok
      rw [ite_eq_left hleOk] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hleOk'
      rcases hleOk' with ⟨⟨⟨hleV, hleP⟩, hedV⟩, hedH⟩
      obtain ⟨edgeR, hcEffE, hedE, hEdge_ineq⟩ :=
        nk48_edge_le_eff_pair hpV hsi0 hsj0 hd0 hd1 hr2clE hellE hellV hleV
      set cEff : ℝ := (leEff.lo.toInt : ℝ) / S48R
      have hcEff_pos : 0 < cEff := nk48_int64_toReal_pos hleP
      have hedR : edgeR ≤ 0 := (nk48_contains_of_valid hedE hedV).2.trans (nk48_int64_toReal_nonpos hedH)
      set sincHalf : Iv48Core.Iv48 := ⟨Iv48.sincLo (Iv48Core.cdivPos64 zIv.hi 2), Iv48Core.S48⟩
      set sqrtSiSj := match Iv48.sqrt (Iv48.mul bi.s bj.s) with | some v => v | none => Iv48.zero
      set leFactor := Iv48.half (Iv48.mul leEff (Iv48.mul sqrtSiSj sincHalf))
      have hsqrt_en : ∃ sR : ℝ, 0 ≤ sR ∧ sR ≤ Real.sqrt (si * sj) ∧ nk48Encloses sqrtSiSj sR := by
        dsimp only [sqrtSiSj]
        cases hsq : Iv48.sqrt (Iv48.mul bi.s bj.s) with
        | none => exact ⟨0, le_rfl, Real.sqrt_nonneg _, nk48_zero⟩
        | some v => exact ⟨Real.sqrt (si * sj), Real.sqrt_nonneg _, le_rfl, (nk48_sqrt (nk48_mul hsiE hsjE) hsq).1⟩
      obtain ⟨sR, hsR0, hsR_le, hsRE⟩ := hsqrt_en
      have hhalf_hi : d / 2 ≤ ((Iv48Core.cdivPos64 zIv.hi 2).toInt : ℝ) / S48R := by
        rw [nk48_cdivPos64_eq]
        have hS48 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R = 281474976710656 := nk48_S48R_eq
        have hz_bd : -(2 ^ 62 : Int) ≤ zIv.hi.toInt ∧ zIv.hi.toInt ≤ 2 ^ 62 := by
          have h0 : 0 ≤ (zIv.hi.toInt : ℝ) / S48R := hd0.trans hzC.2
          have h0I : 0 ≤ zIv.hi.toInt := by exact_mod_cast (div_nonneg_iff.mp h0).elim (·.1) (fun h => absurd h.2 (not_le.mpr hSpos))
          have hpiI : zIv.hi.toInt ≤ 2 ^ 62 := hzHiBd
          exact ⟨by linarith, hpiI⟩
        have hcd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64_spec (a := zIv.hi) (d := (2 : UInt64)) hz_bd (by decide)
        have hcdR : (zIv.hi.toInt : ℝ) ≤ 2 * ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 zIv.hi 2).toInt : ℝ) := by
          exact_mod_cast (by have h1 := hcd.1; have h2 : ((2 : UInt64).toNat : Int) = 2 := rfl; rw [h2] at h1; linarith)
        have hdiv := div_le_div_of_nonneg_right hcdR hSpos.le
        rw [mul_div_assoc] at hdiv; have h2 := hzC.2; dsimp [trIv48] at h2; linarith
      have hscHalf_en : nk48Encloses sincHalf (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2)) :=
        nk48_encloses_of_contains ⟨nk48_sincLo (by linarith) (by linarith) hhalf_hi,
          by change DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) ≤ (Iv48Core.S48.toInt : ℝ) / S48R
             rw [nk48_S48_toInt, show S48R = 281474976710656 from nk48_S48R_eq]; norm_num; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal_le_one (by linarith)⟩
      have hlfE : nk48Encloses leFactor (cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2) :=
        nk48_encloses_of_eq (nk48_half (nk48_mul hcEffE (nk48_mul hsRE hscHalf_en))) (by ring)
      have hsin2_nn : 0 ≤ Real.sin (d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hlf_d : cEff * sR * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal (d / 2) / 2 * d = cEff * (sR * Real.sin (d / 2)) := by
        rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sin_eq_sincReal_mul (d / 2)]; ring
      have hcs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.edge_le_eff_cauchy_schwarz hsi0 hsj0 hd0 hd1
      have hsR_sin : sR * Real.sin (d / 2) ≤ Real.sqrt (si * sj) * Real.sin (d / 2) :=
        mul_le_mul_of_nonneg_right hsR_le hsin2_nn
      by_cases hdm : (decide ((0 : Int64) ≤ phiI'.lo) && decide ((0 : Int64) ≤ negPhiJ'.lo)) = true
      · rw [ite_eq_left hdm] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdm hok
        have hdS := (nk48_contains_of_valid (nk48_sub (nk48_add (nk48_encloses_of_contains hpV.cL) (nk48_encloses_of_contains hpV.cPMin)) (nk48_add hhpE hlfE)) hok.1).2.trans (nk48_int64_toReal_nonpos hok.2)
        have hphi := hphi_direct hdm.1 hdm.2
        have hdmul : ((sp.L : ℝ) + min (sp.pi : ℝ) (sp.pj : ℝ)) * d ≤
            si * sj * Real.sin d / 2 + cEff * (sR * Real.sin (d / 2)) := by
          have := mul_le_mul_of_nonneg_right hdS hd0; linarith [hhp_mul, hlf_d]
        have hce_le : cEff * (sR * Real.sin (d / 2)) ≤ cEff * halfChord si sj d := by
          have h1 : sR * Real.sin (d / 2) ≤ halfChord si sj d := by
            have := hcs.1; unfold halfChord at this ⊢; linarith
          exact mul_le_mul_of_nonneg_left h1 hcEff_pos.le
        linarith [hobj_eq, hdiag_val, hdiag_at, hpsi_le.1, hpsi_le.2, hang_le, hEdge_ineq, hdmul, hce_le, hedR, hphi]
      · rw [ite_eq_right hdm] at hok
        split at hok
        · rename_i hcap
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap hok
          have hcs_res := nk48_dMax_cs_bound hpV hsi1 hsj1 hd0 hcEff_pos rfl hleV hleP hpiV hpjV hsum_nn hpi_bd hpj_bd
            hhpE hhp_mul hlfE hlf_d hsR_sin hcap.1 hcap.2 hok.1 hok.2
          have hce_le2 := mul_le_mul_of_nonneg_left hcs.2 hcEff_pos.le
          linarith [hobj_eq, hdiag_val, hdiag_at, hpsi_le.1, hpsi_le.2, hang_le, hEdge_ineq, hce_le2, hcs_res.1, hcs_res.2, hedR]
        · cases hok
    · have hite : (if (0 : Int64) ≤ p48.lx.lo then (p48.le, Iv48.mul (Iv48.neg p48.lx) (Iv48.quarter r2cl))
          else (Iv48.add p48.le (Iv48.mul ⟨p48.lx.lo, p48.lx.lo⟩ ⟨ell.hi, ell.hi⟩), Iv48.zero)) = (leEff, edgeLx) := by
        by_cases h : (0 : Int64) ≤ p48.lx.lo <;> simp [leEff, edgeLx, h]
      rw [hite] at hok; dsimp only at hok; rw [ite_eq_right hleOk] at hok
      by_cases hdm : (decide ((0 : Int64) ≤ phiI'.lo) && decide ((0 : Int64) ≤ negPhiJ'.lo)) = true
      · rw [ite_eq_left hdm] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdm hok
        exact hdirect_no_le hdm hok.1.1.1 hok.1.1.2 hok.1.2 hok.2
      · rw [ite_eq_right hdm] at hok; cases hok
  · rw [ite_eq_right hlePos] at hok
    by_cases hdm : (decide ((0 : Int64) ≤ phiI'.lo) && decide ((0 : Int64) ≤ negPhiJ'.lo)) = true
    · rw [ite_eq_left hdm] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdm hok
      exact hdirect_no_le hdm hok.1.1.1 hok.1.1.2 hok.1.2 hok.2
    · rw [ite_eq_right hdm] at hok; cases hok

theorem nk48_mul_nonneg_isValid {a b : Iv48Core.Iv48}
    (haV : a.isValid = true) (hbV : b.isValid = true)
    (ha0 : (0 : Int64) ≤ a.lo) (hb0 : (0 : Int64) ≤ b.lo)
    (hprod : a.hi.toInt * b.hi.toInt ≤ 2 ^ 108) :
    (Iv48.mul a b).isValid = true := by
  have haB := nk48_isValid_bounds haV; have hbB := nk48_isValid_bounds hbV
  have ha0I : 0 ≤ a.lo.toInt := Int64.le_iff_toInt_le.mp ha0
  have hb0I : 0 ≤ b.lo.toInt := Int64.le_iff_toInt_le.mp hb0
  have hno_of_nn : ∀ x y : Int64, 0 ≤ x.toInt → x.toInt ≤ 2 ^ 61 → 0 ≤ y.toInt → y.toInt ≤ 2 ^ 61 →
      x.toInt * y.toInt ≤ 2 ^ 108 →
      mul48Floor x y ≠ OVERFLOW48 ∧
      mul48Ceil x y ≠ OVERFLOW48 := by
    intro x y hx0 hx1 hy0 hy1 hxy
    have hsp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U_spec (absU64 x) (absU64 y)
    rcases hm : mul128U (absU64 x) (absU64 y) with ⟨hi, lo⟩
    rw [hm] at hsp; dsimp only [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U] at hsp
    have hux : (absU64 x).toNat = x.toInt.natAbs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (by omega)
    have huy : (absU64 y).toNat = y.toInt.natAbs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (by omega)
    have hprodN : x.toInt.natAbs * y.toInt.natAbs ≤ 2 ^ 108 := by
      have hcast : ((x.toInt.natAbs * y.toInt.natAbs : Nat) : Int) = x.toInt * y.toInt := by
        rw [Int.natCast_mul, Int.natAbs_of_nonneg hx0, Int.natAbs_of_nonneg hy0]
      exact_mod_cast (hcast.symm ▸ hxy)
    have hmaxH : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MAX_HI_MUL.toNat = 2 ^ 45 := by decide
    have hhi_le : hi.toNat ≤ 2 ^ 44 := by
      have h1 : hi.toNat * 2 ^ 64 ≤ 2 ^ 108 := by rw [hux, huy] at hsp; omega
      omega
    have hnot_hi : ¬(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MAX_HI_MUL ≤ hi) := fun h => by
      have := UInt64.le_iff_toNat_le.mp h; omega
    have hnegF : ((x < (0 : Int64)) != (y < (0 : Int64))) = false := by
      have hx' : ¬(x < (0 : Int64)) := fun h => by have := Int64.lt_iff_toInt_lt.mp h; rw [Int64.toInt_zero] at this; omega
      have hy' : ¬(y < (0 : Int64)) := fun h => by have := Int64.lt_iff_toInt_lt.mp h; rw [Int64.toInt_zero] at this; omega
      simp [hx', hy']
    have hq_le : ((hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))).toNat < 2 ^ 61 := by
      have h1 : (hi <<< (16 : UInt64)).toNat = hi.toNat * 2 ^ 16 := by
        rw [UInt64.toNat_shiftLeft, show ((16 : UInt64).toNat % 64) = 16 by decide, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      have h2 : (lo >>> (48 : UInt64)).toNat = lo.toNat / 2 ^ 48 := by
        rw [UInt64.toNat_shiftRight, show ((48 : UInt64).toNat % 64) = 48 by decide, Nat.shiftRight_eq_div_pow]
      have h2lt : (lo >>> (48 : UInt64)).toNat < 2 ^ 16 := by
        have := lo.toBitVec.isLt; rw [h2]; change lo.toNat < 2 ^ 64 at this; omega
      have h2lt' : lo.toNat / 2 ^ 48 < 2 ^ 16 := by
        have := lo.toBitVec.isLt; change lo.toNat < 2 ^ 64 at this; omega
      have hor : (hi.toNat * 2 ^ 16) ||| (lo.toNat / 2 ^ 48) = hi.toNat * 2 ^ 16 + lo.toNat / 2 ^ 48 := by
        have h := nk48_nat_lor_shl (a := hi.toNat) (b := lo.toNat / 2 ^ 48) (k := 16) h2lt'
        rwa [Nat.shiftLeft_eq] at h
      rw [UInt64.toNat_or, h1, h2, hor]; omega
    have hlimU : LIM48U.toNat = 2 ^ 61 := by decide
    set q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
    have hnot_lim_q : ¬(LIM48U < q) := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h; omega
    have hq1_nat : (q + (1 : UInt64)).toNat = q.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt]; omega
    have hnot_lim_q1 : ¬(LIM48U < q + (1 : UInt64)) := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h; omega
    constructor
    · have hdef : mul48Floor x y =
          let neg := (x < (0 : Int64)) != (y < (0 : Int64))
          let (h1, l1) := mul128U (absU64 x) (absU64 y)
          if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MAX_HI_MUL ≤ h1 then OVERFLOW48
          else
            let q' := (h1 <<< (16 : UInt64)) ||| (l1 >>> (48 : UInt64))
            let hasRem := (l1 &&& DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MASK48) != (0 : UInt64)
            if neg then
              let qHi := if hasRem then q' + (1 : UInt64) else q'
              if LIM48U < qHi then OVERFLOW48 else 0 - qHi.toInt64
            else
              if LIM48U < q' then OVERFLOW48 else q'.toInt64 := rfl
      rw [hdef, hm]; dsimp only
      rw [ite_eq_right hnot_hi, ite_eq_right (by rw [hnegF]; decide), ite_eq_right hnot_lim_q]
      intro heq; have hI := congrArg Int64.toInt heq
      have hlim : LIM48U.toNat = 2305843009213693952 := by decide
      have hqB : q.toNat ≤ 2305843009213693952 := by
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hnot_lim_q); rw [hlim] at this; exact this
      rw [uint64_toInt64_toInt (Nat.lt_of_le_of_lt hqB (by norm_num)), DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48_toInt_eq] at hI; omega
    · have hdef : mul48Ceil x y =
          let neg := (x < (0 : Int64)) != (y < (0 : Int64))
          let (h1, l1) := mul128U (absU64 x) (absU64 y)
          if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MAX_HI_MUL ≤ h1 then OVERFLOW48
          else
            let q' := (h1 <<< (16 : UInt64)) ||| (l1 >>> (48 : UInt64))
            let hasRem := (l1 &&& DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MASK48) != (0 : UInt64)
            if neg then
              if LIM48U < q' then OVERFLOW48 else 0 - q'.toInt64
            else
              let qHi := if hasRem then q' + (1 : UInt64) else q'
              if LIM48U < qHi then OVERFLOW48 else qHi.toInt64 := rfl
      rw [hdef, hm]; dsimp only
      rw [ite_eq_right hnot_hi, ite_eq_right (by rw [hnegF]; decide)]
      have hlim : LIM48U.toNat = 2305843009213693952 := by decide
      have hqB : q.toNat ≤ 2305843009213693952 := by
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hnot_lim_q); rw [hlim] at this; exact this
      by_cases hr : ((lo &&& DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MASK48) != (0 : UInt64)) = true
      · rw [ite_eq_left hr, ite_eq_right hnot_lim_q1]
        intro heq; have hI := congrArg Int64.toInt heq
        have hq1B : (q + (1 : UInt64)).toNat ≤ 2305843009213693952 := by
          have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hnot_lim_q1); rw [hlim] at this; exact this
        rw [uint64_toInt64_toInt (Nat.lt_of_le_of_lt hq1B (by norm_num)), hq1_nat, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48_toInt_eq] at hI; omega
      · rw [ite_eq_right hr, ite_eq_right hnot_lim_q]
        intro heq; have hI := congrArg Int64.toInt heq
        rw [uint64_toInt64_toInt (Nat.lt_of_le_of_lt hqB (by norm_num)), DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48_toInt_eq] at hI; omega
  have h1 := hno_of_nn a.lo b.lo ha0I (by omega) hb0I (by omega) (by nlinarith)
  have h2 := hno_of_nn a.hi b.hi (by omega) (by omega) (by omega) (by omega) hprod
  have hsf := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h1.1
  have hsc := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h2.2
  rw [NEG_LIM48_toInt_eq, LIM48_toInt_eq] at hsf hsc
  unfold Iv48.mul
  rw [haV, hbV, Bool.and_self]; dsimp only
  rw [ite_eq_right (by decide), ite_eq_left ha0, ite_eq_left hb0, ite_eq_left (Int64.le_iff_toInt_le.mpr (by rw [Int64.toInt_zero]; omega))]
  rw [nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]
  have hne : ((mul48Floor a.lo b.lo == OVERFLOW48) ||
      (mul48Ceil a.hi b.hi == OVERFLOW48)) = false := by
    simp [beq_eq_false_iff_ne, h1.1, h2.2]
  rw [hne, ite_eq_right (by decide)]
  unfold Iv48.mkChecked
  have hle : (mul48Floor a.lo b.lo).toInt ≤ (mul48Ceil a.hi b.hi).toInt := by nlinarith
  have hc : (decide (Iv48Core.NEG_LIM48 ≤ mul48Floor a.lo b.lo) &&
      decide (mul48Floor a.lo b.lo ≤ mul48Ceil a.hi b.hi) &&
      decide (mul48Ceil a.hi b.hi ≤ Iv48Core.LIM48)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt]; omega
  rw [ite_eq_left hc]
  exact nk48_isValid_mk hsf.1 hle hsc.2.1

theorem nk48_div_arg_isValid {a b r : Iv48Core.Iv48}
    (h : Iv48.div a b = some r) :
    a.isValid = true ∧ b.isValid = true := by
  unfold Iv48.div at h
  cases ha : a.isValid <;> cases hb : b.isValid <;> simp_all

theorem nk48_inv_isValid {a r : Iv48Core.Iv48}
    (h : Iv48.inv a = some r) : r.isValid = true := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv (trIv48 a) = some (trIv48 r) := by
    rw [← trIv48_inv, h]; rfl
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv at h'
  rw [trIv48_isValid]
  have hlim : LIM48U.toNat = 2305843009213693952 := by decide
  split at h'
  · cases h'
  · split at h'
    · rename_i hbad hpos
      have hva : (trIv48 a).isValid = true := by
        cases hv' : (trIv48 a).isValid
        · exfalso; exact hbad (by simp [hv'])
        · rfl
      have hvb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds hva
      have hlo0 : 0 < (trIv48 a).lo.toInt := Int64.lt_iff_toInt_lt.mp hpos
      cases hhi : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (trIv48 a).hi.toUInt64 with
      | none => rw [hhi] at h'; cases h'
      | some pH =>
        rw [hhi] at h'
        cases hlo : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (trIv48 a).lo.toUInt64 with
        | none => rw [hlo] at h'; cases h'
        | some pL =>
          rw [hlo] at h'; simp only [Option.some.injEq] at h'; rw [← h']
          have hHs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48_sound hhi
          have hLs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48_sound hlo
          have huL := int64_toUInt64_toNat hlo0.le
          have huH := int64_toUInt64_toNat (hlo0.le.trans hvb.2.1)
          have hle : pH.1.toNat ≤ pL.2.toNat := by
            have huL' : ((trIv48 a).lo.toUInt64.toNat : Int) = (trIv48 a).lo.toInt := huL
            have huH' : ((trIv48 a).hi.toUInt64.toNat : Int) = (trIv48 a).hi.toInt := huH
            have hS := S48R_pos
            have hposL : (0 : ℝ) < ((trIv48 a).lo.toUInt64.toNat : ℝ) / S48R := div_pos (by exact_mod_cast (by omega : 0 < (trIv48 a).lo.toUInt64.toNat)) hS
            have hleLH : ((trIv48 a).lo.toUInt64.toNat : ℝ) / S48R ≤ ((trIv48 a).hi.toUInt64.toNat : ℝ) / S48R :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : (trIv48 a).lo.toUInt64.toNat ≤ (trIv48 a).hi.toUInt64.toNat)) hS.le
            have hR : (pH.1.toNat : ℝ) / S48R ≤ (pL.2.toNat : ℝ) / S48R :=
              hHs.2.2.2.1.trans ((one_div_le_one_div_of_le hposL hleLH).trans hLs.2.2.2.2)
            exact_mod_cast (div_le_div_iff_of_pos_right hS).mp hR
          have h1 := uint64_toInt64_toInt (u := pH.1) (by omega)
          have h2 := uint64_toInt64_toInt (u := pL.2) (by omega)
          unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked
          have hc : (decide (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48 ≤ pH.1.toInt64) && decide (pH.1.toInt64 ≤ pL.2.toInt64) &&
              decide (pL.2.toInt64 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq,
              LIM48_toInt_eq, h1, h2]; omega
          rw [ite_eq_left hc, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff, NEG_LIM48_toInt_eq,
            LIM48_toInt_eq, h1, h2]; omega
    · split at h'
      · rename_i hbad _ hneg
        have hva : (trIv48 a).isValid = true := by
          cases hv' : (trIv48 a).isValid
          · exfalso; exact hbad (by simp [hv'])
          · rfl
        have hvb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds hva
        have hhi0 : (trIv48 a).hi.toInt < 0 := Int64.lt_iff_toInt_lt.mp hneg
        cases hhi : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (-(trIv48 a).hi).toUInt64 with
        | none => rw [hhi] at h'; cases h'
        | some pH =>
          rw [hhi] at h'
          cases hlo : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (-(trIv48 a).lo).toUInt64 with
          | none => rw [hlo] at h'; cases h'
          | some pL =>
            rw [hlo] at h'; simp only [Option.some.injEq] at h'; rw [← h']
            have hHs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48_sound hhi
            have hLs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48_sound hlo
            have hnH : (-(trIv48 a).hi).toInt = -(trIv48 a).hi.toInt := int64_toInt_neg (by omega)
            have hnL : (-(trIv48 a).lo).toInt = -(trIv48 a).lo.toInt := int64_toInt_neg (by omega)
            have huH := int64_toUInt64_toNat (x := -(trIv48 a).hi) (by omega)
            have huL := int64_toUInt64_toNat (x := -(trIv48 a).lo) (by omega)
            have hle : pL.1.toNat ≤ pH.2.toNat := by
              have huL' : ((-(trIv48 a).lo).toUInt64.toNat : Int) = (-(trIv48 a).lo).toInt := huL
              have huH' : ((-(trIv48 a).hi).toUInt64.toNat : Int) = (-(trIv48 a).hi).toInt := huH
              have hS := S48R_pos
              have hposH : (0 : ℝ) < ((-(trIv48 a).hi).toUInt64.toNat : ℝ) / S48R := div_pos (by exact_mod_cast (by omega : 0 < (-(trIv48 a).hi).toUInt64.toNat)) hS
              have hleHL : ((-(trIv48 a).hi).toUInt64.toNat : ℝ) / S48R ≤ ((-(trIv48 a).lo).toUInt64.toNat : ℝ) / S48R :=
                div_le_div_of_nonneg_right (by exact_mod_cast (by omega : (-(trIv48 a).hi).toUInt64.toNat ≤ (-(trIv48 a).lo).toUInt64.toNat)) hS.le
              have hR : (pL.1.toNat : ℝ) / S48R ≤ (pH.2.toNat : ℝ) / S48R :=
                hLs.2.2.2.1.trans ((one_div_le_one_div_of_le hposH hleHL).trans hHs.2.2.2.2)
              exact_mod_cast (div_le_div_iff_of_pos_right hS).mp hR
            have h1 := uint64_toInt64_toInt (u := pH.2) (by omega)
            have h2 := uint64_toInt64_toInt (u := pL.1) (by omega)
            have hn1 := int64_toInt_neg (a := pH.2.toInt64) (by omega)
            have hn2 := int64_toInt_neg (a := pL.1.toInt64) (by omega)
            unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked
            have hc : (decide (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48 ≤ -pH.2.toInt64) && decide (-pH.2.toInt64 ≤ -pL.1.toInt64) &&
                decide (-pL.1.toInt64 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq,
                LIM48_toInt_eq, hn1, hn2, h1, h2]; omega
            rw [ite_eq_left hc, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff, NEG_LIM48_toInt_eq,
              LIM48_toInt_eq, hn1, hn2, h1, h2]; omega
      · cases h'

theorem nk48_evalBoundaryObjPt48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {siIv sjIv biIv bjIv dIv sdIv ellIv etaIv : Iv48Core.Iv48}
    {branch : Nat} {si sj bi bj d etaI : ℝ}
    (hsi0 : 0 ≤ si) (hsj0 : 0 ≤ sj) (hsi : nk48Encloses siIv si) (hsj : nk48Encloses sjIv sj)
    (hbi : nk48Encloses biIv bi) (hbj : nk48Encloses bjIv bj)
    (hd : nk48Encloses dIv d) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hsd : nk48Encloses sdIv (Real.sin d))
    (hell : nk48Encloses ellIv (halfChord si sj d))
    (heta : if branch = 2 then nk48Encloses etaIv (Real.pi - d - etaI) else nk48Encloses etaIv etaI) :
    nk48Encloses (Iv48Core.evalBoundaryObjPt48 p48 siIv sjIv biIv bjIv dIv sdIv ellIv branch etaIv)
      (boundaryObj sp si sj bi bj d etaI) := by
  unfold Iv48Core.evalBoundaryObjPt48
  dsimp only
  have harea := nk48_half (nk48_mul (nk48_mul hsi hsj) hsd)
  have hang : nk48Encloses
      (if branch == 2 then
        Iv48.add (Iv48.add (Iv48.mul (Iv48.add p48.L p48.pi) dIv) p48.negPiPi) (Iv48.mul p48.dpIJ etaIv)
      else
        Iv48.add (Iv48.add (Iv48.mul (Iv48.add p48.L p48.pj) dIv) p48.negPjPi) (Iv48.mul p48.dpJI etaIv))
      ((sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * (Real.pi - d - etaI)) := by
    by_cases hb2 : branch = 2
    · rw [hb2, ite_eq_left (by decide : ((2 : Nat) == 2) = true)]
      have heta2 : nk48Encloses etaIv (Real.pi - d - etaI) := by rw [ite_eq_left hb2] at heta; exact heta
      exact nk48_encloses_of_eq (nk48_add (nk48_add (nk48_mul (nk48_add (nk48_encloses_of_contains hpV.cL) (nk48_encloses_of_contains hpV.cPi)) hd) (nk48_encloses_of_contains hpV.cNegPiPi))
        (nk48_mul (nk48_encloses_of_contains hpV.cDpIJ) heta2)) (by ring)
    · rw [beq_false_of_ne hb2, ite_eq_right (by decide)]
      have heta1 : nk48Encloses etaIv etaI := by rw [ite_eq_right hb2] at heta; exact heta
      exact nk48_encloses_of_eq (nk48_add (nk48_add (nk48_mul (nk48_add (nk48_encloses_of_contains hpV.cL) (nk48_encloses_of_contains hpV.cPj)) hd) (nk48_encloses_of_contains hpV.cNegPjPi))
        (nk48_mul (nk48_encloses_of_contains hpV.cDpJI) heta1)) (by ring)
  have hedge : nk48Encloses (p48.qEdge.evalPt ellIv) (-(sp.lx : ℝ) * (halfChord si sj d) ^ 2 - (sp.le : ℝ) * halfChord si sj d) := by
    rw [hpV.hEdge]; exact nk48_encloses_of_eq (nk48_qcEvalPt (nk48_neg (nk48_encloses_of_contains hpV.cLx)) (nk48_neg (nk48_encloses_of_contains hpV.cLe)) hell) (by ring)
  have hphiI : nk48Encloses (p48.qPhiI.evalPt siIv) ((sp.p2i : ℝ) * si ^ 2 + (sp.p1i : ℝ) * si) := by
    rw [hpV.hPhiI]; exact nk48_qcEvalPt (nk48_encloses_of_contains hpV.cP2i) (nk48_encloses_of_contains hpV.cP1i) hsi
  have hphiJ : nk48Encloses (p48.qPhiJ.evalPt sjIv) ((sp.p2j : ℝ) * sj ^ 2 + (sp.p1j : ℝ) * sj) := by
    rw [hpV.hPhiJ]; exact nk48_qcEvalPt (nk48_encloses_of_contains hpV.cP2j) (nk48_encloses_of_contains hpV.cP1j) hsj
  have hpsiI := nk48_mul (nk48_encloses_of_contains hpV.cWi) (nk48_sub hbi (nk48_encloses_of_contains hpV.cAlpha))
  have hpsiJ := nk48_mul (nk48_encloses_of_contains hpV.cWj) (nk48_sub hbj (nk48_encloses_of_contains hpV.cAlpha))
  have hhc_sq : halfChord si sj d ^ 2 = chordSq si sj d / 4 :=
    Real.sq_sqrt (by unfold chordSq; have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith : d / 2 ≤ Real.pi); positivity)
  exact nk48_encloses_of_eq (nk48_add (nk48_add (nk48_add (nk48_sub hang harea) hedge) (nk48_sub hphiI hphiJ)) (nk48_add hpsiI hpsiJ))
    (by unfold boundaryObj; rw [hhc_sq]; ring)

theorem nk48_evalGrad3_48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bi bj : Iv48Core.SBetaIv48}
    {sd cd dxi dxj dyi dyj r2 rIv gxi gxj gd : Iv48Core.Iv48}
    {u v d : ℝ}
    (hgr : Iv48Core.evalGrad3_48 p48 bi bj sd cd dxi dxj dyi dyj r2 rIv = some (gxi, gxj, gd))
    (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hsjV : bj.s.isValid = true) (hsj0 : (0 : Int64) ≤ bj.s.lo)
    (hsj_hi : bj.s.hi.toInt ≤ 8 * 2 ^ 48) (hrIv_lo : 2 ^ 41 ≤ rIv.lo.toInt)
    (hsi : nk48Encloses bi.s (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u))
    (hsj : nk48Encloses bj.s (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v))
    (hdsx : nk48Encloses bi.dsdx (((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.sin u / sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u))
    (hdsy : nk48Encloses bj.dsdx (((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.sin v / sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v))
    (hdbx : nk48Encloses bi.dbdx ((((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.cos u - 1) / sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u ^ 2))
    (hdby : nk48Encloses bj.dbdx ((((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.cos v - 1) / sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v ^ 2))
    (hsd : nk48Encloses sd (Real.sin d)) (hcd : nk48Encloses cd (Real.cos d))
    (hdxi : nk48Encloses dxi (dxI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) d))
    (hdxj : nk48Encloses dxj (dxJ (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) d))
    (hdyi : nk48Encloses dyi (dyI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) d))
    (hdyj : nk48Encloses dyj (dyJ (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) d))
    (hr2 : nk48Encloses r2 (chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) d))
    (hr : nk48Encloses rIv (Real.sqrt (chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) d))) :
    gxi.isValid = true ∧ gxj.isValid = true ∧ gd.isValid = true ∧
    nk48Contains gxi (dSmoothBoundaryDxi sp u v d) ∧
    nk48Contains gxj (dSmoothBoundaryDxj sp u v d) ∧
    nk48Contains gd (dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) d) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q u; set sj := sOfX Q v
  set r := Real.sqrt (chordSq si sj d)
  have hsi_pos := sOfX_pos (x := u) hpV.hQ
  have hsj_pos := sOfX_pos (x := v) hpV.hQ
  unfold Iv48Core.evalGrad3_48 at hgr
  cases hi2 : Iv48.inv r2 with
  | none => rw [hi2] at hgr; cases hgr
  | some invR2 =>
    rw [hi2] at hgr
    cases hi1 : Iv48.inv rIv with
    | none => rw [hi1] at hgr; cases hgr
    | some invR =>
      rw [hi1] at hgr; dsimp only at hgr
      split at hgr
      · rename_i hvs
        simp only [Bool.and_eq_true] at hvs
        simp only [Option.some.injEq, Prod.mk.injEq] at hgr
        rcases hgr with ⟨rfl, rfl, rfl⟩
        have ⟨hinvR2, hr2_ne⟩ := nk48_inv hr2 hi2
        have ⟨hinvR, hr_ne⟩ := nk48_inv hr hi1
        have hinvR2V := nk48_inv_arg_isValid hi2
        have hinvRV : invR.isValid = true := nk48_inv_isValid hi1
        have hinvR_pos_lo_and_hi : (0 : Int64) ≤ invR.lo ∧ invR.hi.toInt ≤ 128 * 2 ^ 48 + 1 := by
          have hinv_raw : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv (trIv48 rIv) = some (trIv48 invR) := by
            rw [← trIv48_inv, hi1]; rfl
          unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv at hinv_raw
          have hrv : (trIv48 rIv).isValid = true := nk48_inv_arg_isValid hi1
          have hrpos : (0 : Int64) < (trIv48 rIv).lo := Int64.lt_iff_toInt_lt.mpr (by dsimp [trIv48]; omega)
          simp only [hrv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrpos] at hinv_raw
          cases hH : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (trIv48 rIv).hi.toUInt64 with
          | none => rw [hH] at hinv_raw; cases hinv_raw
          | some pH =>
            rw [hH] at hinv_raw
            cases hL : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (trIv48 rIv).lo.toUInt64 with
            | none => rw [hL] at hinv_raw; cases hinv_raw
            | some pL =>
              rw [hL] at hinv_raw; simp only [Option.some.injEq] at hinv_raw
              have hHs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48_sound hH
              have hLs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48_sound hL
              have hlim : LIM48U.toNat = 2305843009213693952 := by decide
              have hrB := nk48_isValid_bounds (nk48_inv_arg_isValid hi1)
              have huL : ((rIv.lo.toUInt64.toNat : Int)) = rIv.lo.toInt := int64_toUInt64_toNat (x := rIv.lo) (by omega)
              have huH : ((rIv.hi.toUInt64.toNat : Int)) = rIv.hi.toInt := int64_toUInt64_toNat (x := rIv.hi) (by omega)
              have hle : pH.1.toNat ≤ pL.2.toNat := by
                have hS := S48R_pos
                have hposL : (0 : ℝ) < (rIv.lo.toUInt64.toNat : ℝ) / S48R := div_pos (by exact_mod_cast (by omega : 0 < rIv.lo.toUInt64.toNat)) hS
                have hleLH : (rIv.lo.toUInt64.toNat : ℝ) / S48R ≤ (rIv.hi.toUInt64.toNat : ℝ) / S48R :=
                  div_le_div_of_nonneg_right (by exact_mod_cast (by omega : rIv.lo.toUInt64.toNat ≤ rIv.hi.toUInt64.toNat)) hS.le
                have hR : (pH.1.toNat : ℝ) / S48R ≤ (pL.2.toNat : ℝ) / S48R :=
                  hHs.2.2.2.1.trans ((one_div_le_one_div_of_le hposL hleLH).trans hLs.2.2.2.2)
                exact_mod_cast (div_le_div_iff_of_pos_right hS).mp hR
              have h1 := uint64_toInt64_toInt (u := pH.1) (by omega)
              have h2 := uint64_toInt64_toInt (u := pL.2) (by omega)
              have hc : (decide (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48 ≤ pH.1.toInt64) && decide (pH.1.toInt64 ≤ pL.2.toInt64) &&
                  decide (pL.2.toInt64 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq,
                  LIM48_toInt_eq, h1, h2]; omega
              have hlo_eq : invR.lo = pH.1.toInt64 := by
                have ht := congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.lo hinv_raw
                unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked at ht; rw [ite_eq_left hc] at ht; exact ht.symm
              have hhi_eq : invR.hi = pL.2.toInt64 := by
                have ht := congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hi hinv_raw
                unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked at ht; rw [ite_eq_left hc] at ht; exact ht.symm
              refine ⟨by rw [hlo_eq]; exact Int64.le_iff_toInt_le.mpr (by rw [Int64.toInt_zero, h1]; exact Int.natCast_nonneg _), ?_⟩
              rw [hhi_eq, h2]
              have hgap : pL.2.toNat ≤ pL.1.toNat + 1 := nk48_invPos48_gap (by rw [nk48_invPos48_eq]; exact hL)
              have hS := S48R_pos
              have hSval : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R = 281474976710656 := nk48_S48R_eq
              have hloR : (2 ^ 41 : ℝ) / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R ≤ (rIv.lo.toUInt64.toNat : ℝ) / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R := by
                refine div_le_div_of_nonneg_right ?_ hS.le
                exact_mod_cast (by omega : 2 ^ 41 ≤ rIv.lo.toUInt64.toNat)
              have hqR : (pL.1.toNat : ℝ) / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R ≤ 128 := by
                have h1' := hLs.2.2.2.1.trans (one_div_le_one_div_of_le (by positivity) hloR)
                rw [hSval] at h1' ⊢; norm_num at h1' ⊢; linarith
              have hqN : pL.1.toNat ≤ 128 * 2 ^ 48 := by
                have h1' : (pL.1.toNat : ℝ) ≤ 128 * 281474976710656 := by
                  rw [hSval] at hqR; linarith
                exact_mod_cast h1'
              have h2p48N : 2 ^ 48 = 281474976710656 := by norm_num
              have hq_le : pL.2.toNat ≤ 128 * 2 ^ 48 + 1 := by have := hgap; omega
              exact_mod_cast hq_le
        have hinvR_pos_lo := hinvR_pos_lo_and_hi.1
        have hinvR_hi_le := hinvR_pos_lo_and_hi.2
        have hsrV : (Iv48.mul bj.s invR).isValid = true :=
          nk48_mul_nonneg_isValid hsjV hinvRV hsj0 hinvR_pos_lo (by
            have hsjB := nk48_isValid_bounds hsjV; have hiB := nk48_isValid_bounds hinvRV
            have h1 : 0 ≤ invR.hi.toInt := (Int64.le_iff_toInt_le.mp hinvR_pos_lo).trans hiB.2.1
            have h2 : (8 * 2 ^ 48 : Int) * (128 * 2 ^ 48 + 1) ≤ 2 ^ 108 := by norm_num
            nlinarith only [hsj_hi, hinvR_hi_le, hsjB.2.1, h1, hsj0, h2])
        have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr_ne)
        have hr2_pos : 0 < chordSq si sj d := by
          have : 0 ≤ chordSq si sj d := by
            unfold chordSq; have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith : d / 2 ≤ Real.pi); positivity
          exact lt_of_le_of_ne this (Ne.symm hr2_ne)
        have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1
        have hdyi_nn : 0 ≤ dyI sj d := mul_nonneg hsj_pos.le hsin_nn
        have hdyj_nn : 0 ≤ dyJ si d := mul_nonneg hsi_pos.le hsin_nn
        have hdyi_le_r : dyI sj d ≤ r := by
          have hsq : dyI sj d ^ 2 ≤ chordSq si sj d := by
            have := dxI_sq_add_dyI_sq si sj d; nlinarith [sq_nonneg (dxI si sj d)]
          exact Real.le_sqrt_of_sq_le hsq
        have hdyj_le_r : dyJ si d ≤ r := by
          have hsq : dyJ si d ^ 2 ≤ chordSq si sj d := by
            have := dxJ_sq_add_dyJ_sq si sj d; nlinarith [sq_nonneg (dxJ si sj d)]
          exact Real.le_sqrt_of_sq_le hsq
        have hdxI_abs : -r ≤ dxI si sj d ∧ dxI si sj d ≤ r := by
          have hsq : dxI si sj d ^ 2 ≤ chordSq si sj d := by
            have := dxI_sq_add_dyI_sq si sj d; nlinarith [sq_nonneg (dyI sj d)]
          have : |dxI si sj d| ≤ r := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
          exact abs_le.mp this
        have hdxJ_abs : -r ≤ dxJ si sj d ∧ dxJ si sj d ≤ r := by
          have hsq : dxJ si sj d ^ 2 ≤ chordSq si sj d := by
            have := dxJ_sq_add_dyJ_sq si sj d; nlinarith [sq_nonneg (dyJ si d)]
          have : |dxJ si sj d| ≤ r := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
          exact abs_le.mp this
        have hr_sq : r ^ 2 = chordSq si sj d := Real.sq_sqrt hr2_pos.le
        have hinvR_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
        have hinvR_V : invR.isValid = true := hinvRV
        have hrIv_V : rIv.isValid = true := nk48_inv_arg_isValid hi1
        have h1 : -r⁻¹ ≤ -dyI sj d / chordSq si sj d ∧ -dyI sj d / chordSq si sj d ≤ 0 := by
          constructor
          · rw [show -r⁻¹ = -r / chordSq si sj d by rw [← hr_sq]; field_simp [hr_pos.ne']]
            exact div_le_div_of_nonneg_right (by linarith) hr2_pos.le
          · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr2_pos.le
        have h2 : 0 ≤ dyJ si d / chordSq si sj d ∧ dyJ si d / chordSq si sj d ≤ r⁻¹ := by
          constructor
          · exact div_nonneg hdyj_nn hr2_pos.le
          · rw [show r⁻¹ = r / chordSq si sj d by rw [← hr_sq]; field_simp [hr_pos.ne']]
            exact div_le_div_of_nonneg_right hdyj_le_r hr2_pos.le
        have h3 : -(sj / r) ≤ -(sj * dxJ si sj d) / chordSq si sj d ∧ -(sj * dxJ si sj d) / chordSq si sj d ≤ sj / r := by
          have hab : |-(sj * dxJ si sj d)| ≤ sj * r := by
            rw [abs_neg, abs_mul, abs_of_pos hsj_pos]
            exact mul_le_mul_of_nonneg_left (abs_le.mpr hdxJ_abs) hsj_pos.le
          rw [show sj / r = sj * r / chordSq si sj d by rw [← hr_sq]; field_simp [hr_pos.ne']]
          exact ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp hab).1 hr2_pos.le,
                 div_le_div_of_nonneg_right (abs_le.mp hab).2 hr2_pos.le⟩
        have hdsE := nk48_inter (nk48_mul (nk48_neg hdyi) hinvR2) (nk48_neg_hi_zero_encloses_valid hinvR hinvR_V h1.1 h1.2)
        have hdtE := nk48_inter (nk48_mul hdyj hinvR2) (nk48_zero_hi_encloses_valid hinvR hinvR_V h2.1 h2.2)
        have hsrE := nk48_mul hsj hinvR
        have hddE := nk48_inter (nk48_mul (nk48_neg (nk48_mul hsj hdxj)) hinvR2)
          (nk48_sym_box_encloses_valid hsrE hsrV (by simpa [div_eq_mul_inv] using h3.1) (by simpa [div_eq_mul_inv] using h3.2))
        have hdxiCl := nk48_inter hdxi (nk48_sym_box_encloses_valid hr hrIv_V hdxI_abs.1 hdxI_abs.2)
        have hdxjCl := nk48_inter hdxj (nk48_sym_box_encloses_valid hr hrIv_V hdxJ_abs.1 hdxJ_abs.2)
        have h1_neg : (-1 : ℝ) ≤ dxI si sj d * r⁻¹ ∧ dxI si sj d * r⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact ⟨(le_div_iff₀ hr_pos).mpr (by linarith), (div_le_iff₀ hr_pos).mpr (by linarith)⟩
        have h1_negJ : (-1 : ℝ) ≤ dxJ si sj d * r⁻¹ ∧ dxJ si sj d * r⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact ⟨(le_div_iff₀ hr_pos).mpr (by linarith), (div_le_iff₀ hr_pos).mpr (by linarith)⟩
        have hS48_1 : ((Iv48Core.S48.toInt : ℝ) / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R) = 1 := by
          rw [nk48_S48_toInt, show DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R = 281474976710656 from nk48_S48R_eq]; norm_num
        have hnegS48_1 : (((-Iv48Core.S48).toInt : ℝ) / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R) = -1 := by
          rw [Int64.toInt_neg, nk48_S48_toInt, show DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R = 281474976710656 from nk48_S48R_eq]; norm_num
        have hxirE := nk48_inter (nk48_mul hdxi hinvR) (nk48_encloses_of_contains (a := ⟨-Iv48Core.S48, Iv48Core.S48⟩)
          ⟨by dsimp [trIv48]; rw [hnegS48_1]; exact h1_neg.1, by dsimp [trIv48]; rw [hS48_1]; exact h1_neg.2⟩)
        have hxjrE := nk48_inter (nk48_mul hdxj hinvR) (nk48_encloses_of_contains (a := ⟨-Iv48Core.S48, Iv48Core.S48⟩)
          ⟨by dsimp [trIv48]; rw [hnegS48_1]; exact h1_negJ.1, by dsimp [trIv48]; rw [hS48_1]; exact h1_negJ.2⟩)
        have hgSi := nk48_sub (nk48_add (nk48_add (nk48_add (nk48_neg (nk48_half (nk48_mul hsj hsd))) (nk48_encloses_of_contains hpV.cP1i))
            (nk48_mul (nk48_scale2 (nk48_encloses_of_contains hpV.cP2i)) hsi)) (nk48_mul (nk48_encloses_of_contains hpV.cDpJI) hdsE))
          (nk48_half (nk48_add (nk48_mul (nk48_encloses_of_contains hpV.cLx) hdxiCl) (nk48_mul (nk48_encloses_of_contains hpV.cLe) hxirE)))
        have hgSj := nk48_sub (nk48_add (nk48_sub (nk48_sub (nk48_neg (nk48_half (nk48_mul hsi hsd))) (nk48_encloses_of_contains hpV.cP1j))
            (nk48_mul (nk48_scale2 (nk48_encloses_of_contains hpV.cP2j)) hsj)) (nk48_mul (nk48_encloses_of_contains hpV.cDpJI) hdtE))
          (nk48_half (nk48_add (nk48_mul (nk48_encloses_of_contains hpV.cLx) hdxjCl) (nk48_mul (nk48_encloses_of_contains hpV.cLe) hxjrE)))
        have hgD := nk48_sub (nk48_add (nk48_sub (nk48_add (nk48_encloses_of_contains hpV.cL) (nk48_encloses_of_contains hpV.cPj)) (nk48_half (nk48_mul (nk48_mul hsi hsj) hcd)))
            (nk48_mul (nk48_encloses_of_contains hpV.cDpJI) hddE))
          (nk48_mul (nk48_half (nk48_add (nk48_encloses_of_contains hpV.cLx) (nk48_mul (nk48_encloses_of_contains hpV.cLe) hinvR))) (nk48_mul (nk48_mul hsi hsj) hsd))
        have hgXi := nk48_add (nk48_mul hgSi hdsx) (nk48_mul (nk48_encloses_of_contains hpV.cWi) hdbx)
        have hgXj := nk48_add (nk48_mul hgSj hdsy) (nk48_mul (nk48_encloses_of_contains hpV.cWj) hdby)
        refine ⟨hvs.1.1, hvs.1.2, hvs.2, ?_, ?_, ?_⟩
        · exact nk48_contains_of_valid (nk48_encloses_of_eq hgXi (by
            unfold dSmoothBoundaryDxi dBoundaryDsi; simp only [Q, si, sj, r, div_eq_mul_inv])) hvs.1.1
        · exact nk48_contains_of_valid (nk48_encloses_of_eq hgXj (by
            unfold dSmoothBoundaryDxj dBoundaryDsj; simp only [Q, si, sj, r, div_eq_mul_inv])) hvs.1.2
        · exact nk48_contains_of_valid (nk48_encloses_of_eq hgD (by
            unfold dBoundaryDd; simp only [si, sj, r, div_eq_mul_inv])) hvs.2
      · cases hgr

theorem nk48_evalBoundaryAnchorPts48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {branch : Nat} {pti ptj : Iv48Core.SBetaPt48}
    {dIv v r2 : Iv48Core.Iv48}
    {xi xj d : ℝ}
    (hsi : nk48Encloses pti.s (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi))
    (hsj : nk48Encloses ptj.s (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj))
    (hbi : nk48Encloses pti.beta (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi))
    (hbj : nk48Encloses ptj.beta (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj))
    (hd : nk48Encloses dIv d) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (he : Iv48Core.evalBoundaryAnchorPts48 p48 branch pti ptj dIv = some (v, r2)) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    v.isValid = true ∧ r2.isValid = true ∧
    0 < chordSq (sOfX Q xi) (sOfX Q xj) d ∧
    nk48Contains r2 (chordSq (sOfX Q xi) (sOfX Q xj) d) ∧
    nk48Contains v (boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d
      (geomEtaI (sOfX Q xi) (sOfX Q xj) d)) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi; set sj := sOfX Q xj
  have hsi_pos := sOfX_pos (x := xi) hpV.hQ
  have hsj_pos := sOfX_pos (x := xj) hpV.hQ
  have hr2_nn : 0 ≤ chordSq si sj d := by
    unfold chordSq; have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith : d / 2 ≤ Real.pi); positivity
  unfold Iv48Core.evalBoundaryAnchorPts48 at he; dsimp only at he
  set sd := Iv48.sin dIv
  set sd2sq := Iv48.sq (Iv48.sin (Iv48.half dIv))
  set ds := Iv48.sub pti.s ptj.s
  set r2' := Iv48.clampNonneg
    (Iv48.add (Iv48.sq ds)
      (Iv48.scale4 (Iv48.mul (Iv48.mul pti.s ptj.s) sd2sq)))
  have hsd := nk48_sin hd
  have hsd2sq := nk48_sq (nk48_sin (nk48_half hd))
  have hds := nk48_sub hsi hsj
  have hr2E : nk48Encloses r2' (chordSq si sj d) :=
    nk48_clampNonneg (nk48_encloses_of_eq
      (nk48_add (nk48_sq hds) (nk48_scale4 (nk48_mul (nk48_mul hsi hsj) hsd2sq)))
      (by unfold chordSq; ring)) hr2_nn
  cases hsq : Iv48.sqrt (Iv48.quarter r2') with
  | none => rw [hsq] at he; cases he
  | some ell =>
    rw [hsq] at he; dsimp only at he
    have hellE := (nk48_sqrt (nk48_quarter hr2E) hsq).1
    have hdx_eq : dxI si sj d = si - sj + 2 * (sj * Real.sin (d / 2) ^ 2) := by unfold dxI; ring
    have hdxi : nk48Encloses (Iv48.add ds (Iv48.scale2 (Iv48.mul ptj.s sd2sq))) (dxI si sj d) :=
      nk48_encloses_of_eq (nk48_add hds (nk48_scale2 (nk48_mul hsj hsd2sq))) (by dsimp only [si, sj]; rw [hdx_eq])
    have hdxj : nk48Encloses (Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul pti.s sd2sq))) (dxJ si sj d) :=
      nk48_encloses_of_eq (nk48_add (nk48_neg hds) (nk48_scale2 (nk48_mul hsi hsd2sq))) (by unfold dxJ; ring)
    have hdyi : nk48Encloses (Iv48.mul ptj.s sd) (dyI sj d) :=
      nk48_encloses_of_eq (nk48_mul hsj hsd) rfl
    have hdyj : nk48Encloses (Iv48.mul pti.s sd) (dyJ si d) :=
      nk48_encloses_of_eq (nk48_mul hsi hsd) rfl
    have heta_match : ∀ br etaAng,
        (if (branch == 1 && (0 : Int64) < (Iv48.add ds (Iv48.scale2 (Iv48.mul ptj.s sd2sq))).lo) = true then
           (Iv48.div (Iv48.mul ptj.s sd) (Iv48.add ds (Iv48.scale2 (Iv48.mul ptj.s sd2sq)))).map (fun q => (1, Iv48.clamp (Iv48.atan q) 0 Iv48Core.piHi48))
         else if (branch == 2 && (0 : Int64) < (Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul pti.s sd2sq))).lo) = true then
           (Iv48.div (Iv48.mul pti.s sd) (Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul pti.s sd2sq)))).map (fun q => (2, Iv48.clamp (Iv48.atan q) 0 Iv48Core.piHi48))
         else if (branch == 3 && (0 : Int64) < (Iv48.mul ptj.s sd).lo) = true then
           (Iv48.div (Iv48.add ds (Iv48.scale2 (Iv48.mul ptj.s sd2sq))) (Iv48.mul ptj.s sd)).map (fun q => (3, Iv48.clamp (Iv48.sub Iv48.halfPi (Iv48.atan q)) 0 Iv48Core.piHi48))
         else none) = some (br, etaAng) →
        0 < chordSq si sj d ∧
        (if br = 2 then nk48Encloses etaAng (Real.pi - d - geomEtaI si sj d)
         else nk48Encloses etaAng (geomEtaI si sj d)) := by
      intro br etaAng hopt
      have hpi2 : Real.pi ≤ (Iv48Core.piHi48.toInt : ℝ) / S48R := pi48_bounds.2
      have h0S : ((0 : Int64).toInt : ℝ) / S48R = 0 := by simp
      split at hopt
      · rename_i hc1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
        cases hq : Iv48.div _ _ with
        | none => rw [hq] at hopt; cases hopt
        | some q =>
          rw [hq] at hopt; simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hopt
          rcases hopt with ⟨rfl, rfl⟩
          have hdxiV : (Iv48.add ds (Iv48.scale2 (Iv48.mul ptj.s sd2sq))).isValid = true :=
            (nk48_div_arg_isValid hq).2
          have hdxp : 0 < dxI si sj d := (nk48_int64_toReal_pos hc1.2).trans_le (nk48_contains_of_valid hdxi hdxiV).1
          have hr2p : 0 < chordSq si sj d := by
            have := dxI_sq_add_dyI_sq si sj d; nlinarith [sq_nonneg (dyI sj d)]
          have hdiv := nk48_encloses_of_mem (nk48_div hdyi hdxi hq).1
          have heq := geomEtaI_eq_atan_branch1 hsj_pos.le hd0 hd1 hdxp
          refine ⟨hr2p, ?_⟩
          rw [ite_eq_right (by decide : ¬(1 = 2)), heq]
          exact nk48_clamp (nk48_atan hdiv)
            (by rw [← heq, h0S]; exact Real.arccos_nonneg _)
            (by rw [← heq]; exact (Real.arccos_le_pi _).trans hpi2)
      · split at hopt
        · rename_i _ hc2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
          cases hq : Iv48.div _ _ with
          | none => rw [hq] at hopt; cases hopt
          | some q =>
            rw [hq] at hopt; simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hopt
            rcases hopt with ⟨rfl, rfl⟩
            have hdxjV := (nk48_div_arg_isValid hq).2
            have hdxp : 0 < dxJ si sj d := (nk48_int64_toReal_pos hc2.2).trans_le (nk48_contains_of_valid hdxj hdxjV).1
            have hr2p : 0 < chordSq si sj d := by
              have := dxJ_sq_add_dyJ_sq si sj d; nlinarith [sq_nonneg (dyJ si d)]
            have hdiv := nk48_encloses_of_mem (nk48_div hdyj hdxj hq).1
            have heq := geomEtaI_eq_atan_branch2 hsi_pos.le hsj_pos.le hd0 hd1 hdxp
            have hsub : Real.pi - d - geomEtaI si sj d = Real.arctan (dyJ si d / dxJ si sj d) := by linarith
            refine ⟨hr2p, ?_⟩
            rw [ite_eq_left rfl, hsub]
            have hnn : 0 ≤ dyJ si d / dxJ si sj d := div_nonneg (mul_nonneg hsi_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)) hdxp.le
            exact nk48_clamp (nk48_atan hdiv)
              (by rw [h0S]; simpa [Real.arctan_zero] using Real.arctan_mono hnn)
              ((le_of_lt (Real.arctan_lt_pi_div_two _)).trans (by linarith [Real.pi_pos, hpi2]))
        · split at hopt
          · rename_i _ _ hc3
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
            cases hq : Iv48.div _ _ with
            | none => rw [hq] at hopt; cases hopt
            | some q =>
              rw [hq] at hopt; simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hopt
              rcases hopt with ⟨rfl, rfl⟩
              have hdyiV := (nk48_div_arg_isValid hq).2
              have hdyp : 0 < dyI sj d := (nk48_int64_toReal_pos hc3.2).trans_le (nk48_contains_of_valid hdyi hdyiV).1
              have hr2p : 0 < chordSq si sj d := by
                have := dxI_sq_add_dyI_sq si sj d; nlinarith [sq_nonneg (dxI si sj d)]
              have hdiv := nk48_encloses_of_mem (nk48_div hdxi hdyi hq).1
              have heq := geomEtaI_eq_atan_branch3 (si := si) hdyp
              refine ⟨hr2p, ?_⟩
              rw [ite_eq_right (by decide : ¬(3 = 2)), heq]
              exact nk48_clamp (nk48_sub nk48_halfPi (nk48_atan hdiv))
                (by rw [← heq, h0S]; exact Real.arccos_nonneg _)
                (by rw [← heq]; exact (Real.arccos_le_pi _).trans hpi2)
          · cases hopt
    generalize heta_def : (if (branch == 1 && (0 : Int64) < (Iv48.add ds (Iv48.scale2 (Iv48.mul ptj.s sd2sq))).lo) = true then
           (Iv48.div (Iv48.mul ptj.s sd) (Iv48.add ds (Iv48.scale2 (Iv48.mul ptj.s sd2sq)))).map (fun q => (1, Iv48.clamp (Iv48.atan q) 0 Iv48Core.piHi48))
         else if (branch == 2 && (0 : Int64) < (Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul pti.s sd2sq))).lo) = true then
           (Iv48.div (Iv48.mul pti.s sd) (Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul pti.s sd2sq)))).map (fun q => (2, Iv48.clamp (Iv48.atan q) 0 Iv48Core.piHi48))
         else if (branch == 3 && (0 : Int64) < (Iv48.mul ptj.s sd).lo) = true then
           (Iv48.div (Iv48.add ds (Iv48.scale2 (Iv48.mul ptj.s sd2sq))) (Iv48.mul ptj.s sd)).map (fun q => (3, Iv48.clamp (Iv48.sub Iv48.halfPi (Iv48.atan q)) 0 Iv48Core.piHi48))
         else none) = etaOpt at he
    cases etaOpt with
    | none => cases he
    | some pr =>
      rcases pr with ⟨br, etaAng⟩
      dsimp only at he
      split at he
      · rename_i hvr
        simp only [Bool.and_eq_true] at hvr
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        obtain ⟨hr2p, hetaE⟩ := heta_match br etaAng heta_def
        have hvE := nk48_evalBoundaryObjPt48_sound hpV hsi_pos.le hsj_pos.le hsi hsj hbi hbj hd hd0 hd1 hsd hellE hetaE
        exact ⟨hvr.1, hvr.2, hr2p, nk48_contains_of_valid hr2E hvr.2, nk48_contains_of_valid hvE hvr.1⟩
      · cases he

/-! ### `AtScaleU30` `s`-Bounds, `rIv` Lower Bound, Anchor, `diagEtaClamp48`, `computeDLenBounds48`, Surface Grad -/

theorem nk48_div_isValid {a b r : Iv48Core.Iv48}
    (h : Iv48.div a b = some r) : r.isValid = true := by
  rw [nkDiv_eq_scaleUp] at h
  cases hbad : !(a.isValid && b.isValid)
  · rw [hbad, ite_bfalse] at h
    cases h0 : ((0 : Int64) < b.lo || b.hi < (0 : Int64))
    · rw [h0, ite_bfalse] at h; cases h
    · rw [h0, ite_btrue] at h
      rcases hp1 : nkScaleUp48 a b with ⟨a1, b1⟩
      rw [hp1] at h; dsimp only at h
      rcases hp2 : nkScaleUp48 a1 b1 with ⟨a2, b2⟩
      rw [hp2] at h; dsimp only at h
      cases hinv : Iv48.inv b2 with
      | none => rw [hinv] at h; cases h
      | some bi =>
        rw [hinv] at h; dsimp only at h
        cases hv : (Iv48.mul a2 bi).isValid
        · rw [hv, ite_bfalse] at h; cases h
        · rw [hv, ite_btrue] at h; injection h with hr; rw [← hr, hv]
  · rw [hbad, ite_btrue] at h; cases h

theorem nk48_atanPt_bounds (y : Int64) :
    -Iv48Core.halfPiHi48 ≤ (Iv48.atanPt y).lo ∧
    (Iv48.atanPt y).hi ≤ Iv48Core.halfPiHi48 := by
  have hbis : ∀ {cL cH : Int64 → Bool} {lo hi : Int64} {k : Nat},
      -Iv48Core.halfPiHi48 ≤ lo → lo ≤ hi → hi ≤ Iv48Core.halfPiHi48 →
      -Iv48Core.halfPiHi48 ≤ (Iv48.bisect48 cL cH k lo hi).1 ∧
      (Iv48.bisect48 cL cH k lo hi).2 ≤ Iv48Core.halfPiHi48 := by
    intro cL cH lo hi k; induction k generalizing lo hi with
    | zero => intro h1 _ h3; exact ⟨h1, h3⟩
    | succ k ih =>
      intro h1 h2 h3
      unfold Iv48.bisect48; dsimp only
      split
      · exact ⟨h1, h3⟩
      · rename_i hns
        have hloI := Int64.le_iff_toInt_le.mp h1; have hlhI := Int64.le_iff_toInt_le.mp h2; have hhiI := Int64.le_iff_toInt_le.mp h3
        have hhpi := nk48_halfPiHi48_toInt
        have hn_hpi : (-Iv48Core.halfPiHi48).toInt = -442139859501778 := by
          rw [int64_toInt_neg (by omega), hhpi]
        rw [hn_hpi] at hloI; rw [hhpi] at hhiI
        have hadd := int64_toInt_add (a := lo) (b := hi) (by omega) (by omega)
        have hm_fd := fdivPos64_spec (a := lo + hi) (d := (2 : UInt64)) (by omega) (by decide)
        have h2 : ((2 : UInt64).toNat : Int) = 2 := rfl; rw [h2, hadd] at hm_fd
        have hm1 : lo ≤ Iv48Core.fdivPos64 (lo + hi) 2 :=
          Int64.le_iff_toInt_le.mpr (by rw [nk48_fdivPos64_eq]; omega)
        have hm2 : Iv48Core.fdivPos64 (lo + hi) 2 ≤ hi :=
          Int64.le_iff_toInt_le.mpr (by rw [nk48_fdivPos64_eq]; omega)
        split
        · exact ih (Int64.le_trans h1 hm1) hm2 h3
        · split
          · exact ih h1 hm1 (Int64.le_trans hm2 h3)
          · exact ⟨h1, h3⟩
  have htry : ∀ {cL cH : Int64 → Bool} {est loDom hiDom : Int64} {ms : List Int64} {pr : Int64 × Int64},
      Iv48.tryMargins48 cL cH est loDom hiDom ms = some pr →
      loDom ≤ pr.1 ∧ pr.2 ≤ hiDom := by
    intro cL cH est loDom hiDom ms; induction ms with
    | nil => intro _ h; cases h
    | cons m ms ih =>
      intro pr h; unfold Iv48.tryMargins48 at h; dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨Int64.le_iff_toInt_le.mpr (by rw [nk48_int64_toInt_max]; exact le_max_left _ _),
               Int64.le_iff_toInt_le.mpr (by rw [nk48_int64_toInt_min]; exact min_le_left _ _)⟩
      · exact ih h
  unfold Iv48.atanPt
  by_cases hy0 : (y == (0 : Int64)) = true
  · rw [ite_eq_left hy0]; decide
  · rw [ite_eq_right hy0]
    have hmain : ∀ (est : Int64) (cL cH : Int64 → Bool),
        let pr := match Iv48.tryMargins48 cL cH est
            (-Iv48Core.halfPiHi48) Iv48Core.halfPiHi48 [2048, 65536] with
          | some p => p
          | none => Iv48.bisect48 cL cH 52
            (-Iv48Core.halfPiHi48) Iv48Core.halfPiHi48;
        let res : Iv48Core.Iv48 :=
          if cL pr.1 && cH pr.2 then ⟨pr.1, pr.2⟩
          else ⟨-Iv48Core.halfPiHi48, Iv48Core.halfPiHi48⟩;
        -Iv48Core.halfPiHi48 ≤ res.lo ∧ res.hi ≤ Iv48Core.halfPiHi48 := by
      intro est cL cH
      have hpr : -Iv48Core.halfPiHi48 ≤
          (match Iv48.tryMargins48 cL cH est
              (-Iv48Core.halfPiHi48) Iv48Core.halfPiHi48 [2048, 65536] with
            | some p => p
            | none => Iv48.bisect48 cL cH 52
              (-Iv48Core.halfPiHi48) Iv48Core.halfPiHi48).1 ∧
          (match Iv48.tryMargins48 cL cH est
              (-Iv48Core.halfPiHi48) Iv48Core.halfPiHi48 [2048, 65536] with
            | some p => p
            | none => Iv48.bisect48 cL cH 52
              (-Iv48Core.halfPiHi48) Iv48Core.halfPiHi48).2 ≤
          Iv48Core.halfPiHi48 := by
        cases ht : Iv48.tryMargins48 cL cH est
            (-Iv48Core.halfPiHi48) Iv48Core.halfPiHi48 [2048, 65536] with
        | some p => exact htry ht
        | none => exact hbis (Int64.le_refl _) (by decide) (Int64.le_refl _)
      dsimp only
      have hif : ∀ (b : Bool) (x y : Int64),
          -Iv48Core.halfPiHi48 ≤ x → y ≤ Iv48Core.halfPiHi48 →
          -Iv48Core.halfPiHi48 ≤
            (if b = true then (⟨x, y⟩ : Iv48Core.Iv48)
              else ⟨-Iv48Core.halfPiHi48, Iv48Core.halfPiHi48⟩).lo ∧
          (if b = true then (⟨x, y⟩ : Iv48Core.Iv48)
              else ⟨-Iv48Core.halfPiHi48, Iv48Core.halfPiHi48⟩).hi ≤
            Iv48Core.halfPiHi48 :=
        fun b _ _ h1 h2 => by cases b <;> simp [h1, h2]
      exact hif _ _ _ hpr.1 hpr.2
    exact hmain
      (if (0 : Int64) ≤ y then Iv48.guessAtanNonneg48 y else -Iv48.guessAtanNonneg48 (-y))
      (Iv48.certAtanLo y)
      (Iv48.certAtanHi y)

theorem nk48_sinCosIv_unit (a : Iv48Core.Iv48) :
    let sc := Iv48.sinCosIv a
    (-281474976710656 ≤ sc.1.lo.toInt ∧ sc.1.hi.toInt ≤ 281474976710656 ∧
     -281474976710656 ≤ sc.2.lo.toInt ∧ sc.2.hi.toInt ≤ 281474976710656 ∧
     sc.1.lo.toInt ≤ sc.1.hi.toInt) → True := fun _ => trivial

theorem nk48_sinCosIv_bounds (a : Iv48Core.Iv48) :
    -281474976710656 ≤ (Iv48.sinCosIv a).1.lo.toInt ∧
    (Iv48.sinCosIv a).1.hi.toInt ≤ 281474976710656 ∧
    -281474976710656 ≤ (Iv48.sinCosIv a).2.lo.toInt ∧
    (Iv48.sinCosIv a).2.hi.toInt ≤ 281474976710656 := by
  have hS : Iv48Core.S48.toInt = 281474976710656 := nk48_S48_toInt
  have hnS : (-Iv48Core.S48).toInt = -281474976710656 := by
    rw [int64_toInt_neg (by omega), hS]
  unfold Iv48.sinCosIv; dsimp only
  split
  · exact ⟨by rw [hnS], by rw [hS], by rw [hnS], by rw [hS]⟩
  · split
    · exact nk48_sinCosPt_unit a.lo
    · split
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [nk48_int64_toInt_max, hnS]; exact le_max_left _ _
        · rw [nk48_int64_toInt_min, hS]; exact min_le_left _ _
        · rw [nk48_int64_toInt_max, hnS]; exact le_max_left _ _
        · rw [nk48_int64_toInt_min, hS]; exact min_le_left _ _
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [nk48_int64_toInt_max, hnS]; exact le_max_left _ _
        · rw [nk48_int64_toInt_min, hS]; exact min_le_left _ _
        · rw [nk48_int64_toInt_max, hnS]; exact le_max_left _ _
        · rw [nk48_int64_toInt_min, hS]; exact min_le_left _ _

theorem nk48_geom_ivs_valid {si sj sd sd2 : Iv48Core.Iv48}
    (hsiV : si.isValid = true) (hsjV : sj.isValid = true)
    (hsdV : sd.isValid = true) (hsd2V : sd2.isValid = true)
    (hsi0 : 0 ≤ si.lo.toInt) (hsi1 : si.hi.toInt ≤ 8 * 2 ^ 48)
    (hsj0 : 0 ≤ sj.lo.toInt) (hsj1 : sj.hi.toInt ≤ 8 * 2 ^ 48)
    (hsd : -2 ^ 48 ≤ sd.lo.toInt ∧ sd.hi.toInt ≤ 2 ^ 48)
    (hsd2 : -2 ^ 48 ≤ sd2.lo.toInt ∧ sd2.hi.toInt ≤ 2 ^ 48) :
    let sd2sq := Iv48.sq sd2
    let ds := Iv48.sub si sj
    let dxi := Iv48.add ds (Iv48.scale2 (Iv48.mul sj sd2sq))
    let dxj := Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul si sd2sq))
    let dyi := Iv48.mul sj sd
    let dyj := Iv48.mul si sd
    dxi.isValid = true ∧ dxj.isValid = true ∧ dyi.isValid = true ∧ dyj.isValid = true := by
  have hsiB := nk48_isValid_bounds hsiV; have hsjB := nk48_isValid_bounds hsjV
  have hsdB := nk48_isValid_bounds hsdV; have hsd2B := nk48_isValid_bounds hsd2V
  have hS : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R = 281474976710656 := nk48_S48R_eq
  have h2p48 : (2 : Int) ^ 48 = 281474976710656 := by norm_num
  have h2p58 : (2 : Int) ^ 58 = 288230376151711744 := by norm_num
  have h2p59 : (2 : Int) ^ 59 = 576460752303423488 := by norm_num
  have hsq_m := nk48_mul_no_bad hsd2V hsd2V ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hsq_bd : 0 ≤ (Iv48.sq sd2).lo.toInt ∧ (Iv48.sq sd2).hi.toInt ≤ 2 ^ 48 ∧ (Iv48.sq sd2).isValid = true := by
    have hfl := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec (a := sd2.lo) (b := sd2.lo) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    have hm_val : (max (0 - sd2.lo) sd2.hi).toInt ≤ 2 ^ 48 ∧ 0 ≤ (max (0 - sd2.lo) sd2.hi).toInt := by
      have hm := nk48_int64_toInt_max (0 - sd2.lo) sd2.hi
      have hsub := int64_toInt_sub (a := 0) (b := sd2.lo) (by rw [Int64.toInt_zero]; omega) (by rw [Int64.toInt_zero]; omega)
      rw [Int64.toInt_zero] at hsub; omega
    have hce := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec (a := max (0 - sd2.lo) sd2.hi) (b := max (0 - sd2.lo) sd2.hi)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    have hce_le : (mul48Ceil (max (0 - sd2.lo) sd2.hi) (max (0 - sd2.lo) sd2.hi)).toInt ≤ 2 ^ 48 := by nlinarith
    have hmk : ∀ {lo hi : Int64}, -2305843009213693952 ≤ lo.toInt → lo.toInt ≤ hi.toInt → hi.toInt ≤ 2305843009213693952 →
        Iv48.mkChecked lo hi = ⟨lo, hi⟩ := fun h1 h2 h3 => by
      unfold Iv48.mkChecked
      rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt]; exact ⟨⟨h1, h2⟩, h3⟩)]
    rw [NEG_LIM48_toInt_eq, LIM48_toInt_eq] at hfl hce
    unfold Iv48.sq
    simp only [hsd2V, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : (0 : Int64) ≤ sd2.lo
    · rw [ite_eq_left h0]
      have hce2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec (a := sd2.hi) (b := sd2.hi) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
      rw [NEG_LIM48_toInt_eq, LIM48_toInt_eq] at hce2
      have hno1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow (a := sd2.lo) (b := sd2.lo) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      have hno2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow (a := sd2.hi) (b := sd2.hi) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      rw [nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]
      rw [show ((mul48Floor sd2.lo sd2.lo == OVERFLOW48) ||
          (mul48Ceil sd2.hi sd2.hi == OVERFLOW48)) = false by simp [beq_eq_false_iff_ne, hno1, hno2], ite_eq_right (by decide)]
      have h0I : 0 ≤ sd2.lo.toInt := Int64.le_iff_toInt_le.mp h0
      have hfl2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec (a := sd2.lo) (b := sd2.lo) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno1
      rw [NEG_LIM48_toInt_eq, LIM48_toInt_eq] at hfl2
      have hfl0 : 0 ≤ (mul48Floor sd2.lo sd2.lo).toInt := by
        have hsq_nn : 0 ≤ sd2.lo.toInt * sd2.lo.toInt := mul_nonneg h0I h0I
        nlinarith only [hfl2.2.2.2, hsq_nn]
      have hce1 : (mul48Ceil sd2.hi sd2.hi).toInt ≤ 2 ^ 48 := by
        have hmul_le : sd2.hi.toInt * sd2.hi.toInt ≤ (2 ^ 48 : Int) * 2 ^ 48 := by nlinarith only [h0I, hsd2.2, hsd2B.2.1]
        nlinarith only [hce2.2.2.2, hmul_le]
      have hlh : (mul48Floor sd2.lo sd2.lo).toInt ≤ (mul48Ceil sd2.hi sd2.hi).toInt := by
        have hmul_le : sd2.lo.toInt * sd2.lo.toInt ≤ sd2.hi.toInt * sd2.hi.toInt := by nlinarith only [h0I, hsd2B.2.1]
        nlinarith only [hfl2.2.2.1, hce2.2.2.1, hmul_le]
      have hfl_hi : (mul48Floor sd2.lo sd2.lo).toInt ≤ 2 ^ 48 := by linarith
      rw [hmk (by linarith) hlh (by linarith)]; exact ⟨hfl0, hce1, nk48_isValid_mk (by linarith) hlh (by linarith)⟩
    · rw [ite_eq_right h0]
      by_cases h1 : sd2.hi ≤ (0 : Int64)
      · rw [ite_eq_left h1]
        have hno1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow (a := sd2.hi) (b := sd2.hi) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        have hno2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow (a := sd2.lo) (b := sd2.lo) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        have hfl2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec (a := sd2.hi) (b := sd2.hi) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno1
        have hce2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec (a := sd2.lo) (b := sd2.lo) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno2
        rw [NEG_LIM48_toInt_eq, LIM48_toInt_eq] at hfl2 hce2
        rw [nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]
        rw [show ((mul48Floor sd2.hi sd2.hi == OVERFLOW48) ||
            (mul48Ceil sd2.lo sd2.lo == OVERFLOW48)) = false by simp [beq_eq_false_iff_ne, hno1, hno2], ite_eq_right (by decide)]
        have h1I : sd2.hi.toInt ≤ 0 := Int64.le_iff_toInt_le.mp h1
        have hfl0 : 0 ≤ (mul48Floor sd2.hi sd2.hi).toInt := by
          have hsq_nn : 0 ≤ sd2.hi.toInt * sd2.hi.toInt := mul_nonneg_of_nonpos_of_nonpos h1I h1I
          nlinarith only [hfl2.2.2.2, hsq_nn]
        have hce1 : (mul48Ceil sd2.lo sd2.lo).toInt ≤ 2 ^ 48 := by
          have hmul_le : sd2.lo.toInt * sd2.lo.toInt ≤ (2 ^ 48 : Int) * 2 ^ 48 := by nlinarith only [h1I, hsd2.1, hsd2B.2.1]
          nlinarith only [hce2.2.2.2, hmul_le]
        have hlh : (mul48Floor sd2.hi sd2.hi).toInt ≤ (mul48Ceil sd2.lo sd2.lo).toInt := by
          have hmul_le : sd2.hi.toInt * sd2.hi.toInt ≤ sd2.lo.toInt * sd2.lo.toInt := by nlinarith only [h1I, hsd2B.2.1]
          nlinarith only [hfl2.2.2.1, hce2.2.2.1, hmul_le]
        rw [hmk (by linarith) hlh (by linarith)]; exact ⟨hfl0, hce1, nk48_isValid_mk (by linarith) hlh (by linarith)⟩
      · rw [ite_eq_right h1]
        have hno2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow
          (a := max (0 - sd2.lo) sd2.hi) (b := max (0 - sd2.lo) sd2.hi) (by omega) (by omega)
        rw [nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]
        have hbf : (mul48Ceil (max (0 - sd2.lo) sd2.hi) (max (0 - sd2.lo) sd2.hi) == OVERFLOW48) = false :=
          beq_eq_false_iff_ne.mpr hno2
        rw [hbf, ite_eq_right (by decide)]
        have h0c : 0 ≤ (mul48Ceil (max (0 - sd2.lo) sd2.hi) (max (0 - sd2.lo) sd2.hi)).toInt := by
          have hsq_nn : 0 ≤ (max (0 - sd2.lo) sd2.hi).toInt * (max (0 - sd2.lo) sd2.hi).toInt := mul_self_nonneg _
          nlinarith only [hce.2.2.1, hsq_nn]
        have hm0 := hmk (lo := (0 : Int64)) (hi := mul48Ceil (max (0 - sd2.lo) sd2.hi) (max (0 - sd2.lo) sd2.hi)) (by decide) (by rw [Int64.toInt_zero]; exact h0c) (by linarith)
        rw [hm0]
        exact ⟨le_refl _, hce_le, nk48_isValid_mk (by norm_num) (by rw [Int64.toInt_zero]; exact h0c) (by linarith)⟩
  have hsub_ok : ∀ {a b : Iv48Core.Iv48}, a.isValid = true → b.isValid = true →
      -(2 ^ 58 : Int) ≤ a.lo.toInt → a.hi.toInt ≤ 2 ^ 58 → -(2 ^ 58 : Int) ≤ b.lo.toInt → b.hi.toInt ≤ 2 ^ 58 →
      (Iv48.sub a b).isValid = true ∧
      -(2 ^ 59 : Int) ≤ (Iv48.sub a b).lo.toInt ∧
      (Iv48.sub a b).hi.toInt ≤ 2 ^ 59 := by
    intro a b haV hbV ha1 ha2 hb1 hb2
    have haB := nk48_isValid_bounds haV; have hbB := nk48_isValid_bounds hbV
    have hs1 := int64_toInt_sub (a := a.lo) (b := b.hi) (by omega) (by omega)
    have hs2 := int64_toInt_sub (a := a.hi) (b := b.lo) (by omega) (by omega)
    unfold Iv48.sub Iv48.mkChecked
    simp only [haV, hbV, Bool.and_self, ↓reduceIte]
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt]; omega)]
    exact ⟨nk48_isValid_mk (by linarith) (by linarith) (by linarith), by linarith, by linarith⟩
  have hadd_ok : ∀ {a b : Iv48Core.Iv48}, a.isValid = true → b.isValid = true →
      -(2 ^ 59 : Int) ≤ a.lo.toInt → a.hi.toInt ≤ 2 ^ 59 → -(2 ^ 59 : Int) ≤ b.lo.toInt → b.hi.toInt ≤ 2 ^ 59 →
      (Iv48.add a b).isValid = true := by
    intro a b haV hbV ha1 ha2 hb1 hb2
    have haB := nk48_isValid_bounds haV; have hbB := nk48_isValid_bounds hbV
    have hs1 := int64_toInt_add (a := a.lo) (b := b.lo) (by omega) (by omega)
    have hs2 := int64_toInt_add (a := a.hi) (b := b.hi) (by omega) (by omega)
    unfold Iv48.add Iv48.mkChecked
    simp only [haV, hbV, Bool.and_self, ↓reduceIte]
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt]; omega)]
    exact nk48_isValid_mk (by linarith) (by linarith) (by linarith)
  have hds := hsub_ok hsiV hsjV (by omega) (by omega) (by omega) (by omega)
  have hnds : (Iv48.neg (Iv48.sub si sj)).isValid = true ∧
      -(2 ^ 59 : Int) ≤ (Iv48.neg (Iv48.sub si sj)).lo.toInt ∧
      (Iv48.neg (Iv48.sub si sj)).hi.toInt ≤ 2 ^ 59 := by
    have hdsB := nk48_isValid_bounds hds.1
    have hn1 := int64_toInt_neg (a := (Iv48.sub si sj).hi) (by omega)
    have hn2 := int64_toInt_neg (a := (Iv48.sub si sj).lo) (by omega)
    unfold Iv48.neg; simp only [hds.1, ↓reduceIte]
    exact ⟨nk48_isValid_mk (by linarith) (by linarith) (by linarith), by linarith, by linarith⟩
  have hm1 := nk48_mul_no_bad hsjV hsq_bd.2.2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hm2 := nk48_mul_no_bad hsiV hsq_bd.2.2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hs2_ok : ∀ {a : Iv48Core.Iv48}, a.isValid = true →
      -(2 ^ 58 : Int) ≤ a.lo.toInt → a.hi.toInt ≤ 2 ^ 58 →
      (Iv48.scale2 a).isValid = true ∧
      -(2 ^ 59 : Int) ≤ (Iv48.scale2 a).lo.toInt ∧
      (Iv48.scale2 a).hi.toInt ≤ 2 ^ 59 := by
    intro a haV ha1 ha2
    have haB := nk48_isValid_bounds haV
    have h1 := int64_toInt_add (a := a.lo) (b := a.lo) (by omega) (by omega)
    have h2 := int64_toInt_add (a := a.hi) (b := a.hi) (by omega) (by omega)
    unfold Iv48.scale2 Iv48.mkChecked
    simp only [haV, ↓reduceIte]
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt]; omega)]
    exact ⟨nk48_isValid_mk (by linarith) (by linarith) (by linarith), by linarith, by linarith⟩
  have hmul_nn_bd : ∀ {u w : Iv48Core.Iv48},
      u.isValid = true → w.isValid = true →
      0 ≤ u.lo.toInt → u.hi.toInt ≤ 8 * 2 ^ 48 →
      0 ≤ w.lo.toInt → w.hi.toInt ≤ 2 ^ 48 →
      -(2 ^ 58 : Int) ≤ (Iv48.mul u w).lo.toInt ∧
      (Iv48.mul u w).hi.toInt ≤ 2 ^ 58 := by
    intro u w huV hwV hu0 hu1 hw0 hw1
    have huB := nk48_isValid_bounds huV; have hwB := nk48_isValid_bounds hwV
    have hno1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow (a := u.lo) (b := w.lo) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hno2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow (a := u.hi) (b := w.hi) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hfl := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno1
    have hce := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno2
    rw [NEG_LIM48_toInt_eq, LIM48_toInt_eq] at hfl hce
    have hfl0 : 0 ≤ (mul48Floor u.lo w.lo).toInt := by
      have hp_nn : 0 ≤ u.lo.toInt * w.lo.toInt := mul_nonneg hu0 hw0
      nlinarith only [hfl.2.2.2, hp_nn]
    have hce1 : (mul48Ceil u.hi w.hi).toInt ≤ 2 ^ 58 := by
      have hp_le : u.hi.toInt * w.hi.toInt ≤ 8 * 2 ^ 48 * 2 ^ 48 := by nlinarith only [hu0, huB.2.1, hw0, hwB.2.1, hu1, hw1]
      nlinarith only [hce.2.2.2, hp_le]
    have hlh : (mul48Floor u.lo w.lo).toInt ≤ (mul48Ceil u.hi w.hi).toInt := by
      have hp_le : u.lo.toInt * w.lo.toInt ≤ u.hi.toInt * w.hi.toInt := by nlinarith only [hu0, huB.2.1, hw0, hwB.2.1]
      nlinarith only [hfl.2.2.1, hce.2.2.1, hp_le]
    unfold Iv48.mul
    rw [show (!(u.isValid && w.isValid)) = false by rw [huV, hwV]; rfl, ite_eq_right (by decide),
        ite_eq_left (Int64.le_iff_toInt_le.mpr (by rw [Int64.toInt_zero]; exact hu0)),
        ite_eq_left (Int64.le_iff_toInt_le.mpr (by rw [Int64.toInt_zero]; exact hw0))]
    have hwh : (if (0 : Int64) ≤ w.hi then u.hi else u.lo) = u.hi :=
      ite_eq_left (Int64.le_iff_toInt_le.mpr (by rw [Int64.toInt_zero]; omega))
    dsimp only; rw [hwh, nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]
    rw [show ((mul48Floor u.lo w.lo == OVERFLOW48) ||
        (mul48Ceil u.hi w.hi == OVERFLOW48)) = false by simp [beq_eq_false_iff_ne, hno1, hno2],
        ite_eq_right (by decide)]
    unfold Iv48.mkChecked
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt]; omega)]
    exact ⟨by linarith, hce1⟩
  have hm1_bd := hmul_nn_bd hsjV hsq_bd.2.2 hsj0 hsj1 hsq_bd.1 hsq_bd.2.1
  have hm2_bd := hmul_nn_bd hsiV hsq_bd.2.2 hsi0 hsi1 hsq_bd.1 hsq_bd.2.1
  have hs2_1 := hs2_ok hm1.1 hm1_bd.1 hm1_bd.2
  have hs2_2 := hs2_ok hm2.1 hm2_bd.1 hm2_bd.2
  exact ⟨hadd_ok hds.1 hs2_1.1 hds.2.1 hds.2.2 hs2_1.2.1 hs2_1.2.2,
    hadd_ok hnds.1 hs2_2.1 hnds.2.1 hnds.2.2 hs2_2.2.1 hs2_2.2.2,
    (nk48_mul_no_bad hsjV hsdV ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).1,
    (nk48_mul_no_bad hsiV hsdV ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).1⟩

theorem nk48_atScaleU30_q_bounds {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) (hU : AtScaleU30 sp) {c2Ok : Bool}
    (hv : (Iv48Core.toBoundaryIv48 p c2Ok).valid = true) :
    let p48 := Iv48Core.toBoundaryIv48 p c2Ok
    2 ^ 48 ≤ p48.Q.lo.toInt ∧ p48.Q.hi.toInt ≤ 6 * 2 ^ 48 ∧
    p48.Q2p1.hi.toInt ≤ 28 * 2 ^ 48 ∧
    0 ≤ p48.twoQ.lo.toInt ∧ p48.twoQ.hi.toInt ≤ 10 * 2 ^ 48 := by
  have hpV := toBoundaryIv48_valid hp_src hv
  set p48 := Iv48Core.toBoundaryIv48 p c2Ok
  have hQ0 : (sp.qNum : ℝ) / (sp.qDen : ℝ) = (1000000000 : ℝ) / 218039432 := by
    rw [show (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 from hU]; exact DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.Q0_eq_u30_frac
  have hS_eq : VoronoiK2.S = 18446744073709551616 := rfl
  unfold VoronoiK2.BoundarySpec.toIv at hp_src
  dsimp only [toNKBoundarySpec] at hp_src
  split at hp_src; · cases hp_src
  rename_i hbad
  by_cases hn : (sp.qNum == 1000000000 && sp.qDen == 218039432) = true
  · rw [ite_eq_left hn] at hp_src
    cases hsc : VoronoiK2.n30ScaleConsts with
    | none => rw [hsc] at hp_src; cases hp_src
    | some sc =>
      rw [hsc] at hp_src; simp only [Option.some.injEq] at hp_src; subst hp_src
      have hqsc := nk48_n30ScaleConsts_qBounds hsc
      dsimp only [p48, Iv48Core.toBoundaryIv48] at hqsc ⊢
      refine ⟨by norm_num; omega, by norm_num; omega, by norm_num; omega, by omega, by norm_num; omega⟩
  · rw [ite_eq_right hn] at hp_src
    have hd_pos : 0 < sp.qDen := by
      by_contra hle; exact hbad (by rw [Bool.or_eq_true]; exact Or.inl (decide_eq_true (le_of_not_gt hle)))
    have hnum_ge : 4 * sp.qDen ≤ sp.qNum := by
      have : (4 : ℝ) ≤ (sp.qNum : ℝ) / (sp.qDen : ℝ) := by rw [hQ0]; norm_num
      exact_mod_cast (le_div_iff₀ (by exact_mod_cast hd_pos)).mp this
    have hnum_le5 : sp.qNum ≤ 5 * sp.qDen := by
      have : (sp.qNum : ℝ) / (sp.qDen : ℝ) ≤ 5 := by rw [hQ0]; norm_num
      exact_mod_cast (div_le_iff₀ (by exact_mod_cast hd_pos)).mp this
    have hof_bd : ∀ {a : VoronoiK2.FixedIv} {A B : Int},
        A * VoronoiK2.S ≤ a.lo → a.hi ≤ B * VoronoiK2.S →
        -200 ≤ A → B ≤ 200 → (Iv48.ofFixedIv a).isValid = true →
        A * 2 ^ 48 ≤ (Iv48.ofFixedIv a).lo.toInt ∧
        (Iv48.ofFixedIv a).hi.toInt ≤ B * 2 ^ 48 := by
      intro a A B hlo hhi hA hB hva
      unfold Iv48.ofFixedIv at hva ⊢
      dsimp only at hva ⊢; rw [nk_fdivPos_eq, nk_cdivPos_eq] at hva ⊢
      by_cases hc : (decide (-2305843009213693952 ≤ fdivPos a.lo 65536) &&
          decide (fdivPos a.lo 65536 ≤ cdivPos a.hi 65536) &&
          decide (cdivPos a.hi 65536 ≤ 2305843009213693952)) = true
      · rw [ite_eq_left hc]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by omega) (by omega),
            DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by omega) (by omega)]
        have h2p48 : (2 : Int) ^ 48 = 281474976710656 := by norm_num
        have h18 : (18446744073709551616 : Int) = 281474976710656 * 65536 := by norm_num
        rw [h2p48]; unfold fdivPos cdivPos
        rw [hS_eq, h18] at hlo hhi
        constructor
        · refine Int.le_ediv_of_mul_le (by norm_num) ?_
          have h1 : A * 281474976710656 * 65536 = A * (281474976710656 * 65536) := by ring
          rw [h1]; exact hlo
        · have hd : -(B * 281474976710656) ≤ -a.hi / 65536 := by
            refine Int.le_ediv_of_mul_le (by norm_num) ?_
            have h1 : -(B * 281474976710656) * 65536 = -(B * (281474976710656 * 65536)) := by ring
            rw [h1]; linarith [hhi]
          linarith
      · rw [ite_eq_right hc] at hva; rw [nk48_bad_isValid] at hva; cases hva
    have hq_frac : 1 * VoronoiK2.S ≤ (VoronoiK2.FixedIv.ofFrac sp.qNum sp.qDen).lo ∧
        (VoronoiK2.FixedIv.ofFrac sp.qNum sp.qDen).hi ≤ 5 * VoronoiK2.S := by
      unfold VoronoiK2.FixedIv.ofFrac; rw [ite_eq_left hd_pos]; dsimp only
      have hSpos : (0 : Int) < VoronoiK2.S := by rw [hS_eq]; norm_num
      have h1 : 1 * VoronoiK2.S ≤ sp.qNum * VoronoiK2.S / sp.qDen :=
        Int.le_ediv_of_mul_le hd_pos (by nlinarith)
      have h2 : cdivPos (sp.qNum * VoronoiK2.S) sp.qDen ≤ 5 * VoronoiK2.S := by
        unfold cdivPos
        have hd : -(5 * VoronoiK2.S) ≤ -(sp.qNum * VoronoiK2.S) / sp.qDen :=
          Int.le_ediv_of_mul_le hd_pos (by nlinarith [hSpos, hnum_le5])
        omega
      exact ⟨h1, by rw [nk_cdivPos_eq]; exact h2⟩
    set qIv := VoronoiK2.FixedIv.ofFrac sp.qNum sp.qDen
    cases h1 : VoronoiK2.FixedIv.inv qIv with
    | none => rw [h1] at hp_src; dsimp only at hp_src; cases hp_src
    | some invQ =>
      cases h2 : VoronoiK2.FixedIv.sqrt (VoronoiK2.FixedIv.sub (VoronoiK2.FixedIv.sq qIv) VoronoiK2.FixedIv.one) with
      | none => rw [h1, h2] at hp_src; dsimp only at hp_src; cases hp_src
      | some sMaxIv =>
        rw [h1, h2] at hp_src; dsimp only at hp_src
        cases h3 : VoronoiK2.FixedIv.asin invQ with
        | none => rw [h3] at hp_src; dsimp only at hp_src; cases hp_src
        | some alphaIv =>
          cases h4 : VoronoiK2.FixedIv.acos invQ with
          | none => rw [h3, h4] at hp_src; dsimp only at hp_src; cases hp_src
          | some dMaxIv =>
            rw [h3, h4] at hp_src
            by_cases hgrid : (if (dMaxIv.hi % 1024 == 0) = true then dMaxIv.hi else dMaxIv.hi + (1024 - dMaxIv.hi % 1024)) ≤ VoronoiK2.piLo
            · simp only [hgrid, ↓reduceIte, Option.some.injEq] at hp_src; subst hp_src
              have hq_sq_bd : 0 ≤ (VoronoiK2.FixedIv.sq qIv).lo ∧ (VoronoiK2.FixedIv.sq qIv).hi ≤ 25 * VoronoiK2.S := by
                have htr : trFIv (VoronoiK2.FixedIv.sq qIv) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (trFIv qIv) := trFIv_sq qIv
                have hS_eq' : VoronoiK2.S = 2 ^ 64 := rfl
                have hS_pos' : (0 : Int) < VoronoiK2.S := by rw [hS_eq']; norm_num
                have hqlo0 : 0 ≤ qIv.lo := by linarith [hq_frac.1]
                have hqlo_le_hi : qIv.lo ≤ qIv.hi := by
                  dsimp only [qIv, VoronoiK2.FixedIv.ofFrac]
                  rw [ite_eq_left hd_pos]; dsimp only; rw [nk_cdivPos_eq]; unfold cdivPos VoronoiK2.fdivPos
                  have h1' := Int.ediv_mul_le (sp.qNum * VoronoiK2.S) hd_pos.ne'
                  have h2' := Int.mul_ediv_add_emod (-(sp.qNum * VoronoiK2.S)) sp.qDen
                  have h3' := Int.emod_nonneg (-(sp.qNum * VoronoiK2.S)) hd_pos.ne'
                  nlinarith
                have hqhi0 : 0 ≤ qIv.hi := hqlo0.trans hqlo_le_hi
                have hlo0 : 0 ≤ (trFIv qIv).lo := hqlo0
                unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast at htr; rw [ite_eq_left hlo0] at htr
                have hlo := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.lo htr; have hhi := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi htr
                dsimp [trFIv] at hlo hhi
                rw [hlo, hhi]; constructor
                · unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fdivS
                  change 0 ≤ if 0 ≤ qIv.lo * qIv.lo then Int.ofNat ((qIv.lo * qIv.lo).toNat >>> 64) else _
                  rw [ite_eq_left (mul_nonneg hqlo0 hqlo0)]; exact Int.natCast_nonneg _
                · unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cdivS DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fdivS
                  have hsq_le : qIv.hi * qIv.hi ≤ 25 * VoronoiK2.S * VoronoiK2.S := by
                    nlinarith [hq_frac.1, hq_frac.2, hS_pos']
                  change -(if 0 ≤ -(qIv.hi * qIv.hi) then Int.ofNat ((-(qIv.hi * qIv.hi)).toNat >>> 64) else -Int.ofNat ((((- -(qIv.hi * qIv.hi)).toNat - 1) >>> 64) + 1)) ≤ 25 * VoronoiK2.S
                  by_cases hz : qIv.hi * qIv.hi = 0
                  · rw [hz]; simp only [neg_zero, le_refl, ↓reduceIte]
                    have h0 : Int.ofNat (Int.toNat 0 >>> 64) = 0 := rfl
                    rw [h0]; linarith
                  · have hpos : 0 < qIv.hi * qIv.hi := lt_of_le_of_ne (mul_nonneg hqhi0 hqhi0) (Ne.symm hz)
                    have hneg_lt : ¬(0 ≤ -(qIv.hi * qIv.hi)) := by omega
                    rw [ite_eq_right hneg_lt, neg_neg, neg_neg]
                    have hnat : (qIv.hi * qIv.hi).toNat - 1 < 25 * 2 ^ 64 * 2 ^ 64 := by
                      rw [hS_eq'] at hsq_le; omega
                    have hsh : (((qIv.hi * qIv.hi).toNat - 1) >>> 64) < 25 * 2 ^ 64 := by
                      rw [Nat.shiftRight_eq_div_pow]
                      exact Nat.div_lt_of_lt_mul (by omega)
                    rw [hS_eq']
                    exact Int.ofNat_le.mpr (Nat.succ_le_of_lt hsh)
              have hqB := hof_bd (a := qIv) (A := 1) (B := 5) hq_frac.1 hq_frac.2 (by norm_num) (by norm_num) hpV.vQ
              have hq2B := hof_bd (a := VoronoiK2.FixedIv.add (VoronoiK2.FixedIv.sq qIv) VoronoiK2.FixedIv.one) (A := -1) (B := 26)
                (by change (-1) * VoronoiK2.S ≤ (VoronoiK2.FixedIv.sq qIv).lo + VoronoiK2.S; omega)
                (by change (VoronoiK2.FixedIv.sq qIv).hi + VoronoiK2.S ≤ 26 * VoronoiK2.S; omega) (by norm_num) (by norm_num) hpV.vQ2p1
              have h2qB := hof_bd (a := VoronoiK2.FixedIv.scaleInt 2 qIv) (A := 0) (B := 10)
                (by change 0 ≤ 2 * qIv.lo; omega) (by change 2 * qIv.hi ≤ 10 * VoronoiK2.S; omega) (by norm_num) (by norm_num) hpV.vTwoQ
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · change _ ≤ (Iv48.ofFixedIv qIv).lo.toInt; linarith [hqB.1]
              · change (Iv48.ofFixedIv qIv).hi.toInt ≤ _; linarith [hqB.2]
              · change (Iv48.ofFixedIv _).hi.toInt ≤ _; linarith [hq2B.2]
              · change _ ≤ (Iv48.ofFixedIv _).lo.toInt; linarith [h2qB.1]
              · change (Iv48.ofFixedIv _).hi.toInt ≤ _; linarith [h2qB.2]
            · simp only [hgrid, ↓reduceIte] at hp_src; cases hp_src

theorem nk48_sqrtPos48_gap {a r rHi : UInt64}
    (h : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 a = some (r, rHi)) :
    r.toNat ≤ rHi.toNat ∧ rHi.toNat ≤ r.toNat + 1 := by
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound h
  have hlimU : LIM48U.toNat = 2 ^ 61 := by decide
  have hle : r.toNat ≤ rHi.toNat := by
    exact_mod_cast (div_le_div_iff_of_pos_right S48R_pos).mp (hs.2.2.1.trans hs.2.2.2)
  refine ⟨hle, ?_⟩
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 at h
  by_cases ha0 : (a == (0 : UInt64)) = true
  · rw [ite_eq_left ha0] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
  · rw [ite_eq_right ha0] at h
    by_cases hlim : LIM48U < a
    · rw [ite_eq_left hlim] at h; cases h
    · rw [ite_eq_right hlim] at h; dsimp only at h
      by_cases hok : (let bits := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.bitLen64 a
        let e0 : Int64 := (60 : Int64) - bits.toInt64
        let e : Int64 := if (e0.toUInt64 &&& (1 : UInt64)) != (0 : UInt64) then e0 - (1 : Int64) else e0
        let aSc : UInt64 := if (0 : Int64) ≤ e then a <<< e.toUInt64 else a >>> (-e).toUInt64
        let g := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isqrt64 aSc
        let sh : Int64 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 ((48 : Int64) - e) 2
        let rInit : UInt64 := if (0 : Int64) ≤ sh then g <<< sh.toUInt64 else g >>> (-sh).toUInt64
        let x : UInt64 × UInt64 := (a >>> (16 : UInt64), a <<< (48 : UInt64))
        let r1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt48Newton x 2 (max (1 : UInt64) rInit)
        let r0 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt48Adjust x 8 r1
        let pLo := mul128U r0 r0
        let rHi0 := if pLo == x then r0 else r0 + (1 : UInt64)
        rHi0 ≤ LIM48U && DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.le128U pLo x &&
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.le128U x (mul128U rHi0 rHi0)) = true
      · rw [ite_eq_left hok] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hr_eq, hrHi_eq⟩
        let x0 : UInt64 × UInt64 := (a >>> (16 : UInt64), a <<< (48 : UInt64))
        have hcond_eq : rHi = if mul128U r r == x0 then r else r + (1 : UInt64) := by
          rw [← hrHi_eq, ← hr_eq]
        by_cases hcond : (mul128U r r == x0) = true
        · rw [hcond_eq, ite_eq_left hcond]; omega
        · rw [hcond_eq, ite_eq_right hcond]
          have h1 : (1 : UInt64).toNat = 1 := rfl
          have hr_b := hs.1; rw [hlimU] at hr_b
          rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right hok] at h; cases h

theorem nk48_evalSBetaPt48Raw_s_bounds {p48 : Iv48Core.BoundaryIv48}
    (hq2Hi : p48.Q2p1.hi.toInt ≤ 28 * 2 ^ 48)
    (h2q0 : 0 ≤ p48.twoQ.lo.toInt) (h2qHi : p48.twoQ.hi.toInt ≤ 10 * 2 ^ 48)
    (hqV : p48.Q.isValid = true) (hq0 : 2 ^ 48 ≤ p48.Q.lo.toInt) (hqHi : p48.Q.hi.toInt ≤ 6 * 2 ^ 48)
    {x : Int64} {pt : Iv48Core.SBetaPt48}
    (he : Iv48Core.evalSBetaPt48Raw p48.Q p48.Q2p1 p48.twoQ p48.alpha x = some pt) :
    0 ≤ pt.s.lo.toInt ∧ pt.s.hi.toInt ≤ 8 * 2 ^ 48 := by
  unfold Iv48Core.evalSBetaPt48Raw at he; dsimp only at he
  by_cases h0 : (x == (0 : Int64)) = true
  · rw [ite_eq_left h0] at he; simp only [Option.some.injEq] at he; subst he
    have hqB := nk48_isValid_bounds hqV
    have h1I : Iv48.one = ⟨281474976710656, 281474976710656⟩ := rfl
    have hS1 : (281474976710656 : Int64).toInt = 281474976710656 := by decide
    dsimp only; rw [h1I]
    unfold Iv48.sub Iv48.mkChecked
    have h1V : Iv48.isValid ⟨281474976710656, 281474976710656⟩ = true := by decide
    rw [hqV, h1V, Bool.and_self, ite_eq_left (by decide)]; dsimp only
    have hs1 := int64_toInt_sub (a := p48.Q.lo) (b := 281474976710656) (by rw [hS1]; omega) (by rw [hS1]; omega)
    have hs2 := int64_toInt_sub (a := p48.Q.hi) (b := 281474976710656) (by rw [hS1]; omega) (by rw [hS1]; omega)
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt]; omega)]
    dsimp only; omega
  · rw [ite_eq_right h0] at he
    rcases hsce : Iv48.sinCosPt x with ⟨sx, cx⟩
    rw [hsce] at he; dsimp only at he
    cases hsq : Iv48.sqrt
        (Iv48.clampNonneg
          (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx))) with
    | none => rw [hsq] at he; cases he
    | some sIv =>
      rw [hsq] at he; dsimp only at he
      cases hdv : Iv48.div sx (Iv48.sub p48.Q cx) with
      | none => rw [hdv] at he; cases he
      | some ratio =>
        rw [hdv] at he; dsimp only at he
        split at he
        · simp only [Option.some.injEq] at he; subst he; dsimp only
          have hscU := nk48_sinCosPt_unit x; rw [hsce] at hscU; dsimp only at hscU
          have hsq' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt (trIv48 (Iv48.clampNonneg
              (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx)))) = some (trIv48 sIv) := by
            rw [← trIv48_sqrt, hsq]; rfl
          set a0 := Iv48.clampNonneg
            (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx))
          have ha0_hi : a0.hi.toInt ≤ 60 * 2 ^ 48 := by
            have hcxV : cx.isValid = true := (nk48_div_arg_isValid hdv).2 |> fun h => (nk48_sub_isValid h).2
            have h2qV : p48.twoQ.isValid = true := by
              by_contra hnv
              have hnvF : p48.twoQ.isValid = false := Bool.eq_false_iff.mpr hnv
              have hmv : (Iv48.mul p48.twoQ cx).isValid = false := by
                cases h' : (Iv48.mul p48.twoQ cx).isValid
                · rfl
                · exact absurd (nk48_mul_isValid h').1 hnv
              have hsubF : (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx)).isValid = false := by
                cases h' : (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx)).isValid
                · rfl
                · exact absurd (nk48_sub_isValid h').2 (by rw [hmv]; decide)
              have hclV : a0.isValid = false := by
                unfold a0 Iv48.clampNonneg
                rw [ite_eq_right (by rw [hsubF]; decide), nk48_bad_isValid]
              unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt at hsq'
              rw [show (trIv48 a0).isValid = false from hclV] at hsq'; simp at hsq'
            have htc := nk48_mul_no_bad h2qV hcxV ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            have hcxB := nk48_isValid_bounds hcxV
            have h2qB := nk48_isValid_bounds h2qV
            have htc_lo : -11 * 2 ^ 48 ≤ (Iv48.mul p48.twoQ cx).lo.toInt := by
              have h2q0' : (0 : Int64) ≤ p48.twoQ.lo := Int64.le_iff_toInt_le.mpr h2q0
              have hc1 : -(2 ^ 48 : Int) ≤ cx.lo.toInt := by have := hscU.2.2.1; norm_num at this ⊢; linarith
              have hno_lo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow
                (a := if (0 : Int64) ≤ cx.lo then p48.twoQ.lo else p48.twoQ.hi) (b := cx.lo)
                (by by_cases h : (0 : Int64) ≤ cx.lo <;> simp [h] <;> omega) ⟨by omega, by omega⟩
              have hno_hi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow
                (a := if (0 : Int64) ≤ cx.hi then p48.twoQ.hi else p48.twoQ.lo) (b := cx.hi)
                (by by_cases h : (0 : Int64) ≤ cx.hi <;> simp [h] <;> omega) ⟨by omega, by omega⟩
              have hfl := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec
                (a := if (0 : Int64) ≤ cx.lo then p48.twoQ.lo else p48.twoQ.hi) (b := cx.lo)
                (by by_cases h : (0 : Int64) ≤ cx.lo <;> simp [h] <;> omega) ⟨by omega, by omega⟩ hno_lo
              have hce := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec
                (a := if (0 : Int64) ≤ cx.hi then p48.twoQ.hi else p48.twoQ.lo) (b := cx.hi)
                (by by_cases h : (0 : Int64) ≤ cx.hi <;> simp [h] <;> omega) ⟨by omega, by omega⟩ hno_hi
              rw [NEG_LIM48_toInt_eq, LIM48_toInt_eq] at hfl hce
              have hlo_ge : -11 * 2 ^ 48 ≤ (mul48Floor (if (0 : Int64) ≤ cx.lo then p48.twoQ.lo else p48.twoQ.hi) cx.lo).toInt := by
                have hprod : (-10 : Int) * 2 ^ 48 * 2 ^ 48 ≤ (if (0 : Int64) ≤ cx.lo then p48.twoQ.lo else p48.twoQ.hi).toInt * cx.lo.toInt := by
                  by_cases h : (0 : Int64) ≤ cx.lo
                  · simp only [h, ↓reduceIte]; have h0 := Int64.le_iff_toInt_le.mp h; nlinarith
                  · simp only [h, ↓reduceIte]; nlinarith
                have h2_48 : (2 : Int) ^ 48 = 281474976710656 := by norm_num
                nlinarith [hfl.2.2.2, hprod, h2_48]
              have hce_hi : (mul48Ceil (if (0 : Int64) ≤ cx.hi then p48.twoQ.hi else p48.twoQ.lo) cx.hi).toInt ≤ 11 * 2 ^ 48 := by
                have hprod : (if (0 : Int64) ≤ cx.hi then p48.twoQ.hi else p48.twoQ.lo).toInt * cx.hi.toInt ≤ (10 : Int) * 2 ^ 48 * 2 ^ 48 := by
                  by_cases h : (0 : Int64) ≤ cx.hi
                  · simp only [h, ↓reduceIte]; have h0 := Int64.le_iff_toInt_le.mp h; nlinarith
                  · simp only [h, ↓reduceIte]
                    have hlt : cx.hi.toInt < 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h; omega
                    nlinarith
                have h2_48 : (2 : Int) ^ 48 = 281474976710656 := by norm_num
                nlinarith [hce.2.2.2, hprod, h2_48]
              have hlh : (mul48Floor (if (0 : Int64) ≤ cx.lo then p48.twoQ.lo else p48.twoQ.hi) cx.lo).toInt ≤
                  (mul48Ceil (if (0 : Int64) ≤ cx.hi then p48.twoQ.hi else p48.twoQ.lo) cx.hi).toInt := by
                have hprod : (if (0 : Int64) ≤ cx.lo then p48.twoQ.lo else p48.twoQ.hi).toInt * cx.lo.toInt ≤
                    (if (0 : Int64) ≤ cx.hi then p48.twoQ.hi else p48.twoQ.lo).toInt * cx.hi.toInt := by
                  by_cases h1 : (0 : Int64) ≤ cx.lo <;> by_cases h2 : (0 : Int64) ≤ cx.hi <;>
                    simp only [h1, h2, ↓reduceIte]
                  · have hc1 := Int64.le_iff_toInt_le.mp h1; rw [Int64.toInt_zero] at hc1; nlinarith only [h2q0, h2qB.2.1, hcxB.2.1, hc1]
                  · exfalso; exact h2 (Int64.le_iff_toInt_le.mpr (le_trans (Int64.le_iff_toInt_le.mp h1) hcxB.2.1))
                  · have hcl : cx.lo.toInt < 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h1; omega
                    have hch : 0 ≤ cx.hi.toInt := by have := Int64.le_iff_toInt_le.mp h2; rwa [Int64.toInt_zero] at this
                    nlinarith only [h2q0, h2qB.2.1, hcl, hch]
                  · have hch : cx.hi.toInt < 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h2; omega
                    nlinarith only [h2q0, h2qB.2.1, hcxB.2.1, hch]
                nlinarith [hfl.2.2.1, hce.2.2.1, hprod]
              unfold Iv48.mul
              rw [show (!(p48.twoQ.isValid && cx.isValid)) = false by rw [h2qV, hcxV]; rfl,
                  ite_eq_right (by decide), ite_eq_left h2q0']
              dsimp only
              rw [nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]
              have hnof_b : ((mul48Floor (if (0 : Int64) ≤ cx.lo then p48.twoQ.lo else p48.twoQ.hi) cx.lo == OVERFLOW48) ||
                  (mul48Ceil (if (0 : Int64) ≤ cx.hi then p48.twoQ.hi else p48.twoQ.lo) cx.hi == OVERFLOW48)) = false := by
                rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]; exact ⟨hno_lo, hno_hi⟩
              rw [hnof_b, ite_eq_right (by decide)]
              unfold Iv48.mkChecked
              have hmc : (decide (Iv48Core.NEG_LIM48 ≤ mul48Floor (if (0 : Int64) ≤ cx.lo then p48.twoQ.lo else p48.twoQ.hi) cx.lo) &&
                  decide (mul48Floor (if (0 : Int64) ≤ cx.lo then p48.twoQ.lo else p48.twoQ.hi) cx.lo ≤ mul48Ceil (if (0 : Int64) ≤ cx.hi then p48.twoQ.hi else p48.twoQ.lo) cx.hi) &&
                  decide (mul48Ceil (if (0 : Int64) ≤ cx.hi then p48.twoQ.hi else p48.twoQ.lo) cx.hi ≤ Iv48Core.LIM48)) = true := by
                rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
                exact ⟨⟨Int64.le_iff_toInt_le.mpr (by rw [nk48_NEG_LIM48_toInt]; exact hfl.1),
                  Int64.le_iff_toInt_le.mpr hlh⟩,
                  Int64.le_iff_toInt_le.mpr (by rw [nk48_LIM48_toInt]; exact hce.2.1)⟩
              rw [ite_eq_left hmc]
              exact hlo_ge
            have ha0V : a0.isValid = true := by
              unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt at hsq'
              split at hsq'; · cases hsq'
              rename_i hbad; by_cases hv' : a0.isValid = true
              · exact hv'
              · exfalso; have hf : (trIv48 a0).isValid = false := Bool.eq_false_iff.mpr hv'
                exact hbad (by simp only [hf, Bool.not_false, Bool.true_or])
            have hsubV : (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx)).isValid = true := by
              by_cases hv' : (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx)).isValid = true
              · exact hv'
              · exfalso
                have ha0F : a0.isValid = false := by
                  show (Iv48.clampNonneg _).isValid = false
                  unfold Iv48.clampNonneg
                  rw [ite_eq_right hv', nk48_bad_isValid]
                rw [ha0F] at ha0V; cases ha0V
            have hq2V : p48.Q2p1.isValid = true := (nk48_sub_isValid hsubV).1
            have ha0_eq_hi : a0.hi.toInt = max 0 (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx)).hi.toInt := by
              change (Iv48.clampNonneg _).hi.toInt = _
              unfold Iv48.clampNonneg; rw [ite_eq_left hsubV]
              unfold Iv48.mkChecked
              have hssB := nk48_isValid_bounds hsubV
              have h1 := nk48_int64_toInt_max 0 (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx)).lo
              have h2 := nk48_int64_toInt_max 0 (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx)).hi
              rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt, h1, h2, Int64.toInt_zero]; omega)]
              exact h2
            have hsub_hi : (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx)).hi.toInt ≤ 60 * 2 ^ 48 := by
              have hsub_eq : (Iv48.sub p48.Q2p1 (Iv48.mul p48.twoQ cx)).hi.toInt =
                  p48.Q2p1.hi.toInt - (Iv48.mul p48.twoQ cx).lo.toInt := by
                have hsubV' := hsubV
                unfold Iv48.sub at hsubV' ⊢
                rw [hq2V, htc.1, Bool.and_self, ite_eq_left rfl] at hsubV' ⊢
                have htcB := nk48_isValid_bounds htc.1
                have hq2B := nk48_isValid_bounds hq2V
                unfold Iv48.mkChecked at hsubV' ⊢
                by_cases hsum_ok : (decide (Iv48Core.NEG_LIM48 ≤ p48.Q2p1.lo - (Iv48.mul p48.twoQ cx).hi) &&
                    decide (p48.Q2p1.lo - (Iv48.mul p48.twoQ cx).hi ≤ p48.Q2p1.hi - (Iv48.mul p48.twoQ cx).lo) &&
                    decide (p48.Q2p1.hi - (Iv48.mul p48.twoQ cx).lo ≤ Iv48Core.LIM48)) = true
                · rw [ite_eq_left hsum_ok]
                  exact int64_toInt_sub (a := p48.Q2p1.hi) (b := (Iv48.mul p48.twoQ cx).lo) (by omega) (by omega)
                · rw [ite_eq_right hsum_ok, nk48_bad_isValid] at hsubV'; cases hsubV'
              rw [hsub_eq]; omega
            rw [ha0_eq_hi]; omega
          have hlim : LIM48U.toNat = 2305843009213693952 := by decide
          unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt at hsq'
          by_cases hbad_a0 : (!(trIv48 a0).isValid || decide ((trIv48 a0).lo < (0 : Int64))) = true
          · rw [ite_eq_left hbad_a0] at hsq'; cases hsq'
          rw [ite_eq_right hbad_a0] at hsq'
          have ha0V : (trIv48 a0).isValid = true := by
            by_cases hv' : (trIv48 a0).isValid = true
            · exact hv'
            · exfalso; rw [Bool.eq_false_iff.mpr hv'] at hbad_a0; simp at hbad_a0
          have ha0_0 : 0 ≤ (trIv48 a0).lo.toInt := by
            by_contra hlt; push Not at hlt
            have hlt64 : (trIv48 a0).lo < (0 : Int64) := Int64.lt_iff_toInt_lt.mpr (by rw [Int64.toInt_zero]; exact hlt)
            exact hbad_a0 (by rw [decide_eq_true hlt64, Bool.or_true])
          have ha0B := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds ha0V
          have hcheck_pr : ∀ {pr : UInt64 × UInt64} {u : UInt64},
              DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 u = some pr → u.toNat ≤ 60 * 2 ^ 48 →
              pr.2.toNat ≤ 8 * 2 ^ 48 := by
            intro pr u hp hu
            have hps := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp
            have hS48R : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R = 281474976710656 := nk48_S48R_eq
            have hR : (pr.1.toNat : ℝ) / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R + 1 / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R ≤ 8 := by
              have h1 : (pr.1.toNat : ℝ) / 281474976710656 ≤ Real.sqrt ((u.toNat : ℝ) / 281474976710656) := by
                have := hps.2.2.1; rwa [hS48R] at this
              have h2 : Real.sqrt ((u.toNat : ℝ) / 281474976710656) ≤ 79 / 10 := by
                refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
                have huR : (u.toNat : ℝ) ≤ 60 * 2 ^ 48 := by exact_mod_cast hu
                rw [div_le_iff₀ (by norm_num)]
                have hnum : (60 : ℝ) * 2 ^ 48 ≤ (79 / 10) ^ 2 * 281474976710656 := by norm_num
                exact huR.trans hnum
              rw [hS48R]
              have h12 : (pr.1.toNat : ℝ) / 281474976710656 ≤ 79 / 10 := h1.trans h2
              have hsmall : (1 : ℝ) / 281474976710656 ≤ 1 / 10 := by norm_num
              linarith
            rw [hS48R] at hR
            have h1I : pr.1.toNat + 1 ≤ 8 * 2 ^ 48 := by
              rw [← add_div, div_le_iff₀ (by norm_num)] at hR
              have hcast : ((pr.1.toNat + 1 : Nat) : ℝ) ≤ ((8 * 2 ^ 48 : Nat) : ℝ) := by push_cast; linarith
              exact_mod_cast hcast
            have h2I : pr.2.toNat ≤ pr.1.toNat + 1 := (nk48_sqrtPos48_gap hp).2
            omega
          have ha0_hiN : a0.hi.toInt ≤ 16888498602639360 := by norm_num at ha0_hi; exact ha0_hi
          split at hsq'
          · cases hp : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
            | none => rw [hp] at hsq'; cases hsq'
            | some pr =>
              rw [hp] at hsq'; simp only [Option.some.injEq] at hsq'
              have hps := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp
              have hu := int64_toUInt64_toNat ha0_0
              have h1 := uint64_toInt64_toInt (u := pr.1) (by omega)
              have h2 := uint64_toInt64_toInt (u := pr.2) (by omega)
              have hle : pr.1.toNat ≤ pr.2.toNat := by
                exact_mod_cast (div_le_div_iff_of_pos_right S48R_pos).mp (hps.2.2.1.trans hps.2.2.2)
              unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked at hsq'
              rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq, h1, h2]; omega)] at hsq'
              have hloE := congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.lo hsq'
              have hhiE := congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hi hsq'
              dsimp [trIv48] at hloE hhiE
              rw [← hloE, ← hhiE, h1, h2]
              have hlo_le_hi : a0.lo.toInt ≤ a0.hi.toInt := ha0B.2.1
              have hlo_nn : 0 ≤ a0.lo.toInt := ha0_0
              have hu_le : a0.lo.toUInt64.toNat ≤ 60 * 2 ^ 48 := by
                dsimp [trIv48] at hu ha0_hiN ⊢; omega
              exact ⟨Int.natCast_nonneg _, by exact_mod_cast hcheck_pr hp hu_le⟩
          · cases hp1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
            | none => rw [hp1] at hsq'; cases hsq'
            | some pr1 =>
              rw [hp1] at hsq'
              cases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
              | none => rw [hp2] at hsq'; cases hsq'
              | some pr2 =>
                rw [hp2] at hsq'; simp only [Option.some.injEq] at hsq'
                have hps1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp1
                have hps2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp2
                have hu1 := int64_toUInt64_toNat ha0_0
                have hu2 := int64_toUInt64_toNat (ha0_0.trans ha0B.2.1)
                have h1 := uint64_toInt64_toInt (u := pr1.1) (by omega)
                have h2 := uint64_toInt64_toInt (u := pr2.2) (by omega)
                have hlo_le_hi : a0.lo.toInt ≤ a0.hi.toInt := ha0B.2.1
                have hlo_nn : 0 ≤ a0.lo.toInt := ha0_0
                have hsq_le : Real.sqrt (((trIv48 a0).lo.toUInt64.toNat : ℝ) / S48R) ≤ Real.sqrt (((trIv48 a0).hi.toUInt64.toNat : ℝ) / S48R) := by
                  apply Real.sqrt_le_sqrt; refine div_le_div_of_nonneg_right ?_ S48R_pos.le
                  exact_mod_cast (by dsimp [trIv48] at hu1 hu2 ⊢; omega : (trIv48 a0).lo.toUInt64.toNat ≤ (trIv48 a0).hi.toUInt64.toNat)
                have hle : pr1.1.toNat ≤ pr2.2.toNat := by
                  exact_mod_cast (div_le_div_iff_of_pos_right S48R_pos).mp (hps1.2.2.1.trans (hsq_le.trans hps2.2.2.2))
                unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked at hsq'
                rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq, h1, h2]; omega)] at hsq'
                have hloE := congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.lo hsq'
                have hhiE := congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hi hsq'
                dsimp [trIv48] at hloE hhiE
                rw [← hloE, ← hhiE, h1, h2]
                have hu2_le : a0.hi.toUInt64.toNat ≤ 60 * 2 ^ 48 := by
                  dsimp [trIv48] at hu2 ha0_hiN ⊢; omega
                exact ⟨Int.natCast_nonneg _, by exact_mod_cast hcheck_pr hp2 hu2_le⟩
        · cases he

theorem nk48_rIv_lo_ge_2pow41 {r2 rIv : Iv48Core.Iv48}
    (hr2_pos : (0 : Int64) < r2.lo)
    (hinv2 : (Iv48.inv r2).isSome = true)
    (hrIv_src : (∃ ell, Iv48.sqrt (Iv48.quarter r2) = some ell ∧ rIv = Iv48.scale2 ell) ∨
      Iv48.sqrt r2 = some rIv) :
    2 ^ 41 ≤ rIv.lo.toInt := by
  have hr2V : r2.isValid = true := by
    cases hi : Iv48.inv r2 with
    | none => rw [hi] at hinv2; cases hinv2
    | some _ => exact nk48_inv_arg_isValid hi
  have hr2_gt35 : 2 ^ 35 < r2.lo.toInt := by
    cases hi : Iv48.inv r2 with
    | none => rw [hi] at hinv2; cases hinv2
    | some r =>
      have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv (trIv48 r2) = some (trIv48 r) := by rw [← trIv48_inv, hi]; rfl
      unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv at h'
      have hv' : (trIv48 r2).isValid = true := by rw [← trIv48_isValid]; exact hr2V
      simp only [hv', Bool.not_true, Bool.false_eq_true, ↓reduceIte, show (0 : Int64) < (trIv48 r2).lo from hr2_pos] at h'
      cases hH : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (trIv48 r2).hi.toUInt64 with
      | none => rw [hH] at h'; cases h'
      | some _ =>
        rw [hH] at h'
        cases hL : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (trIv48 r2).lo.toUInt64 with
        | none => rw [hL] at h'; cases h'
        | some _ =>
          unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 at hL
          have hu := int64_toUInt64_toNat (x := r2.lo) (by have := Int64.lt_iff_toInt_lt.mp hr2_pos; rw [Int64.toInt_zero] at this; exact this.le)
          by_contra hle; push Not at hle
          have h1 : (trIv48 r2).lo.toUInt64 ≤ ((1 : UInt64) <<< (35 : UInt64)) := by
            refine UInt64.le_iff_toNat_le.mpr ?_; change r2.lo.toUInt64.toNat ≤ _; rw [show ((1 : UInt64) <<< (35 : UInt64)).toNat = 2 ^ 35 by decide]; omega
          rw [ite_eq_left (by rw [decide_eq_true h1]; rfl)] at hL; cases hL
  have hsqrt_lo_ge : ∀ {a s : Iv48Core.Iv48} {k : Nat},
      (2 ^ (2 * k + 1) : Int) ≤ a.lo.toInt → a.isValid = true → k ≤ 20 →
      Iv48.sqrt a = some s → (2 ^ (24 + k) : Int) ≤ s.lo.toInt := by
    intro a s k ha0 haV hk hsq
    have hsq' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt (trIv48 a) = some (trIv48 s) := by rw [← trIv48_sqrt, hsq]; rfl
    have haB := nk48_isValid_bounds haV
    have ha0_nn : 0 ≤ a.lo.toInt := le_trans (by positivity) ha0
    have hu1 := int64_toUInt64_toNat (x := a.lo) ha0_nn
    have hu2 := int64_toUInt64_toNat (x := a.hi) (ha0_nn.trans haB.2.1)
    have hlim : LIM48U.toNat = 2305843009213693952 := by decide
    have hpr_ge : ∀ {pr : UInt64 × UInt64} {u : UInt64},
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 u = some pr → 2 ^ (2 * k + 1) ≤ u.toNat → 2 ^ (24 + k) ≤ pr.1.toNat := by
      intro pr u hp hu
      have hps := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp
      have h2 := hps.2.2.2
      have hsq_ge : ((2 : ℝ) ^ (24 + k)) / S48R + 1 / S48R ≤ Real.sqrt ((u.toNat : ℝ) / S48R) := by
        apply Real.le_sqrt_of_sq_le; rw [nk48_S48R_eq]
        have huR : (2 : ℝ) ^ (2 * k + 1) ≤ (u.toNat : ℝ) := by exact_mod_cast hu
        have h1 : ((2 : ℝ) ^ (24 + k) / 281474976710656 + 1 / 281474976710656) ^ 2 ≤ (2 : ℝ) ^ (2 * k + 1) / 281474976710656 := by
          have hk3 : (3 : ℝ) ≤ (2 : ℝ) ^ (24 + k) := by
            have h24 : (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ (24 + k) := pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at h24; linarith
          have hpow : ((2 : ℝ) ^ (24 + k)) ^ 2 = (2 : ℝ) ^ (2 * k + 1) * 281474976710656 / 2 := by
            rw [← pow_mul, show (24 + k) * 2 = 47 + (2 * k + 1) by omega, pow_add]; norm_num; ring
          have hsq1 : (((2 : ℝ) ^ (24 + k) + 1) / 281474976710656) ^ 2 ≤ ((2 : ℝ) ^ (24 + k) * (1414 / 1000 : ℝ) / 281474976710656) ^ 2 := by
            apply sq_le_sq' <;> linarith
          rw [← add_div]; refine hsq1.trans ?_
          rw [div_pow, mul_pow, hpow]
          have hp2k : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by positivity
          have hmul : (2 : ℝ) ^ (2 * k + 1) * 281474976710656 / 2 * (1414 / 1000 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * k + 1) * 281474976710656 := by
            nlinarith
          have : (2 : ℝ) ^ (2 * k + 1) * 281474976710656 / 2 * (1414 / 1000 : ℝ) ^ 2 / 281474976710656 ^ 2 ≤ (2 : ℝ) ^ (2 * k + 1) * 281474976710656 / 281474976710656 ^ 2 :=
            div_le_div_of_nonneg_right hmul (by positivity)
          have heq : (2 : ℝ) ^ (2 * k + 1) * 281474976710656 / 281474976710656 ^ 2 = (2 : ℝ) ^ (2 * k + 1) / 281474976710656 := by ring
          linarith
        exact h1.trans (div_le_div_of_nonneg_right huR (by norm_num))
      have hpr2 : ((2 ^ (24 + k) : Nat) : ℝ) + 1 ≤ (pr.2.toNat : ℝ) := by
        have : (((2 ^ (24 + k) : Nat) : ℝ) + 1) / S48R ≤ (pr.2.toNat : ℝ) / S48R := by rw [add_div]; push_cast at hsq_ge ⊢; exact hsq_ge.trans h2
        exact (div_le_div_iff_of_pos_right S48R_pos).mp this
      have hpr2_n : 2 ^ (24 + k) + 1 ≤ pr.2.toNat := by exact_mod_cast hpr2
      have h12 := (nk48_sqrtPos48_gap hp).2; omega
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt at hsq'
    have hbadF : (!(trIv48 a).isValid || decide ((trIv48 a).lo < (0 : Int64))) = false := by
      have hv' : (trIv48 a).isValid = true := by rw [← trIv48_isValid]; exact haV
      have hnn : ¬((trIv48 a).lo < (0 : Int64)) := fun h => by
        have := Int64.lt_iff_toInt_lt.mp h; rw [Int64.toInt_zero] at this; dsimp [trIv48] at this
        have : (0 : Int) ≤ 2 ^ (2 * k + 1) := by positivity
        omega
      simp [hv', hnn]
    simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hsq'
    split at hsq'
    · cases hp : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
      | none => rw [hp] at hsq'; cases hsq'
      | some pr =>
        rw [hp] at hsq'; simp only [Option.some.injEq] at hsq'
        have hps := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp
        have h1 := uint64_toInt64_toInt (u := pr.1) (by omega)
        have h2 := uint64_toInt64_toInt (u := pr.2) (by omega)
        have hle := (nk48_sqrtPos48_gap hp).1
        unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked at hsq'
        rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq, h1, h2]; omega)] at hsq'
        have hloE := congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.lo hsq'; dsimp [trIv48] at hloE
        rw [← hloE, h1]
        have hlt : a.lo.toInt ≤ (a.lo.toUInt64.toNat : Int) := by omega
        have hgeN : 2 ^ (2 * k + 1) ≤ a.lo.toUInt64.toNat := by
          have : ((2 ^ (2 * k + 1) : Nat) : Int) ≤ (a.lo.toUInt64.toNat : Int) := by push_cast; exact ha0.trans hlt
          exact Int.ofNat_le.mp this
        exact_mod_cast hpr_ge hp (by dsimp [trIv48]; exact hgeN)
    · cases hp1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
      | none => rw [hp1] at hsq'; cases hsq'
      | some pr1 =>
        rw [hp1] at hsq'
        cases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
        | none => rw [hp2] at hsq'; cases hsq'
        | some pr2 =>
          rw [hp2] at hsq'; simp only [Option.some.injEq] at hsq'
          have hps1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp1
          have hps2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp2
          have h1 := uint64_toInt64_toInt (u := pr1.1) (by omega)
          have h2 := uint64_toInt64_toInt (u := pr2.2) (by omega)
          have hsq_le : Real.sqrt (((trIv48 a).lo.toUInt64.toNat : ℝ) / S48R) ≤ Real.sqrt (((trIv48 a).hi.toUInt64.toNat : ℝ) / S48R) := by
            apply Real.sqrt_le_sqrt; refine div_le_div_of_nonneg_right ?_ S48R_pos.le
            have h1' : (a.lo.toUInt64.toNat : ℝ) = (a.lo.toInt : ℝ) := by exact_mod_cast hu1
            have h2' : (a.hi.toUInt64.toNat : ℝ) = (a.hi.toInt : ℝ) := by exact_mod_cast hu2
            dsimp [trIv48]; rw [h1', h2']; exact_mod_cast haB.2.1
          have hle : pr1.1.toNat ≤ pr2.2.toNat := by
            exact_mod_cast (div_le_div_iff_of_pos_right S48R_pos).mp (hps1.2.2.1.trans (hsq_le.trans hps2.2.2.2))
          unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked at hsq'
          rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq, h1, h2]; omega)] at hsq'
          have hloE := congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.lo hsq'; dsimp [trIv48] at hloE
          rw [← hloE, h1]
          have hlt : a.lo.toInt ≤ (a.lo.toUInt64.toNat : Int) := by omega
          have hgeN : 2 ^ (2 * k + 1) ≤ a.lo.toUInt64.toNat := by
            have : ((2 ^ (2 * k + 1) : Nat) : Int) ≤ (a.lo.toUInt64.toNat : Int) := by push_cast; exact ha0.trans hlt
            exact Int.ofNat_le.mp this
          exact_mod_cast hpr_ge hp1 (by dsimp [trIv48]; exact hgeN)
  rcases hrIv_src with ⟨ell, hsq, rfl⟩ | hsq
  · have hqV : (Iv48.quarter r2).isValid = true := by
      have hsq' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt (trIv48 (Iv48.quarter r2)) = some (trIv48 ell) := by rw [← trIv48_sqrt, hsq]; rfl
      unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt at hsq'
      split at hsq'; · cases hsq'
      rename_i hbad; by_cases hv' : (Iv48.quarter r2).isValid = true
      · exact hv'
      · exfalso; have hf : (trIv48 (Iv48.quarter r2)).isValid = false := Bool.eq_false_iff.mpr hv'
        exact hbad (by simp only [hf, Bool.not_false, Bool.true_or])
    have hq_lo_hi : 2 ^ 33 ≤ (Iv48.quarter r2).lo.toInt ∧
        (Iv48.quarter r2).hi.toInt ≤ 2 ^ 60 := by
      have hr2B := nk48_isValid_bounds hr2V
      have h62 : (2 : Int) ^ 62 = 4611686018427387904 := by norm_num
      have hfd := fdivPos64_spec (a := r2.lo) (d := (4 : UInt64)) (by rw [h62]; omega) (by decide)
      have hcd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64_spec (a := r2.hi) (d := (4 : UInt64)) (by rw [h62]; omega) (by decide)
      have h4 : ((4 : UInt64).toNat : Int) = 4 := rfl; rw [h4] at hfd hcd
      have hq_eq : Iv48.quarter r2 =
          ⟨Iv48Core.fdivPos64 r2.lo 4, Iv48Core.cdivPos64 r2.hi 4⟩ := by
        unfold Iv48.quarter Iv48.divPosU64
        rw [ite_eq_left (by rw [hr2V]; decide)]
      rw [hq_eq]; dsimp only; rw [nk48_fdivPos64_eq, nk48_cdivPos64_eq]; omega
    have hell_lo : 2 ^ 40 ≤ ell.lo.toInt := hsqrt_lo_ge (k := 16) (by norm_num; linarith [hq_lo_hi.1]) hqV (by omega) hsq
    have hellV := nk48_sqrt_isValid hsq
    have hellB := nk48_isValid_bounds hellV
    have hell_hi_le : ell.hi.toInt ≤ 2 ^ 59 := by
      have hsq' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt (trIv48 (Iv48.quarter r2)) = some (trIv48 ell) := by rw [← trIv48_sqrt, hsq]; rfl
      have hpr_hi : ∀ {pr : UInt64 × UInt64} {u : UInt64},
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 u = some pr → u.toNat ≤ 2 ^ 60 → pr.2.toNat ≤ 2 ^ 59 := by
        intro pr u hp hu
        have hps := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp
        have h1R : (pr.1.toNat : ℝ) / S48R ≤ 1024 := by
          refine hps.2.2.1.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
          have hS : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R = 281474976710656 := nk48_S48R_eq; rw [hS]
          have huR : (u.toNat : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hu
          rw [div_le_iff₀ (by norm_num)]; linarith
        have h1N : pr.1.toNat ≤ 1024 * 2 ^ 48 := by
          rw [nk48_S48R_eq, div_le_iff₀ (by norm_num)] at h1R
          exact_mod_cast (by linarith : (pr.1.toNat : ℝ) ≤ 1024 * 2 ^ 48)
        have hgap := (nk48_sqrtPos48_gap hp).2
        norm_num at h1N ⊢; omega
      have hlim : LIM48U.toNat = 2305843009213693952 := by decide
      have hqB := nk48_isValid_bounds hqV
      have hpos33 : (0 : Int) ≤ 2 ^ 33 := by norm_num
      have hu1 := int64_toUInt64_toNat (x := (Iv48.quarter r2).lo) (by omega)
      have hu2 := int64_toUInt64_toNat (x := (Iv48.quarter r2).hi) (by omega)
      unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt at hsq'
      have hbadF : (!(trIv48 (Iv48.quarter r2)).isValid || decide ((trIv48 (Iv48.quarter r2)).lo < (0 : Int64))) = false := by
        have hnn : ¬((trIv48 (Iv48.quarter r2)).lo < (0 : Int64)) := fun h => by
          have := Int64.lt_iff_toInt_lt.mp h; rw [Int64.toInt_zero] at this; dsimp [trIv48] at this
          omega
        have hqv' : (trIv48 (Iv48.quarter r2)).isValid = true := by rw [← trIv48_isValid]; exact hqV
        rw [hqv', decide_eq_false hnn]; rfl
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hsq'
      split at hsq'
      · cases hp : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
        | none => rw [hp] at hsq'; cases hsq'
        | some pr =>
          rw [hp] at hsq'; simp only [Option.some.injEq] at hsq'
          have hps := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp
          have h1 := uint64_toInt64_toInt (u := pr.1) (by omega)
          have h2 := uint64_toInt64_toInt (u := pr.2) (by omega)
          have hle := (nk48_sqrtPos48_gap hp).1
          unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked at hsq'
          rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq, h1, h2]; omega)] at hsq'
          have hhiE := congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hi hsq'; dsimp [trIv48] at hhiE
          rw [← hhiE, h2]; exact_mod_cast hpr_hi hp (by dsimp [trIv48]; omega)
      · cases hp1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
        | none => rw [hp1] at hsq'; cases hsq'
        | some pr1 =>
          rw [hp1] at hsq'
          cases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 _ with
          | none => rw [hp2] at hsq'; cases hsq'
          | some pr2 =>
            rw [hp2] at hsq'; simp only [Option.some.injEq] at hsq'
            have hps1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp1
            have hps2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48_sound hp2
            have h1 := uint64_toInt64_toInt (u := pr1.1) (by omega)
            have h2 := uint64_toInt64_toInt (u := pr2.2) (by omega)
            have hsq_le : Real.sqrt (((trIv48 (Iv48.quarter r2)).lo.toUInt64.toNat : ℝ) / S48R) ≤ Real.sqrt (((trIv48 (Iv48.quarter r2)).hi.toUInt64.toNat : ℝ) / S48R) := by
              apply Real.sqrt_le_sqrt; refine div_le_div_of_nonneg_right ?_ S48R_pos.le
              have hu1' : ((trIv48 (Iv48.quarter r2)).lo.toUInt64.toNat : ℝ) = ((Iv48.quarter r2).lo.toInt : ℝ) := by exact_mod_cast hu1
              have hu2' : ((trIv48 (Iv48.quarter r2)).hi.toUInt64.toNat : ℝ) = ((Iv48.quarter r2).hi.toInt : ℝ) := by exact_mod_cast hu2
              rw [hu1', hu2']; exact_mod_cast hqB.2.1
            have hle : pr1.1.toNat ≤ pr2.2.toNat := by
              exact_mod_cast (div_le_div_iff_of_pos_right S48R_pos).mp (hps1.2.2.1.trans (hsq_le.trans hps2.2.2.2))
            unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked at hsq'
            rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, NEG_LIM48_toInt_eq, LIM48_toInt_eq, h1, h2]; omega)] at hsq'
            have hhiE := congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hi hsq'; dsimp [trIv48] at hhiE
            rw [← hhiE, h2]; exact_mod_cast hpr_hi hp2 (by dsimp [trIv48]; omega)
    have h2l := int64_toInt_add (a := ell.lo) (b := ell.lo) (by omega) (by omega)
    have h2h := int64_toInt_add (a := ell.hi) (b := ell.hi) (by omega) (by omega)
    have h2_eq : Iv48.scale2 ell = ⟨ell.lo + ell.lo, ell.hi + ell.hi⟩ := by
      unfold Iv48.scale2 Iv48.mkChecked
      rw [ite_eq_left hellV]
      rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt, h2l, h2h]; omega)]
    rw [h2_eq]; dsimp only; omega
  · exact hsqrt_lo_ge (k := 17) (by omega) hr2V (by omega) hsq

theorem nk48_evalBoundaryAnchor48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {branch : Nat} {ax ay : Int64} {dIv v r2 : Iv48Core.Iv48} {d : ℝ}
    (hx0 : 0 ≤ ax.toInt) (hx1 : ax.toInt ≤ Iv48Core.piLo48.toInt)
    (hy0 : 0 ≤ ay.toInt) (hy1 : ay.toInt ≤ Iv48Core.piLo48.toInt)
    (hd : nk48Encloses dIv d) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (he : Iv48Core.evalBoundaryAnchor48 p48 branch ax ay dIv = some (v, r2)) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let xi := (ax.toInt : ℝ) / S48R; let xj := (ay.toInt : ℝ) / S48R
    v.isValid = true ∧ r2.isValid = true ∧
    0 < chordSq (sOfX Q xi) (sOfX Q xj) d ∧
    nk48Contains r2 (chordSq (sOfX Q xi) (sOfX Q xj) d) ∧
    nk48Contains v (boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d
      (geomEtaI (sOfX Q xi) (sOfX Q xj) d)) := by
  unfold Iv48Core.evalBoundaryAnchor48 at he
  cases hi : Iv48Core.evalSBetaPt48 p48 ax with
  | none => rw [hi] at he; cases he
  | some pti =>
    rw [hi] at he
    cases hj : Iv48Core.evalSBetaPt48 p48 ay with
    | none => rw [hj] at he; cases he
    | some ptj =>
      rw [hj] at he
      have hsi := nk48_evalSBetaPt48_sound hpV hx0 hx1 hi
      have hsj := nk48_evalSBetaPt48_sound hpV hy0 hy1 hj
      exact nk48_evalBoundaryAnchorPts48_sound hpV hsi.2.2.1 hsj.2.2.1 hsi.2.2.2.1 hsj.2.2.2.1 hd hd0 hd1 he

theorem nk48_diagEtaClamp48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bx by_ cl : Iv48Core.Iv48} {sLo zHi : Int64}
    (hcl : Iv48Core.diagEtaClamp48 p48 bx by_ sLo zHi = some cl)
    {xi xj d : ℝ} (hxi : nk48Contains bx xi) (hxj : nk48Contains by_ xj)
    (hd0 : 0 ≤ d) (hdHi : d ≤ (zHi.toInt : ℝ) / S48R)
    (hsLo : (sLo.toInt : ℝ) / S48R ≤ sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
    (henf : sp.enforceLo = true → |betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi -
      betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj| ≤ d)
    (hr2 : 0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) :
    nk48Encloses cl (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hSpos := S48R_pos
  unfold Iv48Core.diagEtaClamp48 at hcl
  by_cases hgate : (p48.enforceLo && decide ((0 : Int64) < zHi) && decide (zHi < Iv48Core.piLo48) && decide ((0 : Int64) < sLo)) = true
  · simp only [hgate, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
    rcases hgate with ⟨⟨⟨henfP, hzpos⟩, hzpi⟩, hspos⟩
    have hz_lt_pi : (zHi.toInt : ℝ) / S48R < Real.pi :=
      (div_lt_div_of_pos_right (by exact_mod_cast Int64.lt_iff_toInt_lt.mp hzpi) hSpos).trans bnd_piLo48_lt_pi
    cases hbh : Iv48Core.evalSBetaIv48 p48 (Iv48.hull bx by_) with
    | none => rw [hbh] at hcl; cases hcl
    | some bh =>
      rw [hbh] at hcl; dsimp only at hcl
      have ⟨hhLo0, hhHi1, _, hhV, _, _, _, _, hbh_all⟩ := nk48_evalSBetaIv48_sound hpV hbh
      by_cases hdb : (0 : Int64) < bh.dbdx.lo
      · simp only [hdb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcl
        by_cases hsc : Iv48.sincLo zHi ≤ (0 : Int64)
        · rw [ite_eq_left hsc] at hcl; cases hcl
        · rw [ite_eq_right hsc] at hcl
          rcases hscEq : Iv48.sinCosPt (Iv48Core.cdivPos64 zHi 2) with ⟨sh, ch⟩
          have hscC := nk48_sinCosPt (Iv48Core.cdivPos64 zHi 2)
          rw [hscEq] at hcl hscC; dsimp only at hcl hscC
          by_cases hch : (0 : Int64) < ch.lo
          · simp only [hch, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcl
            cases hk1 : Iv48.div ⟨bh.dsdx.hi, bh.dsdx.hi⟩ _ with
            | none => rw [hk1] at hcl; cases hcl
            | some k1 =>
              cases hk2 : Iv48.div sh ch with
              | none => rw [hk1, hk2] at hcl; cases hcl
              | some k2 =>
                rw [hk1, hk2] at hcl; dsimp only at hcl
                split at hcl; · cases hcl
                rename_i hkSumV
                simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not] at hkSumV
                simp only [Option.some.injEq] at hcl; subst hcl
                have hbxV : bx.isValid = true := by
                  unfold Iv48.hull at hhV
                  split at hhV; · exact (Bool.and_eq_true_iff.mp ‹_›).1
                  · rw [nk48_bad_isValid] at hhV; cases hhV
                have hbyV : by_.isValid = true := by
                  unfold Iv48.hull at hhV
                  split at hhV; · exact (Bool.and_eq_true_iff.mp ‹_›).2
                  · rw [nk48_bad_isValid] at hhV; cases hhV
                set hLo : ℝ := ((Iv48.hull bx by_).lo.toInt : ℝ) / S48R
                set hHi : ℝ := ((Iv48.hull bx by_).hi.toInt : ℝ) / S48R
                have hxi_h : xi ∈ Set.Icc hLo hHi := nk48_hull_left (nk48_encloses_of_contains hxi) hhV
                have hxj_h : xj ∈ Set.Icc hLo hHi := nk48_hull_right (nk48_encloses_of_contains hxj) hhV
                have hhLoR : 0 ≤ hLo := div_nonneg (by exact_mod_cast hhLo0) hSpos.le
                have hhHiR : hHi ≤ Real.pi := (div_le_div_of_nonneg_right (by exact_mod_cast hhHi1) hSpos.le).trans bnd_piLo48_lt_pi.le
                have hdbV : bh.dbdx.isValid = true :=
                  (nk48_mul_isValid (nk48_mul_isValid (nk48_div_arg_isValid hk1).2).1).1
                have hdsV : bh.dsdx.isValid = true := by
                  unfold Iv48Core.evalSBetaIv48 at hbh
                  split at hbh; · cases hbh
                  split at hbh
                  · cases hp : Iv48Core.evalSBetaPt48 _ _ with
                    | none => rw [hp] at hbh; cases hbh
                    | some _ =>
                      rw [hp] at hbh; dsimp only at hbh
                      cases hd1 : Iv48.div _ _ with
                      | none => rw [hd1] at hbh; cases hbh
                      | some d1 =>
                        rw [hd1] at hbh; cases hd2 : Iv48.div _ _ with
                        | none => rw [hd2] at hbh; cases hbh
                        | some _ => rw [hd2] at hbh; simp only [Option.some.injEq] at hbh; rw [← hbh]; exact nk48_div_isValid hd1
                  · cases hpa : Iv48Core.evalSBetaPt48 _ _ with
                    | none => rw [hpa] at hbh; cases hbh
                    | some _ =>
                      rw [hpa] at hbh; cases hpb : Iv48Core.evalSBetaPt48 _ _ with
                      | none => rw [hpb] at hbh; cases hbh
                      | some _ =>
                        rw [hpb] at hbh; dsimp only at hbh
                        cases hd1 : Iv48.div _ _ with
                        | none => rw [hd1] at hbh; cases hbh
                        | some d1 =>
                          rw [hd1] at hbh; cases hd2 : Iv48.div _ _ with
                          | none => rw [hd2] at hbh; cases hbh
                          | some _ => rw [hd2] at hbh; simp only [Option.some.injEq] at hbh; rw [← hbh]; exact nk48_div_isValid hd1
                have hdb_pos : 0 < (bh.dbdx.lo.toInt : ℝ) / S48R := nk48_int64_toReal_pos hdb
                have hcl_r := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.diag_eta_clamp_sound hpV.hQ hhLoR hhHiR hxi_h hxj_h hd0 (hdHi.trans_lt hz_lt_pi)
                  (henf (hpV.hEnf ▸ henfP)) hr2 hdb_pos
                  (fun t ht => (nk48_contains_of_valid (hbh_all ht).2.2.1 hdsV).2)
                  (fun t ht => (nk48_contains_of_valid (hbh_all ht).2.2.2 hdbV).1)
                have hsc_pos : 0 < ((Iv48.sincLo zHi).toInt : ℝ) / S48R :=
                  nk48_int64_toReal_pos (Int64.lt_iff_toInt_lt.mpr (by
                    by_contra hle; exact hsc (Int64.le_iff_toInt_le.mpr (by omega))))
                have hsLo_pos : 0 < (sLo.toInt : ℝ) / S48R := nk48_int64_toReal_pos hspos
                have hsc_le := nk48_sincLo hd0 (hdHi.trans_lt hz_lt_pi).le hdHi
                have hden_le : (bh.dbdx.lo.toInt : ℝ) / S48R * ((sLo.toInt : ℝ) / S48R) * ((Iv48.sincLo zHi).toInt : ℝ) / S48R ≤
                    (bh.dbdx.lo.toInt : ℝ) / S48R * sOfX Q xj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d := by
                  have : (bh.dbdx.lo.toInt : ℝ) / S48R * ((sLo.toInt : ℝ) / S48R) * (((Iv48.sincLo zHi).toInt : ℝ) / S48R) =
                      (bh.dbdx.lo.toInt : ℝ) / S48R * ((sLo.toInt : ℝ) / S48R) * ((Iv48.sincLo zHi).toInt : ℝ) / S48R := by ring
                  rw [← this]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hsLo hdb_pos.le) hsc_le hsc_pos.le (mul_nonneg hdb_pos.le (sOfX_pos hpV.hQ).le)
                have hdb_e : nk48Encloses bh.dbdx ((bh.dbdx.lo.toInt : ℝ) / S48R) :=
                  nk48_encloses_of_contains ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast (nk48_isValid_bounds hdbV).2.1) hSpos.le⟩
                have hk1_m := nk48_div (nk48_encloses_of_contains (nk48_point bh.dsdx.hi))
                  (nk48_mul (nk48_mul hdb_e (nk48_encloses_of_contains (nk48_point sLo))) (nk48_encloses_of_contains (nk48_point (Iv48.sincLo zHi)))) hk1
                have hs'Hi_nn : 0 ≤ (bh.dsdx.hi.toInt : ℝ) / S48R := by
                  have h0 := div_nonneg (mul_nonneg (by linarith [hpV.hQ] : 0 ≤ Q) (Real.sin_nonneg_of_nonneg_of_le_pi (hhLoR.trans hxi_h.1) (hxi_h.2.trans hhHiR))) (sOfX_pos (x := xi) hpV.hQ).le
                  have hds_c : nk48Contains bh.dsdx (Q * Real.sin xi / sOfX Q xi) := (hbh_all hxi_h).2.2.1 hdsV
                  exact h0.trans hds_c.2
                have hden_pos : 0 < (bh.dbdx.lo.toInt : ℝ) / S48R * sOfX Q xj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d :=
                  mul_pos (mul_pos hdb_pos (sOfX_pos (x := xj) hpV.hQ)) (hsc_pos.trans_le hsc_le)
                have hk1_hi : (bh.dsdx.hi.toInt : ℝ) / S48R / ((bh.dbdx.lo.toInt : ℝ) / S48R * sOfX Q xj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d) ≤
                    (k1.hi.toInt : ℝ) / S48R := by
                  have hden_eq : (bh.dbdx.lo.toInt : ℝ) / S48R * ((sLo.toInt : ℝ) / S48R) * ((Iv48.sincLo zHi).toInt : ℝ) / S48R =
                      (bh.dbdx.lo.toInt : ℝ) / S48R * ((sLo.toInt : ℝ) / S48R) * (((Iv48.sincLo zHi).toInt : ℝ) / S48R) := by ring
                  have hden_pos0 : 0 < (bh.dbdx.lo.toInt : ℝ) / S48R * ((sLo.toInt : ℝ) / S48R) * ((Iv48.sincLo zHi).toInt : ℝ) / S48R := by
                    rw [hden_eq]; exact mul_pos (mul_pos hdb_pos hsLo_pos) hsc_pos
                  refine (div_le_div_of_nonneg_left hs'Hi_nn hden_pos0 hden_le).trans ?_
                  rw [hden_eq]
                  exact (nk48_contains_of_valid (nk48_encloses_of_mem hk1_m.1) (nk48_div_isValid hk1)).2
                have hd2_le : d / 2 ≤ ((Iv48Core.cdivPos64 zHi 2).toInt : ℝ) / S48R := by
                  rw [nk48_cdivPos64_eq]
                  have hzlt := Int64.lt_iff_toInt_lt.mp hzpi; rw [nk48_piLo48_toInt] at hzlt
                  have hzgt := Int64.lt_iff_toInt_lt.mp hzpos; rw [Int64.toInt_zero] at hzgt
                  have h62 : (2 : Int) ^ 62 = 4611686018427387904 := by norm_num
                  have hcd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64_spec (a := zHi) (d := (2 : UInt64)) (by rw [h62]; omega) (by decide)
                  have h2 : ((2 : UInt64).toNat : Int) = 2 := rfl; rw [h2] at hcd
                  have hzR : (zHi.toInt : ℝ) ≤ 2 * ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 zHi 2).toInt : ℝ) := by exact_mod_cast (by linarith : zHi.toInt ≤ 2 * _)
                  have hdiv := div_le_div_of_nonneg_right hzR hSpos.le
                  rw [mul_div_assoc] at hdiv; linarith
                have hcz_pos : 0 < Real.cos (((Iv48Core.cdivPos64 zHi 2).toInt : ℝ) / S48R) :=
                  (nk48_int64_toReal_pos hch).trans_le ((nk48_contains_of_valid (nk48_encloses_of_mem hscC.2) hscC.2.1).1)
                have hcz_lt : ((Iv48Core.cdivPos64 zHi 2).toInt : ℝ) / S48R < Real.pi / 2 := by
                  have hle_pi : ((Iv48Core.cdivPos64 zHi 2).toInt : ℝ) / S48R ≤ Real.pi := by
                    rw [nk48_cdivPos64_eq]
                    have hzlt := Int64.lt_iff_toInt_lt.mp hzpi; rw [nk48_piLo48_toInt] at hzlt
                    have hzgt := Int64.lt_iff_toInt_lt.mp hzpos; rw [Int64.toInt_zero] at hzgt
                    have h62 : (2 : Int) ^ 62 = 4611686018427387904 := by norm_num
                    have hcd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64_spec (a := zHi) (d := (2 : UInt64)) (by rw [h62]; omega) (by decide)
                    have h2 : ((2 : UInt64).toNat : Int) = 2 := rfl; rw [h2] at hcd
                    have : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 zHi 2).toInt ≤ Iv48Core.piLo48.toInt := by
                      rw [nk48_piLo48_toInt]; omega
                    exact (div_le_div_of_nonneg_right (by exact_mod_cast this) hSpos.le).trans bnd_piLo48_lt_pi.le
                  by_contra hge
                  linarith [Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hge) (hle_pi.trans (by linarith [Real.pi_pos]))]
                have htan_le : Real.sin (d / 2) / Real.cos (d / 2) ≤
                    Real.sin (((Iv48Core.cdivPos64 zHi 2).toInt : ℝ) / S48R) /
                    Real.cos (((Iv48Core.cdivPos64 zHi 2).toInt : ℝ) / S48R) := by
                  have hcd_pos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd2_le.trans_lt hcz_lt⟩
                  rw [div_le_div_iff₀ hcd_pos hcz_pos]
                  have hs_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hcz_lt.le hd2_le
                  have hc_le := Real.antitoneOn_cos ⟨by linarith, hd2_le.trans (hcz_lt.le.trans (by linarith [Real.pi_pos]))⟩
                    ⟨by linarith, hcz_lt.le.trans (by linarith [Real.pi_pos])⟩ hd2_le
                  have hsd_nn : 0 ≤ Real.sin (d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
                  nlinarith
                have hk2_m := nk48_div (nk48_encloses_of_mem hscC.1) (nk48_encloses_of_mem hscC.2) hk2
                have hsum_hi : |dxI (sOfX Q xi) (sOfX Q xj) d / dyI (sOfX Q xj) d| ≤
                    ((Iv48.add k1 k2).hi.toInt : ℝ) / S48R := by
                  have hk1V := (nk48_add_isValid hkSumV).1; have hk2V := (nk48_add_isValid hkSumV).2
                  have hadd := nk48_contains_of_valid (nk48_add
                    (nk48_encloses_of_contains ⟨div_le_div_of_nonneg_right (by exact_mod_cast (nk48_isValid_bounds hk1V).2.1) hSpos.le, le_rfl⟩)
                    (nk48_encloses_of_contains ⟨div_le_div_of_nonneg_right (by exact_mod_cast (nk48_isValid_bounds hk2V).2.1) hSpos.le, le_rfl⟩)) hkSumV
                  have hk2_hi : Real.sin (((Iv48Core.cdivPos64 zHi 2).toInt : ℝ) / S48R) /
                      Real.cos (((Iv48Core.cdivPos64 zHi 2).toInt : ℝ) / S48R) ≤ (k2.hi.toInt : ℝ) / S48R :=
                    (nk48_contains_of_valid (nk48_encloses_of_mem hk2_m.1) hk2V).2
                  exact (hcl_r.2.2.trans (add_le_add hk1_hi (htan_le.trans hk2_hi))).trans hadd.2
                have hsumB := nk48_isValid_bounds hkSumV
                have hatK := nk48_atanPt (y := (Iv48.add k1 k2).hi) (by omega)
                have hat_abs : |Real.arctan (dxI (sOfX Q xi) (sOfX Q xj) d / dyI (sOfX Q xj) d)| ≤
                    ((Iv48.atanPt (Iv48.add k1 k2).hi).hi.toInt : ℝ) / S48R := by
                  rw [abs_le]
                  have h1 := Real.arctan_mono (abs_le.mp hsum_hi).2
                  have h2 := Real.arctan_mono (abs_le.mp hsum_hi).1
                  rw [Real.arctan_neg] at h2
                  have hhi_le : Real.arctan (((Iv48.add k1 k2).hi.toInt : ℝ) / S48R) ≤
                      ((Iv48.atanPt (Iv48.add k1 k2).hi).hi.toInt : ℝ) / S48R := hatK.2.2
                  exact ⟨by linarith, h1.trans hhi_le⟩
                have hhp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPi48_bounds
                have hpi := pi48_bounds
                have hatB := nk48_atanPt_bounds (Iv48.add k1 k2).hi
                have hhpiL := nk48_halfPiLo48_toInt
                have hhpiH := nk48_halfPiHi48_toInt
                have h_lo_b := Int64.le_iff_toInt_le.mp hatB.1
                have h_hi_b := Int64.le_iff_toInt_le.mp hatB.2
                have hn_hpi : (-Iv48Core.halfPiHi48).toInt = -442139859501778 := by
                  rw [int64_toInt_neg (by omega), hhpiH]
                rw [hn_hpi] at h_lo_b; rw [hhpiH] at h_hi_b
                apply nk48_encloses_of_contains
                constructor
                · dsimp only [trIv48]; rw [nk48_int64_toInt_max, Int.cast_max, max_div_of_nonneg hSpos.le]
                  refine max_le (by rw [Int64.toInt_zero, Int.cast_zero, zero_div]; unfold geomEtaI; exact Real.arccos_nonneg _) ?_
                  rw [hcl_r.2.1]
                  have h_lohi : (Iv48.atanPt (Iv48.add k1 k2).hi).lo.toInt ≤
                      (Iv48.atanPt (Iv48.add k1 k2).hi).hi.toInt := by
                    have h12 := hatK.2.1.trans hatK.2.2
                    exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp h12
                  have hsub := int64_toInt_sub (a := Iv48Core.halfPiLo48)
                    (b := (Iv48.atanPt (Iv48.add k1 k2).hi).hi)
                    (by rw [hhpiL]; omega) (by rw [hhpiL]; omega)
                  have hhp1 : (Iv48Core.halfPiLo48.toInt : ℝ) / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R ≤ Real.pi / 2 := hhp.1
                  rw [hsub, Int.cast_sub, sub_div]; linarith [hhp1, (abs_le.mp hat_abs).2]
                · dsimp only [trIv48]; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg hSpos.le]
                  refine le_min ((Real.arccos_le_pi _).trans hpi.2) ?_
                  rw [hcl_r.2.1]
                  have h_lohi : (Iv48.atanPt (Iv48.add k1 k2).hi).lo.toInt ≤
                      (Iv48.atanPt (Iv48.add k1 k2).hi).hi.toInt := by
                    have h12 := hatK.2.1.trans hatK.2.2
                    exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp h12
                  have hadd := int64_toInt_add (a := Iv48Core.halfPiHi48)
                    (b := (Iv48.atanPt (Iv48.add k1 k2).hi).hi)
                    (by rw [hhpiH]; omega) (by rw [hhpiH]; omega)
                  have hhp2 : Real.pi / 2 ≤ (Iv48Core.halfPiHi48.toInt : ℝ) / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R := hhp.2
                  rw [hadd, Int.cast_add, add_div]; linarith [hhp2, (abs_le.mp hat_abs).1]
          · simp [hch] at hcl
      · simp [hdb] at hcl
  · simp [hgate] at hcl

theorem nk48_sq_point_isValid {d : Int64} (hd0 : 0 ≤ d.toInt) (hd1 : d.toInt ≤ 8 * 2 ^ 48) :
    (Iv48.sq ⟨d, d⟩).isValid = true := by
  have hdV : Iv48.isValid ⟨d, d⟩ = true :=
    nk48_isValid_mk (by norm_num at hd0 hd1 ⊢; omega) le_rfl (by norm_num at hd0 hd1 ⊢; omega)
  have h0 : (0 : Int64) ≤ d := Int64.le_iff_toInt_le.mpr (by rw [Int64.toInt_zero]; exact hd0)
  have hno1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow (a := d) (b := d) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hno2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow (a := d) (b := d) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hsf := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno1
  have hsc := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno2
  rw [NEG_LIM48_toInt_eq, LIM48_toInt_eq] at hsf hsc
  unfold Iv48.sq; rw [ite_eq_right (by rw [hdV]; decide), ite_eq_left h0]; dsimp only
  rw [nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]
  rw [show ((mul48Floor d d == OVERFLOW48) ||
      (mul48Ceil d d == OVERFLOW48)) = false by simp [beq_eq_false_iff_ne, hno1, hno2], ite_eq_right (by decide)]
  unfold Iv48.mkChecked
  have hlh : (mul48Floor d d).toInt ≤ (mul48Ceil d d).toInt := by
    nlinarith only [hsf.2.2.1, hsc.2.2.1]
  rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt]; omega)]
  exact nk48_isValid_mk hsf.1 hlh hsc.2.1

theorem nk48_computeDLenBounds48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bi bj : Iv48Core.SBetaIv48}
    {si sj d : ℝ} (hsi0 : 0 < si) (hsj0 : 0 < sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hsi : nk48Encloses bi.s si) (hsj : nk48Encloses bj.s sj)
    (hsiV : bi.s.isValid = true) (hsjV : bj.s.isValid = true)
    (hsi_bd : 0 ≤ bi.s.lo.toInt ∧ bi.s.hi.toInt ≤ 8 * 2 ^ 48)
    (hsj_bd : 0 ≤ bj.s.lo.toInt ∧ bj.s.hi.toInt ≤ 8 * 2 ^ 48)
    (hlmax : chordSq si sj d ≤ (sp.lMaxSq : ℝ)) :
    match Iv48Core.computeDLenBounds48 p48 bi bj with
    | none => False
    | some (dlLo, dlHi, smooth) =>
      d ≤ (dlHi.toInt : ℝ) / S48R ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → t ≤ (dlLo.toInt : ℝ) / S48R → chordSq si sj t ≤ (sp.lMaxSq : ℝ)) ∧
      (smooth = true →
        let c := (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj);
        -1 < c ∧ c < 1 ∧
        nk48Contains ⟨dlLo, dlHi⟩ (Real.arccos c) ∧ d ≤ Real.arccos c) := by
  have hSpos := S48R_pos
  have hpi := pi48_bounds
  have hcos_eq : Real.cos d = (si ^ 2 + sj ^ 2 - chordSq si sj d) / (2 * si * sj) := by
    unfold chordSq
    have h1 := Real.cos_two_mul (d / 2)
    have h2 := Real.sin_sq_add_cos_sq (d / 2)
    rw [show 2 * (d / 2) = d by ring] at h1
    field_simp [hsi0.ne', hsj0.ne']; nlinarith
  have hc_le_cos : (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj) ≤ Real.cos d := by
    rw [hcos_eq]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsiC := nk48_contains_of_valid hsi hsiV
  have hsjC := nk48_contains_of_valid hsj hsjV
  have hsiB := nk48_isValid_bounds hsiV
  have hsjB := nk48_isValid_bounds hsjV
  unfold Iv48Core.computeDLenBounds48
  dsimp only
  set dsMin : Int64 := max (0 : Int64) (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi))
  have hds_le : (dsMin.toInt : ℝ) / S48R ≤ |si - sj| := by
    have h1 : (bi.s.lo - bj.s.hi).toInt = bi.s.lo.toInt - bj.s.hi.toInt :=
      int64_toInt_sub (by linarith [hsiB.1, hsjB.2.2]) (by linarith [hsiB.2.2, hsjB.1])
    have h2 : (bj.s.lo - bi.s.hi).toInt = bj.s.lo.toInt - bi.s.hi.toInt :=
      int64_toInt_sub (by linarith [hsjB.1, hsiB.2.2]) (by linarith [hsjB.2.2, hsiB.1])
    change ((max (0 : Int64) (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi))).toInt : ℝ) / S48R ≤ |si - sj|
    rw [nk48_int64_toInt_max, Int.cast_max, max_div_of_nonneg hSpos.le,
        nk48_int64_toInt_max, Int.cast_max, max_div_of_nonneg hSpos.le]
    refine max_le (by rw [Int64.toInt_zero, Int.cast_zero, zero_div]; exact abs_nonneg _) (max_le ?_ ?_)
    · rw [h1, Int.cast_sub, sub_div]
      exact (show (bi.s.lo.toInt : ℝ) / S48R - (bj.s.hi.toInt : ℝ) / S48R ≤ si - sj by
        have ha1 : (bi.s.lo.toInt : ℝ) / S48R ≤ si := hsiC.1
        have hb2 : sj ≤ (bj.s.hi.toInt : ℝ) / S48R := hsjC.2
        linarith).trans (le_abs_self _)
    · rw [h2, Int.cast_sub, sub_div]
      exact (show (bj.s.lo.toInt : ℝ) / S48R - (bi.s.hi.toInt : ℝ) / S48R ≤ sj - si by
        have hb1 : (bj.s.lo.toInt : ℝ) / S48R ≤ sj := hsjC.1
        have ha2 : si ≤ (bi.s.hi.toInt : ℝ) / S48R := hsiC.2
        linarith).trans (by rw [← abs_neg]; simpa using le_abs_self (sj - si))
  have hds_nn : 0 ≤ dsMin.toInt := by
    change 0 ≤ (max (0 : Int64) _).toInt; rw [nk48_int64_toInt_max]; exact le_max_left _ _
  have hds_hi : dsMin.toInt ≤ 8 * 2 ^ 48 := by
    have h1 := int64_toInt_sub (a := bi.s.lo) (b := bj.s.hi) (by omega) (by omega)
    have h2 := int64_toInt_sub (a := bj.s.lo) (b := bi.s.hi) (by omega) (by omega)
    change (max (0 : Int64) (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi))).toInt ≤ 8 * 2 ^ 48
    rw [nk48_int64_toInt_max, nk48_int64_toInt_max]; norm_num at hsi_bd hsj_bd h1 h2 ⊢; omega
  have hrem_nn : ¬(p48.lMaxSq.hi - (Iv48.sq ⟨dsMin, dsMin⟩).lo < (0 : Int64)) := by
    intro hlt
    have hlB := nk48_isValid_bounds hpV.vLMaxSq
    have hsqV : (Iv48.sq ⟨dsMin, dsMin⟩).isValid = true :=
      nk48_sq_point_isValid hds_nn hds_hi
    have hsqE := nk48_sq (nk48_encloses_of_contains (nk48_point dsMin))
    have : (si - sj) ^ 2 ≤ (sp.lMaxSq : ℝ) := by
      have : 0 ≤ 4 * si * sj * Real.sin (d / 2) ^ 2 := by positivity
      unfold chordSq at hlmax; linarith
    have hds_sq : ((dsMin.toInt : ℝ) / S48R) ^ 2 ≤ (si - sj) ^ 2 := by
      have h0 : 0 ≤ (dsMin.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast hds_nn) hSpos.le
      nlinarith [sq_abs (si - sj)]
    have hsq_le_lmax : ((Iv48.sq ⟨dsMin, dsMin⟩).lo.toInt : ℝ) / S48R ≤ (p48.lMaxSq.hi.toInt : ℝ) / S48R :=
      (nk48_contains_of_valid hsqE hsqV).1.trans (hds_sq.trans (this.trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cLMaxSq) hpV.vLMaxSq).2))
    have hltI := Int64.lt_iff_toInt_lt.mp hlt
    have hsqB := nk48_isValid_bounds hsqV
    rw [int64_toInt_sub (by omega) (by omega), Int64.toInt_zero] at hltI
    have : (p48.lMaxSq.hi.toInt : ℝ) < ((Iv48.sq ⟨dsMin, dsMin⟩).lo.toInt : ℝ) := by exact_mod_cast (by omega : p48.lMaxSq.hi.toInt < _)
    linarith [(div_le_div_iff_of_pos_right hSpos).mp hsq_le_lmax]
  rw [ite_eq_right hrem_nn]
  set c := (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj)
  have hsq_zero_le : (si - sj) ^ 2 ≤ (sp.lMaxSq : ℝ) := by
    have : 0 ≤ 4 * si * sj * Real.sin (d / 2) ^ 2 := by positivity
    unfold chordSq at hlmax; linarith
  have hdl0_ok : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → t ≤ ((0 : Int64).toInt : ℝ) / S48R → chordSq si sj t ≤ (sp.lMaxSq : ℝ) := by
    intro t ht0 _ ht1
    rw [Int64.toInt_zero, Int.cast_zero, zero_div] at ht1
    have ht_eq : t = 0 := le_antisymm ht1 ht0
    subst ht_eq; simpa [chordSq] using hsq_zero_le
  have hcs_of_cos_le : ∀ t : ℝ, (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj) ≤ Real.cos t → chordSq si sj t ≤ (sp.lMaxSq : ℝ) := by
    intro t hct
    have hct_eq : Real.cos t = (si ^ 2 + sj ^ 2 - chordSq si sj t) / (2 * si * sj) := by
      unfold chordSq
      have h1 := Real.cos_two_mul (t / 2)
      have h2 := Real.sin_sq_add_cos_sq (t / 2)
      have hsin : Real.sin (t / 2) ^ 2 = (1 - Real.cos t) / 2 := by
        rw [show 2 * (t / 2) = t by ring] at h1; linarith
      rw [hsin]; field_simp [hsi0.ne', hsj0.ne']; ring
    rw [hct_eq] at hct
    have hnum := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * si * sj)).mp hct
    linarith
  have hcs_of_le_neg1 : (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj) ≤ -1 → ∀ t : ℝ, chordSq si sj t ≤ (sp.lMaxSq : ℝ) := by
    intro hle t
    exact hcs_of_cos_le t (hle.trans (Real.neg_one_le_cos t))
  generalize hnumD : Iv48.sub (Iv48.add (Iv48.sq bi.s) (Iv48.sq bj.s)) p48.lMaxSq = numD
  generalize hdenD : Iv48.scale2 (Iv48.mul bi.s bj.s) = denD
  cases hd : Iv48.div numD denD with
  | none => exact ⟨hd1.trans hpi.2, hdl0_ok, fun h => by cases h⟩
  | some cIv =>
    dsimp only
    have hcC : nk48Contains cIv c := by
      have hnum : nk48Encloses numD (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) := by
        rw [← hnumD]; exact nk48_sub (nk48_add (nk48_sq hsi) (nk48_sq hsj)) (nk48_encloses_of_contains hpV.cLMaxSq)
      have hden : nk48Encloses denD (2 * si * sj) := by
        rw [← hdenD]; exact nk48_encloses_of_eq (nk48_scale2 (nk48_mul hsi hsj)) (by ring : 2 * (si * sj) = 2 * si * sj)
      exact nk48_contains_of_valid (nk48_encloses_of_mem (nk48_div hnum hden hd).1) (nk48_div_isValid hd)
    by_cases h1 : Iv48Core.S48 < cIv.lo
    · exfalso
      have : (1 : ℝ) < c := by
        have hlt' : (1 : ℝ) < (cIv.lo.toInt : ℝ) / S48R := by
          rw [show (1 : ℝ) = (Iv48Core.S48.toInt : ℝ) / S48R by rw [nk48_S48_toInt, nk48_S48R_eq]; norm_num]
          exact div_lt_div_of_pos_right (by exact_mod_cast Int64.lt_iff_toInt_lt.mp h1) hSpos
        exact hlt'.trans_le hcC.1
      linarith [Real.cos_le_one d]
    · rw [ite_eq_right h1]
      by_cases h2 : cIv.hi ≤ -Iv48Core.S48
      · rw [ite_eq_left h2]
        have hcm : c ≤ -1 := hcC.2.trans (by
          rw [show (-1 : ℝ) = ((-Iv48Core.S48).toInt : ℝ) / S48R by rw [Int64.toInt_neg, nk48_S48_toInt, nk48_S48R_eq]; norm_num]
          exact nk48_int64_toReal_le h2)
        exact ⟨hd1.trans hpi.2, fun t _ _ _ => hcs_of_le_neg1 hcm t, fun h => by cases h⟩
      · rw [ite_eq_right h2]
        cases hac : Iv48.acos (Iv48.clampUnit cIv) with
        | none => exact ⟨hd1.trans hpi.2, hdl0_ok, fun h => by cases h⟩
        | some dLenIv =>
          dsimp only
          have hc_le1 : c ≤ 1 := hc_le_cos.trans (Real.cos_le_one d)
          by_cases hcm1 : -1 ≤ c
          · have hacM := (nk48_acos (nk48_clampUnit (nk48_encloses_of_contains hcC) hcm1 hc_le1) hac).1
            have hd_le_ac : d ≤ Real.arccos c := by
              calc d = Real.arccos (Real.cos d) := (Real.arccos_cos hd0 hd1).symm
                _ ≤ Real.arccos c := Real.arccos_le_arccos hc_le_cos
            refine ⟨hd_le_ac.trans hacM.2.2, fun t ht0 ht1 htl => hcs_of_cos_le t ?_, fun hsm => ?_⟩
            · have hle_ac : t ≤ Real.arccos c := htl.trans hacM.2.1
              have hcos := Real.cos_le_cos_of_nonneg_of_le_pi ht0 (Real.arccos_le_pi c) hle_ac
              rwa [Real.cos_arccos hcm1 hc_le1] at hcos
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
              have hm1 : (-1 : ℝ) < c := by
                rw [show (-1 : ℝ) = ((-Iv48Core.S48).toInt : ℝ) / S48R by rw [Int64.toInt_neg, nk48_S48_toInt, nk48_S48R_eq]; norm_num]
                exact (div_lt_div_of_pos_right (by exact_mod_cast Int64.lt_iff_toInt_lt.mp hsm.1) hSpos).trans_le hcC.1
              have hp1 : c < 1 := by
                rw [show (1 : ℝ) = (Iv48Core.S48.toInt : ℝ) / S48R by rw [nk48_S48_toInt, nk48_S48R_eq]; norm_num]
                exact hcC.2.trans_lt (div_lt_div_of_pos_right (by exact_mod_cast Int64.lt_iff_toInt_lt.mp hsm.2) hSpos)
              exact ⟨hm1, hp1, ⟨hacM.2.1, hacM.2.2⟩, hd_le_ac⟩
          · push Not at hcm1
            have hsmF : (decide (-Iv48Core.S48 < cIv.lo) && decide (cIv.hi < Iv48Core.S48)) = false := by
              have : ¬(-Iv48Core.S48 < cIv.lo) := fun hlt => by
                have : (-1 : ℝ) < (cIv.lo.toInt : ℝ) / S48R := by
                  rw [show (-1 : ℝ) = ((-Iv48Core.S48).toInt : ℝ) / S48R by rw [Int64.toInt_neg, nk48_S48_toInt, nk48_S48R_eq]; norm_num]
                  exact div_lt_div_of_pos_right (by exact_mod_cast Int64.lt_iff_toInt_lt.mp hlt) hSpos
                dsimp only [nk48Contains, trIv48] at hcC
                change (-1 : ℝ) < (cIv.lo.toInt : ℝ) / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R at this
                linarith [hcC.1, hcm1]
              simp [this]
            refine ⟨?_, fun t _ _ _ => hcs_of_le_neg1 hcm1.le t, fun h => by rw [hsmF] at h; cases h⟩
            have hcl_m1 : nk48Encloses (Iv48.clampUnit cIv) (-1) := by
              have hhi_gt : -Iv48Core.S48 < cIv.hi := Int64.lt_iff_toInt_lt.mpr (by
                by_contra hle; exact h2 (Int64.le_iff_toInt_le.mpr (by omega)))
              have hm1_hi : (-1 : ℝ) ≤ (cIv.hi.toInt : ℝ) / S48R := by
                rw [show (-1 : ℝ) = ((-Iv48Core.S48).toInt : ℝ) / S48R by rw [Int64.toInt_neg, nk48_S48_toInt, nk48_S48R_eq]; norm_num]
                exact div_le_div_of_nonneg_right (by exact_mod_cast (Int64.lt_iff_toInt_lt.mp hhi_gt).le) hSpos.le
              exact nk48_clampUnit (nk48_encloses_of_contains ⟨hcC.1.trans hcm1.le, hm1_hi⟩) le_rfl (by norm_num)
            have hpi_m := (nk48_acos hcl_m1 hac).1
            exact hd1.trans (by rw [← Real.arccos_neg_one]; exact hpi_m.2.2)

theorem nk48_half_isValid {a : Iv48Core.Iv48} (haV : a.isValid = true) :
    (Iv48.half a).isValid = true := by
  have haB := nk48_isValid_bounds haV
  have hf := fdivPos64_spec (a := a.lo) (d := (2 : UInt64)) (by omega) (by decide)
  have hc := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64_spec (a := a.hi) (d := (2 : UInt64)) (by omega) (by decide)
  have h2 : ((2 : UInt64).toNat : Int) = 2 := rfl; rw [h2] at hf hc
  unfold Iv48.half Iv48.divPosU64
  rw [ite_eq_left (by rw [haV]; decide)]
  rw [nk48_fdivPos64_eq, nk48_cdivPos64_eq]
  exact nk48_isValid_mk (by norm_num at haB hf hc ⊢; omega) (by norm_num at haB hf hc ⊢; omega) (by norm_num at haB hf hc ⊢; omega)

theorem nk48_evalGrad3_48_isValid
    {p48 : Iv48Core.BoundaryIv48}
    {bi bj : Iv48Core.SBetaIv48}
    {sd cd dxi dxj dyi dyj r2 rIv gxi gxj gd : Iv48Core.Iv48}
    (hgr : Iv48Core.evalGrad3_48 p48 bi bj sd cd dxi dxj dyi dyj r2 rIv = some (gxi, gxj, gd)) :
    (Iv48.inv r2).isSome = true ∧
    gxi.isValid = true ∧ gxj.isValid = true ∧ gd.isValid = true := by
  unfold Iv48Core.evalGrad3_48 at hgr
  cases hi2 : Iv48.inv r2 with
  | none => rw [hi2] at hgr; cases hgr
  | some _ =>
    rw [hi2] at hgr
    cases hi1 : Iv48.inv rIv with
    | none => rw [hi1] at hgr; cases hgr
    | some _ =>
      rw [hi1] at hgr; dsimp only at hgr; split at hgr
      · rename_i hvs; simp only [Bool.and_eq_true] at hvs
        simp only [Option.some.injEq, Prod.mk.injEq] at hgr
        rcases hgr with ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, hvs.1.1, hvs.1.2, hvs.2⟩
      · cases hgr

theorem nk48_evalThinSurfGrad48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {branch : Nat} {bi bj : Iv48Core.SBetaIv48}
    {ds zSurf gxiS gxjS gdS sdS r2S : Iv48Core.Iv48}
    {xLo xHi yLo yHi : ℝ}
    (he : Iv48Core.evalThinSurfGrad48 p48 branch bi bj ds zSurf = some (gxiS, gxjS, gdS, sdS, r2S))
    (hs_all : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      nk48Encloses bi.s (sOfX Q u) ∧ nk48Encloses bj.s (sOfX Q v) ∧
      nk48Encloses bi.dsdx (Q * Real.sin u / sOfX Q u) ∧ nk48Encloses bj.dsdx (Q * Real.sin v / sOfX Q v) ∧
      nk48Encloses bi.dbdx ((Q * Real.cos u - 1) / sOfX Q u ^ 2) ∧ nk48Encloses bj.dbdx ((Q * Real.cos v - 1) / sOfX Q v ^ 2))
    (hds_all : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      nk48Encloses ds (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u - sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v))
    (hsiV : bi.s.isValid = true) (hsi0 : 0 ≤ bi.s.lo.toInt) (hsi1 : bi.s.hi.toInt ≤ 8 * 2 ^ 48)
    (hsjV : bj.s.isValid = true) (hsj0 : 0 ≤ bj.s.lo.toInt) (hsj1 : bj.s.hi.toInt ≤ 8 * 2 ^ 48)
    (_ : zSurf.isValid = true)
    (hds_eq : ds = Iv48.sub bi.s bj.s) :
    0 ≤ zSurf.lo.toInt ∧ zSurf.hi.toInt ≤ Iv48Core.piLo48.toInt ∧
    gxiS.isValid = true ∧ gxjS.isValid = true ∧ gdS.isValid = true ∧ r2S.isValid = true ∧
    (∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t, nk48Contains zSurf t →
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      0 < chordSq (sOfX Q u) (sOfX Q v) t ∧
      SmoothBranchCond branch (sOfX Q u) (sOfX Q v) t ∧
      nk48Encloses sdS (Real.sin t) ∧
      nk48Encloses r2S (chordSq (sOfX Q u) (sOfX Q v) t) ∧
      nk48Contains gxiS (dSmoothBoundaryDxi sp u v t) ∧
      nk48Contains gxjS (dSmoothBoundaryDxj sp u v t) ∧
      nk48Contains gdS (dBoundaryDd sp (sOfX Q u) (sOfX Q v) t)) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  unfold Iv48Core.evalThinSurfGrad48 at he; dsimp only at he
  by_cases hzg : ((0 : Int64) ≤ zSurf.lo && zSurf.hi ≤ Iv48Core.piLo48) = true
  · simp only [hzg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hzg
    have hz0 : 0 ≤ zSurf.lo.toInt := Int64.le_iff_toInt_le.mp hzg.1
    have hz1 : zSurf.hi.toInt ≤ Iv48Core.piLo48.toInt := Int64.le_iff_toInt_le.mp hzg.2
    rcases hsc : Iv48.sinCosIv zSurf with ⟨sdS', cdS'⟩
    rw [hsc] at he; dsimp only at he
    set r2E' := Iv48.add (Iv48.sq ds)
      (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s)
        (Iv48.sq (Iv48.sin (Iv48.half zSurf)))))
    by_cases hr2ok : (r2E'.isValid && decide ((0 : Int64) < r2E'.lo)) = true
    · rw [ite_eq_left hr2ok] at he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr2ok
      cases hsq : Iv48.sqrt r2E' with
      | none => rw [hsq] at he; cases he
      | some rIvS =>
        rw [hsq] at he; dsimp only at he
        set brOk := (if (branch == 1) = true then decide ((0 : Int64) < (Iv48.add ds (Iv48.scale2 (Iv48.mul bj.s (Iv48.sq (Iv48.sin (Iv48.half zSurf)))))).lo)
          else if (branch == 2) = true then decide ((0 : Int64) < (Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul bi.s (Iv48.sq (Iv48.sin (Iv48.half zSurf)))))).lo)
          else if (branch == 3) = true then decide ((0 : Int64) < (Iv48.mul bj.s sdS').lo)
          else false)
        have hbr_def : brOk = decide (if (branch == 1) = true then (0 : Int64) < (Iv48.add ds (Iv48.scale2 (Iv48.mul bj.s (Iv48.sq (Iv48.sin (Iv48.half zSurf)))))).lo
            else if (branch == 2) = true then (0 : Int64) < (Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul bi.s (Iv48.sq (Iv48.sin (Iv48.half zSurf)))))).lo
            else if (branch == 3) = true then (0 : Int64) < (Iv48.mul bj.s sdS').lo
            else False) := by
          dsimp only [brOk]; split_ifs <;> simp
        by_cases hbrF : brOk = true
        · have hnb : (!decide (if (branch == 1) = true then (0 : Int64) < (Iv48.add ds (Iv48.scale2 (Iv48.mul bj.s (Iv48.sq (Iv48.sin (Iv48.half zSurf)))))).lo
              else if (branch == 2) = true then (0 : Int64) < (Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul bi.s (Iv48.sq (Iv48.sin (Iv48.half zSurf)))))).lo
              else if (branch == 3) = true then (0 : Int64) < (Iv48.mul bj.s sdS').lo
              else False)) = false := by rw [← hbr_def, hbrF]; rfl
          rw [hnb, ite_eq_right (by decide)] at he
          cases hgr : Iv48Core.evalGrad3_48 _ _ _ _ _ _ _ _ _ _ _ with
          | none => rw [hgr] at he; cases he
          | some g3 =>
            rcases g3 with ⟨gx, gy, gz⟩; rw [hgr] at he
            have htp := Option.some.inj he
            have hgxe : gx = gxiS := congrArg (·.1) htp
            have hgye : gy = gxjS := congrArg (·.2.1) htp
            have hgze : gz = gdS := congrArg (·.2.2.1) htp
            have hsde : sdS' = sdS := congrArg (·.2.2.2.1) htp
            have hr2e : r2E' = r2S := congrArg (·.2.2.2.2) htp
            have hgr' : Iv48Core.evalGrad3_48 p48 bi bj sdS cdS'
                (Iv48.add ds (Iv48.scale2 (Iv48.mul bj.s (Iv48.sq (Iv48.sin (Iv48.half zSurf))))))
                (Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul bi.s (Iv48.sq (Iv48.sin (Iv48.half zSurf))))))
                (Iv48.mul bj.s sdS)
                (Iv48.mul bi.s sdS)
                r2S rIvS = some (gxiS, gxjS, gdS) := by
              rw [← hsde, ← hr2e, ← hgxe, ← hgye, ← hgze]; exact hgr
            rw [hr2e] at hr2ok hsq
            rw [hsde] at hsc hbr_def
            clear hgr hgxe hgye hgze hsde
            have hgvAll := nk48_evalGrad3_48_isValid hgr'
            have hrIv_lo : 2 ^ 41 ≤ rIvS.lo.toInt := nk48_rIv_lo_ge_2pow41 hr2ok.2 hgvAll.1 (Or.inr hsq)
            refine ⟨hz0, hz1, hgvAll.2.1, hgvAll.2.2.1, hgvAll.2.2.2, hr2ok.1, fun u hu v hv t ht => ?_⟩
            have hs := hs_all u hu v hv
            have hds := hds_all u hu v hv
            have ht0 : 0 ≤ t := (div_nonneg (by exact_mod_cast hz0) S48R_pos.le).trans ht.1
            have ht1 : t ≤ Real.pi := ht.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hz1) S48R_pos.le).trans bnd_piLo48_lt_pi.le)
            have hscM := nk48_sinCosIv (nk48_encloses_of_contains ht); rw [hsc] at hscM
            have hsd2sq := nk48_sq (nk48_sin (nk48_half (nk48_encloses_of_contains ht)))
            have hr2E : nk48Encloses r2S (chordSq (sOfX Q u) (sOfX Q v) t) := by
              have h0 := nk48_encloses_of_eq (nk48_add (nk48_sq hds) (nk48_scale4 (nk48_mul (nk48_mul hs.1 hs.2.1) hsd2sq)))
                (show (sOfX Q u - sOfX Q v) ^ 2 + 4 * (sOfX Q u * sOfX Q v * Real.sin (t / 2) ^ 2) = chordSq (sOfX Q u) (sOfX Q v) t by unfold chordSq; ring)
              change nk48Encloses r2E' (chordSq (sOfX Q u) (sOfX Q v) t) at h0
              rwa [hr2e] at h0
            have hr2p : 0 < chordSq (sOfX Q u) (sOfX Q v) t := (nk48_int64_toReal_pos hr2ok.2).trans_le (nk48_contains_of_valid hr2E hr2ok.1).1
            have hdxi := nk48_encloses_of_eq (nk48_add hds (nk48_scale2 (nk48_mul hs.2.1 hsd2sq)))
              (show (sOfX Q u - sOfX Q v) + 2 * (sOfX Q v * Real.sin (t / 2) ^ 2) = dxI (sOfX Q u) (sOfX Q v) t by unfold dxI; ring)
            have hdxj := nk48_encloses_of_eq (nk48_add (nk48_neg hds) (nk48_scale2 (nk48_mul hs.1 hsd2sq)))
              (show -(sOfX Q u - sOfX Q v) + 2 * (sOfX Q u * Real.sin (t / 2) ^ 2) = dxJ (sOfX Q u) (sOfX Q v) t by unfold dxJ; ring)
            have hdyi := nk48_mul hs.2.1 (nk48_encloses_of_mem hscM.1)
            have hdyj := nk48_mul hs.1 (nk48_encloses_of_mem hscM.1)
            have hscB := nk48_sinCosIv_bounds zSurf; rw [hsc] at hscB; dsimp only at hscB
            have hscHB := nk48_sinCosIv_bounds (Iv48.half zSurf)
            have hbad_f : Iv48.bad.isValid = false := by decide
            have hadd_v : ∀ {a b : Iv48Core.Iv48}, (Iv48.add a b).isValid = true → a.isValid = true ∧ b.isValid = true := fun {a b} h => by
              unfold Iv48.add at h
              by_cases hab : (a.isValid && b.isValid) = true
              · exact Bool.and_eq_true_iff.mp hab
              · rw [ite_eq_right hab, hbad_f] at h; cases h
            have hsub_v : ∀ {a b : Iv48Core.Iv48}, (Iv48.sub a b).isValid = true → a.isValid = true ∧ b.isValid = true := fun {a b} h => by
              unfold Iv48.sub at h
              by_cases hab : (a.isValid && b.isValid) = true
              · exact Bool.and_eq_true_iff.mp hab
              · rw [ite_eq_right hab, hbad_f] at h; cases h
            have hmul_v : ∀ {a b : Iv48Core.Iv48}, (Iv48.mul a b).isValid = true → a.isValid = true ∧ b.isValid = true := fun {a b} h => by
              unfold Iv48.mul at h
              by_cases hab : (!(a.isValid && b.isValid)) = true
              · rw [ite_eq_left hab, hbad_f] at h; cases h
              · by_cases hp : (a.isValid && b.isValid) = true
                · exact Bool.and_eq_true_iff.mp hp
                · exfalso; rw [Bool.eq_false_iff.mpr hp] at hab; exact hab rfl
            have hsq_v : ∀ {a : Iv48Core.Iv48}, (Iv48.sq a).isValid = true → a.isValid = true := fun {a} h => by
              unfold Iv48.sq at h
              by_cases ha : (!a.isValid) = true
              · rw [ite_eq_left ha, hbad_f] at h; cases h
              · by_cases hp : a.isValid = true; · exact hp
                · exfalso; rw [Bool.eq_false_iff.mpr hp] at ha; exact ha rfl
            have hsc2_v : ∀ {a : Iv48Core.Iv48}, (Iv48.scale2 a).isValid = true → a.isValid = true := fun {a} h => by
              unfold Iv48.scale2 at h
              by_cases ha : a.isValid = true; · exact ha
              · rw [ite_eq_right ha, hbad_f] at h; cases h
            have hsd2V' : (Iv48.sin (Iv48.half zSurf)).isValid = true :=
              hsq_v (hmul_v (hsc2_v (hsc2_v (hadd_v (hr2e ▸ hr2ok.1)).2))).2
            have hsdV' : sdS.isValid = true := by
              have hgd_def := hgr'; unfold Iv48Core.evalGrad3_48 at hgd_def
              cases hi2 : Iv48.inv r2S with
              | none => rw [hi2] at hgd_def; cases hgd_def
              | some _ =>
                rw [hi2] at hgd_def
                cases hi1 : Iv48.inv rIvS with
                | none => rw [hi1] at hgd_def; cases hgd_def
                | some _ =>
                  rw [hi1] at hgd_def; dsimp only at hgd_def
                  split at hgd_def
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hgd_def
                    have hgd_eq := hgd_def.2.2; rw [← hgd_eq] at hgvAll
                    exact (hmul_v (hmul_v (hsub_v hgvAll.2.2.2).2).2).2
                  · cases hgd_def
            have hgv := nk48_geom_ivs_valid hsiV hsjV hsdV' hsd2V'
              hsi0 hsi1 hsj0 hsj1 ⟨hscB.1, hscB.2.1⟩ ⟨hscHB.1, hscHB.2.1⟩
            dsimp only at hgv; rw [← hds_eq] at hgv
            have hbr : SmoothBranchCond branch (sOfX Q u) (sOfX Q v) t := by
              rw [hbr_def, decide_eq_true_eq] at hbrF
              by_cases h1 : (branch == 1) = true
              · rw [ite_eq_left h1] at hbrF
                exact Or.inl ⟨beq_iff_eq.mp h1, (nk48_int64_toReal_pos hbrF).trans_le (nk48_contains_of_valid hdxi hgv.1).1⟩
              · by_cases h2 : (branch == 2) = true
                · rw [ite_eq_right h1, ite_eq_left h2] at hbrF
                  exact Or.inr (Or.inl ⟨beq_iff_eq.mp h2, (nk48_int64_toReal_pos hbrF).trans_le (nk48_contains_of_valid hdxj hgv.2.1).1⟩)
                · by_cases h3 : (branch == 3) = true
                  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hbrF
                    exact Or.inr (Or.inr ⟨beq_iff_eq.mp h3, (nk48_int64_toReal_pos hbrF).trans_le (nk48_contains_of_valid hdyi hgv.2.2.1).1⟩)
                  · exfalso; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hbrF; exact hbrF
            have hgrS := nk48_evalGrad3_48_sound hpV hgr' ht0 ht1 hsjV (Int64.le_iff_toInt_le.mpr hsj0) hsj1 hrIv_lo
              hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
              (nk48_encloses_of_mem hscM.1) (nk48_encloses_of_mem hscM.2) hdxi hdxj hdyi hdyj hr2E (nk48_sqrt hr2E hsq).1
            exact ⟨hr2p, hbr, nk48_encloses_of_mem hscM.1, hr2E, hgrS.2.2.2.1, hgrS.2.2.2.2.1, hgrS.2.2.2.2.2⟩
        · have hnb : (!decide (if (branch == 1) = true then (0 : Int64) < (Iv48.add ds (Iv48.scale2 (Iv48.mul bj.s (Iv48.sq (Iv48.sin (Iv48.half zSurf)))))).lo
              else if (branch == 2) = true then (0 : Int64) < (Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul bi.s (Iv48.sq (Iv48.sin (Iv48.half zSurf)))))).lo
              else if (branch == 3) = true then (0 : Int64) < (Iv48.mul bj.s sdS').lo
              else False)) = true := by rw [← hbr_def, Bool.eq_false_iff.mpr hbrF]; rfl
          rw [hnb, ite_eq_left rfl] at he; cases he
    · rw [ite_eq_right hr2ok] at he; cases he
  · simp [hzg] at he

theorem nk48_resolveSurfGrad48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {branch : Nat} {bi bj : Iv48Core.SBetaIv48}
    {ds zIv zSurf gxi gxj gd sd r2 gxiS gxjS gdS sdS r2S : Iv48Core.Iv48}
    {force : Bool} {xLo xHi yLo yHi : ℝ}
    (he : Iv48Core.resolveSurfGrad48 p48 branch bi bj ds zIv zSurf gxi gxj gd sd r2 force = some (gxiS, gxjS, gdS, sdS, r2S))
    (hs_all : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      nk48Encloses bi.s (sOfX Q u) ∧ nk48Encloses bj.s (sOfX Q v) ∧
      nk48Encloses bi.dsdx (Q * Real.sin u / sOfX Q u) ∧ nk48Encloses bj.dsdx (Q * Real.sin v / sOfX Q v) ∧
      nk48Encloses bi.dbdx ((Q * Real.cos u - 1) / sOfX Q u ^ 2) ∧ nk48Encloses bj.dbdx ((Q * Real.cos v - 1) / sOfX Q v ^ 2))
    (hds_all : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      nk48Encloses ds (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u - sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v))
    (hsiV : bi.s.isValid = true) (hsi0 : 0 ≤ bi.s.lo.toInt) (hsi1 : bi.s.hi.toInt ≤ 8 * 2 ^ 48)
    (hsjV : bj.s.isValid = true) (hsj0 : 0 ≤ bj.s.lo.toInt) (hsj1 : bj.s.hi.toInt ≤ 8 * 2 ^ 48)
    (hzV : zSurf.isValid = true) (hds_eq : ds = Iv48.sub bi.s bj.s)
    (hzIv_hi : zIv.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hreuse : (zIv.lo ≤ zSurf.lo && zSurf.hi ≤ zIv.hi) = true →
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      gxi.isValid = true ∧ gxj.isValid = true ∧ gd.isValid = true ∧ r2.isValid = true ∧
      (∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t, nk48Contains zSurf t →
        0 < chordSq (sOfX Q u) (sOfX Q v) t ∧ SmoothBranchCond branch (sOfX Q u) (sOfX Q v) t ∧
        nk48Encloses sd (Real.sin t) ∧ nk48Encloses r2 (chordSq (sOfX Q u) (sOfX Q v) t) ∧
        nk48Contains gxi (dSmoothBoundaryDxi sp u v t) ∧
        nk48Contains gxj (dSmoothBoundaryDxj sp u v t) ∧
        nk48Contains gd (dBoundaryDd sp (sOfX Q u) (sOfX Q v) t))) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    zSurf.hi.toInt ≤ Iv48Core.piLo48.toInt ∧
    gxiS.isValid = true ∧ gxjS.isValid = true ∧ gdS.isValid = true ∧ r2S.isValid = true ∧
    (∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t, nk48Contains zSurf t →
      0 < chordSq (sOfX Q u) (sOfX Q v) t ∧ SmoothBranchCond branch (sOfX Q u) (sOfX Q v) t ∧
      nk48Encloses sdS (Real.sin t) ∧ nk48Encloses r2S (chordSq (sOfX Q u) (sOfX Q v) t) ∧
      nk48Contains gxiS (dSmoothBoundaryDxi sp u v t) ∧
      nk48Contains gxjS (dSmoothBoundaryDxj sp u v t) ∧
      nk48Contains gdS (dBoundaryDd sp (sOfX Q u) (sOfX Q v) t)) := by
  unfold Iv48Core.resolveSurfGrad48 at he
  by_cases hsub : (zIv.lo ≤ zSurf.lo && zSurf.hi ≤ zIv.hi) = true
  · rw [ite_eq_left hsub] at he
    have hzS_hi : zSurf.hi.toInt ≤ Iv48Core.piLo48.toInt :=
      (Int64.le_iff_toInt_le.mp (Bool.and_eq_true_iff.mp hsub).2).trans hzIv_hi
    split at he
    · cases ht : Iv48Core.evalThinSurfGrad48 p48 branch bi bj ds zSurf with
      | some r =>
        rw [ht] at he; simp only [Option.some.injEq] at he; subst he
        exact (nk48_evalThinSurfGrad48_sound hpV ht hs_all hds_all hsiV hsi0 hsi1 hsjV hsj0 hsj1 hzV hds_eq).2
      | none =>
        rw [ht] at he; simp only [Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact ⟨hzS_hi, hreuse hsub⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact ⟨hzS_hi, hreuse hsub⟩
  · rw [ite_eq_right hsub] at he
    exact (nk48_evalThinSurfGrad48_sound hpV he hs_all hds_all hsiV hsi0 hsi1 hsjV hsj0 hsj1 hzV hds_eq).2


end DiskCovering.N30.Lower.Residual.Oracles.FastBoundaryIv48Steps
