module

public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Oracles.BetaCache48Lemmas
public import DiskCovering.N30.Lower.Residual.Oracles.FastSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64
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

namespace DiskCovering.N30.Lower.Residual.Oracles.FastBoundaryIv48Core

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

/-! ## Section 2: `Iv48` Boundary Validity, `n30SBetaCache48`, and Soundness -/

theorem nk48_int64_toReal_nonneg {a : Int64} (h : (0 : Int64) ≤ a) :
    0 ≤ (a.toInt : ℝ) / S48R :=
  div_nonneg (by exact_mod_cast Int64.le_iff_toInt_le.mp h) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le

theorem nk48_int64_toReal_nonpos {a : Int64} (h : a ≤ (0 : Int64)) :
    (a.toInt : ℝ) / S48R ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast Int64.le_iff_toInt_le.mp h) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le

theorem nk48_int64_toReal_pos {a : Int64} (h : (0 : Int64) < a) :
    0 < (a.toInt : ℝ) / S48R :=
  div_pos (by exact_mod_cast Int64.lt_iff_toInt_lt.mp h) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos

theorem nk48_int64_toReal_neg {a : Int64} (h : a < (0 : Int64)) :
    (a.toInt : ℝ) / S48R < 0 :=
  div_neg_of_neg_of_pos (by exact_mod_cast Int64.lt_iff_toInt_lt.mp h) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos

theorem nk48_int64_toInt_max (a b : Int64) : (max a b).toInt = max a.toInt b.toInt := by
  change (if a ≤ b then b else a).toInt = max a.toInt b.toInt
  split_ifs with h
  · exact (max_eq_right (Int64.le_iff_toInt_le.mp h)).symm
  · exact (max_eq_left (le_of_not_ge fun h' => h (Int64.le_iff_toInt_le.mpr h'))).symm

theorem nk48_int64_toInt_min (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  change (if a ≤ b then a else b).toInt = min a.toInt b.toInt
  split_ifs with h
  · exact (min_eq_left (Int64.le_iff_toInt_le.mp h)).symm
  · exact (min_eq_right (le_of_not_ge fun h' => h (Int64.le_iff_toInt_le.mpr h'))).symm

theorem nk48_isValid_bounds {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} (h : a.isValid = true) :
    -2305843009213693952 ≤ a.lo.toInt ∧ a.lo.toInt ≤ a.hi.toInt ∧ a.hi.toInt ≤ 2305843009213693952 := by
  have h' : (trIv48 a).isValid = true := by rw [← trIv48_isValid]; exact h
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff] at h'
  dsimp only [trIv48] at h'
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq] at h'
  exact h'

theorem nk48_isValid_mk {a : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h1 : -2305843009213693952 ≤ a.lo.toInt) (h2 : a.lo.toInt ≤ a.hi.toInt)
    (h3 : a.hi.toInt ≤ 2305843009213693952) : a.isValid = true := by
  have h' : (trIv48 a).isValid = true := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff,
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq]
    exact ⟨h1, h2, h3⟩
  rwa [← trIv48_isValid] at h'

theorem nk48_S48_toInt : NativeKernel.VoronoiK2.Iv48Core.S48.toInt = 281474976710656 := by decide
theorem nk48_piLo48_toInt : NativeKernel.VoronoiK2.Iv48Core.piLo48.toInt = 884279719003555 := by decide
theorem nk48_piHi48_toInt : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt = 884279719003556 := by decide
theorem nk48_halfPiLo48_toInt : NativeKernel.VoronoiK2.Iv48Core.halfPiLo48.toInt = 442139859501777 := by decide
theorem nk48_halfPiHi48_toInt : NativeKernel.VoronoiK2.Iv48Core.halfPiHi48.toInt = 442139859501778 := by decide
theorem nk48_LIM48_toInt : NativeKernel.VoronoiK2.Iv48Core.LIM48.toInt = 2305843009213693952 := by decide
theorem nk48_NEG_LIM48_toInt : NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48.toInt = -2305843009213693952 := by decide

theorem nk48_S48R_eq : S48R = 281474976710656 := by
  unfold S48R DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R; norm_num

theorem nk48_absMaxU_bound {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} (hv : a.isValid = true)
    {x : ℝ} (hx : nk48Contains a x) :
    |x| ≤ ((a.absMaxU.toNat : Nat) : ℝ) / S48R := by
  have hb := nk48_isValid_bounds hv
  rw [trIv48_absMaxU]
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.absMaxU
  have hloA := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (a := a.lo) (by omega)
  have hhiA := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (a := a.hi) (by omega)
  have hmax : (max (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 a.lo) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 a.hi)).toNat =
      max a.lo.toInt.natAbs a.hi.toInt.natAbs := by
    change (if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 a.lo ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 a.hi
            then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 a.hi else DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 a.lo).toNat = _
    split_ifs with h
    · rw [hhiA]; exact (max_eq_right (by have := UInt64.le_iff_toNat_le.mp h; omega)).symm
    · rw [hloA]; exact (max_eq_left (by have : ¬((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 a.lo).toNat ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 a.hi).toNat) := fun h' => h (UInt64.le_iff_toNat_le.mpr h'); omega)).symm
  dsimp only [nk48Contains, trIv48] at hx ⊢
  rw [hmax]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : -((max a.lo.toInt.natAbs a.hi.toInt.natAbs : Nat) : Int) ≤ a.lo.toInt := by omega
    have h2 : -((max a.lo.toInt.natAbs a.hi.toInt.natAbs : Nat) : ℝ) / S48R ≤ (a.lo.toInt : ℝ) / S48R :=
      div_le_div_of_nonneg_right (by exact_mod_cast h1) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
    rw [neg_div] at h2; exact h2.trans hx.1
  · have h1 : a.hi.toInt ≤ ((max a.lo.toInt.natAbs a.hi.toInt.natAbs : Nat) : Int) := by omega
    have h1R : (a.hi.toInt : ℝ) ≤ ((max a.lo.toInt.natAbs a.hi.toInt.natAbs : Nat) : ℝ) := by
      have : (a.hi.toInt : ℝ) ≤ (((max a.lo.toInt.natAbs a.hi.toInt.natAbs : Nat) : Int) : ℝ) := Int.cast_le.mpr h1
      simpa using this
    have h2 : (a.hi.toInt : ℝ) / S48R ≤ ((max a.lo.toInt.natAbs a.hi.toInt.natAbs : Nat) : ℝ) / S48R :=
      div_le_div_of_nonneg_right h1R DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
    exact hx.2.trans h2

structure BoundaryIv48Valid (sp : BoundarySpec) (p : NativeKernel.VoronoiK2.BoundaryIv)
    (p48 : NativeKernel.VoronoiK2.Iv48Core.BoundaryIv48) (c2Ok : Bool) : Prop where
  hp_src : (toNKBoundarySpec sp).toIv = some p
  hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)
  hvalid : p48.valid = true
  vQ : p48.Q.isValid = true
  vQ2p1 : p48.Q2p1.isValid = true
  vTwoQ : p48.twoQ.isValid = true
  vAlpha : p48.alpha.isValid = true
  vDMax : p48.dMax.isValid = true
  vSMax : p48.sMax.isValid = true
  vL : p48.L.isValid = true
  vPi : p48.pi.isValid = true
  vPj : p48.pj.isValid = true
  vLx : p48.lx.isValid = true
  vLe : p48.le.isValid = true
  vP1i : p48.p1i.isValid = true
  vP1j : p48.p1j.isValid = true
  vP2i : p48.p2i.isValid = true
  vP2j : p48.p2j.isValid = true
  vWi : p48.wi.isValid = true
  vWj : p48.wj.isValid = true
  vLMaxSq : p48.lMaxSq.isValid = true
  vNegPiPi : p48.negPiPi.isValid = true
  vNegPjPi : p48.negPjPi.isValid = true
  vPMin : p48.pMin.isValid = true
  vDpJI : p48.dpJI.isValid = true
  vDpIJ : p48.dpIJ.isValid = true
  cQ : nk48Contains p48.Q ((sp.qNum : ℝ) / (sp.qDen : ℝ))
  cQ2p1 : nk48Contains p48.Q2p1 (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 + 1)
  cTwoQ : nk48Contains p48.twoQ (2 * ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
  cAlpha : nk48Contains p48.alpha (alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
  cDMax : nk48Contains p48.dMax (xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
  cSMax : nk48Contains p48.sMax (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
  cL : nk48Contains p48.L (sp.L : ℝ)
  cPi : nk48Contains p48.pi (sp.pi : ℝ)
  cPj : nk48Contains p48.pj (sp.pj : ℝ)
  cLx : nk48Contains p48.lx (sp.lx : ℝ)
  cLe : nk48Contains p48.le (sp.le : ℝ)
  cP1i : nk48Contains p48.p1i (sp.p1i : ℝ)
  cP1j : nk48Contains p48.p1j (sp.p1j : ℝ)
  cP2i : nk48Contains p48.p2i (sp.p2i : ℝ)
  cP2j : nk48Contains p48.p2j (sp.p2j : ℝ)
  cWi : nk48Contains p48.wi (sp.wi : ℝ)
  cWj : nk48Contains p48.wj (sp.wj : ℝ)
  cLMaxSq : nk48Contains p48.lMaxSq (sp.lMaxSq : ℝ)
  cNegPiPi : nk48Contains p48.negPiPi (-(sp.pi : ℝ) * Real.pi)
  cNegPjPi : nk48Contains p48.negPjPi (-(sp.pj : ℝ) * Real.pi)
  cPMin : nk48Contains p48.pMin (min (sp.pi : ℝ) (sp.pj : ℝ))
  cDpJI : nk48Contains p48.dpJI ((sp.pj : ℝ) - (sp.pi : ℝ))
  cDpIJ : nk48Contains p48.dpIJ ((sp.pi : ℝ) - (sp.pj : ℝ))
  hPhiI : p48.qPhiI = NativeKernel.VoronoiK2.Iv48Core.mkQuadCoeff48 p48.p2i p48.p1i
  hPhiJ : p48.qPhiJ = NativeKernel.VoronoiK2.Iv48Core.mkQuadCoeff48 p48.p2j p48.p1j
  hEdge : p48.qEdge = NativeKernel.VoronoiK2.Iv48Core.mkQuadCoeff48
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg p48.lx) (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg p48.le)
  hEnf : p48.enforceLo = sp.enforceLo
  hCutEq : p48.cutMult = sp.cutMult
  hCutLe : p48.cutMult ≤ 1000
  hAlphaNn : (0 : Int64) ≤ p48.alpha.lo
  hCutBd : Int.ofNat (2 + p48.cutMult) * p48.alpha.hi.toInt ≤ 2305843009213693952
  hCutLo : (p48.cutTermLo.toInt : ℝ) / S48R ≤ (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ))
  hCutHi : (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ≤ (p48.cutTermHi.toInt : ℝ) / S48R
  hCutLoBd : 0 ≤ p48.cutTermLo.toInt ∧ p48.cutTermLo.toInt ≤ 2305843009213693952
  hCutHiBd : 0 ≤ p48.cutTermHi.toInt ∧ p48.cutTermHi.toInt ≤ 2305843009213693952
  hDMaxGridGe : xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ≤ (p48.dMaxGrid.toInt : ℝ) / S48R
  hDMaxGridLe : p48.dMaxGrid ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48
  hDMaxGridEq : p48.dMaxGrid =
    let r := (p48.dMax.hi.toUInt64 % (2048 : UInt64)).toInt64
    if r == (0 : Int64) then p48.dMax.hi else p48.dMax.hi + ((2048 : Int64) - r)
  hDMaxHiLe : p48.dMax.hi ≤ p48.dMaxGrid
  hDMaxLoNn : (0 : Int64) ≤ p48.dMax.lo
  hQLoNn : (0 : Int64) ≤ p48.Q.lo
  hN30Eq : p48.isN30Q = true →
    ∃ sc, NativeKernel.VoronoiK2.n30ScaleConsts = some sc ∧
      p48.Q = NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.qIv ∧
      p48.Q2p1 = NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.q2p1 ∧
      p48.twoQ = NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.twoQ ∧
      p48.alpha = NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.alphaIv ∧
      p48.dMax = NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.dMaxIv
  hSymPhi : p48.symPhi = true → sp.p1i = sp.p1j ∧ sp.p2i = sp.p2j
  hC2Eq : p48.corner2AlphaOk = c2Ok

theorem nk_boundarySpec_toIv_fields {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) :
    (p.isN30Q = true →
      ∃ sc, NativeKernel.VoronoiK2.n30ScaleConsts = some sc ∧
        p.Q = sc.qIv ∧ p.Q2p1 = sc.q2p1 ∧ p.twoQ = sc.twoQ ∧ p.alpha = sc.alphaIv ∧ p.dMax = sc.dMaxIv) ∧
    (p.symPhi = true → sp.p1i = sp.p1j ∧ sp.p2i = sp.p2j) ∧
    (0 ≤ p.dMax.lo) ∧ (0 ≤ p.Q.lo) := by
  unfold NativeKernel.VoronoiK2.BoundarySpec.toIv at hp_src
  dsimp only [toNKBoundarySpec] at hp_src
  split at hp_src
  · cases hp_src
  · rename_i hbad
    have hbad' : 0 < sp.qDen ∧ sp.qDen < sp.qNum := by
      simp only [Bool.or_eq_true, not_or] at hbad
      exact ⟨lt_of_not_ge fun h => hbad.1 (decide_eq_true h), lt_of_not_ge fun h => hbad.2 (decide_eq_true h)⟩
    have hbis_nn : ∀ {cL cH : Int → Bool} {n lo hi : Int} {k : Nat},
        0 ≤ lo → 0 ≤ hi →
        0 ≤ (NativeKernel.VoronoiK2.FixedIv.bisectBracket cL cH k lo hi).1 := by
      intro cL cH n lo hi k; induction k generalizing lo hi with
      | zero => intro hlo _; exact hlo
      | succ k ih =>
        intro hlo hhi
        unfold NativeKernel.VoronoiK2.FixedIv.bisectBracket; dsimp only
        by_cases h1 : hi - lo ≤ 1
        · rw [ite_eq_left h1]; exact hlo
        · rw [ite_eq_right h1]
          have hm : 0 ≤ NativeKernel.VoronoiK2.fdivPos (lo + hi) 2 := by
            rw [nk_fdivPos_eq]; unfold fdivPos; omega
          by_cases hcL : cL (NativeKernel.VoronoiK2.fdivPos (lo + hi) 2) = true
          · rw [ite_eq_left hcL]; exact ih hm hhi
          · rw [ite_eq_right hcL]
            by_cases hcH : cH (NativeKernel.VoronoiK2.fdivPos (lo + hi) 2) = true
            · rw [ite_eq_left hcH]; exact ih hlo hm
            · rw [ite_eq_right hcH]; exact hlo
    have htry_nn : ∀ {cL cH : Int → Bool} {est loDom hiDom : Int} {ms : List Int} {pr : Int × Int},
        0 ≤ loDom → NativeKernel.VoronoiK2.FixedIv.tryMargins cL cH est loDom hiDom ms = some pr →
        0 ≤ pr.1 := by
      intro cL cH est loDom hiDom ms; induction ms with
      | nil => intro pr _ h; cases h
      | cons m ms ih =>
        intro pr hlo h
        unfold NativeKernel.VoronoiK2.FixedIv.tryMargins at h; dsimp only at h
        by_cases hc : (cL (max loDom (est - m)) && cH (min hiDom (est + m))) = true
        · rw [ite_eq_left hc] at h; simp only [Option.some.injEq] at h; subst h; exact le_trans hlo (le_max_left _ _)
        · rw [ite_eq_right hc] at h; exact ih hlo h
    have hacosPt_nn : ∀ y : Int, 0 ≤ (NativeKernel.VoronoiK2.FixedIv.acosPtRaw y).lo := by
      intro y
      unfold NativeKernel.VoronoiK2.FixedIv.acosPtRaw
      have hf_nn : 0 ≤ (NativeKernel.VoronoiK2.FixedIv.findAcosBracket y).1 := by
        unfold NativeKernel.VoronoiK2.FixedIv.findAcosBracket; dsimp only
        have hpiLo_nn : 0 ≤ NativeKernel.VoronoiK2.piLo := by decide
        have hhpLo_nn : 0 ≤ NativeKernel.VoronoiK2.halfPiLo := by decide
        have hpiHi_nn : 0 ≤ NativeKernel.VoronoiK2.piHi := by decide
        by_cases h1 : NativeKernel.VoronoiK2.S ≤ y
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1]
          by_cases h2 : y ≤ -NativeKernel.VoronoiK2.S
          · rw [ite_eq_left h2]; exact hpiLo_nn
          · rw [ite_eq_right h2]
            by_cases h3 : (y == 0) = true
            · rw [ite_eq_left h3]; exact hhpLo_nn
            · rw [ite_eq_right h3]
              cases ht : NativeKernel.VoronoiK2.FixedIv.tryMargins _ _ _ 0 NativeKernel.VoronoiK2.piHi [16, 256, 4096, 65536] with
              | some pr => exact htry_nn le_rfl ht
              | none => exact hbis_nn (n := 0) le_rfl hpiHi_nn
      rcases hfb : NativeKernel.VoronoiK2.FixedIv.findAcosBracket y with ⟨lo, hi⟩
      rw [hfb] at hf_nn; dsimp only at hf_nn
      split <;> [exact hf_nn; exact le_rfl]
    have hacos_nn : ∀ {a r : NativeKernel.VoronoiK2.FixedIv},
        NativeKernel.VoronoiK2.FixedIv.acos a = some r → 0 ≤ r.lo := by
      intro a r ha
      unfold NativeKernel.VoronoiK2.FixedIv.acos at ha
      by_cases h1 : (decide (a.lo < -NativeKernel.VoronoiK2.S) || decide (NativeKernel.VoronoiK2.S < a.hi) || decide (a.hi < a.lo)) = true
      · rw [ite_eq_left h1] at ha; cases ha
      · rw [ite_eq_right h1] at ha
        by_cases h2 : (a.lo == a.hi) = true
        · rw [ite_eq_left h2] at ha; simp only [Option.some.injEq] at ha; subst ha; exact hacosPt_nn a.lo
        · rw [ite_eq_right h2] at ha; simp only [Option.some.injEq] at ha; subst ha; exact hacosPt_nn a.hi
    have hq_nn : ∀ {n d : Int}, 0 < d → 0 < n → 0 ≤ (NativeKernel.VoronoiK2.FixedIv.ofFrac n d).lo := by
      intro n d hd hn
      unfold NativeKernel.VoronoiK2.FixedIv.ofFrac; rw [ite_eq_left hd]
      have hS : 0 < NativeKernel.VoronoiK2.S := by decide
      exact Int.ediv_nonneg (mul_nonneg hn.le hS.le) hd.le
    by_cases hn : (sp.qNum == 1000000000 && sp.qDen == 218039432) = true
    · rw [ite_eq_left hn] at hp_src
      cases hsc : NativeKernel.VoronoiK2.n30ScaleConsts with
      | none => rw [hsc] at hp_src; cases hp_src
      | some sc =>
        rw [hsc] at hp_src; simp only [Option.some.injEq] at hp_src; subst hp_src
        obtain ⟨_, _, _, _, _, hd, hq, _, _, _, hdm⟩ := nk_n30ScaleConsts_elim hsc
        exact ⟨fun _ => ⟨sc, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          fun hs => by simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs,
          by rw [hdm]; exact hacos_nn hd,
          by rw [hq]; exact hq_nn (by norm_num) (by norm_num)⟩
    · rw [ite_eq_right hn] at hp_src
      cases h1 : NativeKernel.VoronoiK2.FixedIv.inv (NativeKernel.VoronoiK2.FixedIv.ofFrac sp.qNum sp.qDen) with
      | none => rw [h1] at hp_src; cases hp_src
      | some invQ =>
        rw [h1] at hp_src
        cases h2 : NativeKernel.VoronoiK2.FixedIv.sqrt _ with
        | none => rw [h2] at hp_src; cases hp_src
        | some sM =>
          rw [h2] at hp_src; dsimp only at hp_src
          cases h3 : NativeKernel.VoronoiK2.FixedIv.asin invQ with
          | none => rw [h3] at hp_src; cases hp_src
          | some al =>
            rw [h3] at hp_src
            cases h4 : NativeKernel.VoronoiK2.FixedIv.acos invQ with
            | none => rw [h4] at hp_src; cases hp_src
            | some dm =>
              rw [h4] at hp_src; dsimp only at hp_src
              by_cases hg : (if (dm.hi % 1024 == 0) = true then dm.hi else dm.hi + (1024 - dm.hi % 1024)) ≤ NativeKernel.VoronoiK2.piLo
              · rw [ite_eq_left hg] at hp_src; simp only [Option.some.injEq] at hp_src; subst hp_src
                exact ⟨fun h => absurd h hn,
                  fun hs => by simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs,
                  hacos_nn h4, hq_nn hbad'.1 (by omega)⟩
              · rw [ite_eq_right hg] at hp_src; cases hp_src

theorem toBoundaryIv48_valid {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {c2Ok : Bool}
    (hv : (NativeKernel.VoronoiK2.Iv48Core.toBoundaryIv48 p c2Ok).valid = true) :
    BoundaryIv48Valid sp p (NativeKernel.VoronoiK2.Iv48Core.toBoundaryIv48 p c2Ok) c2Ok := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  obtain ⟨hn30_f, hsym_f, hdmLo64_nn, hQLo64_nn⟩ := nk_boundarySpec_toIv_fields hp_src
  unfold NativeKernel.VoronoiK2.Iv48Core.toBoundaryIv48 at hv ⊢
  dsimp only at hv ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨vQ, vQ2p1⟩, vTwoQ⟩, vAlpha⟩, vDMax⟩, vSMax⟩, vL⟩, vPi⟩, vPj⟩, vLx⟩, vLe⟩,
    vP1i⟩, vP1j⟩, vP2i⟩, vP2j⟩, vWi⟩, vWj⟩, vLMaxSq⟩, vNegPiPi⟩, vNegPjPi⟩, vPMin⟩, vDpJI⟩, vDpIJ⟩, hdGridLe⟩, hcmOk⟩
  rcases hcmOk with ⟨⟨⟨hCutLe, _⟩, hAlphaNn⟩, hCutBd⟩
  have hcutEq : p.cutMult = sp.cutMult := hfp.cut_eq
  have hcmOkB : (decide (p.cutMult ≤ 1000) && (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).isValid &&
      decide ((0 : Int64) ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).lo) &&
      decide (Int.ofNat (2 + p.cutMult) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt ≤ 2305843009213693952)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hCutLe, vAlpha⟩, hAlphaNn⟩, hCutBd⟩
  have hcm_nat_le : (p.cutMult : Int) ≤ 1000 := Int.ofNat_le.mpr hCutLe
  have hcm_nat_nn : (0 : Int) ≤ (p.cutMult : Int) := Int.natCast_nonneg _
  have hcm64_toInt : (Int64.ofInt (Int.ofNat p.cutMult)).toInt = Int.ofNat p.cutMult :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by change -(2 ^ 63 : Int) ≤ (p.cutMult : Int); linarith) (by change (p.cutMult : Int) < 2 ^ 63; linarith)
  have hAlphaB := nk48_isValid_bounds vAlpha
  have hAlphaNnI : 0 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).lo.toInt := Int64.le_iff_toInt_le.mp hAlphaNn
  have hcmLoM : (Int64.ofInt (Int.ofNat p.cutMult) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).lo).toInt =
      Int.ofNat p.cutMult * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).lo.toInt := by
    have hcm_le_2p : Int.ofNat p.cutMult ≤ Int.ofNat (2 + p.cutMult) := Int.ofNat_le.mpr (Nat.le_add_left _ _)
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_mul
      (by rw [hcm64_toInt]; change -(2 ^ 63 : Int) ≤ (p.cutMult : Int) * _; have : 0 ≤ (p.cutMult : Int) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).lo.toInt := Int.mul_nonneg hcm_nat_nn hAlphaNnI; omega)
      (by rw [hcm64_toInt]; change (p.cutMult : Int) * _ < 2 ^ 63; have : (p.cutMult : Int) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).lo.toInt ≤ (p.cutMult : Int) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt := Int.mul_le_mul_of_nonneg_left hAlphaB.2.1 hcm_nat_nn; have : (p.cutMult : Int) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt ≤ Int.ofNat (2 + p.cutMult) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt := Int.mul_le_mul_of_nonneg_right hcm_le_2p (by omega); omega), hcm64_toInt]
  have hcmHiM : (Int64.ofInt (Int.ofNat p.cutMult) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi).toInt =
      Int.ofNat p.cutMult * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt := by
    have hcm_le_2p : Int.ofNat p.cutMult ≤ Int.ofNat (2 + p.cutMult) := Int.ofNat_le.mpr (Nat.le_add_left _ _)
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_mul
      (by rw [hcm64_toInt]; change -(2 ^ 63 : Int) ≤ (p.cutMult : Int) * _; have : 0 ≤ (p.cutMult : Int) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt := Int.mul_nonneg hcm_nat_nn (by omega); omega)
      (by rw [hcm64_toInt]; change (p.cutMult : Int) * _ < 2 ^ 63; have : (p.cutMult : Int) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt ≤ Int.ofNat (2 + p.cutMult) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt := Int.mul_le_mul_of_nonneg_right hcm_le_2p (by omega); omega), hcm64_toInt]
  have hcA : nk48Contains (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha) (alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ))) :=
    nk48_contains_of_valid (nk48_ofFixedIv hfp.cAlpha) vAlpha
  have hcDM : nk48Contains (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.dMax) (xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ))) :=
    nk48_contains_of_valid (nk48_ofFixedIv hfp.cDMax) vDMax
  have hDMaxB := nk48_isValid_bounds vDMax
  have hofFixed_lo_nn : ∀ {a : NativeKernel.VoronoiK2.FixedIv},
      0 ≤ a.lo → (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv a).isValid = true →
      (0 : Int64) ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv a).lo := by
    intro a ha hva
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv at hva ⊢
    dsimp only at hva ⊢; rw [nk_fdivPos_eq, nk_cdivPos_eq] at hva ⊢
    by_cases hb : (decide (-2305843009213693952 ≤ fdivPos a.lo 65536) &&
        decide (fdivPos a.lo 65536 ≤ cdivPos a.hi 65536) &&
        decide (cdivPos a.hi 65536 ≤ 2305843009213693952)) = true
    · rw [ite_eq_left hb]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      refine Int64.le_iff_toInt_le.mpr ?_
      change (0 : Int) ≤ (Int64.ofInt (fdivPos a.lo 65536)).toInt
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by omega) (by omega)]
      exact Int.ediv_nonneg ha (by norm_num)
    · rw [ite_eq_right hb] at hva; exact absurd hva (by rw [nk48_bad_isValid]; decide)
  have hdmLo_nn : (0 : Int64) ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.dMax).lo := hofFixed_lo_nn hdmLo64_nn vDMax
  have hdmHi_nn : 0 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.dMax).hi.toInt := by
    have h0 := Int64.le_iff_toInt_le.mp hdmLo_nn; change 0 ≤ _ at h0; omega
  have hDGrid_ge : (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.dMax).hi ≤
      (let r := ((NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.dMax).hi.toUInt64 % (2048 : UInt64)).toInt64
       if r == (0 : Int64) then (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.dMax).hi
       else (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.dMax).hi + ((2048 : Int64) - r)) := by
    dsimp only
    set dh := (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.dMax).hi
    have hu := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toUInt64_toNat hdmHi_nn
    have hrm : (dh.toUInt64 % (2048 : UInt64)).toNat = dh.toUInt64.toNat % 2048 := by
      rw [UInt64.toNat_mod]; rfl
    have hrI : (dh.toUInt64 % (2048 : UInt64)).toInt64.toInt = dh.toInt % 2048 := by
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (by rw [hrm]; omega), hrm, Int.natCast_emod, hu]; rfl
    split_ifs
    · exact Int64.le_refl _
    · refine Int64.le_iff_toInt_le.mpr ?_
      have h2048I : (2048 : Int64).toInt = 2048 := by decide
      have hs : ((2048 : Int64) - (dh.toUInt64 % (2048 : UInt64)).toInt64).toInt = 2048 - dh.toInt % 2048 := by
        rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by rw [h2048I, hrI]; omega) (by rw [h2048I, hrI]; omega), h2048I, hrI]
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega), hs]; omega
  refine {
    hp_src := hp_src, hQ := hfp.hQ
    hvalid := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨vQ, vQ2p1⟩, vTwoQ⟩, vAlpha⟩, vDMax⟩, vSMax⟩, vL⟩, vPi⟩, vPj⟩, vLx⟩, vLe⟩,
        vP1i⟩, vP1j⟩, vP2i⟩, vP2j⟩, vWi⟩, vWj⟩, vLMaxSq⟩, vNegPiPi⟩, vNegPjPi⟩, vPMin⟩, vDpJI⟩, vDpIJ⟩, hdGridLe⟩,
        ⟨⟨⟨hCutLe, vAlpha⟩, hAlphaNn⟩, hCutBd⟩⟩
    vQ, vQ2p1, vTwoQ, vAlpha, vDMax, vSMax, vL, vPi, vPj, vLx, vLe, vP1i, vP1j, vP2i, vP2j, vWi, vWj,
    vLMaxSq, vNegPiPi, vNegPjPi, vPMin, vDpJI, vDpIJ
    cQ := nk48_contains_of_valid (nk48_ofFixedIv hfp.cQ) vQ
    cQ2p1 := nk48_contains_of_valid (nk48_ofFixedIv hfp.cQ2p1) vQ2p1
    cTwoQ := nk48_contains_of_valid (nk48_ofFixedIv hfp.cTwoQ) vTwoQ
    cAlpha := hcA
    cDMax := hcDM
    cSMax := nk48_contains_of_valid (nk48_ofFixedIv hfp.cSMax) vSMax
    cL := nk48_contains_of_valid (nk48_ofFixedIv hfp.cL) vL
    cPi := nk48_contains_of_valid (nk48_ofFixedIv hfp.cpi) vPi
    cPj := nk48_contains_of_valid (nk48_ofFixedIv hfp.cpj) vPj
    cLx := nk48_contains_of_valid (nk48_ofFixedIv hfp.clx) vLx
    cLe := nk48_contains_of_valid (nk48_ofFixedIv hfp.cle) vLe
    cP1i := nk48_contains_of_valid (nk48_ofFixedIv hfp.cp1i) vP1i
    cP1j := nk48_contains_of_valid (nk48_ofFixedIv hfp.cp1j) vP1j
    cP2i := nk48_contains_of_valid (nk48_ofFixedIv hfp.cp2i) vP2i
    cP2j := nk48_contains_of_valid (nk48_ofFixedIv hfp.cp2j) vP2j
    cWi := nk48_contains_of_valid (nk48_ofFixedIv hfp.cwi) vWi
    cWj := nk48_contains_of_valid (nk48_ofFixedIv hfp.cwj) vWj
    cLMaxSq := nk48_contains_of_valid (nk48_ofFixedIv hfp.cLMaxSq) vLMaxSq
    cNegPiPi := nk48_contains_of_valid (nk48_ofFixedIv hfp.cNegPiPi) vNegPiPi
    cNegPjPi := nk48_contains_of_valid (nk48_ofFixedIv hfp.cNegPjPi) vNegPjPi
    cPMin := nk48_contains_of_valid (nk48_ofFixedIv hfp.cPMin) vPMin
    cDpJI := nk48_contains_of_valid (nk48_ofFixedIv hfp.cDpJI) vDpJI
    cDpIJ := nk48_contains_of_valid (nk48_ofFixedIv hfp.cDpIJ) vDpIJ
    hPhiI := rfl, hPhiJ := rfl, hEdge := rfl
    hEnf := hfp.enf_eq, hCutEq := hcutEq, hCutLe := hCutLe
    hAlphaNn := hAlphaNn, hCutBd := hCutBd
    hCutLo := by
      simp only [hcmOkB, ↓reduceIte]; rw [hcmLoM, ← hcutEq]
      push_cast; rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hcA.1 (Nat.cast_nonneg _)
    hCutHi := by
      simp only [hcmOkB, ↓reduceIte]; rw [hcmHiM, ← hcutEq]
      push_cast; rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hcA.2 (Nat.cast_nonneg _)
    hCutLoBd := by
      simp only [hcmOkB, ↓reduceIte]; rw [hcmLoM]
      have hcm_le_2p : Int.ofNat p.cutMult ≤ Int.ofNat (2 + p.cutMult) := Int.ofNat_le.mpr (Nat.le_add_left _ _)
      refine ⟨Int.mul_nonneg hcm_nat_nn hAlphaNnI, ?_⟩
      calc Int.ofNat p.cutMult * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).lo.toInt
          ≤ Int.ofNat p.cutMult * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt :=
            Int.mul_le_mul_of_nonneg_left hAlphaB.2.1 hcm_nat_nn
        _ ≤ Int.ofNat (2 + p.cutMult) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt :=
            Int.mul_le_mul_of_nonneg_right hcm_le_2p (by omega)
        _ ≤ 2305843009213693952 := hCutBd
    hCutHiBd := by
      simp only [hcmOkB, ↓reduceIte]; rw [hcmHiM]
      have hcm_le_2p : Int.ofNat p.cutMult ≤ Int.ofNat (2 + p.cutMult) := Int.ofNat_le.mpr (Nat.le_add_left _ _)
      refine ⟨Int.mul_nonneg hcm_nat_nn (by omega), ?_⟩
      calc Int.ofNat p.cutMult * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt
          ≤ Int.ofNat (2 + p.cutMult) * (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv p.alpha).hi.toInt :=
            Int.mul_le_mul_of_nonneg_right hcm_le_2p (by omega)
        _ ≤ 2305843009213693952 := hCutBd
    hDMaxGridGe := by simp only [vDMax, ↓reduceIte]; exact hcDM.2.trans (nk48_int64_toReal_le hDGrid_ge)
    hDMaxGridLe := by simp only [vDMax, ↓reduceIte] at hdGridLe ⊢; exact hdGridLe
    hDMaxGridEq := by simp only [vDMax, ↓reduceIte]
    hDMaxHiLe := by simp only [vDMax, ↓reduceIte]; exact hDGrid_ge
    hDMaxLoNn := hdmLo_nn
    hQLoNn := hofFixed_lo_nn hQLo64_nn vQ
    hN30Eq := fun hn => by
      obtain ⟨sc, hsc, hq, hq2, h2q, hal, hdm⟩ := hn30_f hn
      exact ⟨sc, hsc, by rw [hq], by rw [hq2], by rw [h2q], by rw [hal], by rw [hdm]⟩
    hSymPhi := hsym_f
    hC2Eq := rfl
  }

/-! ### Exact `invPos48_isSome_n30` & `sqrtPos48_isSome_n30` (zero table unfolding) -/

theorem nk48_uint64_ext {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq h)
theorem nk48_int64_ext {a b : Int64} (h : a.toInt = b.toInt) : a = b :=
  congrArg Int64.ofBitVec (BitVec.eq_of_toInt_eq h)
theorem nk48_u64_size_eq : UInt64.size = 2 ^ 64 := rfl
theorem nk48_nat_lor_shl {a b k : Nat} (hb : b < 2 ^ k) : (a <<< k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_comm a (2 ^ k), Nat.testBit_two_pow_mul_add a hb i]
  by_cases hi : i < k
  · simp [show ¬(i ≥ k) by omega, hi]
  · have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [show i ≥ k by omega, hi, hb0]

theorem nk48_lt128U_iff (a b : UInt64 × UInt64) :
    NativeKernel.VoronoiK2.Iv48Core.lt128U a b = true ↔
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U a < DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U b := by
  unfold NativeKernel.VoronoiK2.Iv48Core.lt128U DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U
  have ha2 : a.2.toNat < 2 ^ 64 := a.2.toBitVec.isLt
  have hb2 : b.2.toNat < 2 ^ 64 := b.2.toBitVec.isLt
  change a.2.toNat < 2 ^ 64 at ha2; change b.2.toNat < 2 ^ 64 at hb2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt]
  constructor
  · rintro (h | ⟨heq, hlt⟩)
    · have : (a.1.toNat + 1) * 2 ^ 64 ≤ b.1.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h
      linarith
    · rw [heq]; omega
  · intro h
    by_cases h1 : a.1.toNat < b.1.toNat
    · exact Or.inl h1
    · right
      have h1e : a.1.toNat = b.1.toNat := by
        by_contra hne
        have : (b.1.toNat + 1) * 2 ^ 64 ≤ a.1.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
        linarith
      exact ⟨nk48_uint64_ext h1e, by rw [h1e] at h; omega⟩

theorem nk48_sub128U_spec {a b : UInt64 × UInt64}
    (hle : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U b ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U a) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U (NativeKernel.VoronoiK2.Iv48Core.sub128U a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U a - DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U b := by
  have ha2 : a.2.toNat < 2 ^ 64 := a.2.toBitVec.isLt
  have hb2 : b.2.toNat < 2 ^ 64 := b.2.toBitVec.isLt
  unfold NativeKernel.VoronoiK2.Iv48Core.sub128U
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U at hle ⊢
  dsimp only at hle ⊢
  have h1le : b.1.toNat ≤ a.1.toNat := by
    by_contra hgt
    have : (a.1.toNat + 1) * 2 ^ 64 ≤ b.1.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases hlt : a.2 < b.2
  · rw [ite_eq_left hlt]
    have hltN : a.2.toNat < b.2.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    have h1lt : b.1.toNat + 1 ≤ a.1.toNat := by
      by_contra hge
      have heq : a.1.toNat = b.1.toNat := by omega
      rw [heq] at hle; omega
    have hlo : (a.2 - b.2).toNat = 2 ^ 64 + a.2.toNat - b.2.toNat := by
      rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]; omega
    have hsub1 : (a.1 - b.1).toNat = a.1.toNat - b.1.toNat :=
      UInt64.toNat_sub_of_le a.1 b.1 (UInt64.le_iff_toNat_le.mpr h1le)
    have hhi : (a.1 - b.1 - (1 : UInt64)).toNat = a.1.toNat - b.1.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le (a.1 - b.1) 1 (UInt64.le_iff_toNat_le.mpr (by rw [hsub1]; change 1 ≤ _; omega)), hsub1]; rfl
    rw [hhi, hlo]
    have heq : (a.1.toNat - b.1.toNat - 1) * 2 ^ 64 + (2 ^ 64 + a.2.toNat - b.2.toNat) +
        (b.1.toNat * 2 ^ 64 + b.2.toNat) = a.1.toNat * 2 ^ 64 + a.2.toNat := by
      zify [show 1 ≤ a.1.toNat - b.1.toNat by omega, h1le, show b.2.toNat ≤ 2 ^ 64 + a.2.toNat by omega]; ring
    exact Nat.eq_sub_of_add_eq heq
  · rw [ite_eq_right hlt]
    have hleN : b.2.toNat ≤ a.2.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr hlt; omega
    have hlo : (a.2 - b.2).toNat = a.2.toNat - b.2.toNat :=
      UInt64.toNat_sub_of_le a.2 b.2 (UInt64.le_iff_toNat_le.mpr hleN)
    have hhi : (a.1 - b.1 - (0 : UInt64)).toNat = a.1.toNat - b.1.toNat := by
      rw [UInt64.sub_zero, UInt64.toNat_sub_of_le a.1 b.1 (UInt64.le_iff_toNat_le.mpr h1le)]
    rw [hhi, hlo]
    have heq : (a.1.toNat - b.1.toNat) * 2 ^ 64 + (a.2.toNat - b.2.toNat) +
        (b.1.toNat * 2 ^ 64 + b.2.toNat) = a.1.toNat * 2 ^ 64 + a.2.toNat := by
      zify [h1le, hleN]; ring
    exact Nat.eq_sub_of_add_eq heq

theorem nk48_shr128ToU64_spec {p : UInt64 × UInt64} {s : UInt64}
    (hs1 : 0 < s.toNat) (hs2 : s.toNat < 64)
    (hfit : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U p / 2 ^ s.toNat < 2 ^ 64) :
    (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 p s).toNat =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U p / 2 ^ s.toNat := by
  unfold NativeKernel.VoronoiK2.Iv48Core.shr128ToU64
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U at hfit ⊢
  have hs0 : (s == (0 : UInt64)) = false := beq_false_of_ne (fun h => by subst h; change 0 < 0 at hs1; omega)
  have hs64 : ¬(s ≥ (64 : UInt64)) := fun h => by have : 64 ≤ s.toNat := UInt64.le_iff_toNat_le.mp h; omega
  rw [hs0]; rw [ite_eq_right (by decide)]; rw [ite_eq_right hs64]
  have hp1_lt : p.1.toNat < 2 ^ s.toNat := by
    by_contra hge
    have h1 : 2 ^ s.toNat ≤ p.1.toNat := by omega
    have h2 : 2 ^ 64 * 2 ^ s.toNat ≤ p.1.toNat * 2 ^ 64 + p.2.toNat := by
      calc 2 ^ 64 * 2 ^ s.toNat = 2 ^ s.toNat * 2 ^ 64 := mul_comm _ _
        _ ≤ p.1.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h1
        _ ≤ p.1.toNat * 2 ^ 64 + p.2.toNat := Nat.le_add_right _ _
    have h3 := Nat.div_le_div_right (c := 2 ^ s.toNat) h2
    rw [Nat.mul_div_cancel _ (by positivity)] at h3; omega
  have hsdiff : ((64 : UInt64) - s).toNat = 64 - s.toNat :=
    UInt64.toNat_sub_of_le 64 s (UInt64.le_iff_toNat_le.mpr (by change s.toNat ≤ 64; omega))
  have hshl : (p.1 <<< ((64 : UInt64) - s)).toNat = p.1.toNat * 2 ^ (64 - s.toNat) := by
    have hpm : p.1.toNat * 2 ^ (64 - s.toNat) < 2 ^ 64 := by
      have h1 : p.1.toNat * 2 ^ (64 - s.toNat) < 2 ^ s.toNat * 2 ^ (64 - s.toNat) :=
        Nat.mul_lt_mul_of_pos_right hp1_lt (by positivity)
      rwa [← Nat.pow_add, show s.toNat + (64 - s.toNat) = 64 by omega] at h1
    rw [UInt64.toNat_shiftLeft, hsdiff, Nat.mod_eq_of_lt (by omega : 64 - s.toNat < 64), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hpm
  have hshr : (p.2 >>> s).toNat = p.2.toNat / 2 ^ s.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs2, Nat.shiftRight_eq_div_pow]
  have hp2_lt : p.2.toNat / 2 ^ s.toNat < 2 ^ (64 - s.toNat) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 64 - s.toNat + s.toNat = 64 by omega]
    exact p.2.toBitVec.isLt
  rw [UInt64.toNat_or, hshl, hshr, ← Nat.shiftLeft_eq, nk48_nat_lor_shl hp2_lt]
  have hmul : p.1.toNat * 2 ^ 64 = (p.1.toNat * 2 ^ (64 - s.toNat)) * 2 ^ s.toNat := by
    rw [mul_assoc, ← Nat.pow_add, show 64 - s.toNat + s.toNat = 64 by omega]
  rw [hmul, add_comm (p.1.toNat * 2 ^ (64 - s.toNat) * 2 ^ s.toNat), Nat.add_mul_div_right _ _ (by positivity), add_comm]

theorem nk48_bitLen64_spec {x : UInt64} (hx : 0 < x.toNat) :
    let b := (NativeKernel.VoronoiK2.Iv48Core.bitLen64 x).toNat
    1 ≤ b ∧ b ≤ 64 ∧ 2 ^ (b - 1) ≤ x.toNat ∧ x.toNat < 2 ^ b := by
  have hne : (x == (0 : UInt64)) = false := beq_false_of_ne (fun h => by subst h; change 0 < 0 at hx; omega)
  have hchain : ∀ (p : UInt64 × UInt64) (k : Nat), 0 < k → k ≤ 32 → p.2.toNat + 2 * k ≤ 64 →
      0 < p.1.toNat → p.1.toNat < 2 ^ (2 * k) →
      2 ^ p.2.toNat * p.1.toNat ≤ x.toNat → x.toNat < 2 ^ p.2.toNat * (p.1.toNat + 1) →
      let q := if p.1 ≥ ((1 : UInt64) <<< (UInt64.ofNat k)) then (p.1 >>> (UInt64.ofNat k), p.2 + UInt64.ofNat k) else p
      0 < q.1.toNat ∧ q.1.toNat < 2 ^ k ∧ q.2.toNat ≤ p.2.toNat + k ∧
      2 ^ q.2.toNat * q.1.toNat ≤ x.toNat ∧ x.toNat < 2 ^ q.2.toNat * (q.1.toNat + 1) := by
    intro p k hk0 hk32 hnk hp0 hpu hlo hhi
    have hk_lt : k < 64 := by omega
    have hok : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by rw [nk48_u64_size_eq]; omega)
    have hpow : ((1 : UInt64) <<< (UInt64.ofNat k)).toNat = 2 ^ k := by
      rw [UInt64.toNat_shiftLeft, hok, Nat.mod_eq_of_lt hk_lt, Nat.shiftLeft_eq]
      change 1 * 2 ^ k % 2 ^ 64 = 2 ^ k
      rw [one_mul]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk_lt)
    by_cases hge : p.1 ≥ ((1 : UInt64) <<< (UInt64.ofNat k))
    · have hgeN : 2 ^ k ≤ p.1.toNat := by have := UInt64.le_iff_toNat_le.mp hge; rwa [hpow] at this
      rw [ite_eq_left hge]
      have hsh : (p.1 >>> (UInt64.ofNat k)).toNat = p.1.toNat / 2 ^ k := by
        rw [UInt64.toNat_shiftRight, hok, Nat.mod_eq_of_lt hk_lt, Nat.shiftRight_eq_div_pow]
      have hna : (p.2 + UInt64.ofNat k).toNat = p.2.toNat + k := by
        rw [UInt64.toNat_add, hok, Nat.mod_eq_of_lt (by omega)]
      dsimp only; rw [hsh, hna]
      refine ⟨Nat.div_pos hgeN (by positivity),
        Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, show k + k = 2 * k by omega]), le_rfl, ?_, ?_⟩
      · calc 2 ^ (p.2.toNat + k) * (p.1.toNat / 2 ^ k)
            = 2 ^ p.2.toNat * (2 ^ k * (p.1.toNat / 2 ^ k)) := by rw [Nat.pow_add, mul_assoc]
          _ ≤ 2 ^ p.2.toNat * p.1.toNat := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
          _ ≤ x.toNat := hlo
      · calc x.toNat < 2 ^ p.2.toNat * (p.1.toNat + 1) := hhi
          _ ≤ 2 ^ p.2.toNat * (2 ^ k * (p.1.toNat / 2 ^ k + 1)) :=
              Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (by positivity))
          _ = 2 ^ (p.2.toNat + k) * (p.1.toNat / 2 ^ k + 1) := by rw [Nat.pow_add, mul_assoc]
    · have hltN : p.1.toNat < 2 ^ k := by
        have := mt UInt64.le_iff_toNat_le.mpr hge; rw [hpow] at this; omega
      rw [ite_eq_right hge]; exact ⟨hp0, hltN, Nat.le_add_right _ _, hlo, hhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.bitLen64
  rw [hne]; dsimp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := hchain (x, 0) 32 (by omega) (by omega) (by change 0 + 64 ≤ 64; omega) hx x.toBitVec.isLt (by simp) (by simp)
  dsimp only at h1
  set p1 := if x ≥ ((1 : UInt64) <<< (32 : UInt64)) then (x >>> (32 : UInt64), (32 : UInt64)) else (x, (0 : UInt64))
  have hp1_eq : p1 = (if x ≥ ((1 : UInt64) <<< (UInt64.ofNat 32)) then (x >>> (UInt64.ofNat 32), (0 : UInt64) + UInt64.ofNat 32) else (x, (0 : UInt64))) := by
    change _ = if x ≥ (1 : UInt64) <<< (32 : UInt64) then (x >>> (32 : UInt64), (0 : UInt64) + 32) else (x, 0)
    rw [UInt64.zero_add]
  rw [← hp1_eq] at h1
  have h1l : p1.2.toNat ≤ 32 := by have := h1.2.2.1; change p1.2.toNat ≤ 0 + 32 at this; omega
  have h2 := hchain p1 16 (by omega) (by omega) (by omega) h1.1 h1.2.1 h1.2.2.2.1 h1.2.2.2.2
  dsimp only at h2
  set p2 := if p1.1 ≥ ((1 : UInt64) <<< (16 : UInt64)) then (p1.1 >>> (16 : UInt64), p1.2 + (16 : UInt64)) else p1
  have h2l : p2.2.toNat ≤ 48 := by have : p2.2.toNat ≤ p1.2.toNat + 16 := h2.2.2.1; omega
  have h3 := hchain p2 8 (by omega) (by omega) (by omega) h2.1 h2.2.1 h2.2.2.2.1 h2.2.2.2.2
  dsimp only at h3
  set p3 := if p2.1 ≥ ((1 : UInt64) <<< (8 : UInt64)) then (p2.1 >>> (8 : UInt64), p2.2 + (8 : UInt64)) else p2
  have h3l : p3.2.toNat ≤ 56 := by have : p3.2.toNat ≤ p2.2.toNat + 8 := h3.2.2.1; omega
  have h4 := hchain p3 4 (by omega) (by omega) (by omega) h3.1 h3.2.1 h3.2.2.2.1 h3.2.2.2.2
  dsimp only at h4
  set p4 := if p3.1 ≥ ((1 : UInt64) <<< (4 : UInt64)) then (p3.1 >>> (4 : UInt64), p3.2 + (4 : UInt64)) else p3
  have h4l : p4.2.toNat ≤ 60 := by have : p4.2.toNat ≤ p3.2.toNat + 4 := h4.2.2.1; omega
  have h5 := hchain p4 2 (by omega) (by omega) (by omega) h4.1 h4.2.1 h4.2.2.2.1 h4.2.2.2.2
  dsimp only at h5
  set p5 := if p4.1 ≥ ((1 : UInt64) <<< (2 : UInt64)) then (p4.1 >>> (2 : UInt64), p4.2 + (2 : UInt64)) else p4
  have h5l : p5.2.toNat ≤ 62 := by have : p5.2.toNat ≤ p4.2.toNat + 2 := h5.2.2.1; omega
  change 1 ≤ (if p5.1 ≥ 2 then p5.2 + 2 else p5.2 + 1).toNat ∧
    (if p5.1 ≥ 2 then p5.2 + 2 else p5.2 + 1).toNat ≤ 64 ∧
    2 ^ ((if p5.1 ≥ 2 then p5.2 + 2 else p5.2 + 1).toNat - 1) ≤ x.toNat ∧
    x.toNat < 2 ^ (if p5.1 ≥ 2 then p5.2 + 2 else p5.2 + 1).toNat
  by_cases hge2 : p5.1 ≥ (2 : UInt64)
  · rw [ite_eq_left hge2]
    have hge2N : 2 ≤ p5.1.toNat := UInt64.le_iff_toNat_le.mp hge2
    have hna : (p5.2 + 2).toNat = p5.2.toNat + 2 := by
      rw [UInt64.toNat_add]; change (p5.2.toNat + 2) % 2 ^ 64 = p5.2.toNat + 2; exact Nat.mod_eq_of_lt (by omega)
    rw [hna]; refine ⟨by omega, by omega, ?_, ?_⟩
    · calc 2 ^ (p5.2.toNat + 2 - 1) = 2 ^ p5.2.toNat * 2 := by rw [show p5.2.toNat + 2 - 1 = p5.2.toNat + 1 by omega, Nat.pow_succ]
        _ ≤ 2 ^ p5.2.toNat * p5.1.toNat := Nat.mul_le_mul_left _ hge2N
        _ ≤ x.toNat := h5.2.2.2.1
    · have hlt4 : p5.1.toNat < 4 := h5.2.1
      calc x.toNat < 2 ^ p5.2.toNat * (p5.1.toNat + 1) := h5.2.2.2.2
        _ ≤ 2 ^ p5.2.toNat * 4 := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (p5.2.toNat + 2) := by rw [Nat.pow_add]
  · rw [ite_eq_right hge2]
    have hlt2N : p5.1.toNat = 1 := by
      have h1' := mt UInt64.le_iff_toNat_le.mpr hge2; change ¬(2 ≤ p5.1.toNat) at h1'
      have h0 : 0 < p5.1.toNat := h5.1; omega
    have hna : (p5.2 + 1).toNat = p5.2.toNat + 1 := by
      rw [UInt64.toNat_add]; change (p5.2.toNat + 1) % 2 ^ 64 = p5.2.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
    rw [hna]; refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [Nat.add_sub_cancel]; have : 2 ^ p5.2.toNat * p5.1.toNat ≤ x.toNat := h5.2.2.2.1; rwa [hlt2N, mul_one] at this
    · have : x.toNat < 2 ^ p5.2.toNat * (p5.1.toNat + 1) := h5.2.2.2.2; rwa [hlt2N, show (1 : Nat) + 1 = 2 by omega, ← Nat.pow_succ] at this

theorem nk48_mul128U_spec_nk (a b : UInt64) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U (NativeKernel.VoronoiK2.Iv48Core.mul128U a b) = a.toNat * b.toNat :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U_spec a b

theorem nk48_le128U_iff_nk (a b : UInt64 × UInt64) :
    NativeKernel.VoronoiK2.Iv48Core.le128U a b = true ↔
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U a ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U b :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.le128U_iff a b

theorem nk48_val128U_eq_iff (a b : UInt64 × UInt64) :
    (a == b) = true ↔ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U a = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U b := by
  have ha2 : a.2.toNat < 2 ^ 64 := a.2.toBitVec.isLt
  have hb2 : b.2.toNat < 2 ^ 64 := b.2.toBitVec.isLt
  rw [beq_iff_eq]; unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U
  constructor
  · rintro rfl; rfl
  · intro h
    have h1 : a.1.toNat = b.1.toNat := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right (2 ^ 64) hlt; linarith
      · have := Nat.mul_le_mul_right (2 ^ 64) hgt; linarith
    have h2 : a.2.toNat = b.2.toNat := by rw [h1] at h; omega
    exact Prod.ext (nk48_uint64_ext h1) (nk48_uint64_ext h2)

theorem nk48_inv48Adjust_exact {a : UInt64} (ha0 : 0 < a.toNat) (ha_hi : a.toNat < 2 ^ 63)
    (k : Nat) (q : UInt64) (hq_lo : 1 ≤ q.toNat)
    (hdist : let qt := 2 ^ 96 / a.toNat; qt ≤ q.toNat + k ∧ q.toNat ≤ qt + k)
    (hqt_hi : 2 ^ 96 / a.toNat + k + 2 < 2 ^ 64) :
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Adjust a k q).toNat = 2 ^ 96 / a.toNat := by
  induction k generalizing q with
  | zero =>
    dsimp only at hdist
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Adjust; omega
  | succ k ih =>
    dsimp only at hdist
    set tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
    have htgt : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U tgt = 2 ^ 96 := by
      unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U; decide
    have hqt_le : 2 ^ 96 / a.toNat * a.toNat ≤ 2 ^ 96 := Nat.div_mul_le_self _ _
    have hqt_gt : 2 ^ 96 < (2 ^ 96 / a.toNat + 1) * a.toNat := by
      have := Nat.lt_mul_div_succ (2 ^ 96) ha0; linarith
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Adjust; dsimp only
    by_cases h1 : NativeKernel.VoronoiK2.Iv48Core.lt128U tgt (NativeKernel.VoronoiK2.Iv48Core.mul128U q a) = true
    · rw [ite_eq_left h1]
      rw [nk48_lt128U_iff, htgt, nk48_mul128U_spec_nk] at h1
      have hgt : 2 ^ 96 / a.toNat < q.toNat := by
        by_contra hle; push Not at hle
        exact absurd (Nat.mul_le_mul_right a.toNat hle) (by omega)
      have hq1 : (q - 1).toNat = q.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le q 1 (UInt64.le_iff_toNat_le.mpr (by change 1 ≤ q.toNat; omega))]; rfl
      have hqpos : 1 ≤ 2 ^ 96 / a.toNat := Nat.div_pos (by omega : a.toNat ≤ 2 ^ 96) ha0
      exact ih (q - 1) (by rw [hq1]; omega) ⟨by rw [hq1]; omega, by rw [hq1]; omega⟩ (by omega)
    · rw [ite_eq_right h1]
      have hle1 : q.toNat * a.toNat ≤ 2 ^ 96 := by
        have := mt (nk48_lt128U_iff tgt (NativeKernel.VoronoiK2.Iv48Core.mul128U q a)).mpr h1
        rw [htgt, nk48_mul128U_spec_nk] at this; omega
      have hq_le_qt : q.toNat ≤ 2 ^ 96 / a.toNat := (Nat.le_div_iff_mul_le ha0).mpr hle1
      have hqp : (q + 1).toNat = q.toNat + 1 := by
        rw [UInt64.toNat_add]; change (q.toNat + 1) % 2 ^ 64 = q.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
      by_cases h2 : NativeKernel.VoronoiK2.Iv48Core.le128U (NativeKernel.VoronoiK2.Iv48Core.mul128U (q + 1) a) tgt = true
      · rw [ite_eq_left h2]
        rw [nk48_le128U_iff_nk, htgt, nk48_mul128U_spec_nk, hqp] at h2
        have hlt : q.toNat + 1 ≤ 2 ^ 96 / a.toNat := (Nat.le_div_iff_mul_le ha0).mpr h2
        exact ih (q + 1) (by rw [hqp]; omega) ⟨by rw [hqp]; omega, by rw [hqp]; omega⟩ (by omega)
      · rw [ite_eq_right h2]
        have hgt2 : 2 ^ 96 < (q.toNat + 1) * a.toNat := by
          have := mt (nk48_le128U_iff_nk (NativeKernel.VoronoiK2.Iv48Core.mul128U (q + 1) a) tgt).mpr h2
          rw [htgt, nk48_mul128U_spec_nk, hqp] at this; omega
        by_contra hne
        have : q.toNat + 1 ≤ 2 ^ 96 / a.toNat := by omega
        exact absurd (Nat.mul_le_mul_right a.toNat this) (by omega)

theorem nk48_inv48Newton_step_err {a s denom q : UInt64}
    (ha_lo : 3 * 2 ^ 48 ≤ a.toNat) (ha_hi : a.toNat ≤ 6 * 2 ^ 48)
    (hs_eq : s.toNat = (NativeKernel.VoronoiK2.Iv48Core.bitLen64 a).toNat - 28)
    (hbits : 50 ≤ (NativeKernel.VoronoiK2.Iv48Core.bitLen64 a).toNat ∧
             (NativeKernel.VoronoiK2.Iv48Core.bitLen64 a).toNat ≤ 51)
    (hden_eq : denom.toNat = a.toNat / 2 ^ s.toNat)
    (hden_lo : 2 ^ 27 ≤ denom.toNat) (hden_hi : denom.toNat < 2 ^ 28)
    (_hq_lo : 2 ^ 48 / 6 - 100000 ≤ q.toNat) (_hq_hi : q.toNat ≤ 2 ^ 48 / 3 + 100000)
    (herr : q.toNat ≤ 2 ^ 96 / a.toNat + 100000 ∧ 2 ^ 96 / a.toNat ≤ q.toNat + 100000) :
    let q' := NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom 1 q
    q'.toNat ≤ 2 ^ 96 / a.toNat + 4 ∧ 2 ^ 96 / a.toNat ≤ q'.toNat + 4 := by
  have ha0 : 0 < a.toNat := by omega
  have hqt_lo : 2 ^ 96 / (6 * 2 ^ 48) ≤ 2 ^ 96 / a.toNat := Nat.div_le_div_left ha_hi ha0
  have hqt_hi : 2 ^ 96 / a.toNat ≤ 2 ^ 96 / (3 * 2 ^ 48) := Nat.div_le_div_left ha_lo (by norm_num)
  have hs_bnd : 22 ≤ s.toNat ∧ s.toNat ≤ 23 := by omega
  have hdenom_mul : denom.toNat * 2 ^ s.toNat ≤ a.toNat ∧ a.toNat < (denom.toNat + 1) * 2 ^ s.toNat := by
    rw [hden_eq]
    exact ⟨Nat.div_mul_le_self _ _, by have := Nat.lt_mul_div_succ a.toNat (by positivity : 0 < 2 ^ s.toNat); linarith⟩
  have hstep_bnd : ∀ d : UInt64 × UInt64,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d ≤ 100001 * a.toNat →
      let dq := max (1 : UInt64) (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 d s / denom)
      dq.toNat ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / a.toNat + 1 ∧
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / a.toNat ≤ dq.toNat + 2 := by
    intro d hd
    have hfit : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / 2 ^ s.toNat < 2 ^ 64 := by
      have h1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d ≤ 100001 * (6 * 2 ^ 48) := hd.trans (Nat.mul_le_mul_left _ ha_hi)
      have h2 : 2 ^ 22 ≤ 2 ^ s.toNat := Nat.pow_le_pow_right (by omega) hs_bnd.1
      have h3 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / 2 ^ s.toNat ≤ (100001 * (6 * 2 ^ 48)) / 2 ^ 22 :=
        Nat.div_le_div h1 h2 (by norm_num)
      omega
    have hsh := nk48_shr128ToU64_spec (by omega) (by omega) hfit
    have hdv_toNat : (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 d s / denom).toNat =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (denom.toNat * 2 ^ s.toNat) := by
      rw [UInt64.toNat_div, hsh, Nat.div_div_eq_div_mul, mul_comm (2 ^ s.toNat)]
    have hdq_eq : (max (1 : UInt64) (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 d s / denom)).toNat =
        max 1 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (denom.toNat * 2 ^ s.toNat)) := by
      change (if (1 : UInt64) ≤ _ then _ else (1 : UInt64)).toNat = _
      split_ifs with h
      · have hN := UInt64.le_iff_toNat_le.mp h; rw [hdv_toNat] at hN ⊢; change 1 ≤ _ at hN; exact (max_eq_right hN).symm
      · have hN := mt UInt64.le_iff_toNat_le.mpr h; rw [hdv_toNat] at hN; change ¬(1 ≤ _) at hN; change 1 = _; exact (max_eq_left (Nat.le_of_not_gt (fun hg => hN hg.le))).symm
    dsimp only; rw [hdq_eq]
    have hlo_q : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / a.toNat ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (denom.toNat * 2 ^ s.toNat) :=
      Nat.div_le_div_left hdenom_mul.1 (Nat.mul_pos (by omega) (by positivity))
    have hq_le : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / a.toNat ≤ 100001 :=
      (Nat.div_le_div_right hd).trans (by rw [Nat.mul_div_cancel _ ha0])
    have hhi_q : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (denom.toNat * 2 ^ s.toNat) ≤
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / a.toNat + 1 := by
      by_contra hgt; push Not at hgt
      set qq := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / a.toNat
      have hm1 : (qq + 2) * (denom.toNat * 2 ^ s.toNat) ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by positivity))).mp hgt
      have hm2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d < (qq + 1) * a.toNat := by
        have := Nat.lt_mul_div_succ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d) ha0; exact this.trans_eq (mul_comm _ _)
      have ha_sub : a.toNat ≤ denom.toNat * 2 ^ s.toNat + 2 ^ s.toNat := by
        have := hdenom_mul.2; rw [add_mul, one_mul] at this; omega
      have hgap : (qq + 1) * 2 ^ s.toNat < denom.toNat * 2 ^ s.toNat :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      have hmul_c := Nat.mul_le_mul_left (qq + 1) ha_sub
      rw [mul_add] at hmul_c
      have hm1' : (qq + 1) * (denom.toNat * 2 ^ s.toNat) + denom.toNat * 2 ^ s.toNat ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d := by
        have hsp : (qq + 2) * (denom.toNat * 2 ^ s.toNat) = (qq + 1) * (denom.toNat * 2 ^ s.toNat) + denom.toNat * 2 ^ s.toNat := by ring
        rw [← hsp]; exact hm1
      have hbad1 : (qq + 1) * a.toNat < (qq + 1) * (denom.toNat * 2 ^ s.toNat) + denom.toNat * 2 ^ s.toNat :=
        lt_of_le_of_lt hmul_c (Nat.add_lt_add_left hgap _)
      exact absurd (lt_of_lt_of_le hbad1 hm1') (not_lt.mpr hm2.le)
    exact ⟨max_le (Nat.succ_pos _) hhi_q, le_trans hlo_q (le_trans (le_max_right 1 _) (Nat.le_add_right _ 2))⟩
  set tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
  have htgt : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U tgt = 2 ^ 96 := by
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U; decide
  have hqt_mul : 2 ^ 96 / a.toNat * a.toNat ≤ 2 ^ 96 ∧ 2 ^ 96 < (2 ^ 96 / a.toNat + 1) * a.toNat :=
    ⟨Nat.div_mul_le_self _ _, by have := Nat.lt_mul_div_succ (2 ^ 96) ha0; linarith⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton; dsimp only
  by_cases heq : (NativeKernel.VoronoiK2.Iv48Core.mul128U q a == tgt) = true
  · rw [ite_eq_left heq]
    have hm := (nk48_val128U_eq_iff _ _).mp heq; rw [nk48_mul128U_spec_nk, htgt] at hm
    have hq_eq : q.toNat = 2 ^ 96 / a.toNat := by rw [← hm, Nat.mul_div_cancel _ ha0]
    omega
  · rw [ite_eq_right heq]
    by_cases hlt : NativeKernel.VoronoiK2.Iv48Core.lt128U (NativeKernel.VoronoiK2.Iv48Core.mul128U q a) tgt = true
    · rw [ite_eq_left hlt]
      have hprod_lt : q.toNat * a.toNat < 2 ^ 96 := by
        have := (nk48_lt128U_iff _ _).mp hlt; rwa [nk48_mul128U_spec_nk, htgt] at this
      generalize hd_eq : NativeKernel.VoronoiK2.Iv48Core.sub128U tgt (NativeKernel.VoronoiK2.Iv48Core.mul128U q a) = d
      have hd_val : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d = 2 ^ 96 - q.toNat * a.toNat := by
        rw [← hd_eq, nk48_sub128U_spec (by rw [nk48_mul128U_spec_nk, htgt]; exact hprod_lt.le), htgt, nk48_mul128U_spec_nk]
      by_cases hdone : (d.1 == (0 : UInt64) && d.2 < a) = true
      · rw [ite_eq_left hdone]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hdone
        have hd_lt : 2 ^ 96 - q.toNat * a.toNat < a.toNat := by
          rw [← hd_val]; unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U; rw [hdone.1]; change 0 * _ + d.2.toNat < _; omega
        have hq_eq : q.toNat = 2 ^ 96 / a.toNat := by
          have h1 : q.toNat ≤ 2 ^ 96 / a.toNat := (Nat.le_div_iff_mul_le ha0).mpr hprod_lt.le
          have h2 : 2 ^ 96 < (q.toNat + 1) * a.toNat := by rw [add_mul, one_mul]; omega
          by_contra hne; exact absurd (Nat.mul_le_mul_right a.toNat (by omega : q.toNat + 1 ≤ 2 ^ 96 / a.toNat)) (by omega)
        omega
      · rw [ite_eq_right hdone]
        set qt := 2 ^ 96 / a.toNat
        have hq_le_qt : q.toNat ≤ qt := (Nat.le_div_iff_mul_le ha0).mpr hprod_lt.le
        have hdiff_le : 2 ^ 96 - q.toNat * a.toNat ≤ (qt - q.toNat + 1) * a.toNat := by
          have h1 : 2 ^ 96 ≤ (qt + 1) * a.toNat := hqt_mul.2.le
          have h2 : (qt - q.toNat + 1) * a.toNat + q.toNat * a.toNat = (qt + 1) * a.toNat := by
            rw [← add_mul]; congr 1; omega
          exact Nat.sub_le_of_le_add (h1.trans_eq h2.symm)
        have hd_le_100k : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d ≤ 100001 * a.toNat := by
          rw [hd_val]; exact hdiff_le.trans (Nat.mul_le_mul_right _ (by omega))
        have hda_bnd : qt - q.toNat ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / a.toNat ∧
            DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / a.toNat ≤ qt - q.toNat + 1 := by
          constructor
          · apply (Nat.le_div_iff_mul_le ha0).mpr
            rw [hd_val]
            have h1 : qt * a.toNat ≤ 2 ^ 96 := hqt_mul.1
            have h2 : (qt - q.toNat) * a.toNat + q.toNat * a.toNat = qt * a.toNat := by
              rw [← add_mul]; congr 1; omega
            exact Nat.le_sub_of_add_le (h2.trans_le h1)
          · have h1 := Nat.div_le_div_right (c := a.toNat) hdiff_le
            rwa [Nat.mul_div_cancel _ ha0, ← hd_val] at h1
        have hsb := hstep_bnd d hd_le_100k; dsimp only at hsb
        set dq := max (1 : UInt64) (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 d s / denom)
        have hadd : (q + dq).toNat = q.toNat + dq.toNat := by
          rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
        change (q + dq).toNat ≤ qt + 4 ∧ qt ≤ (q + dq).toNat + 4
        rw [hadd]; omega
    · rw [ite_eq_right hlt]
      set qt := 2 ^ 96 / a.toNat
      have hprod_gt : 2 ^ 96 < q.toNat * a.toNat := by
        have hge : 2 ^ 96 ≤ q.toNat * a.toNat := by
          have h1 := mt (nk48_lt128U_iff _ _).mpr hlt; rw [nk48_mul128U_spec_nk, htgt] at h1; exact not_lt.mp h1
        have hne : q.toNat * a.toNat ≠ 2 ^ 96 := by
          intro h; exact heq ((nk48_val128U_eq_iff _ _).mpr (by rw [nk48_mul128U_spec_nk, htgt, h]))
        exact lt_of_le_of_ne hge (Ne.symm hne)
      generalize hd_eq : NativeKernel.VoronoiK2.Iv48Core.sub128U (NativeKernel.VoronoiK2.Iv48Core.mul128U q a) tgt = d
      have hd_val : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d = q.toNat * a.toNat - 2 ^ 96 := by
        rw [← hd_eq, nk48_sub128U_spec (by rw [nk48_mul128U_spec_nk, htgt]; exact hprod_gt.le), nk48_mul128U_spec_nk, htgt]
      have hqt_lt_q : qt + 1 ≤ q.toNat := by
        by_contra hle; push Not at hle
        exact absurd (lt_of_lt_of_le hprod_gt (Nat.mul_le_mul_right a.toNat (by omega : q.toNat ≤ qt))) (not_lt.mpr hqt_mul.1)
      have hdiff_le : q.toNat * a.toNat - 2 ^ 96 ≤ (q.toNat - qt) * a.toNat := by
        have h1 : qt * a.toNat ≤ 2 ^ 96 := hqt_mul.1
        have h2 : (q.toNat - qt) * a.toNat + qt * a.toNat = q.toNat * a.toNat := by
          rw [← add_mul]; congr 1; omega
        exact Nat.sub_le_of_le_add (h2.symm ▸ Nat.add_le_add_left h1 _)
      have hdiff_ge : (q.toNat - qt - 1) * a.toNat ≤ q.toNat * a.toNat - 2 ^ 96 := by
        have h1 : 2 ^ 96 ≤ (qt + 1) * a.toNat := hqt_mul.2.le
        have h2 : (q.toNat - qt - 1) * a.toNat + (qt + 1) * a.toNat = q.toNat * a.toNat := by
          rw [← add_mul]; congr 1; omega
        exact Nat.le_sub_of_add_le (h2.symm ▸ Nat.add_le_add_left h1 _)
      have hd_le_100k : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d ≤ 100001 * a.toNat := by
        rw [hd_val]; exact hdiff_le.trans (Nat.mul_le_mul_right _ (by omega))
      have hda_bnd : q.toNat - qt - 1 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / a.toNat ∧
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / a.toNat ≤ q.toNat - qt := by
        constructor
        · apply (Nat.le_div_iff_mul_le ha0).mpr; rw [hd_val]; exact hdiff_ge
        · have h1 := Nat.div_le_div_right (c := a.toNat) hdiff_le
          rwa [Nat.mul_div_cancel _ ha0, ← hd_val] at h1
      have hsb := hstep_bnd d hd_le_100k; dsimp only at hsb
      set dq := max (1 : UInt64) (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 d s / denom)
      have hdq_lt : dq < q := UInt64.lt_iff_toNat_lt.mpr (by omega)
      rw [ite_eq_left hdq_lt]
      have hsub : (q - dq).toNat = q.toNat - dq.toNat :=
        UInt64.toNat_sub_of_le q dq (UInt64.le_iff_toNat_le.mpr (by omega))
      change (q - dq).toNat ≤ qt + 4 ∧ qt ≤ (q - dq).toNat + 4
      rw [hsub]; omega

theorem nk48_invPos48_isSome_n30 {a : UInt64}
    (ha_lo : 3 * 2 ^ 48 ≤ a.toNat) (ha_hi : a.toNat ≤ 6 * 2 ^ 48) :
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.invPos48 a).isSome = true := by
  have ha0 : 0 < a.toNat := by omega
  have hbad : (decide (a ≤ ((1 : UInt64) <<< (35 : UInt64))) || decide (NativeKernel.VoronoiK2.Iv48Core.LIM48U < a)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · intro h; have hle := UInt64.le_iff_toNat_le.mp h
      have h1 : ((1 : UInt64) <<< (35 : UInt64)).toNat = 2 ^ 35 := by decide
      rw [h1] at hle; linarith
    · intro h; have hlt := UInt64.lt_iff_toNat_lt.mp h
      have h2 : NativeKernel.VoronoiK2.Iv48Core.LIM48U.toNat = 2 ^ 61 := by decide
      rw [h2] at hlt; linarith
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.invPos48
  rw [hbad]; rw [ite_eq_right (by decide)]
  set bits := NativeKernel.VoronoiK2.Iv48Core.bitLen64 a
  have hbl := nk48_bitLen64_spec ha0; dsimp only at hbl
  change 1 ≤ bits.toNat ∧ bits.toNat ≤ 64 ∧ 2 ^ (bits.toNat - 1) ≤ a.toNat ∧ a.toNat < 2 ^ bits.toNat at hbl
  have hbits_bnd : 50 ≤ bits.toNat ∧ bits.toNat ≤ 51 := by
    constructor
    · by_contra hlt; have : 2 ^ bits.toNat ≤ 2 ^ 49 := Nat.pow_le_pow_right (by omega) (by omega); linarith [hbl.2.2.2]
    · by_contra hgt; have : 2 ^ 51 ≤ 2 ^ (bits.toNat - 1) := Nat.pow_le_pow_right (by omega) (by omega); linarith [hbl.2.2.1]
  have hbsub31 : (bits - 31).toNat = bits.toNat - 31 :=
    UInt64.toNat_sub_of_le bits 31 (UInt64.le_iff_toNat_le.mpr (by change 31 ≤ bits.toNat; omega))
  have hbsub28 : (bits - 28).toNat = bits.toNat - 28 :=
    UInt64.toNat_sub_of_le bits 28 (UInt64.le_iff_toNat_le.mpr (by change 28 ≤ bits.toNat; omega))
  have htop_eq : (a >>> (bits - 31)).toNat = a.toNat / 2 ^ (bits.toNat - 31) := by
    rw [UInt64.toNat_shiftRight, hbsub31, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  set top31 := a >>> (bits - 31)
  have htop_bnd : 2 ^ 30 ≤ top31.toNat ∧ top31.toNat < 2 ^ 31 := by
    rw [htop_eq]
    constructor
    · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [← Nat.pow_add, show 30 + (bits.toNat - 31) = bits.toNat - 1 by omega]; exact hbl.2.2.1
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 31 + (bits.toNat - 31) = bits.toNat by omega]
      exact hbl.2.2.2
  set q0 := ((1 : UInt64) <<< (61 : UInt64)) / top31
  have hq0_eq : q0.toNat = 2 ^ 61 / top31.toNat := by
    rw [UInt64.toNat_div]; rfl
  have hble66 : bits ≤ (66 : UInt64) := UInt64.le_iff_toNat_le.mpr (by change bits.toNat ≤ 66; omega)
  have h66sub : ((66 : UInt64) - bits).toNat = 66 - bits.toNat :=
    UInt64.toNat_sub_of_le 66 bits hble66
  set qInit := if bits ≤ (66 : UInt64) then q0 <<< ((66 : UInt64) - bits) else q0 >>> (bits - (66 : UInt64))
  have hqInit_eq : qInit.toNat = (2 ^ 61 / top31.toNat) * 2 ^ (66 - bits.toNat) := by
    simp only [qInit, ite_eq_left hble66, UInt64.toNat_shiftLeft, h66sub, Nat.mod_eq_of_lt (by omega : 66 - bits.toNat < 64),
      Nat.shiftLeft_eq, hq0_eq]
    exact Nat.mod_eq_of_lt (by
      have h1 : 2 ^ 61 / top31.toNat ≤ 2 ^ 31 :=
        (Nat.div_le_div_left htop_bnd.1 (by norm_num)).trans (by norm_num)
      have h2 : 2 ^ (66 - bits.toNat) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 := Nat.mul_le_mul h1 h2; omega)
  -- Error of qInit relative to 2^96 / a is at most 2^17 (actually < 87382 ≤ 100000).
  have htop_mul : top31.toNat * 2 ^ (bits.toNat - 31) ≤ a.toNat ∧ a.toNat < (top31.toNat + 1) * 2 ^ (bits.toNat - 31) := by
    rw [htop_eq]; exact ⟨Nat.div_mul_le_self _ _, by have := Nat.lt_mul_div_succ a.toNat (by positivity : 0 < 2 ^ (bits.toNat - 31)); linarith⟩
  have hqInit_err : qInit.toNat ≤ 2 ^ 96 / a.toNat + 100000 ∧ 2 ^ 96 / a.toNat ≤ qInit.toNat + 100000 := by
    have hpow_id : 2 ^ 61 * 2 ^ (66 - bits.toNat) * 2 ^ (bits.toNat - 31) = 2 ^ 96 := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hqInit_lo_a : qInit.toNat * a.toNat ≤ (2 ^ 96 / a.toNat + 100000) * a.toNat := by
      rw [hqInit_eq]
      have h1 : (2 ^ 61 / top31.toNat) * top31.toNat ≤ 2 ^ 61 := Nat.div_mul_le_self _ _
      have h2 : qInit.toNat * (top31.toNat * 2 ^ (bits.toNat - 31)) ≤ 2 ^ 96 := by
        calc qInit.toNat * (top31.toNat * 2 ^ (bits.toNat - 31))
            = (2 ^ 61 / top31.toNat) * 2 ^ (66 - bits.toNat) * (top31.toNat * 2 ^ (bits.toNat - 31)) := by rw [hqInit_eq]
          _ = ((2 ^ 61 / top31.toNat) * top31.toNat) * (2 ^ (66 - bits.toNat) * 2 ^ (bits.toNat - 31)) := by ring
          _ ≤ 2 ^ 61 * (2 ^ (66 - bits.toNat) * 2 ^ (bits.toNat - 31)) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ 96 := by rw [← mul_assoc, hpow_id]
      have h3 : qInit.toNat * a.toNat ≤ qInit.toNat * (top31.toNat * 2 ^ (bits.toNat - 31)) + qInit.toNat * 2 ^ (bits.toNat - 31) := by
        rw [← mul_add]; apply Nat.mul_le_mul_left
        have := htop_mul.2; rw [add_mul, one_mul] at this; omega
      have h4 : qInit.toNat * 2 ^ (bits.toNat - 31) ≤ 99999 * a.toNat := by
        rw [hqInit_eq]
        have h1' : (2 ^ 61 / top31.toNat) ≤ 2 ^ 31 :=
          (Nat.div_le_div_left htop_bnd.1 (by norm_num)).trans (by norm_num)
        have hpow_le : 2 ^ (66 - bits.toNat) * 2 ^ (bits.toNat - 31) = 2 ^ 35 := by rw [← Nat.pow_add]; congr 1; omega
        calc (2 ^ 61 / top31.toNat) * 2 ^ (66 - bits.toNat) * 2 ^ (bits.toNat - 31)
            = (2 ^ 61 / top31.toNat) * (2 ^ (66 - bits.toNat) * 2 ^ (bits.toNat - 31)) := mul_assoc _ _ _
          _ = (2 ^ 61 / top31.toNat) * 2 ^ 35 := by rw [hpow_le]
          _ ≤ 2 ^ 31 * 2 ^ 35 := Nat.mul_le_mul_right _ h1'
          _ ≤ 99999 * (3 * 2 ^ 48) := by norm_num
          _ ≤ 99999 * a.toNat := Nat.mul_le_mul_left _ ha_lo
      have h5 := Nat.lt_mul_div_succ (2 ^ 96) ha0
      rw [← hqInit_eq]
      calc qInit.toNat * a.toNat
          ≤ qInit.toNat * (top31.toNat * 2 ^ (bits.toNat - 31)) + qInit.toNat * 2 ^ (bits.toNat - 31) := h3
        _ ≤ 2 ^ 96 + 99999 * a.toNat := Nat.add_le_add h2 h4
        _ ≤ (2 ^ 96 / a.toNat + 1) * a.toNat + 99999 * a.toNat := by nlinarith
        _ = (2 ^ 96 / a.toNat + 100000) * a.toNat := by ring
    have hqInit_hi_a : 2 ^ 96 / a.toNat * a.toNat ≤ (qInit.toNat + 100000) * a.toNat := by
      have h1 : 2 ^ 61 < (2 ^ 61 / top31.toNat + 1) * top31.toNat := by
        have := Nat.lt_mul_div_succ (2 ^ 61) (by omega : 0 < top31.toNat); linarith
      have h2 : 2 ^ 96 ≤ (2 ^ 61 / top31.toNat + 1) * 2 ^ (66 - bits.toNat) * a.toNat := by
        calc 2 ^ 96 = 2 ^ 61 * 2 ^ (66 - bits.toNat) * 2 ^ (bits.toNat - 31) := hpow_id.symm
          _ ≤ (2 ^ 61 / top31.toNat + 1) * top31.toNat * 2 ^ (66 - bits.toNat) * 2 ^ (bits.toNat - 31) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1.le)
          _ = (2 ^ 61 / top31.toNat + 1) * 2 ^ (66 - bits.toNat) * (top31.toNat * 2 ^ (bits.toNat - 31)) := by ring
          _ ≤ (2 ^ 61 / top31.toNat + 1) * 2 ^ (66 - bits.toNat) * a.toNat := Nat.mul_le_mul_left _ htop_mul.1
      have h3 : (2 ^ 61 / top31.toNat + 1) * 2 ^ (66 - bits.toNat) ≤ qInit.toNat + 100000 := by
        rw [hqInit_eq, add_mul, one_mul]
        have : 2 ^ (66 - bits.toNat) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact (Nat.div_mul_le_self _ _).trans (h2.trans (Nat.mul_le_mul_right _ h3))
    exact ⟨Nat.le_of_mul_le_mul_right hqInit_lo_a ha0, Nat.le_of_mul_le_mul_right hqInit_hi_a ha0⟩
  set s := max (8 : UInt64) (bits - (28 : UInt64))
  have hs_eq : s.toNat = bits.toNat - 28 := by
    change (if (8 : UInt64) ≤ bits - 28 then bits - 28 else 8).toNat = _
    split_ifs with h
    · exact hbsub28
    · have := mt UInt64.le_iff_toNat_le.mpr h; rw [hbsub28] at this; change ¬(8 ≤ bits.toNat - 28) at this; omega
  have hsh_a : (a >>> s).toNat = a.toNat / 2 ^ s.toNat := by
    rw [UInt64.toNat_shiftRight, hs_eq, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have hden_bnd0 : 2 ^ 27 ≤ a.toNat / 2 ^ s.toNat ∧ a.toNat / 2 ^ s.toNat < 2 ^ 28 := by
    constructor
    · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [← Nat.pow_add, show 27 + s.toNat = bits.toNat - 1 by omega]; exact hbl.2.2.1
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 28 + s.toNat = bits.toNat by omega]
      exact hbl.2.2.2
  set denom := max (1 : UInt64) (a >>> s)
  have hden_eq : denom.toNat = a.toNat / 2 ^ s.toNat := by
    change (if (1 : UInt64) ≤ a >>> s then a >>> s else 1).toNat = _
    split_ifs with h
    · exact hsh_a
    · have := mt UInt64.le_iff_toNat_le.mpr h; rw [hsh_a] at this; change ¬(1 ≤ _) at this; omega
  have hqt_bnd : 2 ^ 96 / (6 * 2 ^ 48) ≤ 2 ^ 96 / a.toNat ∧ 2 ^ 96 / a.toNat ≤ 2 ^ 96 / (3 * 2 ^ 48) :=
    ⟨Nat.div_le_div_left ha_hi ha0, Nat.div_le_div_left ha_lo (by norm_num)⟩
  have hqInit_bnd : 2 ^ 48 / 6 - 100000 ≤ qInit.toNat ∧ qInit.toNat ≤ 2 ^ 48 / 3 + 100000 := by
    have hqt1 : 2 ^ 48 / 6 ≤ 2 ^ 96 / a.toNat := by
      have : 2 ^ 96 / (6 * 2 ^ 48) = 2 ^ 48 / 6 := by norm_num
      omega
    have hqt2 : 2 ^ 96 / a.toNat ≤ 2 ^ 48 / 3 := by
      have : 2 ^ 96 / (3 * 2 ^ 48) = 2 ^ 48 / 3 := by norm_num
      omega
    omega
  have hstep1 := nk48_inv48Newton_step_err ha_lo ha_hi hs_eq hbits_bnd hden_eq
    (by rw [hden_eq]; exact hden_bnd0.1) (by rw [hden_eq]; exact hden_bnd0.2)
    hqInit_bnd.1 hqInit_bnd.2 hqInit_err
  set qm := NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom 1 qInit
  have hqm_lo : 2 ^ 48 / 6 - 100000 ≤ qm.toNat := by
    have : 2 ^ 96 / (6 * 2 ^ 48) = 2 ^ 48 / 6 := by norm_num
    omega
  have hqm_hi : qm.toNat ≤ 2 ^ 48 / 3 + 100000 := by
    have : 2 ^ 96 / (3 * 2 ^ 48) = 2 ^ 48 / 3 := by norm_num
    omega
  have hstep2 := nk48_inv48Newton_step_err ha_lo ha_hi hs_eq hbits_bnd hden_eq
    (by rw [hden_eq]; exact hden_bnd0.1) (by rw [hden_eq]; exact hden_bnd0.2)
    hqm_lo hqm_hi ⟨by omega, by omega⟩
  have hq1_eq : ∀ q : UInt64,
      NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom 2 q =
      NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom 1
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom 1 q) := by
    intro q
    conv_lhs => unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton
    conv_rhs => arg 5; unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton
    dsimp only
    by_cases h1 : (NativeKernel.VoronoiK2.Iv48Core.mul128U q a == ((1 : UInt64) <<< (32 : UInt64), 0)) = true
    · simp only [h1, ↓reduceIte]
      unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton; dsimp only
      simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : NativeKernel.VoronoiK2.Iv48Core.lt128U (NativeKernel.VoronoiK2.Iv48Core.mul128U q a) ((1 : UInt64) <<< (32 : UInt64), 0) = true
      · simp only [h2, ↓reduceIte]
        by_cases h3 : ((NativeKernel.VoronoiK2.Iv48Core.sub128U ((1 : UInt64) <<< (32 : UInt64), 0) (NativeKernel.VoronoiK2.Iv48Core.mul128U q a)).1 == 0 &&
            (NativeKernel.VoronoiK2.Iv48Core.sub128U ((1 : UInt64) <<< (32 : UInt64), 0) (NativeKernel.VoronoiK2.Iv48Core.mul128U q a)).2 < a) = true
        · simp only [h3, ↓reduceIte]
          unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton; dsimp only
          simp only [h1, Bool.false_eq_true, h2, h3, ↓reduceIte]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
  set q1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom 2 qInit
  have hq1_err : q1.toNat ≤ 2 ^ 96 / a.toNat + 4 ∧ 2 ^ 96 / a.toNat ≤ q1.toNat + 4 := by
    have h2 : (NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom 1 qm).toNat ≤ 2 ^ 96 / a.toNat + 4 ∧
        2 ^ 96 / a.toNat ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom 1 qm).toNat + 4 := hstep2
    rw [show q1 = NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom 1 qm from hq1_eq qInit]
    exact h2
  have hq_exact : (NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Adjust a 8 q1).toNat = 2 ^ 96 / a.toNat :=
    nk48_inv48Adjust_exact ha0 (by omega) 8 q1 (by omega) ⟨by omega, by omega⟩ (by omega)
  set q := NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Adjust a 8 q1
  set tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
  have htgt : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U tgt = 2 ^ 96 := by
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U; decide
  have hcond : ((if NativeKernel.VoronoiK2.Iv48Core.mul128U q a == tgt then q else q + 1) ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48U &&
      NativeKernel.VoronoiK2.Iv48Core.le128U (NativeKernel.VoronoiK2.Iv48Core.mul128U q a) tgt &&
      NativeKernel.VoronoiK2.Iv48Core.le128U tgt (NativeKernel.VoronoiK2.Iv48Core.mul128U (if NativeKernel.VoronoiK2.Iv48Core.mul128U q a == tgt then q else q + 1) a)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, nk48_le128U_iff_nk, htgt, nk48_mul128U_spec_nk, hq_exact]
    refine ⟨⟨?_, Nat.div_mul_le_self _ _⟩, ?_⟩
    · split_ifs
      · exact UInt64.le_iff_toNat_le.mpr (by rw [hq_exact]; change 2 ^ 96 / a.toNat ≤ 2 ^ 61; omega)
      · exact UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_add, hq_exact]; change (2 ^ 96 / a.toNat + 1) % 2 ^ 64 ≤ 2 ^ 61; omega)
    · split_ifs with he
      · have hm := (nk48_val128U_eq_iff _ _).mp he; rw [nk48_mul128U_spec_nk, htgt] at hm; exact hm.symm.le
      · rw [UInt64.toNat_add, hq_exact]; change 2 ^ 96 ≤ (2 ^ 96 / a.toNat + 1) % 2 ^ 64 * a.toNat
        rw [Nat.mod_eq_of_lt (by omega : 2 ^ 96 / a.toNat + 1 < 2 ^ 64)]
        have := Nat.lt_mul_div_succ (2 ^ 96) ha0; linarith
  rw [ite_eq_left hcond]; rfl


-- Newton decreases strictly whenever x > sqrt(n), with 2*(y - r) ≤ x - r.
theorem nk48_isqrt64Loop_exact_n30 {n : UInt64} (hn_lo : 2 ^ 58 ≤ n.toNat) (hn_hi : n.toNat < 2 ^ 60)
    (x0 : UInt64) (hx0_lo : Nat.sqrt n.toNat ≤ x0.toNat) (hx0_hi : x0.toNat ≤ 2 ^ 30) :
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64Loop n 12 x0).toNat = Nat.sqrt n.toNat := by
  have hns_le := Nat.sqrt_le n.toNat
  have hns_lt := Nat.lt_succ_sqrt n.toNat
  have hns_lo : 2 ^ 29 ≤ Nat.sqrt n.toNat := Nat.le_sqrt.mpr (by norm_num at hn_lo ⊢; omega)
  have hns_hi : Nat.sqrt n.toNat < 2 ^ 30 := by
    by_contra hge
    have h1 := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
    linarith [hns_le, hn_hi]
  have hstep : ∀ (x : UInt64), Nat.sqrt n.toNat ≤ x.toNat → x.toNat ≤ 2 ^ 30 →
      let y := (x + n / x) >>> (1 : UInt64)
      y.toNat = (x.toNat + n.toNat / x.toNat) / 2 ∧
      (x.toNat = Nat.sqrt n.toNat → x.toNat ≤ y.toNat) ∧
      (Nat.sqrt n.toNat < x.toNat →
        Nat.sqrt n.toNat ≤ y.toNat ∧ y.toNat < x.toNat ∧
        (y.toNat - Nat.sqrt n.toNat) ≤ (x.toNat - Nat.sqrt n.toNat) * (x.toNat - Nat.sqrt n.toNat) / 2 ^ 30 + 1) := by
    intro x hlo hhi
    have hx0 : 0 < x.toNat := by omega
    have hdiv_le : n.toNat / x.toNat ≤ 2 ^ 31 :=
      (Nat.div_le_div_left (by omega : 2 ^ 29 ≤ x.toNat) (by norm_num)).trans (by omega)
    have hy_eq : ((x + n / x) >>> (1 : UInt64)).toNat = (x.toNat + n.toNat / x.toNat) / 2 := by
      have ha : (x + n / x).toNat = x.toNat + n.toNat / x.toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_div]; exact Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftRight_eq_div_pow, ha]
    refine ⟨hy_eq, ?_, ?_⟩
    · intro heq; rw [hy_eq, heq]
      have hd : Nat.sqrt n.toNat ≤ n.toNat / Nat.sqrt n.toNat :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [sq] using hns_le)
      omega
    · intro hgt; rw [hy_eq]
      set r := Nat.sqrt n.toNat
      have hd_lt : n.toNat / x.toNat ≤ r := by
        by_contra hge
        have hd_m := Nat.div_mul_le_self n.toNat x.toNat
        have h1 : x.toNat * (r + 1) ≤ n.toNat := by
          calc x.toNat * (r + 1) ≤ x.toNat * (n.toNat / x.toNat) := Nat.mul_le_mul_left _ (by omega)
            _ = (n.toNat / x.toNat) * x.toNat := mul_comm _ _
            _ ≤ n.toNat := hd_m
        have h2 : (r + 1) * (r + 1) ≤ x.toNat * (r + 1) := Nat.mul_le_mul_right _ (by omega)
        linarith [hns_lt]
      have hy_ge : r ≤ (x.toNat + n.toNat / x.toNat) / 2 := by
        have h1 : 2 * r ≤ x.toNat + n.toNat / x.toNat := by
          have hx_dm : n.toNat < (n.toNat / x.toNat + 1) * x.toNat := by
            have := Nat.lt_mul_div_succ n.toNat hx0; exact this.trans_eq (mul_comm _ _)
          by_contra hlt2
          have hsum_le : x.toNat + n.toNat / x.toNat ≤ 2 * r - 1 := by omega
          have hle_mul : x.toNat * (n.toNat / x.toNat + 1) ≤ r * r := by
            zify [show r ≤ x.toNat by omega, show n.toNat / x.toNat ≤ r by omega] at hsum_le ⊢
            nlinarith [sq_nonneg ((x.toNat : Int) - r)]
          linarith [hns_le, hx_dm, hle_mul]
        omega
      have hy_quad : (x.toNat + n.toNat / x.toNat) / 2 - r ≤ (x.toNat - r) * (x.toNat - r) / 2 ^ 30 + 1 := by
        set e := x.toNat - r
        have hx_eq : x.toNat = r + e := by omega
        have hn_le : n.toNat ≤ r * r + 2 * r := by
          have hlt' : n.toNat < (r + 1) * (r + 1) := hns_lt
          have hsp : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
          omega
        have hmul : ((x.toNat + n.toNat / x.toNat) / 2) * (2 * x.toNat) ≤ (2 * r + 2) * x.toNat + e * e := by
          have h2y : ((x.toNat + n.toNat / x.toNat) / 2) * 2 ≤ x.toNat + n.toNat / x.toNat := Nat.div_mul_le_self _ _
          have hd_m : (n.toNat / x.toNat) * x.toNat ≤ n.toNat := Nat.div_mul_le_self _ _
          have hstep1 : ((x.toNat + n.toNat / x.toNat) / 2) * (2 * x.toNat) ≤ x.toNat * x.toNat + n.toNat := by
            calc ((x.toNat + n.toNat / x.toNat) / 2) * (2 * x.toNat)
                = (((x.toNat + n.toNat / x.toNat) / 2) * 2) * x.toNat := by ring
              _ ≤ (x.toNat + n.toNat / x.toNat) * x.toNat := Nat.mul_le_mul_right _ h2y
              _ = x.toNat * x.toNat + (n.toNat / x.toNat) * x.toNat := by ring
              _ ≤ x.toNat * x.toNat + n.toNat := Nat.add_le_add_left hd_m _
          have hid : x.toNat * x.toNat + (r * r + 2 * r) = 2 * r * x.toNat + e * e + 2 * r := by
            rw [hx_eq]; ring
          have h2r : 2 * r ≤ 2 * x.toNat := by omega
          linarith
        have hsub_mul : ((x.toNat + n.toNat / x.toNat) / 2 - r) * (2 * x.toNat) ≤ 2 * x.toNat + e * e := by
          have hsp : ((x.toNat + n.toNat / x.toNat) / 2 - r) * (2 * x.toNat) + r * (2 * x.toNat) =
              ((x.toNat + n.toNat / x.toNat) / 2) * (2 * x.toNat) := by
            rw [← add_mul]; congr 1; omega
          have hsp2 : (2 * r + 2) * x.toNat + e * e = (2 * x.toNat + e * e) + r * (2 * x.toNat) := by ring
          linarith
        have hge230 : 2 ^ 30 ≤ 2 * x.toNat := by omega
        have hdiv : ((x.toNat + n.toNat / x.toNat) / 2 - r) ≤ (2 * x.toNat + e * e) / (2 * x.toNat) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hsub_mul
        have hdiv2 : (2 * x.toNat + e * e) / (2 * x.toNat) = e * e / (2 * x.toNat) + 1 := by
          rw [add_comm, Nat.add_div_right _ (by omega)]
        have hdiv3 : e * e / (2 * x.toNat) ≤ e * e / 2 ^ 30 :=
          Nat.div_le_div_left hge230 (by norm_num)
        exact hdiv.trans (by rw [hdiv2]; exact Nat.add_le_add_right hdiv3 1)
      exact ⟨hy_ge, by omega, hy_quad⟩
  have hrun : ∀ (k : Nat) (x : UInt64) (B : Nat),
      Nat.sqrt n.toNat ≤ x.toNat → x.toNat ≤ 2 ^ 30 → x.toNat - Nat.sqrt n.toNat ≤ B →
      (∃ x' : UInt64,
        Nat.sqrt n.toNat ≤ x'.toNat ∧ x'.toNat ≤ 2 ^ 30 ∧
        x'.toNat - Nat.sqrt n.toNat ≤ B * B / 2 ^ 30 + 1 ∧
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64Loop n (k + 1) x).toNat =
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64Loop n k x').toNat) ∨
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64Loop n (k + 1) x).toNat = Nat.sqrt n.toNat := by
    intro k x B hlo hhi he
    have hunf : NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64Loop n (k + 1) x =
        if x == (0 : UInt64) then (0 : UInt64)
        else let y := (x + n / x) >>> (1 : UInt64)
          if y ≥ x then x else NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64Loop n k y := rfl
    have hne : (x == (0 : UInt64)) = false := beq_false_of_ne (fun h => by rw [h] at hlo; change _ ≤ 0 at hlo; omega)
    obtain ⟨_, heq_done, hgt_step⟩ := hstep x hlo hhi
    set y := (x + n / x) >>> (1 : UInt64)
    by_cases hxeq : x.toNat = Nat.sqrt n.toNat
    · right; rw [hunf, hne, ite_eq_right (by decide)]; dsimp only
      rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (heq_done hxeq)), hxeq]
    · obtain ⟨hy_ge, hy_lt, hy_q⟩ := hgt_step (by omega)
      have hnot : ¬(y ≥ x) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
      left
      refine ⟨y, hy_ge, by omega, ?_, ?_⟩
      · have hsq : (x.toNat - Nat.sqrt n.toNat) * (x.toNat - Nat.sqrt n.toNat) ≤ B * B := Nat.mul_le_mul he he
        exact hy_q.trans (Nat.add_le_add_right (Nat.div_le_div_right hsq) 1)
      · rw [hunf, hne, ite_eq_right (by decide)]; dsimp only; rw [ite_eq_right hnot]
  have h1 := hrun 11 x0 (2 ^ 29) hx0_lo hx0_hi (by omega)
  rcases h1 with ⟨x1, hx1l, hx1h, hx1e, he1⟩ | hd; swap; exact hd
  rw [he1]
  have h2 := hrun 10 x1 (2 ^ 28 + 1) hx1l hx1h (by norm_num at hx1e ⊢; omega)
  rcases h2 with ⟨x2, hx2l, hx2h, hx2e, he2⟩ | hd; swap; exact hd
  rw [he2]
  have h3 := hrun 9 x2 (2 ^ 26 + 2) hx2l hx2h (by norm_num at hx2e ⊢; omega)
  rcases h3 with ⟨x3, hx3l, hx3h, hx3e, he3⟩ | hd; swap; exact hd
  rw [he3]
  have h4 := hrun 8 x3 (2 ^ 22 + 2) hx3l hx3h (by norm_num at hx3e ⊢; omega)
  rcases h4 with ⟨x4, hx4l, hx4h, hx4e, he4⟩ | hd; swap; exact hd
  rw [he4]
  have h5 := hrun 7 x4 (2 ^ 14 + 2) hx4l hx4h (by norm_num at hx4e ⊢; omega)
  rcases h5 with ⟨x5, hx5l, hx5h, hx5e, he5⟩ | hd; swap; exact hd
  rw [he5]
  have h6 := hrun 6 x5 2 hx5l hx5h (by norm_num at hx5e ⊢; omega)
  rcases h6 with ⟨x6, hx6l, hx6h, hx6e, he6⟩ | hd; swap; exact hd
  rw [he6]
  have h7 := hrun 5 x6 1 hx6l hx6h (by norm_num at hx6e ⊢; omega)
  rcases h7 with ⟨x7, hx7l, hx7h, hx7e, he7⟩ | hd; swap; exact hd
  rw [he7]
  -- Now x7 - r ≤ 1! One more step hits r, next step exits.
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64Loop
  have hne7 : (x7 == (0 : UInt64)) = false := beq_false_of_ne (fun h => by rw [h] at hx7l; change _ ≤ 0 at hx7l; omega)
  rw [hne7]; rw [ite_eq_right (by decide)]; dsimp only
  obtain ⟨_, heq7, hgt7⟩ := hstep x7 hx7l hx7h
  by_cases h7eq : x7.toNat = Nat.sqrt n.toNat
  · rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (heq7 h7eq)), h7eq]
  · obtain ⟨hy7_ge, hy7_lt, _⟩ := hgt7 (by omega)
    have hy7_eq : ((x7 + n / x7) >>> (1 : UInt64)).toNat = Nat.sqrt n.toNat := by norm_num at hx7e; omega
    have hnot7 : ¬(((x7 + n / x7) >>> (1 : UInt64)) ≥ x7) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    rw [ite_eq_right hnot7]
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64Loop
    set x8 := (x7 + n / x7) >>> (1 : UInt64)
    have hne8 : (x8 == (0 : UInt64)) = false := beq_false_of_ne (fun h => by rw [h] at hy7_eq; change 0 = _ at hy7_eq; omega)
    rw [hne8]; rw [ite_eq_right (by decide)]; dsimp only
    obtain ⟨_, heq8, _⟩ := hstep x8 (by omega) (by omega)
    rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (heq8 hy7_eq)), hy7_eq]

theorem nk48_sqrt48Adjust_exact {x : UInt64 × UInt64} {rStar : Nat}
    (hrStar : rStar = Nat.sqrt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x))
    (hrS0 : 1 ≤ rStar) (hr_hi : rStar < 2 ^ 60) :
    ∀ (k : Nat) (r : UInt64), 1 ≤ r.toNat → r.toNat ≤ rStar + k → rStar ≤ r.toNat + k →
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Adjust x k r).toNat = rStar := by
  have hle_iff : ∀ u : Nat, u * u ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x ↔ u ≤ rStar := fun u => by
    rw [hrStar, Nat.le_sqrt]
  intro k
  induction k with
  | zero => intro r _ h1 h2; change r.toNat = rStar; omega
  | succ k ih =>
    intro r hr0 h1 h2
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Adjust
    by_cases hgt : NativeKernel.VoronoiK2.Iv48Core.lt128U x (NativeKernel.VoronoiK2.Iv48Core.mul128U r r) = true
    · rw [ite_eq_left hgt]
      rw [nk48_lt128U_iff, nk48_mul128U_spec_nk] at hgt
      have hrg : rStar < r.toNat := by by_contra hle; have := (hle_iff r.toNat).mpr (by omega); omega
      have hsub : (r - 1).toNat = r.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le r 1 (UInt64.le_iff_toNat_le.mpr (by change 1 ≤ r.toNat; omega))]; rfl
      exact ih (r - 1) (by rw [hsub]; omega) (by rw [hsub]; omega) (by rw [hsub]; omega)
    · rw [ite_eq_right hgt]
      have hrl : r.toNat ≤ rStar := by
        have := mt (nk48_lt128U_iff x (NativeKernel.VoronoiK2.Iv48Core.mul128U r r)).mpr hgt
        rw [nk48_mul128U_spec_nk] at this; exact (hle_iff r.toNat).mp (by omega)
      have hrp : (r + 1).toNat = r.toNat + 1 := by
        rw [UInt64.toNat_add]; change (r.toNat + 1) % 2 ^ 64 = r.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
      by_cases hle : NativeKernel.VoronoiK2.Iv48Core.le128U (NativeKernel.VoronoiK2.Iv48Core.mul128U (r + 1) (r + 1)) x = true
      · rw [ite_eq_left hle]
        rw [nk48_le128U_iff_nk, nk48_mul128U_spec_nk, hrp] at hle
        have := (hle_iff (r.toNat + 1)).mp hle
        exact ih (r + 1) (by rw [hrp]; omega) (by rw [hrp]; omega) (by rw [hrp]; omega)
      · rw [ite_eq_right hle]
        have := mt (nk48_le128U_iff_nk (NativeKernel.VoronoiK2.Iv48Core.mul128U (r + 1) (r + 1)) x).mpr hle
        rw [nk48_mul128U_spec_nk, hrp] at this
        have : ¬(r.toNat + 1 ≤ rStar) := fun hc => this ((hle_iff (r.toNat + 1)).mpr hc)
        omega

theorem nk48_sqrt48Newton_step_err {x : UInt64 × UInt64} {rStar : Nat}
    (hrStar : rStar = Nat.sqrt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x))
    (hrS_lo : 2 ^ 49 + 100 ≤ rStar) (hrS_hi : rStar + 100 < 2 ^ 51)
    {r : UInt64} (hr_lo : 2 ^ 49 ≤ r.toNat) (hr_hi : r.toNat < 2 ^ 51)
    (herr : r.toNat ≤ rStar + 2 ^ 21 ∧ rStar ≤ r.toNat + 2 ^ 21) :
    let r' := NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 1 r
    2 ^ 49 ≤ r'.toNat ∧ r'.toNat < 2 ^ 51 ∧ r'.toNat ≤ rStar + 4 ∧ rStar ≤ r'.toNat + 4 := by
  have hx_lo : rStar * rStar ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x := by
    rw [hrStar]; simpa [sq] using Nat.sqrt_le (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x)
  have hx_hi : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x < (rStar + 1) * (rStar + 1) := by
    rw [hrStar]; simpa [sq] using Nat.lt_succ_sqrt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x)
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton; dsimp only
  by_cases heq : (NativeKernel.VoronoiK2.Iv48Core.mul128U r r == x) = true
  · rw [ite_eq_left heq]
    have hm := (nk48_val128U_eq_iff _ _).mp heq; rw [nk48_mul128U_spec_nk] at hm
    have hre : r.toNat = rStar := by rw [hrStar, ← hm, Nat.sqrt_eq]
    omega
  · rw [ite_eq_right heq]
    set rbits := NativeKernel.VoronoiK2.Iv48Core.bitLen64 r
    have hbl := nk48_bitLen64_spec (x := r) (by omega); dsimp only at hbl
    change 1 ≤ rbits.toNat ∧ rbits.toNat ≤ 64 ∧ 2 ^ (rbits.toNat - 1) ≤ r.toNat ∧ r.toNat < 2 ^ rbits.toNat at hbl
    have hrb_bnd : 50 ≤ rbits.toNat ∧ rbits.toNat ≤ 51 := by
      constructor
      · by_contra hlt; have : 2 ^ rbits.toNat ≤ 2 ^ 49 := Nat.pow_le_pow_right (by omega) (by omega); omega
      · by_contra hgt; have : 2 ^ 51 ≤ 2 ^ (rbits.toNat - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
    set s := max (18 : UInt64) (if rbits > (28 : UInt64) then rbits - (28 : UInt64) else (0 : UInt64))
    have hs_eq : s.toNat = rbits.toNat - 28 := by
      have hgt28 : rbits > (28 : UInt64) := UInt64.lt_iff_toNat_lt.mpr (by change 28 < rbits.toNat; omega)
      have hsub : (rbits - 28).toNat = rbits.toNat - 28 :=
        UInt64.toNat_sub_of_le rbits 28 (UInt64.le_iff_toNat_le.mpr (by change 28 ≤ rbits.toNat; omega))
      simp only [s, ite_eq_left hgt28]
      change (if (18 : UInt64) ≤ rbits - 28 then rbits - 28 else 18).toNat = _
      split_ifs with h
      · exact hsub
      · have := mt UInt64.le_iff_toNat_le.mpr h; rw [hsub] at this; change ¬(18 ≤ _) at this; omega
    have hs_bnd : 22 ≤ s.toNat ∧ s.toNat ≤ 23 := by omega
    have h2r_eq : (r + r).toNat = 2 * r.toNat := by
      rw [UInt64.toNat_add]; exact by rw [Nat.mod_eq_of_lt (by omega)]; omega
    set denom := max (1 : UInt64) ((r + r) >>> s)
    have hsh_2r : ((r + r) >>> s).toNat = (2 * r.toNat) / 2 ^ s.toNat := by
      rw [UInt64.toNat_shiftRight, h2r_eq, hs_eq, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    have hden_bnd0 : 2 ^ 28 ≤ (2 * r.toNat) / 2 ^ s.toNat ∧ (2 * r.toNat) / 2 ^ s.toNat < 2 ^ 29 := by
      constructor
      · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        rw [← Nat.pow_add, show 28 + s.toNat = rbits.toNat by omega]
        have : 2 * 2 ^ (rbits.toNat - 1) = 2 ^ rbits.toNat := by
          conv_rhs => rw [show rbits.toNat = (rbits.toNat - 1) + 1 by omega, Nat.pow_succ]
          ring
        have hrb_le := hbl.2.2.1; linarith
      · rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 29 + s.toNat = rbits.toNat + 1 by omega, Nat.pow_succ]
        omega
    have hden_eq : denom.toNat = (2 * r.toNat) / 2 ^ s.toNat := by
      change (if (1 : UInt64) ≤ (r + r) >>> s then (r + r) >>> s else 1).toNat = _
      split_ifs with h
      · exact hsh_2r
      · have := mt UInt64.le_iff_toNat_le.mpr h; rw [hsh_2r] at this; change ¬(1 ≤ _) at this; omega
    have hden_mul : denom.toNat * 2 ^ s.toNat ≤ 2 * r.toNat ∧ 2 * r.toNat < (denom.toNat + 1) * 2 ^ s.toNat := by
      rw [hden_eq]
      exact ⟨Nat.div_mul_le_self _ _, by have := Nat.lt_mul_div_succ (2 * r.toNat) (by positivity : 0 < 2 ^ s.toNat); linarith⟩
    have hstep_bnd : ∀ d : UInt64 × UInt64,
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d ≤ (2 ^ 21 + 2) * (2 * r.toNat) →
        let st := max (1 : UInt64) (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 d s / denom)
        st.toNat ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (2 * r.toNat) + 1 ∧
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (2 * r.toNat) ≤ st.toNat + 1 := by
      intro d hd
      have hfit : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / 2 ^ s.toNat < 2 ^ 64 := by
        have h1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d ≤ (2 ^ 21 + 2) * (2 * 2 ^ 51) :=
          hd.trans (Nat.mul_le_mul_left _ (by omega))
        have h2 : 2 ^ 22 ≤ 2 ^ s.toNat := Nat.pow_le_pow_right (by omega) hs_bnd.1
        have h3 := Nat.div_le_div h1 h2 (by norm_num); omega
      have hsh := nk48_shr128ToU64_spec (by omega) (by omega) hfit
      have hdv : (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 d s / denom).toNat =
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (denom.toNat * 2 ^ s.toNat) := by
        rw [UInt64.toNat_div, hsh, Nat.div_div_eq_div_mul, mul_comm (2 ^ s.toNat)]
      have hst_eq : (max (1 : UInt64) (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 d s / denom)).toNat =
          max 1 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (denom.toNat * 2 ^ s.toNat)) := by
        change (if (1 : UInt64) ≤ _ then _ else (1 : UInt64)).toNat = _
        split_ifs with h
        · have hN := UInt64.le_iff_toNat_le.mp h; rw [hdv] at hN ⊢; change 1 ≤ _ at hN; exact (max_eq_right hN).symm
        · have hN := mt UInt64.le_iff_toNat_le.mpr h; rw [hdv] at hN; change ¬(1 ≤ _) at hN; change 1 = _; exact (max_eq_left (Nat.le_of_not_gt (fun hg => hN hg.le))).symm
      dsimp only; rw [hst_eq]
      have hlo_q : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (2 * r.toNat) ≤
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (denom.toNat * 2 ^ s.toNat) :=
        Nat.div_le_div_left hden_mul.1 (Nat.mul_pos (by omega) (by positivity))
      have hq_le : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (2 * r.toNat) ≤ 2 ^ 21 + 2 :=
        (Nat.div_le_div_right hd).trans (by rw [Nat.mul_div_cancel _ (by omega)])
      have hhi_q : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (denom.toNat * 2 ^ s.toNat) ≤
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (2 * r.toNat) + 1 := by
        by_contra hgt; push Not at hgt
        set qq := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (2 * r.toNat)
        have hm1 : (qq + 2) * (denom.toNat * 2 ^ s.toNat) ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d :=
          (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by positivity))).mp hgt
        have hm2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d < (qq + 1) * (2 * r.toNat) := by
          have := Nat.lt_mul_div_succ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d) (by omega : 0 < 2 * r.toNat); exact this.trans_eq (mul_comm _ _)
        have ha_sub : 2 * r.toNat ≤ denom.toNat * 2 ^ s.toNat + 2 ^ s.toNat := by
          have := hden_mul.2; rw [add_mul, one_mul] at this; exact this.le
        have hgap : (qq + 1) * 2 ^ s.toNat < denom.toNat * 2 ^ s.toNat :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        have hmul_c := Nat.mul_le_mul_left (qq + 1) ha_sub
        rw [mul_add] at hmul_c
        have hm1' : (qq + 1) * (denom.toNat * 2 ^ s.toNat) + denom.toNat * 2 ^ s.toNat ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d := by
          have hsp : (qq + 2) * (denom.toNat * 2 ^ s.toNat) = (qq + 1) * (denom.toNat * 2 ^ s.toNat) + denom.toNat * 2 ^ s.toNat := by ring
          rw [← hsp]; exact hm1
        have hbad1 : (qq + 1) * (2 * r.toNat) < (qq + 1) * (denom.toNat * 2 ^ s.toNat) + denom.toNat * 2 ^ s.toNat :=
          lt_of_le_of_lt hmul_c (Nat.add_lt_add_left hgap _)
        exact absurd (lt_of_lt_of_le hbad1 hm1') (not_lt.mpr hm2.le)
      exact ⟨max_le (Nat.succ_pos _) hhi_q, le_trans hlo_q (le_trans (le_max_right 1 _) (Nat.le_add_right _ 1))⟩
    by_cases hlt : NativeKernel.VoronoiK2.Iv48Core.lt128U (NativeKernel.VoronoiK2.Iv48Core.mul128U r r) x = true
    · rw [ite_eq_left hlt]
      have hp_lt : r.toNat * r.toNat < DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x := by
        have := (nk48_lt128U_iff _ _).mp hlt; rwa [nk48_mul128U_spec_nk] at this
      generalize hd_eq : NativeKernel.VoronoiK2.Iv48Core.sub128U x (NativeKernel.VoronoiK2.Iv48Core.mul128U r r) = d
      have hd_val : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x - r.toNat * r.toNat := by
        rw [← hd_eq, nk48_sub128U_spec (by rw [nk48_mul128U_spec_nk]; exact hp_lt.le), nk48_mul128U_spec_nk]
      have hrr_eq : (r + r + 1).toNat = 2 * r.toNat + 1 := by
        rw [UInt64.toNat_add, h2r_eq]; change (2 * r.toNat + 1) % 2 ^ 64 = 2 * r.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
      by_cases hdone : (d.1 == (0 : UInt64) && d.2 < r + r + (1 : UInt64)) = true
      · rw [ite_eq_left hdone]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hdone
        have hd_lt : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x - r.toNat * r.toNat < 2 * r.toNat + 1 := by
          rw [← hd_val, show DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d = d.1.toNat * 2 ^ 64 + d.2.toNat from rfl,
              hdone.1, show (0 : UInt64).toNat = 0 from rfl, zero_mul, zero_add]
          exact hdone.2.trans_eq hrr_eq
        have hre : r.toNat = rStar := by
          have h1 : r.toNat ≤ rStar := by rw [hrStar]; exact Nat.le_sqrt.mpr hp_lt.le
          have h2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x < (r.toNat + 1) * (r.toNat + 1) := by
            have : (r.toNat + 1) * (r.toNat + 1) = r.toNat * r.toNat + (2 * r.toNat + 1) := by ring
            omega
          by_contra hne
          have := Nat.mul_le_mul (by omega : r.toNat + 1 ≤ rStar) (by omega : r.toNat + 1 ≤ rStar); omega
        omega
      · rw [ite_eq_right hdone]
        have hr_le : r.toNat ≤ rStar := by rw [hrStar]; exact Nat.le_sqrt.mpr hp_lt.le
        set k := rStar - r.toNat
        have hk_le : k ≤ 2 ^ 21 := by omega
        have hd_lo : k * (2 * r.toNat) ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d := by
          rw [hd_val]
          have : r.toNat * r.toNat + k * (2 * r.toNat) ≤ rStar * rStar := by
            have : rStar = r.toNat + k := by omega
            rw [this]; nlinarith
          exact Nat.le_sub_of_add_le (by linarith [hx_lo])
        have hd_hi : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d ≤ (k + 1) * (2 * r.toNat) + (k + 1) * (k + 1) := by
          rw [hd_val]
          have : rStar + 1 = r.toNat + (k + 1) := by omega
          rw [this] at hx_hi
          have : (r.toNat + (k + 1)) * (r.toNat + (k + 1)) = r.toNat * r.toNat + (k + 1) * (2 * r.toNat) + (k + 1) * (k + 1) := by ring
          exact Nat.sub_le_of_le_add (by linarith)
        have hkk_lt : (k + 1) * (k + 1) < 2 * r.toNat := by
          have : (k + 1) * (k + 1) ≤ (2 ^ 21 + 1) * (2 ^ 21 + 1) := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hd_bnd : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d ≤ (2 ^ 21 + 2) * (2 * r.toNat) := by
          have h1 := Nat.mul_le_mul_right (2 * r.toNat) (by omega : k + 1 ≤ 2 ^ 21 + 1)
          linarith
        have hda_bnd : k ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (2 * r.toNat) ∧
            DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (2 * r.toNat) ≤ k + 1 := by
          constructor
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr hd_lo
          · have h1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d < (k + 2) * (2 * r.toNat) := by
              have : (k + 2) * (2 * r.toNat) = (k + 1) * (2 * r.toNat) + 2 * r.toNat := by ring
              omega
            have := Nat.div_lt_of_lt_mul (by rwa [mul_comm] : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d < (2 * r.toNat) * (k + 2)); omega
        have hsb := hstep_bnd d hd_bnd; dsimp only at hsb
        set st := max (1 : UInt64) (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 d s / denom)
        have hadd : (r + st).toNat = r.toNat + st.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
        change 2 ^ 49 ≤ (r + st).toNat ∧ (r + st).toNat < 2 ^ 51 ∧ (r + st).toNat ≤ rStar + 4 ∧ rStar ≤ (r + st).toNat + 4
        rw [hadd]; exact ⟨by omega, by omega, by omega, by omega⟩
    · rw [ite_eq_right hlt]
      have hp_gt : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x < r.toNat * r.toNat := by
        have hge : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x ≤ r.toNat * r.toNat := by
          have h1 := mt (nk48_lt128U_iff _ _).mpr hlt; rw [nk48_mul128U_spec_nk] at h1; exact not_lt.mp h1
        have hne : r.toNat * r.toNat ≠ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x := fun h =>
          heq ((nk48_val128U_eq_iff _ _).mpr (by rw [nk48_mul128U_spec_nk, h]))
        exact lt_of_le_of_ne hge (Ne.symm hne)
      generalize hd_eq : NativeKernel.VoronoiK2.Iv48Core.sub128U (NativeKernel.VoronoiK2.Iv48Core.mul128U r r) x = d
      have hd_val : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d = r.toNat * r.toNat - DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x := by
        rw [← hd_eq, nk48_sub128U_spec (by rw [nk48_mul128U_spec_nk]; exact hp_gt.le), nk48_mul128U_spec_nk]
      have hr_gt : rStar + 1 ≤ r.toNat := by
        by_contra hle; push Not at hle
        have hle' : r.toNat ≤ rStar := Nat.le_of_lt_succ hle
        exact not_lt.mpr ((Nat.mul_le_mul hle' hle').trans hx_lo) hp_gt
      set k := r.toNat - rStar
      have hk_bnd : 1 ≤ k ∧ k ≤ 2 ^ 21 := by omega
      have hd_hi : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d ≤ k * (2 * r.toNat) := by
        rw [hd_val]
        have hr_eq : r.toNat = rStar + k := by omega
        have hid : r.toNat * r.toNat = rStar * rStar + k * (2 * rStar + k) := by rw [hr_eq]; ring
        have hle' : k * (2 * rStar + k) ≤ k * (2 * r.toNat) := Nat.mul_le_mul_left k (by omega)
        have hsum : r.toNat * r.toNat ≤ k * (2 * r.toNat) + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x :=
          calc r.toNat * r.toNat = rStar * rStar + k * (2 * rStar + k) := hid
            _ ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x + k * (2 * r.toNat) := Nat.add_le_add hx_lo hle'
            _ = k * (2 * r.toNat) + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x := add_comm _ _
        exact Nat.sub_le_of_le_add hsum
      have hd_lo : (k - 1) * (2 * r.toNat) ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d + k * k := by
        rw [hd_val]
        have hr_eq : r.toNat = rStar + k := by omega
        have hk1 : k = (k - 1) + 1 := by omega
        have h1 : (rStar + 1) * (rStar + 1) + (k - 1) * (2 * r.toNat) ≤ r.toNat * r.toNat + k * k := by
          rw [hr_eq, hk1]
          have hsp : (rStar + ((k - 1) + 1)) * (rStar + ((k - 1) + 1)) + ((k - 1) + 1) * ((k - 1) + 1) =
              (rStar + 1) * (rStar + 1) + (k - 1) * (2 * (rStar + ((k - 1) + 1))) + (2 * (k - 1) + 1) := by ring
          exact hsp.symm ▸ Nat.le_add_right _ _
        have h2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x ≤ (rStar + 1) * (rStar + 1) := hx_hi.le
        have h3 : (k - 1) * (2 * r.toNat) + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x ≤ r.toNat * r.toNat + k * k := by
          calc (k - 1) * (2 * r.toNat) + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x
              ≤ (k - 1) * (2 * r.toNat) + (rStar + 1) * (rStar + 1) := Nat.add_le_add_left h2 _
            _ = (rStar + 1) * (rStar + 1) + (k - 1) * (2 * r.toNat) := add_comm _ _
            _ ≤ r.toNat * r.toNat + k * k := h1
        have hsub : r.toNat * r.toNat - DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x = r.toNat * r.toNat :=
          Nat.sub_add_cancel hp_gt.le
        have h4 : (k - 1) * (2 * r.toNat) + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x ≤
            (r.toNat * r.toNat - DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x + k * k) + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x := by
          rw [add_right_comm, hsub]; exact h3
        exact Nat.le_of_add_le_add_right h4
      have hkk_lt : k * k < 2 * r.toNat := by
        have := Nat.mul_le_mul hk_bnd.2 hk_bnd.2; omega
      have hd_bnd : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d ≤ (2 ^ 21 + 2) * (2 * r.toNat) :=
        hd_hi.trans (Nat.mul_le_mul_right _ (by omega))
      have hda_bnd : k - 2 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (2 * r.toNat) ∧
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d / (2 * r.toNat) ≤ k := by
        constructor
        · by_cases hk2 : k ≤ 2
          · exact Nat.zero_le _ |> fun h => by rwa [Nat.sub_eq_zero_of_le hk2]
          · apply (Nat.le_div_iff_mul_le (by omega)).mpr
            have hsp : (k - 1) * (2 * r.toNat) = (k - 2) * (2 * r.toNat) + 2 * r.toNat := by
              rw [show k - 1 = (k - 2) + 1 by omega]; ring
            have hsum : (k - 2) * (2 * r.toNat) + k * k ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U d + k * k := by
              have : (k - 2) * (2 * r.toNat) + k * k < (k - 2) * (2 * r.toNat) + 2 * r.toNat := Nat.add_lt_add_left hkk_lt _
              exact (this.le.trans_eq hsp.symm).trans hd_lo
            exact Nat.le_of_add_le_add_right hsum
        · exact (Nat.div_le_div_right hd_hi).trans (by rw [Nat.mul_div_cancel _ (by omega)])
      have hsb := hstep_bnd d hd_bnd; dsimp only at hsb
      set st := max (1 : UInt64) (NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 d s / denom)
      have hst_lt : st < r := UInt64.lt_iff_toNat_lt.mpr (by omega)
      rw [ite_eq_left hst_lt]
      have hsub : (r - st).toNat = r.toNat - st.toNat :=
        UInt64.toNat_sub_of_le r st (UInt64.le_iff_toNat_le.mpr (by omega))
      change 2 ^ 49 ≤ (r - st).toNat ∧ (r - st).toNat < 2 ^ 51 ∧ (r - st).toNat ≤ rStar + 4 ∧ rStar ≤ (r - st).toNat + 4
      rw [hsub]; exact ⟨by omega, by omega, by omega, by omega⟩

theorem nk48_sqrtPos48_isSome_n30 {a : UInt64}
    (ha_lo : 12 * 2 ^ 48 ≤ a.toNat) (ha_hi : a.toNat ≤ 32 * 2 ^ 48) :
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrtPos48 a).isSome = true := by
  have ha0 : 0 < a.toNat := by omega
  have hne0 : (a == (0 : UInt64)) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at ha0; exact Nat.lt_irrefl 0 ha0
  have hnotlim : ¬(NativeKernel.VoronoiK2.Iv48Core.LIM48U < a) := by
    intro h; have hlt := UInt64.lt_iff_toNat_lt.mp h
    have h2 : NativeKernel.VoronoiK2.Iv48Core.LIM48U.toNat = 2 ^ 61 := by decide
    rw [h2] at hlt; linarith
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrtPos48
  rw [hne0]; rw [ite_eq_right (by decide)]; rw [ite_eq_right hnotlim]
  set bits := NativeKernel.VoronoiK2.Iv48Core.bitLen64 a
  have hbl := nk48_bitLen64_spec ha0; dsimp only at hbl
  change 1 ≤ bits.toNat ∧ bits.toNat ≤ 64 ∧ 2 ^ (bits.toNat - 1) ≤ a.toNat ∧ a.toNat < 2 ^ bits.toNat at hbl
  have hbits_bnd : 52 ≤ bits.toNat ∧ bits.toNat ≤ 54 := by
    constructor
    · by_contra hlt; have : 2 ^ bits.toNat ≤ 2 ^ 51 := Nat.pow_le_pow_right (by omega) (by omega); linarith [hbl.2.2.2]
    · by_contra hgt; have : 2 ^ 54 ≤ 2 ^ (bits.toNat - 1) := Nat.pow_le_pow_right (by omega) (by omega); linarith [hbl.2.2.1]
  have hb_cases : bits.toNat = 52 ∨ bits.toNat = 53 ∨ bits.toNat = 54 := by omega
  set e0 : Int64 := (60 : Int64) - bits.toInt64
  set e : Int64 := if (e0.toUInt64 &&& (1 : UInt64)) != (0 : UInt64) then e0 - (1 : Int64) else e0
  set aSc : UInt64 := if (0 : Int64) ≤ e then a <<< e.toUInt64 else a >>> (-e).toUInt64
  set sh : Int64 := NativeKernel.VoronoiK2.Iv48Core.fdivPos64 ((48 : Int64) - e) 2
  have he_sh_aSc : (e = 8 ∧ sh = 20 ∧ aSc.toNat = a.toNat * 2 ^ 8) ∨
                   (e = 6 ∧ sh = 21 ∧ aSc.toNat = a.toNat * 2 ^ 6) := by
    rcases hb_cases with hb | hb | hb
    · left
      have hb64 : bits = 52 := nk48_uint64_ext hb
      have he0 : e0 = 8 := by simp only [e0, hb64]; decide
      have he : e = 8 := by simp only [e, he0]; decide
      have hsh : sh = 20 := by simp only [sh, he]; decide
      have haS : aSc.toNat = a.toNat * 2 ^ 8 := by
        simp only [aSc, he, ite_eq_left (by decide : (0 : Int64) ≤ 8), UInt64.toNat_shiftLeft]
        have h8 : (8 : Int64).toUInt64.toNat % 64 = 8 := by decide
        rw [h8, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨he, hsh, haS⟩
    · right
      have hb64 : bits = 53 := nk48_uint64_ext hb
      have he0 : e0 = 7 := by simp only [e0, hb64]; decide
      have he : e = 6 := by simp only [e, he0]; decide
      have hsh : sh = 21 := by simp only [sh, he]; decide
      have haS : aSc.toNat = a.toNat * 2 ^ 6 := by
        simp only [aSc, he, ite_eq_left (by decide : (0 : Int64) ≤ 6), UInt64.toNat_shiftLeft]
        have h6 : (6 : Int64).toUInt64.toNat % 64 = 6 := by decide
        rw [h6, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨he, hsh, haS⟩
    · right
      have hb64 : bits = 54 := nk48_uint64_ext hb
      have he0 : e0 = 6 := by simp only [e0, hb64]; decide
      have he : e = 6 := by simp only [e, he0]; decide
      have hsh : sh = 21 := by simp only [sh, he]; decide
      have haS : aSc.toNat = a.toNat * 2 ^ 6 := by
        simp only [aSc, he, ite_eq_left (by decide : (0 : Int64) ≤ 6), UInt64.toNat_shiftLeft]
        have h6 : (6 : Int64).toUInt64.toNat % 64 = 6 := by decide
        rw [h6, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨he, hsh, haS⟩
  have haSc_bnd : 2 ^ 58 ≤ aSc.toNat ∧ aSc.toNat < 2 ^ 60 := by
    rcases he_sh_aSc with ⟨he, _, h⟩ | ⟨he, _, h⟩
    · have : bits.toNat = 52 := by
        by_contra hne
        have hge52 : 52 ≤ bits.toNat - 1 := by omega
        rcases hb_cases with hb | hb | hb
        · exact hne hb
        · have hb64 : bits = 53 := nk48_uint64_ext hb
          have he0' : e0 = 7 := by simp only [e0, hb64]; decide
          have h6 : e = 6 := by simp only [e, he0']; decide
          exact absurd (he.symm.trans h6) (by decide)
        · have hb64 : bits = 54 := nk48_uint64_ext hb
          have he0' : e0 = 6 := by simp only [e0, hb64]; decide
          have h6 : e = 6 := by simp only [e, he0']; decide
          exact absurd (he.symm.trans h6) (by decide)
      have hlt52 : a.toNat < 2 ^ 52 := by rw [this] at hbl; exact hbl.2.2.2
      exact ⟨by linarith, by linarith⟩
    · rcases hb_cases with hb | hb | hb
      · have hb64 : bits = 52 := nk48_uint64_ext hb
        have he0' : e0 = 8 := by simp only [e0, hb64]; decide
        have h52 : e = 8 := by simp only [e, he0']; decide
        exact absurd (he.symm.trans h52) (by decide)
      · have : 2 ^ 52 ≤ a.toNat ∧ a.toNat < 2 ^ 53 := by
          rw [hb] at hbl; exact ⟨hbl.2.2.1, hbl.2.2.2⟩
        exact ⟨by linarith, by linarith⟩
      · have : 2 ^ 53 ≤ a.toNat ∧ a.toNat < 2 ^ 54 := by
          rw [hb] at hbl; exact ⟨hbl.2.2.1, hbl.2.2.2⟩
        exact ⟨by linarith, by linarith⟩
  set g := NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64 aSc
  have hg_exact : g.toNat = Nat.sqrt aSc.toNat := by
    change (NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64 aSc).toNat = _
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64
    have hne : (aSc == (0 : UInt64)) = false := by
      rw [beq_eq_false_iff_ne]; intro h; rw [h] at haSc_bnd; exact absurd haSc_bnd.1 (by decide)
    rw [hne]; rw [ite_eq_right (by decide)]; dsimp only
    have hblS := nk48_bitLen64_spec (x := aSc) (by omega); dsimp only at hblS
    change 1 ≤ (NativeKernel.VoronoiK2.Iv48Core.bitLen64 aSc).toNat ∧ _ ∧ _ ∧ _ at hblS
    have hblS_bnd : (NativeKernel.VoronoiK2.Iv48Core.bitLen64 aSc).toNat = 59 ∨
                    (NativeKernel.VoronoiK2.Iv48Core.bitLen64 aSc).toNat = 60 := by
      have h1 : 59 ≤ (NativeKernel.VoronoiK2.Iv48Core.bitLen64 aSc).toNat := by
        by_contra hlt; have : 2 ^ (NativeKernel.VoronoiK2.Iv48Core.bitLen64 aSc).toNat ≤ 2 ^ 58 := Nat.pow_le_pow_right (by omega) (by omega); linarith [hblS.2.2.2]
      have h2 : (NativeKernel.VoronoiK2.Iv48Core.bitLen64 aSc).toNat ≤ 60 := by
        by_contra hgt; have : 2 ^ 60 ≤ 2 ^ ((NativeKernel.VoronoiK2.Iv48Core.bitLen64 aSc).toNat - 1) := Nat.pow_le_pow_right (by omega) (by omega); linarith [hblS.2.2.1]
      omega
    have hinit : ((1 : UInt64) <<< ((NativeKernel.VoronoiK2.Iv48Core.bitLen64 aSc + 1) >>> (1 : UInt64))).toNat = 2 ^ 30 := by
      rcases hblS_bnd with h | h
      · rw [show NativeKernel.VoronoiK2.Iv48Core.bitLen64 aSc = 59 from nk48_uint64_ext h]; decide
      · rw [show NativeKernel.VoronoiK2.Iv48Core.bitLen64 aSc = 60 from nk48_uint64_ext h]; decide
    have hns_lo : 2 ^ 29 ≤ Nat.sqrt aSc.toNat := Nat.le_sqrt.mpr (by linarith [haSc_bnd.1])
    have hns_hi : Nat.sqrt aSc.toNat < 2 ^ 30 := by
      by_contra hge
      have h1 : 2 ^ 30 * 2 ^ 30 ≤ Nat.sqrt aSc.toNat * Nat.sqrt aSc.toNat := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
      have h2 : Nat.sqrt aSc.toNat * Nat.sqrt aSc.toNat ≤ aSc.toNat := Nat.sqrt_le aSc.toNat
      linarith [haSc_bnd.2, h1, h2]
    exact nk48_isqrt64Loop_exact_n30 haSc_bnd.1 haSc_bnd.2 _ (by rw [hinit]; exact hns_hi.le) (by rw [hinit])
  set rInit : UInt64 := if (0 : Int64) ≤ sh then g <<< sh.toUInt64 else g >>> (-sh).toUInt64
  set x : UInt64 × UInt64 := (a >>> (16 : UInt64), a <<< (48 : UInt64))
  have hx_val : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x = a.toNat * 2 ^ 48 := by
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U; dsimp only [x]
    have h1 : (a >>> (16 : UInt64)).toNat = a.toNat / 2 ^ 16 := by
      rw [UInt64.toNat_shiftRight, show (16 : UInt64).toNat % 64 = 16 by decide, Nat.shiftRight_eq_div_pow]
    have h2 : (a <<< (48 : UInt64)).toNat = (a.toNat % 2 ^ 16) * 2 ^ 48 := by
      rw [UInt64.toNat_shiftLeft, show (48 : UInt64).toNat % 64 = 48 by decide, Nat.shiftLeft_eq]
      have hd : a.toNat = (a.toNat / 2 ^ 16) * 2 ^ 16 + a.toNat % 2 ^ 16 := by omega
      have hmul : a.toNat * 2 ^ 48 = (a.toNat / 2 ^ 16) * 2 ^ 64 + (a.toNat % 2 ^ 16) * 2 ^ 48 := by
        calc a.toNat * 2 ^ 48 = ((a.toNat / 2 ^ 16) * 2 ^ 16 + a.toNat % 2 ^ 16) * 2 ^ 48 := by rw [← hd]
          _ = _ := by ring
      rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    have hd : a.toNat = (a.toNat / 2 ^ 16) * 2 ^ 16 + a.toNat % 2 ^ 16 := by omega
    calc (a.toNat / 2 ^ 16) * 2 ^ 64 + (a.toNat % 2 ^ 16) * 2 ^ 48
        = ((a.toNat / 2 ^ 16) * 2 ^ 16 + a.toNat % 2 ^ 16) * 2 ^ 48 := by ring
      _ = a.toNat * 2 ^ 48 := by rw [← hd]
  set rStar := Nat.sqrt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x)
  have hrS_le : rStar * rStar ≤ a.toNat * 2 ^ 48 := by rw [← hx_val]; simpa [sq] using Nat.sqrt_le _
  have hrS_lt : a.toNat * 2 ^ 48 < (rStar + 1) * (rStar + 1) := by rw [← hx_val]; simpa [sq] using Nat.lt_succ_sqrt _
  have hrS_bnd : 2 ^ 49 + 100 ≤ rStar ∧ rStar + 100 < 2 ^ 51 := by
    constructor
    · rw [show rStar = Nat.sqrt (a.toNat * 2 ^ 48) from congrArg Nat.sqrt hx_val]
      exact Nat.le_sqrt.mpr (by
        have hc : (2 ^ 49 + 100) * (2 ^ 49 + 100) ≤ 12 * 2 ^ 48 * 2 ^ 48 := by norm_num
        linarith)
    · by_contra hge
      have h1 : (2 ^ 51 - 100) * (2 ^ 51 - 100) ≤ rStar * rStar := Nat.mul_le_mul (by omega) (by omega)
      have hc : 32 * 2 ^ 48 * 2 ^ 48 < (2 ^ 51 - 100) * (2 ^ 51 - 100) := by norm_num
      linarith [hrS_le, h1, hc]
  have hg_bnd : 2 ^ 29 ≤ g.toNat ∧ g.toNat < 2 ^ 30 := by
    rw [hg_exact]; constructor
    · exact Nat.le_sqrt.mpr (by linarith [haSc_bnd.1])
    · by_contra hge; have := Nat.sqrt_le aSc.toNat; have := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge); linarith [haSc_bnd.2]
  have hns_le := Nat.sqrt_le aSc.toNat
  have hns_lt := Nat.lt_succ_sqrt aSc.toNat
  have hri_err : 2 ^ 49 ≤ rInit.toNat ∧ rInit.toNat < 2 ^ 51 ∧ rInit.toNat ≤ rStar ∧ rStar ≤ rInit.toNat + 2 ^ 21 := by
    rcases he_sh_aSc with ⟨_, hsh, haS⟩ | ⟨_, hsh, haS⟩
    · have hrv : rInit.toNat = g.toNat * 2 ^ 20 := by
        simp only [rInit, hsh, ite_eq_left (by decide : (0 : Int64) ≤ 20), UInt64.toNat_shiftLeft]
        have h20 : (20 : Int64).toUInt64.toNat % 64 = 20 := by decide
        rw [h20, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by linarith [hg_bnd.2])
      have hsq_lo : (g.toNat * 2 ^ 20) * (g.toNat * 2 ^ 20) ≤ a.toNat * 2 ^ 48 := by
        have : g.toNat * g.toNat ≤ a.toNat * 2 ^ 8 := by rw [hg_exact, ← haS]; simpa [sq] using hns_le
        calc (g.toNat * 2 ^ 20) * (g.toNat * 2 ^ 20) = (g.toNat * g.toNat) * 2 ^ 40 := by ring
          _ ≤ (a.toNat * 2 ^ 8) * 2 ^ 40 := Nat.mul_le_mul_right _ this
          _ = a.toNat * 2 ^ 48 := by ring
      have hsq_hi : a.toNat * 2 ^ 48 < ((g.toNat + 1) * 2 ^ 20) * ((g.toNat + 1) * 2 ^ 20) := by
        have : a.toNat * 2 ^ 8 < (g.toNat + 1) * (g.toNat + 1) := by rw [hg_exact, ← haS]; simpa [sq] using hns_lt
        calc a.toNat * 2 ^ 48 = (a.toNat * 2 ^ 8) * 2 ^ 40 := by ring
          _ < ((g.toNat + 1) * (g.toNat + 1)) * 2 ^ 40 := Nat.mul_lt_mul_of_pos_right this (by positivity)
          _ = ((g.toNat + 1) * 2 ^ 20) * ((g.toNat + 1) * 2 ^ 20) := by ring
      have hge : rInit.toNat ≤ rStar := by
        rw [hrv, show rStar = Nat.sqrt (a.toNat * 2 ^ 48) from congrArg Nat.sqrt hx_val]; exact Nat.le_sqrt.mpr hsq_lo
      have hlt : rStar < (g.toNat + 1) * 2 ^ 20 := by
        by_contra hge'; have := Nat.mul_le_mul (not_lt.mp hge') (not_lt.mp hge'); linarith
      refine ⟨by linarith [hg_bnd.1], by linarith [hg_bnd.2], hge, by linarith⟩
    · have hrv : rInit.toNat = g.toNat * 2 ^ 21 := by
        simp only [rInit, hsh, ite_eq_left (by decide : (0 : Int64) ≤ 21), UInt64.toNat_shiftLeft]
        have h21 : (21 : Int64).toUInt64.toNat % 64 = 21 := by decide
        rw [h21, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by linarith [hg_bnd.2])
      have hsq_lo : (g.toNat * 2 ^ 21) * (g.toNat * 2 ^ 21) ≤ a.toNat * 2 ^ 48 := by
        have : g.toNat * g.toNat ≤ a.toNat * 2 ^ 6 := by rw [hg_exact, ← haS]; simpa [sq] using hns_le
        calc (g.toNat * 2 ^ 21) * (g.toNat * 2 ^ 21) = (g.toNat * g.toNat) * 2 ^ 42 := by ring
          _ ≤ (a.toNat * 2 ^ 6) * 2 ^ 42 := Nat.mul_le_mul_right _ this
          _ = a.toNat * 2 ^ 48 := by ring
      have hsq_hi : a.toNat * 2 ^ 48 < ((g.toNat + 1) * 2 ^ 21) * ((g.toNat + 1) * 2 ^ 21) := by
        have : a.toNat * 2 ^ 6 < (g.toNat + 1) * (g.toNat + 1) := by rw [hg_exact, ← haS]; simpa [sq] using hns_lt
        calc a.toNat * 2 ^ 48 = (a.toNat * 2 ^ 6) * 2 ^ 42 := by ring
          _ < ((g.toNat + 1) * (g.toNat + 1)) * 2 ^ 42 := Nat.mul_lt_mul_of_pos_right this (by positivity)
          _ = ((g.toNat + 1) * 2 ^ 21) * ((g.toNat + 1) * 2 ^ 21) := by ring
      have hge : rInit.toNat ≤ rStar := by
        rw [hrv, show rStar = Nat.sqrt (a.toNat * 2 ^ 48) from congrArg Nat.sqrt hx_val]; exact Nat.le_sqrt.mpr hsq_lo
      have hlt : rStar < (g.toNat + 1) * 2 ^ 21 := by
        by_contra hge'; have := Nat.mul_le_mul (not_lt.mp hge') (not_lt.mp hge'); linarith
      refine ⟨by linarith [hg_bnd.1], by linarith [hg_bnd.2], hge, by linarith⟩
  have hmax : max (1 : UInt64) rInit = rInit := by
    change (if (1 : UInt64) ≤ rInit then rInit else 1) = rInit
    exact ite_eq_left (UInt64.le_iff_toNat_le.mpr (by change 1 ≤ rInit.toNat; linarith [hri_err.1]))
  have hstep1 := nk48_sqrt48Newton_step_err rfl hrS_bnd.1 hrS_bnd.2 hri_err.1 hri_err.2.1 ⟨by linarith [hri_err.2.2.1], by linarith [hri_err.2.2.2]⟩
  set rm := NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 1 rInit
  have hstep2 := nk48_sqrt48Newton_step_err rfl hrS_bnd.1 hrS_bnd.2 hstep1.1 hstep1.2.1 ⟨by linarith [hstep1.2.2.1], by linarith [hstep1.2.2.2]⟩
  have hr1_eq : ∀ r : UInt64,
      NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 2 r =
      NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 1
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 1 r) := by
    intro r
    conv_lhs => unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton
    conv_rhs => arg 3; unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton
    dsimp only
    by_cases h1 : (NativeKernel.VoronoiK2.Iv48Core.mul128U r r == x) = true
    · simp only [h1, ↓reduceIte]
      unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton; dsimp only
      simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : NativeKernel.VoronoiK2.Iv48Core.lt128U (NativeKernel.VoronoiK2.Iv48Core.mul128U r r) x = true
      · simp only [h2, ↓reduceIte]
        by_cases h3 : ((NativeKernel.VoronoiK2.Iv48Core.sub128U x (NativeKernel.VoronoiK2.Iv48Core.mul128U r r)).1 == 0 &&
            (NativeKernel.VoronoiK2.Iv48Core.sub128U x (NativeKernel.VoronoiK2.Iv48Core.mul128U r r)).2 < r + r + 1) = true
        · simp only [h3, ↓reduceIte]
          unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton; dsimp only
          simp only [h1, Bool.false_eq_true, h2, h3, ↓reduceIte]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
  set r1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 2 (max (1 : UInt64) rInit)
  have hr1_err : 2 ^ 49 ≤ r1.toNat ∧ r1.toNat ≤ rStar + 4 ∧ rStar ≤ r1.toNat + 4 := by
    have h2 : 2 ^ 49 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 1 rm).toNat ∧
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 1 rm).toNat < 2 ^ 51 ∧
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 1 rm).toNat ≤ rStar + 4 ∧
        rStar ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 1 rm).toNat + 4 := hstep2
    rw [show r1 = NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 1 rm from by
      change NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x 2 (max (1 : UInt64) rInit) = _
      rw [hmax, hr1_eq rInit]]
    exact ⟨h2.1, h2.2.2.1, h2.2.2.2⟩
  have hr_exact : (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Adjust x 8 r1).toNat = rStar :=
    nk48_sqrt48Adjust_exact rfl (by omega) (by omega) 8 r1 (by omega) (by omega) (by omega)
  set r := NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Adjust x 8 r1
  have hpLo_le : rStar * rStar ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x := by rw [hx_val]; exact hrS_le
  set rHi := if (NativeKernel.VoronoiK2.Iv48Core.mul128U r r == x) = true then r else r + 1
  have hrHi_le : rHi ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48U := by
    have hlim : NativeKernel.VoronoiK2.Iv48Core.LIM48U.toNat = 2 ^ 61 := by decide
    apply UInt64.le_iff_toNat_le.mpr; rw [hlim]
    dsimp only [rHi]
    split_ifs
    · rw [hr_exact]; omega
    · rw [UInt64.toNat_add, hr_exact]; change (rStar + 1) % 2 ^ 64 ≤ 2 ^ 61; omega
  have hrHi_ge : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U x ≤ rHi.toNat * rHi.toNat := by
    dsimp only [rHi]
    split_ifs with he
    · have hm := (nk48_val128U_eq_iff _ _).mp he; rw [nk48_mul128U_spec_nk, hr_exact] at hm; rw [hr_exact]; exact hm.symm.le
    · rw [UInt64.toNat_add, hr_exact]; change _ ≤ ((rStar + 1) % 2 ^ 64) * ((rStar + 1) % 2 ^ 64)
      rw [Nat.mod_eq_of_lt (by omega : rStar + 1 < 2 ^ 64), hx_val]; exact hrS_lt.le
  have hcond : (decide (rHi ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48U) &&
      NativeKernel.VoronoiK2.Iv48Core.le128U (NativeKernel.VoronoiK2.Iv48Core.mul128U r r) x &&
      NativeKernel.VoronoiK2.Iv48Core.le128U x (NativeKernel.VoronoiK2.Iv48Core.mul128U rHi rHi)) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, nk48_le128U_iff_nk, nk48_le128U_iff_nk,
        nk48_mul128U_spec_nk, nk48_mul128U_spec_nk, hr_exact]
    exact ⟨⟨hrHi_le, hpLo_le⟩, hrHi_ge⟩
  rw [ite_eq_left hcond]; rfl

theorem nk48_betaOfX_bounds_Icc {Q xLo xHi x : ℝ} (hQ : 1 < Q)
    (hx0 : 0 ≤ xLo) (hx1 : xHi ≤ Real.pi) (hx : x ∈ Set.Icc xLo xHi) :
    min (betaOfX Q xLo) (betaOfX Q xHi) ≤ betaOfX Q x ∧
    betaOfX Q x ≤ (if xHi ≤ xMax Q then betaOfX Q xHi else alphaMax Q) := by
  have hdm0 : 0 ≤ xMax Q := Real.arccos_nonneg _
  have hdm1 : xMax Q ≤ Real.pi := Real.arccos_le_pi _
  have hQ0 : 0 < Q := by linarith
  have hcos_dm : Q * Real.cos (xMax Q) = 1 := by
    unfold xMax; rw [Real.cos_arccos (by linarith [div_pos one_pos hQ0]) ((div_le_one hQ0).mpr hQ.le)]
    field_simp [hQ0.ne']
  have hmono : MonotoneOn (betaOfX Q) (Set.Icc 0 (xMax Q)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (xMax Q))
    · exact (bnd_cont_betaOfX hQ).continuousOn
    · intro t ht; exact (hasDerivAt_betaOfX hQ).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hasDerivAt_betaOfX hQ).deriv]
      have hcos : Real.cos (xMax Q) ≤ Real.cos t := Real.antitoneOn_cos ⟨ht.1.le, ht.2.le.trans hdm1⟩ ⟨hdm0, hdm1⟩ ht.2.le
      exact div_nonneg (by nlinarith) (sq_nonneg _)
  have hanti : AntitoneOn (betaOfX Q) (Set.Icc (xMax Q) Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (xMax Q) Real.pi)
    · exact (bnd_cont_betaOfX hQ).continuousOn
    · intro t ht; exact (hasDerivAt_betaOfX hQ).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hasDerivAt_betaOfX hQ).deriv]
      have hcos : Real.cos t ≤ Real.cos (xMax Q) := Real.antitoneOn_cos ⟨hdm0, hdm1⟩ ⟨hdm0.trans ht.1.le, ht.2.le⟩ ht.1.le
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  constructor
  · by_cases h1 : x ≤ xMax Q
    · exact (min_le_left _ _).trans (hmono ⟨hx0, hx.1.trans h1⟩ ⟨hx0.trans hx.1, h1⟩ hx.1)
    · have hxge : xMax Q ≤ x := by linarith
      exact (min_le_right _ _).trans (hanti ⟨hxge, hx.2.trans hx1⟩ ⟨hxge.trans hx.2, hx1⟩ hx.2)
  · split_ifs with hhi
    · exact hmono ⟨hx0.trans hx.1, hx.2.trans hhi⟩ ⟨hx0.trans (hx.1.trans hx.2), hhi⟩ hx.2
    · by_cases hm : x ≤ xMax Q
      · exact (betaOfX_mem hQ (hx0.trans hx.1) hm).2
      · have hge : xMax Q ≤ x := by linarith
        exact (hanti ⟨le_rfl, hdm1⟩ ⟨hge, hx.2.trans hx1⟩ hge).trans (betaOfX_mem hQ hdm0 le_rfl).2

theorem nk48_evalSBetaPt48Raw_sound {Q : ℝ}
    {qIv q2p1 twoQ alphaIv : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hQ : 1 < Q) (hq : nk48Encloses qIv Q) (hqV : qIv.isValid = true) (hqLoNn : (0 : Int64) ≤ qIv.lo)
    (hq2 : nk48Encloses q2p1 (Q ^ 2 + 1))
    (h2q : nk48Encloses twoQ (2 * Q)) (hal : nk48Encloses alphaIv (alphaMax Q))
    (halV : alphaIv.isValid = true)
    {x : Int64} {pt : NativeKernel.VoronoiK2.Iv48Core.SBetaPt48}
    (hx0 : 0 ≤ x.toInt) (hx1 : (x.toInt : ℝ) / S48R ≤ Real.pi)
    (he : NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv x = some pt) :
    let xR := (x.toInt : ℝ) / S48R
    nk48Encloses pt.sx (Real.sin xR) ∧ nk48Encloses pt.cx (Real.cos xR) ∧
    nk48Encloses pt.s (sOfX Q xR) ∧ nk48Encloses pt.beta (betaOfX Q xR) ∧
    pt.sx.isValid = true ∧ pt.cx.isValid = true ∧ pt.s.isValid = true ∧ pt.beta.isValid = true ∧
    0 ≤ pt.beta.lo.toInt ∧ pt.beta.hi.toInt ≤ alphaIv.hi.toInt := by
  have hxR0 : 0 ≤ (x.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast hx0) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
  have halB := nk48_contains_of_valid hal halV
  have halLim := nk48_isValid_bounds halV
  have hbM : 0 ≤ betaOfX Q ((x.toInt : ℝ) / S48R) ∧ betaOfX Q ((x.toInt : ℝ) / S48R) ≤ alphaMax Q := by
    have h := nk48_betaOfX_bounds_Icc hQ hxR0 hx1 ⟨le_rfl, le_rfl⟩
    refine ⟨(betaOfX_mem_Icc_pi hQ hxR0 hx1).1, h.2.trans ?_⟩
    split_ifs with hm
    · exact (betaOfX_mem hQ hxR0 hm).2
    · exact le_rfl
  unfold NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw at he
  dsimp only at he
  by_cases h0 : (x == (0 : Int64)) = true
  · rw [ite_eq_left h0] at he; simp only [Option.some.injEq] at he; subst he
    have hxZ : x = 0 := beq_iff_eq.mp h0
    subst hxZ
    have hsx : (0 : ℝ) = Real.sin 0 := by simp
    have hcx : (1 : ℝ) = Real.cos 0 := by simp
    have hs : Q - 1 = sOfX Q 0 := by
      unfold sOfX; rw [Real.cos_zero, mul_one, show Q ^ 2 + 1 - 2 * Q = (Q - 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    have hbv : betaOfX Q 0 = 0 := by unfold betaOfX; simp
    have hqB := nk48_isValid_bounds hqV
    have hqLo0 : 0 ≤ qIv.lo.toInt := Int64.le_iff_toInt_le.mp hqLoNn
    have h1I : NativeKernel.VoronoiK2.Iv48Core.Iv48.one = ⟨281474976710656, 281474976710656⟩ := rfl
    have hS1 : (281474976710656 : Int64).toInt = 281474976710656 := by decide
    have hsub : (qIv.lo - 281474976710656).toInt = qIv.lo.toInt - 281474976710656 := by
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by rw [hS1]; omega) (by rw [hS1]; omega), hS1]
    have hsubH : (qIv.hi - 281474976710656).toInt = qIv.hi.toInt - 281474976710656 := by
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by rw [hS1]; omega) (by rw [hS1]; omega), hS1]
    have hchkB : (decide (NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ qIv.lo - 281474976710656) &&
        decide (qIv.hi - 281474976710656 ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48) &&
        decide (qIv.lo - 281474976710656 ≤ qIv.hi - 281474976710656)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt, hsub, hsubH]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hvalid_sub : (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub qIv NativeKernel.VoronoiK2.Iv48Core.Iv48.one).isValid = true := by
      rw [h1I]
      unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked
      have h1V : NativeKernel.VoronoiK2.Iv48Core.Iv48.isValid ⟨281474976710656, 281474976710656⟩ = true :=
        nk48_isValid_mk (by decide) (by decide) (by decide)
      rw [hqV, h1V, Bool.and_self]; rw [ite_eq_left (by decide)]; dsimp only
      have hchkB' : (decide (NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ qIv.lo - 281474976710656) &&
          decide (qIv.lo - 281474976710656 ≤ qIv.hi - 281474976710656) &&
          decide (qIv.hi - 281474976710656 ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt, hsub, hsubH]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [ite_eq_left hchkB']
      exact nk48_isValid_mk (by rw [hsub]; omega) (by rw [hsub, hsubH]; omega) (by rw [hsubH]; omega)
    have halHi_nn : 0 ≤ alphaIv.hi.toInt := by
      have h0R : (0 : ℝ) ≤ (alphaIv.hi.toInt : ℝ) / S48R := (hbM.1.trans hbM.2).trans halB.2
      have h0R' : (0 : ℝ) ≤ (alphaIv.hi.toInt : ℝ) := by
        rcases div_nonneg_iff.mp h0R with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos]
      exact_mod_cast h0R'
    refine ⟨nk48_encloses_of_eq nk48_zero (by rw [Int64.toInt_zero, Int.cast_zero, zero_div]; simp),
      nk48_encloses_of_eq nk48_one (by rw [Int64.toInt_zero, Int.cast_zero, zero_div]; simp),
      nk48_encloses_of_eq (nk48_sub hq nk48_one) (by rw [Int64.toInt_zero, Int.cast_zero, zero_div]; exact hs),
      nk48_encloses_of_eq nk48_zero (by rw [Int64.toInt_zero, Int.cast_zero, zero_div]; simp [hbv]),
      (by decide : NativeKernel.VoronoiK2.Iv48Core.Iv48.zero.isValid = true),
      (by decide : NativeKernel.VoronoiK2.Iv48Core.Iv48.one.isValid = true),
      hvalid_sub,
      (by decide : NativeKernel.VoronoiK2.Iv48Core.Iv48.zero.isValid = true),
      le_rfl, halHi_nn⟩
  · rw [ite_eq_right h0] at he
    have hsc := nk48_sinCosPt x
    rcases hsc1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt x with ⟨sx, cx⟩
    rw [hsc1] at he hsc; dsimp only at he hsc
    have hs2 := nk48_clampNonneg (nk48_sub hq2 (nk48_mul h2q (nk48_encloses_of_mem hsc.2))) (sOfX_sq_pos hQ).le
    cases hsq : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub q2p1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul twoQ cx))) with
    | none => rw [hsq] at he; cases he
    | some sIv =>
      rw [hsq] at he; dsimp only at he
      cases hdv : NativeKernel.VoronoiK2.Iv48Core.Iv48.div sx
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub qIv cx) with
      | none => rw [hdv] at he; cases he
      | some ratio =>
        rw [hdv] at he; dsimp only at he
        by_cases hbv : (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio) 0 alphaIv.hi).isValid = true
        · rw [ite_eq_left hbv] at he; simp only [Option.some.injEq] at he; subst he
          have hsE := (nk48_sqrt hs2 hsq).1
          have hrE := nk48_encloses_of_mem (nk48_div (nk48_encloses_of_mem hsc.1) (nk48_sub hq (nk48_encloses_of_mem hsc.2)) hdv).1
          have hbE := nk48_clamp (lo := 0) (hi := alphaIv.hi) (nk48_atan hrE)
            (by rw [Int64.toInt_zero, Int.cast_zero, zero_div]; exact hbM.1) (hbM.2.trans halB.2)
          have hcl_bd : 0 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio) 0 alphaIv.hi).lo.toInt ∧
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio) 0 alphaIv.hi).hi.toInt ≤ alphaIv.hi.toInt := by
            unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp at hbv ⊢
            by_cases htv : (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).isValid = true
            · rw [ite_eq_left htv] at hbv ⊢
              unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked at hbv ⊢
              by_cases hc : (decide (NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ max 0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).lo) &&
                  decide (max 0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).lo ≤ min alphaIv.hi (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).hi) &&
                  decide (min alphaIv.hi (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).hi ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48)) = true
              · rw [ite_eq_left hc]
                rw [nk48_int64_toInt_max, nk48_int64_toInt_min]
                exact ⟨le_max_left (0 : Int) _, min_le_left alphaIv.hi.toInt _⟩
              · rw [ite_eq_right hc] at hbv; exact absurd hbv (by rw [nk48_bad_isValid]; decide)
            · rw [ite_eq_right htv] at hbv; exact absurd hbv (by rw [nk48_bad_isValid]; decide)
          have hsIvV : sIv.isValid = true := by
            have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt
                (trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub q2p1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul twoQ cx)))) =
                some (trIv48 sIv) := by rw [← trIv48_sqrt, hsq]; rfl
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
                  have hlim : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U.toNat = 2305843009213693952 := by decide
                  have h1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (u := pr.1) (by omega)
                  have h2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (u := pr.2) (by omega)
                  have hle : pr.1.toNat ≤ pr.2.toNat := by
                    have hR : (pr.1.toNat : ℝ) / S48R ≤ (pr.2.toNat : ℝ) / S48R := hps.2.2.1.trans hps.2.2.2
                    have : (pr.1.toNat : ℝ) ≤ (pr.2.toNat : ℝ) := (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp hR
                    exact_mod_cast this
                  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked
                  have hc : (decide (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48 ≤ pr.1.toInt64) && decide (pr.1.toInt64 ≤ pr.2.toInt64) &&
                      decide (pr.2.toInt64 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48)) = true := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq,
                      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq, h1, h2]; omega
                  rw [ite_eq_left hc, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq,
                    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq, h1, h2]; omega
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
                    have hlim : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U.toNat = 2305843009213693952 := by decide
                    have h1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (u := pr1.1) (by omega)
                    have h2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (u := pr2.2) (by omega)
                    have hle : pr1.1.toNat ≤ pr2.2.toNat := by
                      rename_i hbad _
                      set a0 := trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg
                        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub q2p1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul twoQ cx)))
                      have ha0_eq : ((trIv48 q2p1).sub ((trIv48 twoQ).mul (trIv48 cx))).clampNonneg = a0 := by
                        simp only [a0, trIv48_clampNonneg, trIv48_sub, trIv48_mul]
                      have hva : a0.isValid = true := by
                        cases hv' : a0.isValid
                        · exfalso; exact hbad (by simp [hv'])
                        · rfl
                      have hvb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds hva
                      have hlo0 : 0 ≤ a0.lo.toInt := by
                        by_contra hlt; push Not at hlt
                        have hltI : a0.lo < (0 : Int64) := Int64.lt_iff_toInt_lt.mpr (by rw [Int64.toInt_zero]; exact hlt)
                        exact hbad (by simp [hltI])
                      have hu1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toUInt64_toNat hlo0
                      have hu2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toUInt64_toNat (hlo0.trans hvb.2.1)
                      have hsq_le : Real.sqrt ((a0.lo.toUInt64.toNat : ℝ) / S48R) ≤
                          Real.sqrt ((a0.hi.toUInt64.toNat : ℝ) / S48R) := by
                        apply Real.sqrt_le_sqrt
                        refine div_le_div_of_nonneg_right ?_ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
                        have hleI : (a0.lo.toUInt64.toNat : Int) ≤ (a0.hi.toUInt64.toNat : Int) := by rw [hu1, hu2]; exact hvb.2.1
                        exact_mod_cast hleI
                      have hR : (pr1.1.toNat : ℝ) / S48R ≤ (pr2.2.toNat : ℝ) / S48R :=
                        hps1.2.2.1.trans (hsq_le.trans hps2.2.2.2)
                      have : (pr1.1.toNat : ℝ) ≤ (pr2.2.toNat : ℝ) := (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp hR
                      exact_mod_cast this
                    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked
                    have hc : (decide (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48 ≤ pr1.1.toInt64) && decide (pr1.1.toInt64 ≤ pr2.2.toInt64) &&
                        decide (pr2.2.toInt64 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48)) = true := by
                      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq,
                        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq, h1, h2]; omega
                    rw [ite_eq_left hc, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq,
                      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq, h1, h2]; omega
          exact ⟨nk48_encloses_of_mem hsc.1, nk48_encloses_of_mem hsc.2, hsE, hbE, hsc.1.1, hsc.2.1, hsIvV, hbv, hcl_bd.1, hcl_bd.2⟩
        · rw [ite_eq_right hbv] at he; cases he

/-! ### `Iv48` Unit Bounds, `n30SBetaCache48`, and `evalSBetaIv48` Soundness -/

theorem nk48_ofFixedIv_unit_bounds {a : NativeKernel.VoronoiK2.FixedIv}
    (hlo : -NativeKernel.VoronoiK2.S ≤ a.lo) (hhi : a.hi ≤ NativeKernel.VoronoiK2.S)
    (hlh : a.lo ≤ a.hi) :
    -281474976710656 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv a).lo.toInt ∧
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv a).hi.toInt ≤ 281474976710656 := by
  have hS : NativeKernel.VoronoiK2.S = 18446744073709551616 := rfl
  have hf_eq : NativeKernel.VoronoiK2.fdivPos a.lo 65536 = a.lo / 65536 := rfl
  have hc_eq : NativeKernel.VoronoiK2.cdivPos a.hi 65536 = -((-a.hi) / 65536) := rfl
  have h1 : -281474976710656 ≤ a.lo / 65536 := by omega
  have h2 : a.lo / 65536 ≤ -((-a.hi) / 65536) := by omega
  have h3 : -((-a.hi) / 65536) ≤ 281474976710656 := by omega
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv
  dsimp only
  rw [hf_eq, hc_eq]
  have hcond : (decide (-2305843009213693952 ≤ a.lo / 65536) &&
      decide (a.lo / 65536 ≤ -((-a.hi) / 65536)) &&
      decide (-((-a.hi) / 65536) ≤ 2305843009213693952)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [ite_eq_left hcond]
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by omega) (by omega),
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by omega) (by omega)]
  exact ⟨h1, h3⟩

theorem nk48_sinPtRaw_unit_bounds (r : Int) :
    -281474976710656 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r)).lo.toInt ∧
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r)).hi.toInt ≤ 281474976710656 := by
  have h64 : (trFIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r)).Contains (Real.sin ((r : ℝ) / (S : ℝ))) := by
    rw [trFIv_sinPtRaw]; exact FixedIv.sinPtRaw_contains r
  have hlh : (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r).lo ≤ (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r).hi := by
    have : ((NativeKernel.VoronoiK2.FixedIv.sinPtRaw r).lo : ℝ) ≤ ((NativeKernel.VoronoiK2.FixedIv.sinPtRaw r).hi : ℝ) :=
      (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h64.1.trans h64.2)
    exact_mod_cast this
  have hbd : -NativeKernel.VoronoiK2.S ≤ (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r).lo ∧
      (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r).hi ≤ NativeKernel.VoronoiK2.S := by
    rw [← trFIv_lo, ← trFIv_hi, trFIv_sinPtRaw, nk_S_eq]
    unfold FixedIv.sinPtRaw; split_ifs <;> simp
  exact nk48_ofFixedIv_unit_bounds hbd.1 hbd.2 hlh

theorem nk48_cosPtRaw_unit_bounds (r : Int) :
    -281474976710656 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw r)).lo.toInt ∧
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw r)).hi.toInt ≤ 281474976710656 := by
  have h64 : (trFIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw r)).Contains (Real.cos ((r : ℝ) / (S : ℝ))) := by
    rw [trFIv_cosPtRaw]; exact FixedIv.cosPtRaw_contains r
  have hlh : (NativeKernel.VoronoiK2.FixedIv.cosPtRaw r).lo ≤ (NativeKernel.VoronoiK2.FixedIv.cosPtRaw r).hi := by
    have : ((NativeKernel.VoronoiK2.FixedIv.cosPtRaw r).lo : ℝ) ≤ ((NativeKernel.VoronoiK2.FixedIv.cosPtRaw r).hi : ℝ) :=
      (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h64.1.trans h64.2)
    exact_mod_cast this
  have hbd : -NativeKernel.VoronoiK2.S ≤ (NativeKernel.VoronoiK2.FixedIv.cosPtRaw r).lo ∧
      (NativeKernel.VoronoiK2.FixedIv.cosPtRaw r).hi ≤ NativeKernel.VoronoiK2.S := by
    rw [← trFIv_lo, ← trFIv_hi, trFIv_cosPtRaw, nk_S_eq]
    unfold FixedIv.cosPtRaw; split_ifs <;> simp
  exact nk48_ofFixedIv_unit_bounds hbd.1 hbd.2 hlh

theorem nk48_clamp_unit_pair (a b c d : Int64) :
    (-281474976710656 : Int) ≤ (max (-NativeKernel.VoronoiK2.Iv48Core.S48) a).toInt ∧
    (min NativeKernel.VoronoiK2.Iv48Core.S48 b).toInt ≤ 281474976710656 ∧
    (-281474976710656 : Int) ≤ (max (-NativeKernel.VoronoiK2.Iv48Core.S48) c).toInt ∧
    (min NativeKernel.VoronoiK2.Iv48Core.S48 d).toInt ≤ 281474976710656 := by
  have hS48 : NativeKernel.VoronoiK2.Iv48Core.S48.toInt = 281474976710656 := nk48_S48_toInt
  have hnegS48 : (-NativeKernel.VoronoiK2.Iv48Core.S48).toInt = -281474976710656 := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_neg (by rw [hS48]; omega), hS48]
  exact ⟨by rw [nk48_int64_toInt_max, hnegS48]; exact le_max_left _ _,
         by rw [nk48_int64_toInt_min, hS48]; exact min_le_left _ _,
         by rw [nk48_int64_toInt_max, hnegS48]; exact le_max_left _ _,
         by rw [nk48_int64_toInt_min, hS48]; exact min_le_left _ _⟩

theorem nk48_sinCosPtPosStep_unit (r : Int64) (k : Nat)
    (sk ck : NativeKernel.VoronoiK2.Iv48Core.Iv48)
    (hsk : (-281474976710656 : Int) ≤ sk.lo.toInt ∧ sk.hi.toInt ≤ 281474976710656)
    (hck : (-281474976710656 : Int) ≤ ck.lo.toInt ∧ ck.hi.toInt ≤ 281474976710656) :
    (-281474976710656 : Int) ≤ (nkSinCosPtPos48Step r k sk ck).1.lo.toInt ∧
    (nkSinCosPtPos48Step r k sk ck).1.hi.toInt ≤ 281474976710656 ∧
    (-281474976710656 : Int) ≤ (nkSinCosPtPos48Step r k sk ck).2.lo.toInt ∧
    (nkSinCosPtPos48Step r k sk ck).2.hi.toInt ≤ 281474976710656 := by
  have hstep : ∀ (h : Int64),
      let res := if h == (0 : Int64) then (sk, ck)
        else if -NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 ≤ h && h ≤ NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 then
          let h2Lo := NativeKernel.VoronoiK2.Iv48Core.mul48Floor h h
          let h2Hi := NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h h
          let h4Lo := NativeKernel.VoronoiK2.Iv48Core.mul48Floor h2Lo h2Lo
          let h4Hi := NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h2Hi h2Hi
          let chLo := NativeKernel.VoronoiK2.Iv48Core.S48 - NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h2Hi 2 + NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h4Lo 24 - (2 : Int64)
          let chHi := min NativeKernel.VoronoiK2.Iv48Core.S48 (NativeKernel.VoronoiK2.Iv48Core.S48 - NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h2Lo 2 + NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h4Hi 24 + (1 : Int64))
          let ch : NativeKernel.VoronoiK2.Iv48Core.Iv48 := ⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) chLo, chHi⟩
          let fLo := NativeKernel.VoronoiK2.Iv48Core.S48 - NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h2Hi 6 + NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h4Lo 120 - (1 : Int64)
          let fHi := NativeKernel.VoronoiK2.Iv48Core.S48 - NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h2Lo 6 + NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h4Hi 120 + (1 : Int64)
          let shLo := if (0 : Int64) ≤ h then NativeKernel.VoronoiK2.Iv48Core.mul48Floor h fLo - (1 : Int64) else NativeKernel.VoronoiK2.Iv48Core.mul48Floor h fHi - (1 : Int64)
          let shHi := if (0 : Int64) ≤ h then NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h fHi + (1 : Int64) else NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h fLo + (1 : Int64)
          let sh : NativeKernel.VoronoiK2.Iv48Core.Iv48 := ⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) shLo, min NativeKernel.VoronoiK2.Iv48Core.S48 shHi⟩
          let sRes := NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sk ch) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ck sh)
          let cRes := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ck ch) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sk sh)
          (⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) sRes.lo, min NativeKernel.VoronoiK2.Iv48Core.S48 sRes.hi⟩,
           ⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) cRes.lo, min NativeKernel.VoronoiK2.Iv48Core.S48 cRes.hi⟩)
        else
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw (r.toInt * 65536)),
           NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw (r.toInt * 65536)))
      (-281474976710656 : Int) ≤ res.1.lo.toInt ∧ res.1.hi.toInt ≤ 281474976710656 ∧
      (-281474976710656 : Int) ≤ res.2.lo.toInt ∧ res.2.hi.toInt ≤ 281474976710656 := by
    intro h res
    by_cases hh0 : (h == (0 : Int64)) = true
    · simp only [res, hh0, ↓reduceIte]; exact ⟨hsk.1, hsk.2, hck.1, hck.2⟩
    · simp only [res, Bool.eq_false_iff.mpr hh0, Bool.false_eq_true, ↓reduceIte]
      by_cases hhr : (-NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 ≤ h && h ≤ NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48) = true
      · rw [ite_eq_left hhr]; exact nk48_clamp_unit_pair _ _ _ _
      · rw [ite_eq_right hhr]
        exact ⟨(nk48_sinPtRaw_unit_bounds _).1, (nk48_sinPtRaw_unit_bounds _).2,
               (nk48_cosPtRaw_unit_bounds _).1, (nk48_cosPtRaw_unit_bounds _).2⟩
  exact hstep (r - Int64.ofInt (Int.ofNat k) * NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48)

theorem nk48_sinCosPtPos_unit (r : Int64) :
    let sc := NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos r
    (-281474976710656 : Int) ≤ sc.1.lo.toInt ∧ sc.1.hi.toInt ≤ 281474976710656 ∧
    (-281474976710656 : Int) ≤ sc.2.lo.toInt ∧ sc.2.hi.toInt ≤ 281474976710656 := by
  have haux : ∀ rem k acc,
      (∀ j (hj : j < acc.size),
        (-281474976710656 : Int) ≤ acc[j].1.lo.toInt ∧ acc[j].1.hi.toInt ≤ 281474976710656 ∧
        (-281474976710656 : Int) ≤ acc[j].2.lo.toInt ∧ acc[j].2.hi.toInt ≤ 281474976710656) →
      ∀ j (hj : j < (NativeKernel.VoronoiK2.Iv48Core.Iv48.buildTrigTab48Aux rem k acc).size),
        (-281474976710656 : Int) ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.buildTrigTab48Aux rem k acc)[j].1.lo.toInt ∧
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.buildTrigTab48Aux rem k acc)[j].1.hi.toInt ≤ 281474976710656 ∧
        (-281474976710656 : Int) ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.buildTrigTab48Aux rem k acc)[j].2.lo.toInt ∧
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.buildTrigTab48Aux rem k acc)[j].2.hi.toInt ≤ 281474976710656 := by
    intro rem; induction rem with
    | zero => intro _ _ hacc j hj; exact hacc j hj
    | succ rem ih =>
      intro k acc hacc j hj
      unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.buildTrigTab48Aux at hj ⊢
      refine ih (k + 1) _ (fun i hi => ?_) j hj
      by_cases hlt : i < acc.size
      · rw [Array.getElem_push_lt hlt]; exact hacc i hlt
      · have heq : i = acc.size := by rw [Array.size_push] at hi; omega
        subst heq; rw [Array.getElem_push_eq]
        by_cases hk0 : (k == 0) = true
        · rw [ite_eq_left hk0]; exact ⟨by decide, by decide, by decide, by decide⟩
        · rw [ite_eq_right hk0]
          have hs := nk48_sinPtRaw_unit_bounds (Int.ofNat k * NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48.toInt * 65536)
          have hc := nk48_cosPtRaw_unit_bounds (Int.ofNat k * NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48.toInt * 65536)
          exact ⟨hs.1, hs.2, hc.1, hc.2⟩
  have htab : ∀ j (hj : j < NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48.size),
      (-281474976710656 : Int) ≤ NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48[j].1.lo.toInt ∧
      NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48[j].1.hi.toInt ≤ 281474976710656 ∧
      (-281474976710656 : Int) ≤ NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48[j].2.lo.toInt ∧
      NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48[j].2.hi.toInt ≤ 281474976710656 := by
    rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48.eq_def]
    generalize (514 : Nat) = N
    exact haux N 0 _ (fun _ h => by simp at h)
  have hgen : ∀ (t1 : Array (NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48)),
      (∀ j (hj : j < t1.size),
        (-281474976710656 : Int) ≤ t1[j].1.lo.toInt ∧ t1[j].1.hi.toInt ≤ 281474976710656 ∧
        (-281474976710656 : Int) ≤ t1[j].2.lo.toInt ∧ t1[j].2.hi.toInt ≤ 281474976710656) →
      (-281474976710656 : Int) ≤ (nkSinCosPtPos48T t1 r).1.lo.toInt ∧
      (nkSinCosPtPos48T t1 r).1.hi.toInt ≤ 281474976710656 ∧
      (-281474976710656 : Int) ≤ (nkSinCosPtPos48T t1 r).2.lo.toInt ∧
      (nkSinCosPtPos48T t1 r).2.hi.toInt ≤ 281474976710656 := by
    intro t1 ht1
    let halfStep := NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 2
    let k := ((r + halfStep).toUInt64 / NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48.toUInt64).toNat
    have heq : nkSinCosPtPos48T t1 r =
        if hk : k < t1.size then nkSinCosPtPos48Step r k t1[k].1 t1[k].2
        else (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw (r.toInt * 65536)),
              NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw (r.toInt * 65536))) := rfl
    rw [heq]
    by_cases hk : k < t1.size
    · rw [dite_eq_left hk]
      have htk := ht1 k hk
      exact nk48_sinCosPtPosStep_unit r k t1[k].1 t1[k].2 ⟨htk.1, htk.2.1⟩ ⟨htk.2.2.1, htk.2.2.2⟩
    · rw [dite_eq_right hk]
      exact ⟨(nk48_sinPtRaw_unit_bounds _).1, (nk48_sinPtRaw_unit_bounds _).2,
             (nk48_cosPtRaw_unit_bounds _).1, (nk48_cosPtRaw_unit_bounds _).2⟩
  show (-281474976710656 : Int) ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos r).1.lo.toInt ∧ _
  rw [nkSinCosPtPos48_eq_T]
  exact hgen _ htab

theorem nk48_neg_unit {a : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ha : (-281474976710656 : Int) ≤ a.lo.toInt ∧ a.hi.toInt ≤ 281474976710656) :
    (-281474976710656 : Int) ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg a).lo.toInt ∧
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg a).hi.toInt ≤ 281474976710656 := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.neg
  cases hv : a.isValid
  · rw [ite_eq_right (by decide)]; exact ⟨by decide, by decide⟩
  · rw [ite_eq_left rfl]; have hb := nk48_isValid_bounds hv
    have hn1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_neg (a := a.hi) (by omega)
    have hn2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_neg (a := a.lo) (by omega)
    exact ⟨by rw [hn1]; omega, by rw [hn2]; omega⟩

theorem nk48_sinCosPt_unit (r : Int64) :
    (-281474976710656 : Int) ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).1.lo.toInt ∧
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).1.hi.toInt ≤ 281474976710656 ∧
    (-281474976710656 : Int) ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).2.lo.toInt ∧
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).2.hi.toInt ≤ 281474976710656 := by
  have hp1 := nk48_sinCosPtPos_unit r
  have hp2 := nk48_sinCosPtPos_unit (-r)
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt.eq_def]
  rcases hpp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos r with ⟨sp1, cp1⟩
  rcases hpp2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos (-r) with ⟨sp2, cp2⟩
  rw [hpp1] at hp1; rw [hpp2] at hp2
  dsimp only at hp1 hp2 ⊢
  by_cases h1 : ((0 : Int64) ≤ r && r ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48 + NativeKernel.VoronoiK2.Iv48Core.piHi48) = true
  · rw [ite_eq_left h1]; exact hp1
  · rw [ite_eq_right h1]
    by_cases h2 : (-(NativeKernel.VoronoiK2.Iv48Core.piHi48 + NativeKernel.VoronoiK2.Iv48Core.piHi48) ≤ r && r < (0 : Int64)) = true
    · rw [ite_eq_left h2]
      have hn := nk48_neg_unit ⟨hp2.1, hp2.2.1⟩
      exact ⟨hn.1, hn.2, hp2.2.2.1, hp2.2.2.2⟩
    · rw [ite_eq_right h2]
      exact ⟨(nk48_sinPtRaw_unit_bounds _).1, (nk48_sinPtRaw_unit_bounds _).2,
             (nk48_cosPtRaw_unit_bounds _).1, (nk48_cosPtRaw_unit_bounds _).2⟩

theorem nk48_n30ScaleConsts_qBounds {sc : NativeKernel.VoronoiK2.ScaleConsts}
    (hsc : NativeKernel.VoronoiK2.n30ScaleConsts = some sc) :
    let qIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.qIv
    let q2p1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.q2p1
    let twoQ := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.twoQ
    let alphaIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.alphaIv
    let dMaxIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.dMaxIv
    qIv.isValid = true ∧ q2p1.isValid = true ∧ twoQ.isValid = true ∧ alphaIv.isValid = true ∧
    1266637395197952 ≤ qIv.lo.toInt ∧ qIv.hi.toInt ≤ 1322932390540083 ∧
    6192449487634432 ≤ q2p1.lo.toInt ∧ q2p1.hi.toInt ≤ 6220596985305497 ∧
    2533274790395904 ≤ twoQ.lo.toInt ∧ twoQ.hi.toInt ≤ 2617717283409100 ∧
    0 ≤ alphaIv.hi.toInt ∧ alphaIv.hi.toInt ≤ 562949953421312 ∧
    281474976710656 ≤ dMaxIv.hi.toInt := by
  obtain ⟨invQ, alphaIv, dMaxIv, hi, ha, hd, hq, hq2, h2q, hal, hdm⟩ := nk_n30ScaleConsts_elim hsc
  have hbis_bd : ∀ {cL cH : Int → Bool} {lo hi : Int} {k : Nat},
      -NativeKernel.VoronoiK2.halfPiHi ≤ lo → lo ≤ hi → hi ≤ NativeKernel.VoronoiK2.halfPiHi →
      -NativeKernel.VoronoiK2.halfPiHi ≤ (NativeKernel.VoronoiK2.FixedIv.bisectBracket cL cH k lo hi).1 ∧
      (NativeKernel.VoronoiK2.FixedIv.bisectBracket cL cH k lo hi).1 ≤ (NativeKernel.VoronoiK2.FixedIv.bisectBracket cL cH k lo hi).2 ∧
      (NativeKernel.VoronoiK2.FixedIv.bisectBracket cL cH k lo hi).2 ≤ NativeKernel.VoronoiK2.halfPiHi := by
    intro cL cH lo hi k; induction k generalizing lo hi with
    | zero => intro h1 h2 h3; exact ⟨h1, h2, h3⟩
    | succ k ih =>
      intro h1 h2 h3
      unfold NativeKernel.VoronoiK2.FixedIv.bisectBracket; dsimp only
      by_cases hs : hi - lo ≤ 1
      · rw [ite_eq_left hs]; exact ⟨h1, h2, h3⟩
      · rw [ite_eq_right hs]
        have hm : lo ≤ NativeKernel.VoronoiK2.fdivPos (lo + hi) 2 ∧ NativeKernel.VoronoiK2.fdivPos (lo + hi) 2 ≤ hi := by
          rw [nk_fdivPos_eq]; unfold fdivPos; omega
        split
        · exact ih (h1.trans hm.1) hm.2 h3
        · split
          · exact ih h1 hm.1 (hm.2.trans h3)
          · exact ⟨h1, h2, h3⟩
  have htry_bd : ∀ {cL cH : Int → Bool} {est loDom hiDom : Int} {ms : List Int} {pr : Int × Int},
      loDom ≤ hiDom →
      NativeKernel.VoronoiK2.FixedIv.tryMargins cL cH est loDom hiDom ms = some pr →
      loDom ≤ pr.1 ∧ pr.2 ≤ hiDom := by
    intro cL cH est loDom hiDom ms; induction ms with
    | nil => intro _ _ h; cases h
    | cons m ms ih =>
      intro pr hld h
      unfold NativeKernel.VoronoiK2.FixedIv.tryMargins at h; dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact ⟨le_max_left _ _, min_le_left _ _⟩
      · exact ih hld h
  have hS_eq : NativeKernel.VoronoiK2.S = 18446744073709551616 := rfl
  have hhpiLo : NativeKernel.VoronoiK2.halfPiLo = 28976077832308491369 := by decide
  have hhpiHi : NativeKernel.VoronoiK2.halfPiHi = 28976077832308491370 := by decide
  have hasinPt_bd : ∀ y : Int,
      -NativeKernel.VoronoiK2.halfPiHi ≤ (NativeKernel.VoronoiK2.FixedIv.asinPtRaw y).lo ∧
      (NativeKernel.VoronoiK2.FixedIv.asinPtRaw y).hi ≤ NativeKernel.VoronoiK2.halfPiHi := by
    intro y
    unfold NativeKernel.VoronoiK2.FixedIv.asinPtRaw
    have hfb_bd : -NativeKernel.VoronoiK2.halfPiHi ≤ (NativeKernel.VoronoiK2.FixedIv.findAsinBracket y).1 ∧
        (NativeKernel.VoronoiK2.FixedIv.findAsinBracket y).2 ≤ NativeKernel.VoronoiK2.halfPiHi := by
      unfold NativeKernel.VoronoiK2.FixedIv.findAsinBracket; dsimp only
      split
      · exact ⟨le_rfl, by omega⟩
      · split
        · exact ⟨by omega, le_rfl⟩
        · split
          · exact ⟨by omega, by omega⟩
          · split
            · rename_i pr htry; exact htry_bd (by omega) htry
            · have := hbis_bd (cL := NativeKernel.VoronoiK2.FixedIv.certAsinLo y)
                (cH := NativeKernel.VoronoiK2.FixedIv.certAsinHi y) (k := 68) le_rfl (by omega) le_rfl
              exact ⟨this.1, this.2.2⟩
    rcases hfb : NativeKernel.VoronoiK2.FixedIv.findAsinBracket y with ⟨lo, hi⟩
    rw [hfb] at hfb_bd; dsimp only at hfb_bd
    split <;> [exact hfb_bd; exact ⟨le_rfl, le_rfl⟩]
  have hal_c : (trFIv alphaIv).Contains (alphaMax ((1000000000 : ℝ) / 218039432)) := by
    have hq_c : (trFIv (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432)).Contains ((1000000000 : ℝ) / 218039432) := by
      rw [trFIv_ofFrac]; exact FixedIv.ofFrac_contains (by norm_num)
    have hi' : FixedIv.inv (trFIv (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432)) = some (trFIv invQ) := by
      rw [← trFIv_inv, hi]; rfl
    have ha' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.asinFast (trFIv invQ) = some (trFIv alphaIv) := by
      rw [← trFIv_asin, ha]; rfl
    exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.asinFast_contains (by simpa only [one_div] using (FixedIv.inv_contains hi' hq_c).1) ha'
  have hlo_hi : alphaIv.lo ≤ alphaIv.hi := by
    have : (alphaIv.lo : ℝ) ≤ (alphaIv.hi : ℝ) :=
      (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hal_c.1.trans hal_c.2)
    exact_mod_cast this
  have halpha_nn : 0 ≤ alphaMax ((1000000000 : ℝ) / 218039432) := Real.arcsin_nonneg.mpr (by norm_num)
  have hal_hi_nn : 0 ≤ alphaIv.hi := by
    have h0R : (0 : ℝ) ≤ (alphaIv.hi : ℝ) / (S : ℝ) := halpha_nn.trans hal_c.2
    have h0R' : (0 : ℝ) ≤ (alphaIv.hi : ℝ) := by
      rcases div_nonneg_iff.mp h0R with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith [FixedIv.S_pos_real]
    exact_mod_cast h0R'
  have hal_bd : -NativeKernel.VoronoiK2.halfPiHi ≤ alphaIv.lo ∧ alphaIv.hi ≤ NativeKernel.VoronoiK2.halfPiHi := by
    unfold NativeKernel.VoronoiK2.FixedIv.asin at ha
    split at ha
    · cases ha
    · split at ha
      · simp only [Option.some.injEq] at ha; subst ha; exact hasinPt_bd invQ.lo
      · simp only [Option.some.injEq] at ha; subst ha; exact ⟨(hasinPt_bd invQ.lo).1, (hasinPt_bd invQ.hi).2⟩
  have hhal48 : (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv alphaIv).isValid = true ∧
      0 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv alphaIv).hi.toInt ∧
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv alphaIv).hi.toInt ≤ 562949953421312 := by
    have hf_eq : NativeKernel.VoronoiK2.fdivPos alphaIv.lo 65536 = alphaIv.lo / 65536 := rfl
    have hc_eq : NativeKernel.VoronoiK2.cdivPos alphaIv.hi 65536 = -((-alphaIv.hi) / 65536) := rfl
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv; dsimp only; rw [hf_eq, hc_eq]
    have hcond : (decide (-2305843009213693952 ≤ alphaIv.lo / 65536) &&
        decide (alphaIv.lo / 65536 ≤ -((-alphaIv.hi) / 65536)) &&
        decide (-((-alphaIv.hi) / 65536) ≤ 2305843009213693952)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [ite_eq_left hcond]
    have h1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (x := alphaIv.lo / 65536) (by omega) (by omega)
    have h2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (x := -((-alphaIv.hi) / 65536)) (by omega) (by omega)
    exact ⟨nk48_isValid_mk (by rw [h1]; omega) (by rw [h1, h2]; omega) (by rw [h2]; omega),
      by rw [h2]; omega, by rw [h2]; omega⟩
  have hdm_ge : 281474976710656 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv dMaxIv).hi.toInt := by
    have hq_c : (trFIv (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432)).Contains ((1000000000 : ℝ) / 218039432) := by
      rw [trFIv_ofFrac]; exact FixedIv.ofFrac_contains (by norm_num)
    have hi' : FixedIv.inv (trFIv (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432)) = some (trFIv invQ) := by
      rw [← trFIv_inv, hi]; rfl
    have hd' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosFast (trFIv invQ) = some (trFIv dMaxIv) := by
      rw [← trFIv_acos, hd]; rfl
    have hdC : (trFIv dMaxIv).Contains (xMax ((1000000000 : ℝ) / 218039432)) :=
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosFast_contains (by simpa only [one_div] using (FixedIv.inv_contains hi' hq_c).1) hd'
    have h1_lt_x : (1 : ℝ) ≤ xMax ((1000000000 : ℝ) / 218039432) := by
      unfold xMax; rw [one_div]
      have hcos1 : 1 - (1 : ℝ) ^ 2 / 2 ≤ Real.cos 1 := Real.one_sub_sq_div_two_le_cos
      have hle : ((1000000000 : ℝ) / 218039432)⁻¹ ≤ Real.cos 1 := by linarith
      calc (1 : ℝ) = Real.arccos (Real.cos 1) := (Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])).symm
        _ ≤ Real.arccos (((1000000000 : ℝ) / 218039432)⁻¹) := Real.arccos_le_arccos hle
    have hdm48 : nk48Contains (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv dMaxIv) (xMax ((1000000000 : ℝ) / 218039432)) := by
      have hbd := nk48_ofFixedIv hdC
      have hd_lh : dMaxIv.lo ≤ dMaxIv.hi := by
        exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hdC.1.trans hdC.2)
      have hpiHi_eq : NativeKernel.VoronoiK2.piHi = 57952155664616982740 := by decide
      have hbis_pi : ∀ {cL cH : Int → Bool} {lo hi : Int} {k : Nat},
          0 ≤ lo → lo ≤ hi → hi ≤ NativeKernel.VoronoiK2.piHi →
          0 ≤ (NativeKernel.VoronoiK2.FixedIv.bisectBracket cL cH k lo hi).1 ∧
          (NativeKernel.VoronoiK2.FixedIv.bisectBracket cL cH k lo hi).1 ≤ (NativeKernel.VoronoiK2.FixedIv.bisectBracket cL cH k lo hi).2 ∧
          (NativeKernel.VoronoiK2.FixedIv.bisectBracket cL cH k lo hi).2 ≤ NativeKernel.VoronoiK2.piHi := by
        intro cL cH lo hi k; induction k generalizing lo hi with
        | zero => intro h1 h2 h3; exact ⟨h1, h2, h3⟩
        | succ k ih =>
          intro h1 h2 h3; unfold NativeKernel.VoronoiK2.FixedIv.bisectBracket; dsimp only
          by_cases hs : hi - lo ≤ 1
          · rw [ite_eq_left hs]; exact ⟨h1, h2, h3⟩
          · rw [ite_eq_right hs]
            have hm : lo ≤ NativeKernel.VoronoiK2.fdivPos (lo + hi) 2 ∧ NativeKernel.VoronoiK2.fdivPos (lo + hi) 2 ≤ hi := by
              rw [nk_fdivPos_eq]; unfold fdivPos; omega
            split
            · exact ih (h1.trans hm.1) hm.2 h3
            · split
              · exact ih h1 hm.1 (hm.2.trans h3)
              · exact ⟨h1, h2, h3⟩
      have hacosPt_bd : ∀ y : Int,
          0 ≤ (NativeKernel.VoronoiK2.FixedIv.acosPtRaw y).lo ∧
          (NativeKernel.VoronoiK2.FixedIv.acosPtRaw y).hi ≤ NativeKernel.VoronoiK2.piHi := by
        intro y; unfold NativeKernel.VoronoiK2.FixedIv.acosPtRaw
        have hfb_bd : 0 ≤ (NativeKernel.VoronoiK2.FixedIv.findAcosBracket y).1 ∧
            (NativeKernel.VoronoiK2.FixedIv.findAcosBracket y).2 ≤ NativeKernel.VoronoiK2.piHi := by
          unfold NativeKernel.VoronoiK2.FixedIv.findAcosBracket; dsimp only
          have hpiLo_eq : NativeKernel.VoronoiK2.piLo = 57952155664616982739 := by decide
          split
          · exact ⟨le_rfl, by omega⟩
          · split
            · exact ⟨by omega, by omega⟩
            · split
              · exact ⟨by omega, by omega⟩
              · split
                · rename_i pr htry; exact htry_bd (by omega) htry
                · have := hbis_pi (cL := NativeKernel.VoronoiK2.FixedIv.certAcosLo y)
                    (cH := NativeKernel.VoronoiK2.FixedIv.certAcosHi y) (k := 68) le_rfl (by omega) le_rfl
                  exact ⟨this.1, this.2.2⟩
        rcases hfb : NativeKernel.VoronoiK2.FixedIv.findAcosBracket y with ⟨lo, hi⟩
        rw [hfb] at hfb_bd; dsimp only at hfb_bd
        split <;> [exact hfb_bd; exact ⟨le_rfl, le_rfl⟩]
      have hdm_bd : 0 ≤ dMaxIv.lo ∧ dMaxIv.hi ≤ NativeKernel.VoronoiK2.piHi := by
        unfold NativeKernel.VoronoiK2.FixedIv.acos at hd
        split at hd
        · cases hd
        · split at hd
          · simp only [Option.some.injEq] at hd; subst hd; exact hacosPt_bd invQ.lo
          · simp only [Option.some.injEq] at hd; subst hd; exact ⟨(hacosPt_bd invQ.hi).1, (hacosPt_bd invQ.lo).2⟩
      have hdm_hi_le : dMaxIv.hi ≤ NativeKernel.VoronoiK2.S * 4 := by omega
      have hdm_lo_ge : -NativeKernel.VoronoiK2.S ≤ dMaxIv.lo := by omega
      have hf_eq : NativeKernel.VoronoiK2.fdivPos dMaxIv.lo 65536 = dMaxIv.lo / 65536 := rfl
      have hc_eq : NativeKernel.VoronoiK2.cdivPos dMaxIv.hi 65536 = -((-dMaxIv.hi) / 65536) := rfl
      have hv : (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv dMaxIv).isValid = true := by
        unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv; dsimp only; rw [hf_eq, hc_eq]
        have hS_eq' : NativeKernel.VoronoiK2.S = 18446744073709551616 := rfl
        have hcond : (decide (-2305843009213693952 ≤ dMaxIv.lo / 65536) &&
            decide (dMaxIv.lo / 65536 ≤ -((-dMaxIv.hi) / 65536)) &&
            decide (-((-dMaxIv.hi) / 65536) ≤ 2305843009213693952)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [ite_eq_left hcond]
        have h1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (x := dMaxIv.lo / 65536) (by omega) (by omega)
        have h2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (x := -((-dMaxIv.hi) / 65536)) (by omega) (by omega)
        exact nk48_isValid_mk (by rw [h1]; omega) (by rw [h1, h2]; omega) (by rw [h2]; omega)
      exact nk48_contains_of_valid hbd hv
    have h1R : (281474976710656 : ℝ) / S48R ≤ ((NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv dMaxIv).hi.toInt : ℝ) / S48R := by
      have : (281474976710656 : ℝ) / S48R = 1 := by rw [nk48_S48R_eq]; norm_num
      rw [this]; exact h1_lt_x.trans hdm48.2
    exact_mod_cast (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp h1R
  rw [hq, hq2, h2q, hal, hdm]
  exact ⟨by decide, by decide, by decide, hhal48.1,
    by decide, by decide, by decide, by decide, by decide, by decide, hhal48.2.1, hhal48.2.2, hdm_ge⟩

theorem nk48_mul_no_bad {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (haV : a.isValid = true) (hbV : b.isValid = true)
    (ha : -(2 ^ 54 : Int) ≤ a.lo.toInt ∧ a.hi.toInt ≤ 2 ^ 54)
    (hb : -(2 ^ 54 : Int) ≤ b.lo.toInt ∧ b.hi.toInt ≤ 2 ^ 54) :
    let m := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a b
    m.isValid = true ∧
    (∀ x y : ℝ, nk48Contains a x → nk48Contains b y → nk48Contains m (x * y)) ∧
    (-(2 ^ 60 : Int) ≤ m.lo.toInt ∧ m.hi.toInt ≤ 2 ^ 60) := by
  have haB := nk48_isValid_bounds haV
  have hbB := nk48_isValid_bounds hbV
  have hfl : ∀ x y : Int64, -(2 ^ 54 : Int) ≤ x.toInt → x.toInt ≤ 2 ^ 54 →
      -(2 ^ 54 : Int) ≤ y.toInt → y.toInt ≤ 2 ^ 54 →
      NativeKernel.VoronoiK2.Iv48Core.mul48Floor x y ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 ∧
      (NativeKernel.VoronoiK2.Iv48Core.mul48Floor x y).toInt * 2 ^ 48 ≤ x.toInt * y.toInt ∧
      x.toInt * y.toInt - 2 ^ 48 < (NativeKernel.VoronoiK2.Iv48Core.mul48Floor x y).toInt * 2 ^ 48 ∧
      -2305843009213693952 ≤ (NativeKernel.VoronoiK2.Iv48Core.mul48Floor x y).toInt ∧
      (NativeKernel.VoronoiK2.Iv48Core.mul48Floor x y).toInt ≤ 2305843009213693952 := by
    intro x y hx1 hx2 hy1 hy2
    have hno : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor x y ≠ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 :=
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    have hsp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq] at hsp
    rw [nk48_mul48Floor_eq, nk48_OVERFLOW48_eq]
    exact ⟨hno, hsp.2.2.1, hsp.2.2.2, hsp.1, hsp.2.1⟩
  have hce : ∀ x y : Int64, -(2 ^ 54 : Int) ≤ x.toInt → x.toInt ≤ 2 ^ 54 →
      -(2 ^ 54 : Int) ≤ y.toInt → y.toInt ≤ 2 ^ 54 →
      NativeKernel.VoronoiK2.Iv48Core.mul48Ceil x y ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 ∧
      x.toInt * y.toInt ≤ (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil x y).toInt * 2 ^ 48 ∧
      (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil x y).toInt * 2 ^ 48 < x.toInt * y.toInt + 2 ^ 48 ∧
      -2305843009213693952 ≤ (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil x y).toInt ∧
      (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil x y).toInt ≤ 2305843009213693952 := by
    intro x y hx1 hx2 hy1 hy2
    have hno : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil x y ≠ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 :=
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    have hsp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq] at hsp
    rw [nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]
    exact ⟨hno, hsp.2.2.1, hsp.2.2.2, hsp.1, hsp.2.1⟩
  have hcheck : ∀ {mn mx : Int64},
      -2305843009213693952 ≤ mn.toInt → mn.toInt ≤ mx.toInt → mx.toInt ≤ 2305843009213693952 →
      NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked mn mx = ⟨mn, mx⟩ := by
    intro mn mx h1 h2 h3
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked
    have hc : (decide (NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ mn) && decide (mn ≤ mx) &&
        decide (mx ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt]
      exact ⟨⟨h1, h2⟩, h3⟩
    rw [ite_eq_left hc]
  have hmn_mx : ∀ x1 y1 x2 y2 : Int64,
      -(2 ^ 54 : Int) ≤ x1.toInt → x1.toInt ≤ 2 ^ 54 → -(2 ^ 54 : Int) ≤ y1.toInt → y1.toInt ≤ 2 ^ 54 →
      -(2 ^ 54 : Int) ≤ x2.toInt → x2.toInt ≤ 2 ^ 54 → -(2 ^ 54 : Int) ≤ y2.toInt → y2.toInt ≤ 2 ^ 54 →
      x1.toInt * y1.toInt ≤ x2.toInt * y2.toInt →
      (NativeKernel.VoronoiK2.Iv48Core.mul48Floor x1 y1).toInt ≤ (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil x2 y2).toInt := by
    intro x1 y1 x2 y2 h1 h2 h3 h4 h5 h6 h7 h8 hle
    have hfl' := (hfl x1 y1 h1 h2 h3 h4).2.1
    have hce' := (hce x2 y2 h5 h6 h7 h8).2.1
    exact Int.le_of_mul_le_mul_right ((hfl'.trans hle).trans hce') (by norm_num : (0 : Int) < 2 ^ 48)
  have hfl60 : ∀ x y : Int64, -(2 ^ 54 : Int) ≤ x.toInt → x.toInt ≤ 2 ^ 54 →
      -(2 ^ 54 : Int) ≤ y.toInt → y.toInt ≤ 2 ^ 54 →
      -(2 ^ 60 : Int) ≤ (NativeKernel.VoronoiK2.Iv48Core.mul48Floor x y).toInt := by
    intro x y hx1 hx2 hy1 hy2
    have hlt := (hfl x y hx1 hx2 hy1 hy2).2.2.1
    have hprod : -(2 ^ 108 : Int) ≤ x.toInt * y.toInt := by
      have ha_abs : |x.toInt| ≤ 2 ^ 54 := abs_le.mpr ⟨hx1, hx2⟩
      have hb_abs : |y.toInt| ≤ 2 ^ 54 := abs_le.mpr ⟨hy1, hy2⟩
      have hm : |x.toInt * y.toInt| ≤ 2 ^ 108 := by
        rw [abs_mul]; exact (Int.mul_le_mul ha_abs hb_abs (abs_nonneg _) (by norm_num)).trans (by norm_num)
      exact (abs_le.mp hm).1
    omega
  have hce60 : ∀ x y : Int64, -(2 ^ 54 : Int) ≤ x.toInt → x.toInt ≤ 2 ^ 54 →
      -(2 ^ 54 : Int) ≤ y.toInt → y.toInt ≤ 2 ^ 54 →
      (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil x y).toInt ≤ 2 ^ 60 := by
    intro x y hx1 hx2 hy1 hy2
    have hlt := (hce x y hx1 hx2 hy1 hy2).2.2.1
    have hprod : x.toInt * y.toInt ≤ 2 ^ 108 := by
      have ha_abs : |x.toInt| ≤ 2 ^ 54 := abs_le.mpr ⟨hx1, hx2⟩
      have hb_abs : |y.toInt| ≤ 2 ^ 54 := abs_le.mpr ⟨hy1, hy2⟩
      have hm : |x.toInt * y.toInt| ≤ 2 ^ 108 := by
        rw [abs_mul]; exact (Int.mul_le_mul ha_abs hb_abs (abs_nonneg _) (by norm_num)).trans (by norm_num)
      exact (abs_le.mp hm).2
    omega
  have hcase : ∀ (x1 y1 x2 y2 : Int64),
      -(2 ^ 54 : Int) ≤ x1.toInt ∧ x1.toInt ≤ 2 ^ 54 → -(2 ^ 54 : Int) ≤ y1.toInt ∧ y1.toInt ≤ 2 ^ 54 →
      -(2 ^ 54 : Int) ≤ x2.toInt ∧ x2.toInt ≤ 2 ^ 54 → -(2 ^ 54 : Int) ≤ y2.toInt ∧ y2.toInt ≤ 2 ^ 54 →
      x1.toInt * y1.toInt ≤ x2.toInt * y2.toInt →
      let r := let lo := NativeKernel.VoronoiK2.Iv48Core.mul48Floor x1 y1
               let hi := NativeKernel.VoronoiK2.Iv48Core.mul48Ceil x2 y2
               if lo == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 || hi == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 then NativeKernel.VoronoiK2.Iv48Core.Iv48.bad
               else NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked lo hi
      r.isValid = true ∧ (-(2 ^ 60 : Int) ≤ r.lo.toInt ∧ r.hi.toInt ≤ 2 ^ 60) := by
    intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 hle
    have f1 := hfl x1 y1 hx1.1 hx1.2 hy1.1 hy1.2
    have c1 := hce x2 y2 hx2.1 hx2.2 hy2.1 hy2.2
    have hne : ((NativeKernel.VoronoiK2.Iv48Core.mul48Floor x1 y1 == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48) ||
        (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil x2 y2 == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48)) = false := by
      simp [beq_eq_false_iff_ne, f1.1, c1.1]
    dsimp only; rw [hne, ite_eq_right (by decide)]
    have hlh := hmn_mx x1 y1 x2 y2 hx1.1 hx1.2 hy1.1 hy1.2 hx2.1 hx2.2 hy2.1 hy2.2 hle
    rw [hcheck f1.2.2.2.1 hlh c1.2.2.2.2]
    exact ⟨nk48_isValid_mk f1.2.2.2.1 hlh c1.2.2.2.2,
      ⟨hfl60 x1 y1 hx1.1 hx1.2 hy1.1 hy1.2, hce60 x2 y2 hx2.1 hx2.2 hy2.1 hy2.2⟩⟩
  have hres : (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a b).isValid = true ∧
      (-(2 ^ 60 : Int) ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a b).lo.toInt ∧
       (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a b).hi.toInt ≤ 2 ^ 60) := by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
    rw [haV, hbV, Bool.and_self]; dsimp only
    rw [ite_eq_right (by decide)]
    have haLo := ha.1; have haHi := ha.2; have hbLo := hb.1; have hbHi := hb.2
    have h0I : (0 : Int64).toInt = 0 := Int64.toInt_zero
    by_cases ha0 : (0 : Int64) ≤ a.lo
    · rw [ite_eq_left ha0]
      have ha0I : 0 ≤ a.lo.toInt := by have := Int64.le_iff_toInt_le.mp ha0; rwa [h0I] at this
      by_cases hbl : (0 : Int64) ≤ b.lo
      · have hblI : 0 ≤ b.lo.toInt := by have := Int64.le_iff_toInt_le.mp hbl; rwa [h0I] at this
        have hbh : (0 : Int64) ≤ b.hi := Int64.le_iff_toInt_le.mpr (by rw [h0I]; omega)
        rw [ite_eq_left hbl, ite_eq_left hbh]
        exact hcase a.lo b.lo a.hi b.hi ⟨haLo, by omega⟩ ⟨hbLo, by omega⟩ ⟨by omega, haHi⟩ ⟨by omega, hbHi⟩
          (Int.mul_le_mul haB.2.1 hbB.2.1 hblI (by omega))
      · have hblI : b.lo.toInt < 0 := by by_contra hge; exact hbl (Int64.le_iff_toInt_le.mpr (by rw [h0I]; omega))
        by_cases hbh : (0 : Int64) ≤ b.hi
        · have hbhI : 0 ≤ b.hi.toInt := by have := Int64.le_iff_toInt_le.mp hbh; rwa [h0I] at this
          rw [ite_eq_right hbl, ite_eq_left hbh]
          exact hcase a.hi b.lo a.hi b.hi ⟨by omega, haHi⟩ ⟨hbLo, by omega⟩ ⟨by omega, haHi⟩ ⟨by omega, hbHi⟩
            (Int.mul_le_mul_of_nonneg_left hbB.2.1 (by omega))
        · have hbhI : b.hi.toInt < 0 := by by_contra hge; exact hbh (Int64.le_iff_toInt_le.mpr (by rw [h0I]; omega))
          rw [ite_eq_right hbl, ite_eq_right hbh]
          exact hcase a.hi b.lo a.lo b.hi ⟨by omega, haHi⟩ ⟨hbLo, by omega⟩ ⟨haLo, by omega⟩ ⟨by omega, hbHi⟩
            ((Int.mul_le_mul_of_nonpos_right haB.2.1 hblI.le).trans (Int.mul_le_mul_of_nonneg_left hbB.2.1 ha0I))
    · rw [ite_eq_right ha0]
      have ha_neg_lo : a.lo.toInt < 0 := by by_contra hge; exact ha0 (Int64.le_iff_toInt_le.mpr (by rw [h0I]; omega))
      by_cases ha1 : a.hi ≤ (0 : Int64)
      · rw [ite_eq_left ha1]
        have ha1I : a.hi.toInt ≤ 0 := by have := Int64.le_iff_toInt_le.mp ha1; rwa [h0I] at this
        by_cases hbh : (0 : Int64) ≤ b.hi
        · have hbhI : 0 ≤ b.hi.toInt := by have := Int64.le_iff_toInt_le.mp hbh; rwa [h0I] at this
          by_cases hbl : (0 : Int64) ≤ b.lo
          · have hblI : 0 ≤ b.lo.toInt := by have := Int64.le_iff_toInt_le.mp hbl; rwa [h0I] at this
            rw [ite_eq_left hbh, ite_eq_left hbl]
            exact hcase a.lo b.hi a.hi b.lo ⟨haLo, by omega⟩ ⟨by omega, hbHi⟩ ⟨by omega, haHi⟩ ⟨hbLo, by omega⟩
              ((Int.mul_le_mul_of_nonneg_right haB.2.1 hbhI).trans (Int.mul_le_mul_of_nonpos_left ha1I hbB.2.1))
          · have hblI : b.lo.toInt < 0 := by by_contra hge; exact hbl (Int64.le_iff_toInt_le.mpr (by rw [h0I]; omega))
            rw [ite_eq_left hbh, ite_eq_right hbl]
            exact hcase a.lo b.hi a.lo b.lo ⟨haLo, by omega⟩ ⟨by omega, hbHi⟩ ⟨haLo, by omega⟩ ⟨hbLo, by omega⟩
              (Int.mul_le_mul_of_nonpos_left ha_neg_lo.le hbB.2.1)
        · have hbhI : b.hi.toInt < 0 := by by_contra hge; exact hbh (Int64.le_iff_toInt_le.mpr (by rw [h0I]; omega))
          have hbl : ¬((0 : Int64) ≤ b.lo) := fun h => by have := Int64.le_iff_toInt_le.mp h; rw [h0I] at this; omega
          rw [ite_eq_right hbh, ite_eq_right hbl]
          exact hcase a.hi b.hi a.lo b.lo ⟨by omega, haHi⟩ ⟨by omega, hbHi⟩ ⟨haLo, by omega⟩ ⟨hbLo, by omega⟩
            ((Int.mul_le_mul_of_nonpos_right haB.2.1 hbhI.le).trans (Int.mul_le_mul_of_nonpos_left ha_neg_lo.le hbB.2.1))
      · rw [ite_eq_right ha1]
        have ha_pos_hi : 0 < a.hi.toInt := by by_contra hle; exact ha1 (Int64.le_iff_toInt_le.mpr (by rw [h0I]; omega))
        by_cases hb0 : (0 : Int64) ≤ b.lo
        · rw [ite_eq_left hb0]
          have hb0I : 0 ≤ b.lo.toInt := by have := Int64.le_iff_toInt_le.mp hb0; rwa [h0I] at this
          exact hcase a.lo b.hi a.hi b.hi ⟨haLo, by omega⟩ ⟨by omega, hbHi⟩ ⟨by omega, haHi⟩ ⟨by omega, hbHi⟩
            (Int.mul_le_mul_of_nonneg_right haB.2.1 (by omega))
        · rw [ite_eq_right hb0]
          have hb_neg_lo : b.lo.toInt < 0 := by by_contra hge; exact hb0 (Int64.le_iff_toInt_le.mpr (by rw [h0I]; omega))
          by_cases hb1 : b.hi ≤ (0 : Int64)
          · rw [ite_eq_left hb1]
            have hb1I : b.hi.toInt ≤ 0 := by have := Int64.le_iff_toInt_le.mp hb1; rwa [h0I] at this
            exact hcase a.hi b.lo a.lo b.lo ⟨by omega, haHi⟩ ⟨hbLo, by omega⟩ ⟨haLo, by omega⟩ ⟨hbLo, by omega⟩
              (Int.mul_le_mul_of_nonpos_right haB.2.1 hb_neg_lo.le)
          · rw [ite_eq_right hb1]
            have hb_pos_hi : 0 < b.hi.toInt := by by_contra hle; exact hb1 (Int64.le_iff_toInt_le.mpr (by rw [h0I]; omega))
            have f2 := hfl a.lo b.hi ha.1 (by omega) (by omega) hb.2
            have f3 := hfl a.hi b.lo (by omega) ha.2 hb.1 (by omega)
            have c1 := hce a.lo b.lo ha.1 (by omega) hb.1 (by omega)
            have c4 := hce a.hi b.hi (by omega) ha.2 (by omega) hb.2
            have hne : ((NativeKernel.VoronoiK2.Iv48Core.mul48Floor a.lo b.hi == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48) ||
                (NativeKernel.VoronoiK2.Iv48Core.mul48Floor a.hi b.lo == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48) ||
                (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil a.lo b.lo == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48) ||
                (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil a.hi b.hi == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48)) = false := by
              simp [beq_eq_false_iff_ne, f2.1, f3.1, c1.1, c4.1]
            rw [hne, ite_eq_right (by decide)]
            have hminL : -2305843009213693952 ≤ (min (NativeKernel.VoronoiK2.Iv48Core.mul48Floor a.lo b.hi) (NativeKernel.VoronoiK2.Iv48Core.mul48Floor a.hi b.lo)).toInt := by
              rw [nk48_int64_toInt_min]; exact le_min f2.2.2.2.1 f3.2.2.2.1
            have hmaxH : (max (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil a.lo b.lo) (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil a.hi b.hi)).toInt ≤ 2305843009213693952 := by
              rw [nk48_int64_toInt_max]; exact max_le c1.2.2.2.2 c4.2.2.2.2
            have hle_fc : (min (NativeKernel.VoronoiK2.Iv48Core.mul48Floor a.lo b.hi) (NativeKernel.VoronoiK2.Iv48Core.mul48Floor a.hi b.lo)).toInt ≤
                (max (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil a.lo b.lo) (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil a.hi b.hi)).toInt := by
              rw [nk48_int64_toInt_min, nk48_int64_toInt_max]
              exact (min_le_left _ _).trans ((hmn_mx a.lo b.hi a.hi b.hi ha.1 (by omega) (by omega) hb.2 (by omega) ha.2 (by omega) hb.2
                (Int.mul_le_mul_of_nonneg_right haB.2.1 hb_pos_hi.le)).trans (le_max_right _ _))
            rw [hcheck hminL hle_fc hmaxH]
            exact ⟨nk48_isValid_mk hminL hle_fc hmaxH,
              ⟨by rw [nk48_int64_toInt_min]; exact le_min (hfl60 a.lo b.hi ha.1 (by omega) (by omega) hb.2) (hfl60 a.hi b.lo (by omega) ha.2 hb.1 (by omega)),
               by rw [nk48_int64_toInt_max]; exact max_le (hce60 a.lo b.lo ha.1 (by omega) hb.1 (by omega)) (hce60 a.hi b.hi (by omega) ha.2 (by omega) hb.2)⟩⟩
  refine ⟨hres.1, fun x y hx hy => ?_, hres.2⟩
  exact nk48_contains_of_valid (nk48_mul (nk48_encloses_of_contains hx) (nk48_encloses_of_contains hy)) hres.1

theorem nk48_invPos48_gap {a q qHi : UInt64}
    (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.invPos48 a = some (q, qHi)) :
    qHi.toNat ≤ q.toNat + 1 := by
  have h1 : ∀ (q' : UInt64),
      (let tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
       let pLo := NativeKernel.VoronoiK2.Iv48Core.mul128U q' a
       let qHi' := if pLo == tgt then q' else q' + (1 : UInt64)
       if qHi' ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48U &&
          NativeKernel.VoronoiK2.Iv48Core.le128U pLo tgt &&
          NativeKernel.VoronoiK2.Iv48Core.le128U tgt (NativeKernel.VoronoiK2.Iv48Core.mul128U qHi' a) then
         some (q', qHi')
       else none) = some (q, qHi) → qHi.toNat ≤ q.toNat + 1 := by
    intro q' hq'
    dsimp only at hq'
    set tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
    set pLo := NativeKernel.VoronoiK2.Iv48Core.mul128U q' a
    set qHi' := if pLo == tgt then q' else q' + (1 : UInt64)
    by_cases hc : (qHi' ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48U &&
        NativeKernel.VoronoiK2.Iv48Core.le128U pLo tgt &&
        NativeKernel.VoronoiK2.Iv48Core.le128U tgt (NativeKernel.VoronoiK2.Iv48Core.mul128U qHi' a)) = true
    · rw [ite_eq_left hc] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      rcases hq' with ⟨rfl, rfl⟩
      show qHi'.toNat ≤ q'.toNat + 1
      dsimp only [qHi']
      split_ifs
      · exact Nat.le_succ _
      · rw [UInt64.toNat_add]; exact (Nat.mod_le _ _).trans (by rw [show (1 : UInt64).toNat = 1 from rfl])
    · rw [ite_eq_right hc] at hq'; cases hq'
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.invPos48 at h
  by_cases hbad : (a ≤ ((1 : UInt64) <<< (35 : UInt64)) || NativeKernel.VoronoiK2.Iv48Core.LIM48U < a) = true
  · rw [ite_eq_left hbad] at h; cases h
  · rw [ite_eq_right hbad] at h; exact h1 _ h

theorem nk48_div_n30_isSome {sx den : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hsxV : sx.isValid = true) (hdenV : den.isValid = true)
    (hsxU : -281474976710656 ≤ sx.lo.toInt ∧ sx.hi.toInt ≤ 281474976710656)
    (hdenLo : 3 * 2 ^ 48 ≤ den.lo.toInt) (hdenHi : den.hi.toInt ≤ 6 * 2 ^ 48) :
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.div sx den).isSome = true := by
  have hdenB := nk48_isValid_bounds hdenV
  have hden_lo_u : den.lo.toUInt64.toNat = den.lo.toInt.toNat := by
    have := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toUInt64_toNat (x := den.lo) (by omega); omega
  have hden_hi_u : den.hi.toUInt64.toNat = den.hi.toInt.toNat := by
    have := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toUInt64_toNat (x := den.hi) (by omega); omega
  have hinv_lo := nk48_invPos48_isSome_n30 (a := den.lo.toUInt64) (by omega) (by omega)
  have hinv_hi := nk48_invPos48_isSome_n30 (a := den.hi.toUInt64) (by omega) (by omega)
  have hpos : (0 : Int64) < den.lo := Int64.lt_iff_toInt_lt.mpr (by rw [Int64.toInt_zero]; omega)
  have hno_scale : ¬(den.absMaxU < ((1 : UInt64) <<< (37 : UInt64))) := by
    intro hlt; have hl := UInt64.lt_iff_toNat_lt.mp hlt
    have h1 : ((1 : UInt64) <<< (37 : UInt64)).toNat = 2 ^ 37 := by decide
    have hab : (NativeKernel.VoronoiK2.Iv48Core.absU64 den.lo).toNat = den.lo.toUInt64.toNat := by
      rw [nk48_absU64_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (by omega)]; omega
    have hmx : (NativeKernel.VoronoiK2.Iv48Core.absU64 den.lo).toNat ≤ den.absMaxU.toNat := by
      unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.absMaxU
      exact UInt64.le_iff_toNat_le.mp (by change _ ≤ if _ ≤ _ then _ else _; split_ifs with h <;> [exact h; exact UInt64.le_refl _])
    omega
  have hinv_eq : NativeKernel.VoronoiK2.Iv48Core.Iv48.div sx den =
      match NativeKernel.VoronoiK2.Iv48Core.Iv48.inv den with
      | some bi => let m := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sx bi; if m.isValid then some m else none
      | none => none := by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.div
    rw [hsxV, hdenV, Bool.and_self, Bool.not_true, decide_eq_true hpos, Bool.true_or,
        ite_eq_right (by decide), ite_eq_left rfl]
    simp only [decide_eq_false hno_scale, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hinv_eq]
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv
  rw [hdenV, Bool.not_true, ite_eq_right (by decide), ite_eq_left hpos]
  cases hhi : NativeKernel.VoronoiK2.Iv48Core.Iv48.invPos48 den.hi.toUInt64 with
  | none => rw [hhi] at hinv_hi; cases hinv_hi
  | some prH =>
    cases hlo : NativeKernel.VoronoiK2.Iv48Core.Iv48.invPos48 den.lo.toUInt64 with
    | none => rw [hlo] at hinv_lo; cases hinv_lo
    | some prL =>
      have hHs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48_sound (by rw [← nk48_invPos48_eq]; exact hhi)
      have hLs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48_sound (by rw [← nk48_invPos48_eq]; exact hlo)
      have hlimU : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U.toNat = 2305843009213693952 := by decide
      have hgap : prL.2.toNat ≤ prL.1.toNat + 1 := nk48_invPos48_gap hlo
      have hprL_lo_le : prL.1.toNat ≤ 281474976710656 := by
        have h1 := hLs.2.2.2.1
        have hdenR : (3 : ℝ) ≤ (den.lo.toUInt64.toNat : ℝ) / S48R := by
          rw [nk48_S48R_eq]
          have : (3 * 2 ^ 48 : ℝ) ≤ (den.lo.toUInt64.toNat : ℝ) := by exact_mod_cast (by omega : 3 * 2 ^ 48 ≤ den.lo.toUInt64.toNat)
          linarith
        have hinv_le1 : 1 / ((den.lo.toUInt64.toNat : ℝ) / S48R) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        have hqR : (prL.1.toNat : ℝ) / S48R ≤ 1 := h1.trans hinv_le1
        have hqR' : (prL.1.toNat : ℝ) ≤ S48R := (div_le_one DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp hqR
        rw [nk48_S48R_eq] at hqR'; exact_mod_cast hqR'
      have hH_le_L : prH.1.toNat ≤ prL.2.toNat := by
        have hlo_pos : (0 : ℝ) < (den.lo.toUInt64.toNat : ℝ) / S48R :=
          div_pos (by exact_mod_cast hLs.1) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
        have hdlh : (den.lo.toUInt64.toNat : ℝ) / S48R ≤ (den.hi.toUInt64.toNat : ℝ) / S48R :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : den.lo.toUInt64.toNat ≤ den.hi.toUInt64.toNat))
            DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
        have hdiv : (prH.1.toNat : ℝ) / S48R ≤ (prL.2.toNat : ℝ) / S48R :=
          hHs.2.2.2.1.trans ((one_div_le_one_div_of_le hlo_pos hdlh).trans hLs.2.2.2.2)
        have hR : (prH.1.toNat : ℝ) ≤ (prL.2.toNat : ℝ) :=
          (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp hdiv
        exact_mod_cast hR
      have hiH := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (u := prH.1) (by omega)
      have hiL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (u := prL.2) (by omega)
      have hmk : NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked prH.1.toInt64 prL.2.toInt64 = ⟨prH.1.toInt64, prL.2.toInt64⟩ := by
        unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked
        have hc : (decide (NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ prH.1.toInt64) &&
            decide (prH.1.toInt64 ≤ prL.2.toInt64) &&
            decide (prL.2.toInt64 ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt, hiH, hiL]; omega
        rw [ite_eq_left hc]
      dsimp only; rw [hmk]
      have hbiV : NativeKernel.VoronoiK2.Iv48Core.Iv48.isValid ⟨prH.1.toInt64, prL.2.toInt64⟩ = true :=
        nk48_isValid_mk (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      have hmul := nk48_mul_no_bad hsxV hbiV ⟨by omega, by omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
      rw [ite_eq_left hmul.1]; rfl

theorem nk48_evalSBetaPt48Raw_isSome_n30 {sc : NativeKernel.VoronoiK2.ScaleConsts}
    (hsc : NativeKernel.VoronoiK2.n30ScaleConsts = some sc) {x : Int64}
    (hx0 : 0 ≤ x.toInt) (hx1 : (x.toInt : ℝ) / S48R ≤ Real.pi) :
    (NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.qIv)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.q2p1)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.twoQ)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.alphaIv) x).isSome = true := by
  obtain ⟨hqV, hq2V, h2qV, halV, hqLo, hqHi, hq2Lo, hq2Hi, h2qLo, h2qHi, halLoNn, halHiLe, _⟩ :=
    nk48_n30ScaleConsts_qBounds hsc
  set qIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.qIv
  set q2p1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.q2p1
  set twoQ := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.twoQ
  set alphaIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.alphaIv
  unfold NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw; dsimp only
  by_cases h0 : (x == (0 : Int64)) = true
  · rw [ite_eq_left h0]; rfl
  · rw [ite_eq_right h0]
    have hscM := nk48_sinCosPt x
    have hscU := nk48_sinCosPt_unit x
    rcases hsce : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt x with ⟨sx, cx⟩
    rw [hsce] at hscM hscU; dsimp only at hscM hscU
    have hsxV : sx.isValid = true := (trIv48_isValid sx).symm.trans hscM.1.1
    have hcxV : cx.isValid = true := (trIv48_isValid cx).symm.trans hscM.2.1
    have hqB := nk48_isValid_bounds hqV
    have hq2B := nk48_isValid_bounds hq2V
    have h2qB := nk48_isValid_bounds h2qV
    have hsxB := nk48_isValid_bounds hsxV
    have hcxB := nk48_isValid_bounds hcxV
    -- `twoQ * cx` is valid and bounded in `[-9.4 * S48, 9.4 * S48]`
    have htc := nk48_mul_no_bad h2qV hcxV ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    set tc := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul twoQ cx
    have htc_bounds : -2645864781080167 ≤ tc.lo.toInt ∧ tc.hi.toInt ≤ 2645864781080167 := by
      have hfl_b : ∀ y : Int64, -281474976710656 ≤ y.toInt → y.toInt ≤ 281474976710656 →
          -2645864781080167 ≤ (NativeKernel.VoronoiK2.Iv48Core.mul48Floor twoQ.hi y).toInt := by
        intro y hy1 hy2
        have hno : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor twoQ.hi y ≠ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 :=
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        have hsp := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno).2.2.2
        have hprod : -2617717283409100 * 281474976710656 ≤ twoQ.hi.toInt * y.toInt := by
          have : (-281474976710656 : Int) * twoQ.hi.toInt ≤ y.toInt * twoQ.hi.toInt := Int.mul_le_mul_of_nonneg_right hy1 (by omega)
          have : (twoQ.hi.toInt : Int) * (-281474976710656) ≥ 2617717283409100 * (-281474976710656) := Int.mul_le_mul_of_nonpos_right h2qHi (by norm_num)
          rw [Int.mul_comm twoQ.hi.toInt y.toInt]; linarith
        rw [nk48_mul48Floor_eq]; omega
      have hce_b : ∀ y : Int64, -281474976710656 ≤ y.toInt → y.toInt ≤ 281474976710656 →
          (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil twoQ.hi y).toInt ≤ 2645864781080167 := by
        intro y hy1 hy2
        have hno : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil twoQ.hi y ≠ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 :=
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        have hsp := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno).2.2.2
        have hprod : twoQ.hi.toInt * y.toInt ≤ 2617717283409100 * 281474976710656 :=
          (Int.mul_le_mul_of_nonneg_left hy2 (by omega)).trans (Int.mul_le_mul_of_nonneg_right h2qHi (by norm_num))
        rw [nk48_mul48Ceil_eq]; omega
      have hfl_b2 : ∀ y : Int64, 0 ≤ y.toInt → y.toInt ≤ 281474976710656 →
          -2645864781080167 ≤ (NativeKernel.VoronoiK2.Iv48Core.mul48Floor twoQ.lo y).toInt := by
        intro y hy1 hy2
        have hno : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor twoQ.lo y ≠ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 :=
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        have hsp := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno).2.2.2
        have hprod : 0 ≤ twoQ.lo.toInt * y.toInt := Int.mul_nonneg (by omega) hy1
        rw [nk48_mul48Floor_eq]; omega
      have hce_b2 : ∀ y : Int64, -281474976710656 ≤ y.toInt → y.toInt ≤ 0 →
          (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil twoQ.lo y).toInt ≤ 2645864781080167 := by
        intro y hy1 hy2
        have hno : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil twoQ.lo y ≠ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 :=
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        have hsp := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hno).2.2.2
        have hprod : twoQ.lo.toInt * y.toInt ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hy2
        rw [nk48_mul48Ceil_eq]; omega
      have h2q0 : (0 : Int64) ≤ twoQ.lo := Int64.le_iff_toInt_le.mpr (by rw [Int64.toInt_zero]; omega)
      have htc_v : tc.isValid = true := htc.1
      unfold tc NativeKernel.VoronoiK2.Iv48Core.Iv48.mul at htc_v ⊢
      rw [h2qV, hcxV, Bool.and_self, ite_eq_right (by decide), ite_eq_left h2q0] at htc_v ⊢
      by_cases hc0 : (0 : Int64) ≤ cx.lo
      · have hch : (0 : Int64) ≤ cx.hi := Int64.le_iff_toInt_le.mpr (by have := Int64.le_iff_toInt_le.mp hc0; omega)
        rw [ite_eq_left hc0, ite_eq_left hch] at htc_v ⊢
        have hne : ((NativeKernel.VoronoiK2.Iv48Core.mul48Floor twoQ.lo cx.lo == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48) ||
            (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil twoQ.hi cx.hi == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48)) = false := by
          have hn1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow (a := twoQ.lo) (b := cx.lo) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have hn2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow (a := twoQ.hi) (b := cx.hi) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          simp [nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq, hn1, hn2]
        dsimp only at htc_v ⊢
        rw [hne, ite_eq_right (by decide)] at htc_v ⊢
        unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked at htc_v ⊢
        split at htc_v
        · rw [ite_eq_left (by assumption)]
          exact ⟨hfl_b2 cx.lo (by have := Int64.le_iff_toInt_le.mp hc0; rw [Int64.toInt_zero] at this; exact this) (by omega),
                 hce_b cx.hi (by omega) hscU.2.2.2⟩
        · exact absurd htc_v (by rw [nk48_bad_isValid]; decide)
      · rw [ite_eq_right hc0] at htc_v ⊢
        by_cases hch : (0 : Int64) ≤ cx.hi
        · rw [ite_eq_left hch] at htc_v ⊢
          have hne : ((NativeKernel.VoronoiK2.Iv48Core.mul48Floor twoQ.hi cx.lo == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48) ||
              (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil twoQ.hi cx.hi == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48)) = false := by
            have hn1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow (a := twoQ.hi) (b := cx.lo) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            have hn2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow (a := twoQ.hi) (b := cx.hi) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            simp [nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq, hn1, hn2]
          dsimp only at htc_v ⊢
          rw [hne, ite_eq_right (by decide)] at htc_v ⊢
          unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked at htc_v ⊢
          split at htc_v
          · rw [ite_eq_left (by assumption)]
            exact ⟨hfl_b cx.lo hscU.2.2.1 (by omega), hce_b cx.hi (by omega) hscU.2.2.2⟩
          · exact absurd htc_v (by rw [nk48_bad_isValid]; decide)
        · rw [ite_eq_right hch] at htc_v ⊢
          have hne : ((NativeKernel.VoronoiK2.Iv48Core.mul48Floor twoQ.hi cx.lo == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48) ||
              (NativeKernel.VoronoiK2.Iv48Core.mul48Ceil twoQ.lo cx.hi == NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48)) = false := by
            have hn1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_no_overflow (a := twoQ.hi) (b := cx.lo) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            have hn2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_no_overflow (a := twoQ.lo) (b := cx.hi) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            simp [nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq, hn1, hn2]
          dsimp only at htc_v ⊢
          rw [hne, ite_eq_right (by decide)] at htc_v ⊢
          unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked at htc_v ⊢
          split at htc_v
          · rw [ite_eq_left (by assumption)]
            have hchI : cx.hi.toInt ≤ 0 := by by_contra hgt; exact hch (Int64.le_iff_toInt_le.mpr (by rw [Int64.toInt_zero]; omega))
            exact ⟨hfl_b cx.lo hscU.2.2.1 (by omega), hce_b2 cx.hi (by omega) hchI⟩
          · exact absurd htc_v (by rw [nk48_bad_isValid]; decide)
    have htc_lo : -2645864781080167 ≤ tc.lo.toInt := htc_bounds.1
    have htc_hi : tc.hi.toInt ≤ 2645864781080167 := htc_bounds.2
    -- `s2 = clampNonneg (q2p1 - tc)` has `12 * 2^48 ≤ s2.lo ≤ s2.hi ≤ 32 * 2^48`
    set s2raw := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub q2p1 tc
    have htcB := nk48_isValid_bounds htc.1
    have hs2r_lo : (q2p1.lo - tc.hi).toInt = q2p1.lo.toInt - tc.hi.toInt :=
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by omega) (by omega)
    have hs2r_hi : (q2p1.hi - tc.lo).toInt = q2p1.hi.toInt - tc.lo.toInt :=
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by omega) (by omega)
    have hs2raw_eq : s2raw = ⟨q2p1.lo - tc.hi, q2p1.hi - tc.lo⟩ := by
      unfold s2raw NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked
      rw [hq2V, htc.1, Bool.and_self]; rw [ite_eq_left (by decide)]
      have hc : (decide (NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ q2p1.lo - tc.hi) &&
          decide (q2p1.lo - tc.hi ≤ q2p1.hi - tc.lo) &&
          decide (q2p1.hi - tc.lo ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt, hs2r_lo, hs2r_hi]
        omega
      rw [ite_eq_left hc]
    set s2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg s2raw
    have hs2_eq : s2 = s2raw := by
      unfold s2 NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg
      rw [hs2raw_eq]
      have hv0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.isValid ⟨q2p1.lo - tc.hi, q2p1.hi - tc.lo⟩ = true :=
        nk48_isValid_mk (by dsimp only; rw [hs2r_lo]; omega) (by dsimp only; rw [hs2r_lo, hs2r_hi]; omega) (by dsimp only; rw [hs2r_hi]; omega)
      rw [ite_eq_left hv0]
      have hm1 : max (0 : Int64) (q2p1.lo - tc.hi) = q2p1.lo - tc.hi := by
        apply nk48_int64_ext; rw [nk48_int64_toInt_max, Int64.toInt_zero, hs2r_lo]; omega
      have hm2 : max (0 : Int64) (q2p1.hi - tc.lo) = q2p1.hi - tc.lo := by
        apply nk48_int64_ext; rw [nk48_int64_toInt_max, Int64.toInt_zero, hs2r_hi]; omega
      rw [hm1, hm2]
      unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked
      have hc : (decide (NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ q2p1.lo - tc.hi) &&
          decide (q2p1.lo - tc.hi ≤ q2p1.hi - tc.lo) &&
          decide (q2p1.hi - tc.lo ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt, hs2r_lo, hs2r_hi]; omega
      rw [ite_eq_left hc]
    have hs2_lo_eq : s2.lo.toInt = q2p1.lo.toInt - tc.hi.toInt := by rw [hs2_eq, hs2raw_eq]; exact hs2r_lo
    have hs2_hi_eq : s2.hi.toInt = q2p1.hi.toInt - tc.lo.toInt := by rw [hs2_eq, hs2raw_eq]; exact hs2r_hi
    have hs2_sq_some : (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt s2).isSome = true := by
      have hlo_b : 12 * 2 ^ 48 ≤ s2.lo.toInt ∧ s2.lo.toInt ≤ 32 * 2 ^ 48 := by
        rw [hs2_lo_eq]; omega
      have hhi_b : 12 * 2 ^ 48 ≤ s2.hi.toInt ∧ s2.hi.toInt ≤ 32 * 2 ^ 48 := by
        rw [hs2_hi_eq]; omega
      have hlo_u : s2.lo.toUInt64.toNat = s2.lo.toInt.toNat := by
        have := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toUInt64_toNat (x := s2.lo) (by omega); omega
      have hhi_u : s2.hi.toUInt64.toNat = s2.hi.toInt.toNat := by
        have := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toUInt64_toNat (x := s2.hi) (by omega); omega
      have hlo_sq := nk48_sqrtPos48_isSome_n30 (a := s2.lo.toUInt64) (by omega) (by omega)
      have hhi_sq := nk48_sqrtPos48_isSome_n30 (a := s2.hi.toUInt64) (by omega) (by omega)
      unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt
      have hv : s2.isValid = true := nk48_isValid_mk (by omega) (by omega) (by omega)
      have hnn : ¬(s2.lo < (0 : Int64)) := fun h => by
        have := Int64.lt_iff_toInt_lt.mp h; rw [Int64.toInt_zero] at this; omega
      rw [hv, Bool.not_true, Bool.false_or, decide_eq_false hnn, ite_eq_right (by decide)]
      split
      · cases hp : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrtPos48 s2.lo.toUInt64 with
        | none => rw [hp] at hlo_sq; cases hlo_sq
        | some _ => rfl
      · cases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrtPos48 s2.lo.toUInt64 with
        | none => rw [hp1] at hlo_sq; cases hlo_sq
        | some _ =>
          cases hp2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrtPos48 s2.hi.toUInt64 with
          | none => rw [hp2] at hhi_sq; cases hhi_sq
          | some _ => rfl
    cases hsq : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt s2 with
    | none => rw [hsq] at hs2_sq_some; cases hs2_sq_some
    | some sIv =>
      -- `den = qIv - cx` lies in `[3 * 2^48, 6 * 2^48]`
      set den := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub qIv cx
      have hdl : (qIv.lo - cx.hi).toInt = qIv.lo.toInt - cx.hi.toInt :=
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by omega) (by omega)
      have hdh : (qIv.hi - cx.lo).toInt = qIv.hi.toInt - cx.lo.toInt :=
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by omega) (by omega)
      have hden_eq : den = ⟨qIv.lo - cx.hi, qIv.hi - cx.lo⟩ := by
        unfold den NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked
        rw [hqV, hcxV, Bool.and_self]; rw [ite_eq_left (by decide)]
        have hc : (decide (NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ qIv.lo - cx.hi) &&
            decide (qIv.lo - cx.hi ≤ qIv.hi - cx.lo) &&
            decide (qIv.hi - cx.lo ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt, hdl, hdh]
          omega
        rw [ite_eq_left hc]
      have hden_lo_eq : den.lo.toInt = qIv.lo.toInt - cx.hi.toInt := by rw [hden_eq]; exact hdl
      have hden_hi_eq : den.hi.toInt = qIv.hi.toInt - cx.lo.toInt := by rw [hden_eq]; exact hdh
      have hden_lo_b : 3 * 2 ^ 48 ≤ den.lo.toInt ∧ den.lo.toInt ≤ 6 * 2 ^ 48 := by rw [hden_lo_eq]; omega
      have hden_hi_b : 3 * 2 ^ 48 ≤ den.hi.toInt ∧ den.hi.toInt ≤ 6 * 2 ^ 48 := by rw [hden_hi_eq]; omega
      have hden_lh : den.lo.toInt ≤ den.hi.toInt := by rw [hden_lo_eq, hden_hi_eq]; omega
      have hdenV : den.isValid = true := nk48_isValid_mk (by omega) hden_lh (by omega)
      have hden_lo_u : den.lo.toUInt64.toNat = den.lo.toInt.toNat := by
        have := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toUInt64_toNat (x := den.lo) (by omega); omega
      have hden_hi_u : den.hi.toUInt64.toNat = den.hi.toInt.toNat := by
        have := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toUInt64_toNat (x := den.hi) (by omega); omega
      have hinv_lo := nk48_invPos48_isSome_n30 (a := den.lo.toUInt64) (by omega) (by omega)
      have hinv_hi := nk48_invPos48_isSome_n30 (a := den.hi.toUInt64) (by omega) (by omega)
      have hdv_some : (NativeKernel.VoronoiK2.Iv48Core.Iv48.div sx den).isSome = true :=
        nk48_div_n30_isSome hsxV hdenV ⟨hscU.1, hscU.2.1⟩ hden_lo_b.1 hden_hi_b.2
      cases hdv : NativeKernel.VoronoiK2.Iv48Core.Iv48.div sx den with
      | none => rw [hdv] at hdv_some; cases hdv_some
      | some ratio =>
        dsimp only
        have hQ_gt : (1 : ℝ) < (1000000000 : ℝ) / 218039432 := by norm_num
        obtain ⟨invQ', alphaIv', _, hi', ha', _, hq', _, _, hal', _⟩ := nk_n30ScaleConsts_elim hsc
        have hqC : nk48Encloses qIv ((1000000000 : ℝ) / 218039432) := by
          apply nk48_ofFixedIv; rw [hq', trFIv_ofFrac]; exact FixedIv.ofFrac_contains (by norm_num)
        have halC : nk48Encloses alphaIv (alphaMax ((1000000000 : ℝ) / 218039432)) := by
          apply nk48_ofFixedIv
          have hq64 : (trFIv (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432)).Contains ((1000000000 : ℝ) / 218039432) := by
            rw [trFIv_ofFrac]; exact FixedIv.ofFrac_contains (by norm_num)
          have hi64 : FixedIv.inv (trFIv (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432)) = some (trFIv invQ') := by
            rw [← trFIv_inv, hi']; rfl
          have ha64 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.asinFast (trFIv invQ') = some (trFIv alphaIv') := by
            rw [← trFIv_asin, ha']; rfl
          rw [hal']; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.asinFast_contains (by simpa only [one_div] using (FixedIv.inv_contains hi64 hq64).1) ha64
        have hrE : nk48Encloses ratio (Real.sin ((x.toInt : ℝ) / S48R) / ((1000000000 : ℝ) / 218039432 - Real.cos ((x.toInt : ℝ) / S48R))) :=
          nk48_encloses_of_mem (nk48_div (nk48_encloses_of_mem hscM.1) (nk48_sub hqC (nk48_encloses_of_mem hscM.2)) hdv).1
        have hxR0 : 0 ≤ (x.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast hx0) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
        have hbM : 0 ≤ betaOfX ((1000000000 : ℝ) / 218039432) ((x.toInt : ℝ) / S48R) ∧
            betaOfX ((1000000000 : ℝ) / 218039432) ((x.toInt : ℝ) / S48R) ≤ alphaMax ((1000000000 : ℝ) / 218039432) := by
          have hb := nk48_betaOfX_bounds_Icc hQ_gt hxR0 hx1 ⟨le_rfl, le_rfl⟩
          refine ⟨(betaOfX_mem_Icc_pi hQ_gt hxR0 hx1).1, hb.2.trans ?_⟩
          split_ifs with hm
          · exact (betaOfX_mem hQ_gt hxR0 hm).2
          · exact le_rfl
        have halB := nk48_contains_of_valid halC halV
        have hSpos := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
        have hatV : (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).isValid = true := by
          have hrV : ratio.isValid = true := (trIv48_isValid _).symm.trans (nk48_div (nk48_encloses_of_mem hscM.1) (nk48_sub hqC (nk48_encloses_of_mem hscM.2)) hdv).1.1
          have hrB := nk48_isValid_bounds hrV
          have hpLo := nk48_atanPt (y := ratio.lo) (by omega)
          have hpHi := nk48_atanPt (y := ratio.hi) (by omega)
          have hloV : (NativeKernel.VoronoiK2.Iv48Core.Iv48.atanPt ratio.lo).isValid = true := (trIv48_isValid _).symm.trans hpLo.1
          have hhiV : (NativeKernel.VoronoiK2.Iv48Core.Iv48.atanPt ratio.hi).isValid = true := (trIv48_isValid _).symm.trans hpHi.1
          have hloC := nk48_contains_of_valid (nk48_encloses_of_mem hpLo) hloV
          have hhiC := nk48_contains_of_valid (nk48_encloses_of_mem hpHi) hhiV
          have hloB := nk48_isValid_bounds hloV
          have hhiB := nk48_isValid_bounds hhiV
          unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.atan
          rw [hrV, Bool.not_true, ite_eq_right (by decide)]
          split_ifs
          · exact hloV
          · have hmono : Real.arctan ((ratio.lo.toInt : ℝ) / S48R) ≤ Real.arctan ((ratio.hi.toInt : ℝ) / S48R) :=
              Real.arctan_mono (div_le_div_of_nonneg_right (by exact_mod_cast hrB.2.1) hSpos.le)
            have hleR : ((NativeKernel.VoronoiK2.Iv48Core.Iv48.atanPt ratio.lo).lo.toInt : ℝ) ≤
                ((NativeKernel.VoronoiK2.Iv48Core.Iv48.atanPt ratio.hi).hi.toInt : ℝ) :=
              (div_le_div_iff_of_pos_right hSpos).mp (hloC.1.trans (hmono.trans hhiC.2))
            exact nk48_isValid_mk hloB.1 (by exact_mod_cast hleR) hhiB.2.2
        have hatC := nk48_contains_of_valid (nk48_atan hrE) hatV
        have hbv : (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio) 0 alphaIv.hi).isValid = true := by
          unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp
          rw [ite_eq_left hatV]
          unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked
          have hlo_le : (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).lo.toInt ≤ alphaIv.hi.toInt := by
            exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp (hatC.1.trans (hbM.2.trans halB.2))
          have hhi_ge : 0 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).hi.toInt := by
            have h0 : (0 : ℝ) / S48R ≤ ((NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).hi.toInt : ℝ) / S48R := by
              rw [zero_div]; exact hbM.1.trans hatC.2
            exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp h0
          have hatB := nk48_isValid_bounds hatV
          have hc : (decide (NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ max (0 : Int64) (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).lo) &&
              decide (max (0 : Int64) (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).lo ≤ min alphaIv.hi (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).hi) &&
              decide (min alphaIv.hi (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan ratio).hi ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, nk48_NEG_LIM48_toInt, nk48_LIM48_toInt,
              nk48_int64_toInt_max, nk48_int64_toInt_min, Int64.toInt_zero]
            have := nk48_isValid_bounds halV
            omega
          rw [ite_eq_left hc]
          exact nk48_isValid_mk (by rw [nk48_int64_toInt_max, Int64.toInt_zero]; omega)
            (by rw [nk48_int64_toInt_max, nk48_int64_toInt_min, Int64.toInt_zero]; have := nk48_isValid_bounds halV; omega)
            (by rw [nk48_int64_toInt_min]; omega)
        rw [ite_eq_left hbv]; rfl


end DiskCovering.N30.Lower.Residual.Oracles.FastBoundaryIv48Core
