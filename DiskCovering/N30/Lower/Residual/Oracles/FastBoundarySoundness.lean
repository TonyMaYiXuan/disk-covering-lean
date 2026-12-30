module

public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Oracles.BetaCache48Lemmas
public import DiskCovering.N30.Lower.Residual.Oracles.FastSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64
public import DiskCovering.N30.Lower.Residual.Oracles.FastBoundaryIv48Core
public import DiskCovering.N30.Lower.Residual.Oracles.FastBoundaryIv48Steps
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

namespace DiskCovering.N30.Lower.Residual.Oracles.FastBoundarySoundness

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

open DiskCovering.N30.Lower.Residual.Oracles.FastBoundaryIv48Steps

/-! ### Final Worklist, Diagonal UB, Leaf Bound, and Public Soundness Exports -/

private theorem nk48_int64_le_max_left (a b : Int64) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a; split_ifs with h
  · exact h
  · exact Int64.le_refl a

private theorem nk48_int64_le_max_right (a b : Int64) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a; split_ifs with h
  · exact Int64.le_refl b
  · exact Int64.le_iff_toInt_le.mpr (by rw [Int64.le_iff_toInt_le] at h; omega)

private theorem nk48_worklist_nb_ge {curBound tol48 lo : Int64}
    (htol0 : 0 < tol48.toInt) (htol1 : tol48.toInt ≤ 2305843009213693952)
    (hcb : curBound.toInt ≤ 2305843009213693952) :
    curBound ≤ max (curBound + max (1 : Int64) (Iv48Core.fdivPos64 tol48 4)) (lo + tol48) := by
  have hfd := fdivPos64_spec (a := tol48) (d := (4 : UInt64)) ⟨by omega, by omega⟩ (by decide)
  have h4 : ((4 : UInt64).toNat : Int) = 4 := rfl
  rw [h4] at hfd
  have hst_eq : (max (1 : Int64) (Iv48Core.fdivPos64 tol48 4)).toInt =
      max 1 (tol48.toInt / 4) := by
    rw [nk48_int64_toInt_max, nk48_fdivPos64_eq]
    have h1_i : (1 : Int64).toInt = 1 := rfl
    rw [h1_i]; congr 1; omega
  have hst0 : 1 ≤ (max (1 : Int64) (Iv48Core.fdivPos64 tol48 4)).toInt := by
    rw [hst_eq]; exact le_max_left ..
  have hst1 : (max (1 : Int64) (Iv48Core.fdivPos64 tol48 4)).toInt ≤ 2 ^ 59 := by
    rw [hst_eq]; have : (2 : Int) ^ 59 = 576460752303423488 := by norm_num
    exact max_le (by omega) (by omega)
  have hcb_min : -(2 ^ 63 : Int) ≤ curBound.toInt := by
    have h := curBound.toBitVec.le_toInt; change -(2 ^ 63 : Int) ≤ curBound.toInt at h; exact h
  have hadd := int64_toInt_add (a := curBound)
    (b := max (1 : Int64) (Iv48Core.fdivPos64 tol48 4)) (by omega) (by omega)
  exact Int64.le_trans (Int64.le_iff_toInt_le.mpr (by omega)) (nk48_int64_le_max_left ..)

private theorem nk48_evalSBetaIv48_s_bounds {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {c2Ok : Bool}
    (hpV : BoundaryIv48Valid sp p (Iv48Core.toBoundaryIv48 p c2Ok) c2Ok)
    (hU : AtScaleU30 sp)
    {xIv : Iv48Core.Iv48} {res : Iv48Core.SBetaIv48}
    (he : Iv48Core.evalSBetaIv48 (Iv48Core.toBoundaryIv48 p c2Ok) xIv = some res) :
    0 ≤ res.s.lo.toInt ∧ res.s.hi.toInt ≤ 8 * 2 ^ 48 := by
  have hqb := nk48_atScaleU30_q_bounds hpV.hp_src hU hpV.hvalid
  have hpt : ∀ {x : Int64} {pt : Iv48Core.SBetaPt48},
      0 ≤ x.toInt → x.toInt ≤ Iv48Core.piLo48.toInt →
      Iv48Core.evalSBetaPt48 (Iv48Core.toBoundaryIv48 p c2Ok) x = some pt →
      0 ≤ pt.s.lo.toInt ∧ pt.s.hi.toInt ≤ 8 * 2 ^ 48 := by
    intro x pt hx0 hx1 hep
    have hxR1 : (x.toInt : ℝ) / S48R ≤ Real.pi :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hx1) S48R_pos.le).trans bnd_piLo48_lt_pi.le
    set p48 := Iv48Core.toBoundaryIv48 p c2Ok
    have hraw : Iv48Core.evalSBetaPt48Raw p48.Q p48.Q2p1 p48.twoQ p48.alpha x = some pt →
        0 ≤ pt.s.lo.toInt ∧ pt.s.hi.toInt ≤ 8 * 2 ^ 48 :=
      fun hr => nk48_evalSBetaPt48Raw_s_bounds hqb.2.2.1 hqb.2.2.2.1 hqb.2.2.2.2 hpV.vQ hqb.1 hqb.2.1 hr
    unfold Iv48Core.evalSBetaPt48 at hep
    by_cases hn30 : p48.isN30Q = true
    · rw [ite_eq_left hn30] at hep
      obtain ⟨sc, hsc, hQeq, hQ2eq, h2Qeq, haleq, hdMeq⟩ := hpV.hN30Eq hn30
      obtain ⟨hstep, hdGrid, hdMaxHi, hptsSz, hdMaxPt, hpts⟩ := DiskCovering.N30.Lower.Residual.Oracles.BetaCache48Lemmas.nk48_n30SBetaCache48_fields hsc
      by_cases hdm : (x == Iv48Core.n30SBetaCache48.dMaxHi) = true
      · rw [ite_eq_left hdm] at hep; simp only [Option.some.injEq] at hep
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
        · rw [hep, ← hQeq, ← hQ2eq, ← h2Qeq, ← haleq, ← hxEq] at heq; exact hraw heq.symm
        · rw [hnone] at hsome; cases hsome
      · rw [ite_eq_right hdm] at hep
        by_cases hgd : ((0 : Int64) ≤ x && x ≤ Iv48Core.n30SBetaCache48.dGrid &&
            (x.toUInt64 % Iv48Core.n30SBetaCache48.step.toUInt64 == (0 : UInt64))) = true
        · rw [ite_eq_left hgd] at hep; dsimp only at hep
          set k := (x.toUInt64 / Iv48Core.n30SBetaCache48.step.toUInt64).toNat
          by_cases hk : k < Iv48Core.n30SBetaCache48.pts.size
          · rw [dite_eq_left hk] at hep; simp only [Option.some.injEq] at hep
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
              have hfd := fdivPos64_spec
                (a := Iv48Core.n30SBetaCache48.dGrid) (d := (2048 : UInt64)) ⟨by linarith, by linarith⟩ (by decide)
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
              rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_mul (by rw [hk_i64, hkl]; linarith) (by rw [hk_i64, hkl]; linarith), hk_i64, hkl]
            have hsome := nk48_evalSBetaPt48Raw_isSome_n30 hsc hx0 hxR1
            rcases hpts k hk with heq | hnone
            · rw [hep, ← hstep, hx_eq_k, ← hQeq, ← hQ2eq, ← h2Qeq, ← haleq] at heq; exact hraw heq.symm
            · rw [← hstep, hx_eq_k] at hnone; rw [hnone] at hsome; cases hsome
          · rw [dite_eq_right hk] at hep; exact hraw hep
        · rw [ite_eq_right hgd] at hep; exact hraw hep
    · rw [ite_eq_right hn30] at hep; exact hraw hep
  have hS := nk48_evalSBetaIv48_sound hpV he
  unfold Iv48Core.evalSBetaIv48 at he
  by_cases hbad : (!xIv.isValid || xIv.lo < (0 : Int64) || Iv48Core.piLo48 < xIv.hi) = true
  · rw [ite_eq_left hbad] at he; cases he
  · rw [ite_eq_right hbad] at he
    have hxb := nk48_isValid_bounds hS.2.2.2.1
    by_cases heq : (xIv.lo == xIv.hi) = true
    · rw [ite_eq_left heq] at he
      cases hp : Iv48Core.evalSBetaPt48 (Iv48Core.toBoundaryIv48 p c2Ok) xIv.lo with
      | none => rw [hp] at he; cases he
      | some pt =>
        rw [hp] at he; dsimp only at he
        cases h1 : Iv48.div _ _ with
        | none => rw [h1] at he; cases he
        | some _ =>
          cases h2 : Iv48.div _ _ with
          | none => rw [h1, h2] at he; cases he
          | some _ =>
            rw [h1, h2] at he; simp only [Option.some.injEq] at he; subst he
            exact hpt hS.1 (hxb.2.1.trans hS.2.1) hp
    · rw [ite_eq_right heq] at he
      cases ha : Iv48Core.evalSBetaPt48 (Iv48Core.toBoundaryIv48 p c2Ok) xIv.lo with
      | none => rw [ha] at he; cases he
      | some pa =>
        rw [ha] at he
        cases hb : Iv48Core.evalSBetaPt48 (Iv48Core.toBoundaryIv48 p c2Ok) xIv.hi with
        | none => rw [hb] at he; cases he
        | some pb =>
          rw [hb] at he; dsimp only at he
          cases h1 : Iv48.div _ _ with
          | none => rw [h1] at he; cases he
          | some _ =>
            cases h2 : Iv48.div _ _ with
            | none => rw [h1, h2] at he; cases he
            | some _ =>
              rw [h1, h2] at he; simp only [Option.some.injEq] at he; subst he
              exact ⟨(hpt hS.1 (hxb.2.1.trans hS.2.1) ha).1, (hpt (hS.1.trans hxb.2.1) hS.2.1 hb).2⟩

private theorem nk48_worklist3_48_sound
    {step : Iv48Core.Box3_48 → VoronoiK2.StepRes Iv48Core.Box3_48}
    {BoxOk : Iv48Core.Box3_48 → Prop}
    (hok : ∀ b, step b = .ok → BoxOk b)
    (hred : ∀ b ax b', step b = .split ax b' → BoxOk b' → BoxOk b)
    (hsplitX : ∀ b : Iv48Core.Box3_48, BoxOk ⟨b.x.split.1, b.y, b.z⟩ → BoxOk ⟨b.x.split.2, b.y, b.z⟩ → BoxOk b)
    (hsplitY : ∀ b : Iv48Core.Box3_48, BoxOk ⟨b.x, b.y.split.1, b.z⟩ → BoxOk ⟨b.x, b.y.split.2, b.z⟩ → BoxOk b)
    (hsplitZ : ∀ b : Iv48Core.Box3_48, BoxOk ⟨b.x, b.y, b.z.split.1⟩ → BoxOk ⟨b.x, b.y, b.z.split.2⟩ → BoxOk b) :
    ∀ fuel items, Iv48Core.worklist3_48 step fuel items = 0 →
      ∀ pair ∈ items, BoxOk pair.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro items h; cases items with
    | nil => intro _ hp; cases hp
    | cons _ _ => unfold Iv48Core.worklist3_48 at h; cases h
  | succ f ih =>
    intro items h; cases items with
    | nil => intro _ hp; cases hp
    | cons hd rest =>
      rcases hd with ⟨d, b⟩
      unfold Iv48Core.worklist3_48 at h
      cases hs : step b with
      | ok =>
        rw [hs] at h; intro pair hp
        rcases List.mem_cons.mp hp with rfl | hr
        · exact hok b hs
        · exact ih rest h pair hr
      | refute => rw [hs] at h; cases h
      | split ax b' =>
        rw [hs] at h; dsimp only at h
        split at h; · cases h
        split at h; · cases h
        set wx := b'.x.hi - b'.x.lo
        set wy := b'.y.hi - b'.y.lo
        set wz := b'.z.hi - b'.z.lo
        set chosen :=
          if ax == 0 && wx > (1 : Int64) then 0
          else if ax == 1 && wy > (1 : Int64) then 1
          else if ax == 2 && wz > (1 : Int64) then 2
          else if wx ≥ wy && wx ≥ wz then 0
          else if wy ≥ wz then 1 else 2
        let bpair : Iv48Core.Box3_48 × Iv48Core.Box3_48 :=
          if chosen == 0 then let (x1, x2) := b'.x.split; (⟨x1, b'.y, b'.z⟩, ⟨x2, b'.y, b'.z⟩)
          else if chosen == 1 then let (y1, y2) := b'.y.split; (⟨b'.x, y1, b'.z⟩, ⟨b'.x, y2, b'.z⟩)
          else let (z1, z2) := b'.z.split; (⟨b'.x, b'.y, z1⟩, ⟨b'.x, b'.y, z2⟩)
        have hih := ih ((d - 1, bpair.1) :: (d - 1, bpair.2) :: rest) h
        have h1 : BoxOk bpair.1 := hih _ (List.mem_cons_self ..)
        have h2 : BoxOk bpair.2 := hih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hb' : BoxOk b' := by
          by_cases hc0 : (chosen == 0) = true
          · simp only [bpair, hc0, ↓reduceIte] at h1 h2; exact hsplitX b' h1 h2
          · by_cases hc1 : (chosen == 1) = true
            · simp only [bpair, hc0, hc1, Bool.false_eq_true, ↓reduceIte] at h1 h2; exact hsplitY b' h1 h2
            · simp only [bpair, hc0, hc1, Bool.false_eq_true, ↓reduceIte] at h1 h2; exact hsplitZ b' h1 h2
        intro pair hp
        rcases List.mem_cons.mp hp with rfl | hr
        · exact hred b ax b' hs hb'
        · exact hih pair (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

private theorem nk48_diagStep_raiseLo_eq
    {p48 : Iv48Core.BoundaryIv48} {negMinPPi48 : Iv48Core.Iv48}
    {b h lo : Int64} {bx b' : Iv48Core.Box1_48}
    (hs : Iv48Core.boundaryDiagStepUB48 p48 negMinPPi48 b h bx = .raiseLo lo b') :
    b' = bx := by
  unfold Iv48Core.boundaryDiagStepUB48 at hs
  by_cases h0 : bx.x.hi < bx.x.lo
  · rw [ite_eq_left h0] at hs; cases hs
  · rw [ite_eq_right h0] at hs
    cases hev : Iv48Core.evalSBetaIv48 p48 bx.x with
    | none => rw [hev] at hs; cases hs
    | some bh =>
      rw [hev] at hs; dsimp only at hs
      let dp1 := Iv48.sub p48.p1i p48.p1j
      let dp2 := Iv48.sub p48.p2i p48.p2j
      let wSum := Iv48.add p48.wi p48.wj
      let sCl : Iv48Core.Iv48 := ⟨bh.s.lo, min bh.s.hi p48.sMax.hi⟩
      let nat := Iv48.add (Iv48.add negMinPPi48 (Iv48.quadRange dp2 dp1 sCl)) (Iv48.mul wSum (Iv48.sub bh.beta p48.alpha))
      by_cases h1 : (!nat.isValid) = true
      · rw [ite_eq_left h1] at hs; cases hs
      · rw [ite_eq_right h1] at hs
        by_cases h2 : nat.hi ≤ b
        · rw [ite_eq_left h2] at hs; cases hs
        · rw [ite_eq_right h2] at hs
          let gS := Iv48.add dp1 (Iv48.mul (Iv48.scale2 dp2) bh.s)
          let gx := Iv48.add (Iv48.mul gS bh.dsdx) (Iv48.mul wSum bh.dbdx)
          by_cases h3 : (!gx.isValid) = true
          · rw [ite_eq_left h3] at hs; cases hs
          · rw [ite_eq_right h3] at hs
            let ax := Iv48.mvtAnchor bx.x gx
            let rx := Iv48.mvtRem bx.x gx ax
            cases hp : Iv48Core.evalSBetaPt48 p48 ax with
            | none => rw [hp] at hs; cases hs
            | some pt =>
              rw [hp] at hs; dsimp only at hs
              generalize (Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq pt.s)) (Iv48.mul dp1 pt.s))) (Iv48.mul wSum (Iv48.sub pt.beta p48.alpha))) = va at hs
              generalize Iv48.mvtAnchor bx.x gx = ax at hs
              generalize Iv48.mvtRem bx.x gx ax = rx at hs
              generalize hc4 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ b)) = c4 at hs
              cases c4
              · generalize hc5 : (decide ((0 : Int64) ≤ ax) && decide (ax ≤ p48.dMax.lo) && va.isValid && decide (b + (2 : Int64) < va.lo)) = c5 at hs
                cases c5
                · generalize hc6 : (decide ((0 : Int64) ≤ ax) && decide (ax ≤ p48.dMax.hi) && va.isValid && decide (b + (2 : Int64) < va.lo)) = c6 at hs
                  cases c6
                  · generalize hc8 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ h)) = c8 at hs
                    cases c8 <;> cases hs
                  · cases hf : Iv48Core.evalSBetaPt48 p48 (min ax p48.dMax.lo) with
                    | none => rw [hf] at hs; cases hs
                    | some pf =>
                      rw [hf] at hs; dsimp only at hs
                      generalize (Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq pf.s)) (Iv48.mul dp1 pf.s))) (Iv48.mul wSum (Iv48.sub pf.beta p48.alpha))) = vf at hs
                      generalize hc7 : (vf.isValid && decide (b + (2 : Int64) < vf.lo)) = c7 at hs
                      cases c7
                      · generalize hc8 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ h)) = c8 at hs
                        cases c8 <;> cases hs
                      · exact (Iv48Core.UBStepRes.raiseLo.inj hs).2.symm
                · exact (Iv48Core.UBStepRes.raiseLo.inj hs).2.symm
              · cases hs

private theorem nk48_diagStep_split_eq
    {p48 : Iv48Core.BoundaryIv48} {negMinPPi48 : Iv48Core.Iv48}
    {b h : Int64} {ax0 : Nat} {bx b' : Iv48Core.Box1_48}
    (hs : Iv48Core.boundaryDiagStepUB48 p48 negMinPPi48 b h bx = .split ax0 b') :
    b' = bx := by
  unfold Iv48Core.boundaryDiagStepUB48 at hs
  by_cases h0 : bx.x.hi < bx.x.lo
  · rw [ite_eq_left h0] at hs; cases hs
  · rw [ite_eq_right h0] at hs
    cases hev : Iv48Core.evalSBetaIv48 p48 bx.x with
    | none => rw [hev] at hs; exact (Iv48Core.UBStepRes.split.inj hs).2.symm
    | some bh =>
      rw [hev] at hs; dsimp only at hs
      let dp1 := Iv48.sub p48.p1i p48.p1j
      let dp2 := Iv48.sub p48.p2i p48.p2j
      let wSum := Iv48.add p48.wi p48.wj
      let sCl : Iv48Core.Iv48 := ⟨bh.s.lo, min bh.s.hi p48.sMax.hi⟩
      let nat := Iv48.add (Iv48.add negMinPPi48 (Iv48.quadRange dp2 dp1 sCl)) (Iv48.mul wSum (Iv48.sub bh.beta p48.alpha))
      generalize hc1 : (!nat.isValid) = c1 at hs
      cases c1
      · generalize hc2 : decide (nat.hi ≤ b) = c2 at hs
        by_cases h2 : nat.hi ≤ b
        · rw [ite_eq_left h2] at hs; cases hs
        · rw [ite_eq_right h2] at hs
          let gS := Iv48.add dp1 (Iv48.mul (Iv48.scale2 dp2) bh.s)
          let gx := Iv48.add (Iv48.mul gS bh.dsdx) (Iv48.mul wSum bh.dbdx)
          generalize hc3 : (!gx.isValid) = c3 at hs
          cases c3
          · let ax := Iv48.mvtAnchor bx.x gx
            cases hp : Iv48Core.evalSBetaPt48 p48 ax with
            | none => rw [hp] at hs; exact (Iv48Core.UBStepRes.split.inj hs).2.symm
            | some pt =>
              rw [hp] at hs; dsimp only at hs
              generalize (Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq pt.s)) (Iv48.mul dp1 pt.s))) (Iv48.mul wSum (Iv48.sub pt.beta p48.alpha))) = va at hs
              generalize Iv48.mvtRem bx.x gx ax = rx at hs
              generalize hc4 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ b)) = c4 at hs
              cases c4
              · generalize hc5 : (decide ((0 : Int64) ≤ ax) && decide (ax ≤ p48.dMax.lo) && va.isValid && decide (b + (2 : Int64) < va.lo)) = c5 at hs
                cases c5
                · generalize hc6 : (decide ((0 : Int64) ≤ ax) && decide (ax ≤ p48.dMax.hi) && va.isValid && decide (b + (2 : Int64) < va.lo)) = c6 at hs
                  cases c6
                  · generalize hc8 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ h)) = c8 at hs
                    cases c8
                    · exact (Iv48Core.UBStepRes.split.inj hs).2.symm
                    · cases hs
                  · cases hf : Iv48Core.evalSBetaPt48 p48 (min ax p48.dMax.lo) with
                    | none => rw [hf] at hs; exact (Iv48Core.UBStepRes.split.inj hs).2.symm
                    | some pf =>
                      rw [hf] at hs; dsimp only at hs
                      generalize (Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq pf.s)) (Iv48.mul dp1 pf.s))) (Iv48.mul wSum (Iv48.sub pf.beta p48.alpha))) = vf at hs
                      generalize hc7 : (vf.isValid && decide (b + (2 : Int64) < vf.lo)) = c7 at hs
                      cases c7
                      · generalize hc8 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ h)) = c8 at hs
                        cases c8
                        · exact (Iv48Core.UBStepRes.split.inj hs).2.symm
                        · cases hs
                      · cases hs
                · cases hs
              · cases hs
          · exact (Iv48Core.UBStepRes.split.inj hs).2.symm
      · exact (Iv48Core.UBStepRes.split.inj hs).2.symm

private theorem nk48_worklist1UB48_sound
    {p48 : Iv48Core.BoundaryIv48} {negMinPPi48 : Iv48Core.Iv48}
    {tol48 : Int64} {BoxOk : Int64 → Iv48Core.Box1_48 → Prop}
    (htol0 : 0 < tol48.toInt) (htol1 : tol48.toInt ≤ 2305843009213693952)
    (hmono : ∀ {a b : Int64} {bx}, a ≤ b → BoxOk a bx → BoxOk b bx)
    (hok : ∀ (b h : Int64) bx, Iv48Core.boundaryDiagStepUB48 p48 negMinPPi48 b h bx = .ok → BoxOk b bx)
    (hraiseHi : ∀ (b h h' : Int64) bx, Iv48Core.boundaryDiagStepUB48 p48 negMinPPi48 b h bx = .raiseHi h' → BoxOk h' bx)
    (hsplitX : ∀ (b : Int64) bx, BoxOk b ⟨bx.x.split.1⟩ → BoxOk b ⟨bx.x.split.2⟩ → BoxOk b bx)
    (hleaf : ∀ (_ : Int64) bx h,
      Iv48Core.evalSBetaIv48 p48 bx.x = some h →
      let dp1 := Iv48.sub p48.p1i p48.p1j
      let dp2 := Iv48.sub p48.p2i p48.p2j
      let wSum := Iv48.add p48.wi p48.wj
      let sCl : Iv48Core.Iv48 := ⟨h.s.lo, min h.s.hi p48.sMax.hi⟩
      let nat := Iv48.add
        (Iv48.add negMinPPi48 (Iv48.quadRange dp2 dp1 sCl))
        (Iv48.mul wSum (Iv48.sub h.beta p48.alpha))
      nat.isValid = true → BoxOk nat.hi bx) :
    ∀ fuel curBound baseBound items outB,
      curBound.toInt ≤ 2305843009213693952 →
      Iv48Core.worklist1UB48 p48 negMinPPi48 tol48 fuel curBound baseBound items = some outB →
      curBound ≤ outB ∧ ∀ pair ∈ items, BoxOk outB pair.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro curBound _ items outB _ h; cases items with
    | nil =>
      unfold Iv48Core.worklist1UB48 at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨Int64.le_refl _, fun _ hp => by cases hp⟩
    | cons _ _ => unfold Iv48Core.worklist1UB48 at h; cases h
  | succ f ih =>
    intro curBound baseBound items outB hcb h; cases items with
    | nil =>
      unfold Iv48Core.worklist1UB48 at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨Int64.le_refl _, fun _ hp => by cases hp⟩
    | cons hd rest =>
      rcases hd with ⟨d, bx⟩
      unfold Iv48Core.worklist1UB48 at h; dsimp only at h
      cases hs : Iv48Core.boundaryDiagStepUB48 p48 negMinPPi48 curBound (baseBound + Iv48Core.fdivPos64 tol48 2) bx with
      | ok =>
        rw [hs] at h; obtain ⟨hle, hrest⟩ := ih _ _ _ _ hcb h
        exact ⟨hle, fun pair hp => by
          rcases List.mem_cons.mp hp with rfl | hr
          · exact hmono hle (hok _ _ _ hs)
          · exact hrest pair hr⟩
      | raiseHi h' =>
        rw [hs] at h; dsimp only at h
        by_cases hlim : max curBound h' ≤ Iv48Core.LIM48
        · rw [ite_eq_left hlim] at h
          have hnb : (max curBound h').toInt ≤ 2305843009213693952 := by
            rw [← nk48_LIM48_toInt]; exact Int64.le_iff_toInt_le.mp hlim
          obtain ⟨hle, hrest⟩ := ih _ _ _ _ hnb h
          exact ⟨Int64.le_trans (nk48_int64_le_max_left ..) hle, fun pair hp => by
            rcases List.mem_cons.mp hp with rfl | hr
            · exact hmono (Int64.le_trans (nk48_int64_le_max_right ..) hle) (hraiseHi _ _ _ _ hs)
            · exact hrest pair hr⟩
        · rw [ite_eq_right hlim] at h; cases h
      | raiseLo lo b' =>
        rw [hs] at h; dsimp only at h
        by_cases hlim : max (curBound + max (1 : Int64) (Iv48Core.fdivPos64 tol48 4)) (lo + tol48) ≤ Iv48Core.LIM48
        · rw [ite_eq_left hlim] at h
          have hnb : (max (curBound + max (1 : Int64) (Iv48Core.fdivPos64 tol48 4)) (lo + tol48)).toInt ≤ 2305843009213693952 := by
            rw [← nk48_LIM48_toInt]; exact Int64.le_iff_toInt_le.mp hlim
          obtain ⟨hle, hall⟩ := ih _ _ _ _ hnb h
          have hge := nk48_worklist_nb_ge (lo := lo) htol0 htol1 hcb
          have hb_eq := nk48_diagStep_raiseLo_eq hs
          subst hb_eq
          exact ⟨Int64.le_trans hge hle, hall⟩
        · rw [ite_eq_right hlim] at h; cases h
      | split _ b' =>
        rw [hs] at h; dsimp only at h
        have hb_eq := nk48_diagStep_split_eq hs
        subst hb_eq
        by_cases hleafC : (d == 0 || b'.x.hi - b'.x.lo ≤ (1 : Int64)) = true
        · rw [ite_eq_left hleafC] at h
          cases hev : Iv48Core.evalSBetaIv48 p48 b'.x with
          | none => rw [hev] at h; cases h
          | some bh =>
            rw [hev] at h; dsimp only at h
            split at h
            · rename_i hnv
              set nat := Iv48.add
                (Iv48.add negMinPPi48
                  (Iv48.quadRange (Iv48.sub p48.p2i p48.p2j)
                    (Iv48.sub p48.p1i p48.p1j) ⟨bh.s.lo, min bh.s.hi p48.sMax.hi⟩))
                (Iv48.mul (Iv48.add p48.wi p48.wj)
                  (Iv48.sub bh.beta p48.alpha))
              by_cases hlim : max curBound nat.hi ≤ Iv48Core.LIM48
              · rw [ite_eq_left hlim] at h
                have hnb : (max curBound nat.hi).toInt ≤ 2305843009213693952 := by
                  rw [← nk48_LIM48_toInt]; exact Int64.le_iff_toInt_le.mp hlim
                obtain ⟨hle, hrest⟩ := ih _ _ _ _ hnb h
                exact ⟨Int64.le_trans (nk48_int64_le_max_left ..) hle, fun pair hp => by
                  rcases List.mem_cons.mp hp with rfl | hr
                  · exact hmono (Int64.le_trans (nk48_int64_le_max_right ..) hle) (hleaf curBound b' bh hev hnv)
                  · exact hrest pair hr⟩
              · rw [ite_eq_right hlim] at h; cases h
            · cases h
        · rw [ite_eq_right hleafC] at h
          obtain ⟨hle, hall⟩ := ih _ _ _ _ hcb h
          exact ⟨hle, fun pair hp => by
            rcases List.mem_cons.mp hp with rfl | hr
            · exact hsplitX outB b' (hall _ (List.mem_cons_self ..)) (hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            · exact hall pair (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))⟩

private theorem nk48_worklist3UB48_sound
    {p48 : Iv48Core.BoundaryIv48} {tol48 : Int64}
    {BoxOk : Int64 → Iv48Core.Box3_48 → Prop}
    (htol0 : 0 < tol48.toInt) (htol1 : tol48.toInt ≤ 2305843009213693952)
    (hmono : ∀ {a b : Int64} {bx}, a ≤ b → BoxOk a bx → BoxOk b bx)
    (initB : Int64)
    (hok : ∀ (b h : Int64) bx, initB ≤ b → Iv48Core.boundaryStepBoxUB48 p48 b h bx = .ok → BoxOk b bx)
    (hraiseHi : ∀ (b h h' : Int64) bx, initB ≤ b → Iv48Core.boundaryStepBoxUB48 p48 b h bx = .raiseHi h' → BoxOk h' bx)
    (hraiseLo : ∀ (b h lo : Int64) b' bx, initB ≤ b → Iv48Core.boundaryStepBoxUB48 p48 b h bx = .raiseLo lo b' → ∀ bo, BoxOk bo b' → BoxOk bo bx)
    (hsplitRed : ∀ (b h : Int64) ax b' bx, initB ≤ b → Iv48Core.boundaryStepBoxUB48 p48 b h bx = .split ax b' → ∀ bo, BoxOk bo b' → BoxOk bo bx)
    (hleaf : ∀ (_ : Int64) bx h', Iv48Core.boundaryLeafHi48 p48 bx = some h' → BoxOk h' bx)
    (hsplitX : ∀ (b : Int64) (bx : Iv48Core.Box3_48), BoxOk b ⟨bx.x.split.1, bx.y, bx.z⟩ → BoxOk b ⟨bx.x.split.2, bx.y, bx.z⟩ → BoxOk b bx)
    (hsplitY : ∀ (b : Int64) (bx : Iv48Core.Box3_48), BoxOk b ⟨bx.x, bx.y.split.1, bx.z⟩ → BoxOk b ⟨bx.x, bx.y.split.2, bx.z⟩ → BoxOk b bx)
    (hsplitZ : ∀ (b : Int64) (bx : Iv48Core.Box3_48), BoxOk b ⟨bx.x, bx.y, bx.z.split.1⟩ → BoxOk b ⟨bx.x, bx.y, bx.z.split.2⟩ → BoxOk b bx) :
    ∀ fuel curBound baseBound items outB,
      initB ≤ curBound → curBound.toInt ≤ 2305843009213693952 →
      Iv48Core.worklist3UB48 p48 tol48 fuel curBound baseBound items = some outB →
      curBound ≤ outB ∧ ∀ pair ∈ items, BoxOk outB pair.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro curBound _ items outB _ _ h; cases items with
    | nil =>
      unfold Iv48Core.worklist3UB48 at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨Int64.le_refl _, fun _ hp => by cases hp⟩
    | cons _ _ => unfold Iv48Core.worklist3UB48 at h; cases h
  | succ f ih =>
    intro curBound baseBound items outB hgeI hcb h; cases items with
    | nil =>
      unfold Iv48Core.worklist3UB48 at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨Int64.le_refl _, fun _ hp => by cases hp⟩
    | cons hd rest =>
      rcases hd with ⟨d, bx⟩
      unfold Iv48Core.worklist3UB48 at h; dsimp only at h
      cases hs : Iv48Core.boundaryStepBoxUB48 p48 curBound (baseBound + Iv48Core.fdivPos64 tol48 2) bx with
      | ok =>
        rw [hs] at h; obtain ⟨hle, hrest⟩ := ih _ _ _ _ hgeI hcb h
        exact ⟨hle, fun pair hp => by
          rcases List.mem_cons.mp hp with rfl | hr
          · exact hmono hle (hok _ _ _ hgeI hs)
          · exact hrest pair hr⟩
      | raiseHi h' =>
        rw [hs] at h; dsimp only at h
        by_cases hlim : max curBound h' ≤ Iv48Core.LIM48
        · rw [ite_eq_left hlim] at h
          have hnb : (max curBound h').toInt ≤ 2305843009213693952 := by
            rw [← nk48_LIM48_toInt]; exact Int64.le_iff_toInt_le.mp hlim
          obtain ⟨hle, hrest⟩ := ih _ _ _ _ (Int64.le_trans hgeI (nk48_int64_le_max_left ..)) hnb h
          exact ⟨Int64.le_trans (nk48_int64_le_max_left ..) hle, fun pair hp => by
            rcases List.mem_cons.mp hp with rfl | hr
            · exact hmono (Int64.le_trans (nk48_int64_le_max_right ..) hle) (hraiseHi _ _ _ _ hgeI hs)
            · exact hrest pair hr⟩
        · rw [ite_eq_right hlim] at h; cases h
      | raiseLo lo b' =>
        rw [hs] at h; dsimp only at h
        by_cases hlim : max (curBound + max (1 : Int64) (Iv48Core.fdivPos64 tol48 4)) (lo + tol48) ≤ Iv48Core.LIM48
        · rw [ite_eq_left hlim] at h
          have hnb : (max (curBound + max (1 : Int64) (Iv48Core.fdivPos64 tol48 4)) (lo + tol48)).toInt ≤ 2305843009213693952 := by
            rw [← nk48_LIM48_toInt]; exact Int64.le_iff_toInt_le.mp hlim
          obtain ⟨hle, hall⟩ := ih _ _ _ _ (Int64.le_trans hgeI (nk48_worklist_nb_ge (lo := lo) htol0 htol1 hcb)) hnb h
          exact ⟨Int64.le_trans (nk48_worklist_nb_ge (lo := lo) htol0 htol1 hcb) hle, fun pair hp => by
            rcases List.mem_cons.mp hp with rfl | hr
            · exact hraiseLo _ _ _ _ _ hgeI hs outB (hall _ (List.mem_cons_self ..))
            · exact hall pair (List.mem_cons_of_mem _ hr)⟩
        · rw [ite_eq_right hlim] at h; cases h
      | split ax b' =>
        rw [hs] at h; dsimp only at h
        set wx := b'.x.hi - b'.x.lo
        set wy := b'.y.hi - b'.y.lo
        set wz := b'.z.hi - b'.z.lo
        by_cases hleafC : (d == 0 || (wx ≤ (1 : Int64) && wy ≤ (1 : Int64) && wz ≤ (1 : Int64))) = true
        · rw [ite_eq_left hleafC] at h
          cases hl : Iv48Core.boundaryLeafHi48 p48 b' with
          | none => rw [hl] at h; cases h
          | some h' =>
            rw [hl] at h; dsimp only at h
            by_cases hle0 : h' ≤ curBound
            · rw [ite_eq_left hle0] at h
              obtain ⟨hle, hrest⟩ := ih _ _ _ _ hgeI hcb h
              exact ⟨hle, fun pair hp => by
                rcases List.mem_cons.mp hp with rfl | hr
                · exact hsplitRed _ _ _ _ _ hgeI hs outB (hmono (Int64.le_trans hle0 hle) (hleaf curBound b' h' hl))
                · exact hrest pair hr⟩
            · rw [ite_eq_right hle0] at h
              cases ht : Iv48Core.tryClampedFeasLo48 p48 curBound 1
                  (Iv48Core.fdivPos64 (b'.x.lo + b'.x.hi) 2)
                  (Iv48Core.fdivPos64 (b'.y.lo + b'.y.hi) 2) b'.z.lo b'.z.hi with
              | some lo =>
                rw [ht] at h; dsimp only at h
                by_cases hlim : max (max curBound h') (lo + tol48) ≤ Iv48Core.LIM48
                · rw [ite_eq_left hlim] at h
                  have hnb : (max (max curBound h') (lo + tol48)).toInt ≤ 2305843009213693952 := by
                    rw [← nk48_LIM48_toInt]; exact Int64.le_iff_toInt_le.mp hlim
                  obtain ⟨hle, hrest⟩ := ih _ _ _ _ (Int64.le_trans hgeI (Int64.le_trans (nk48_int64_le_max_left ..) (nk48_int64_le_max_left ..))) hnb h
                  have hc_le : curBound ≤ outB := Int64.le_trans (nk48_int64_le_max_left ..) (Int64.le_trans (nk48_int64_le_max_left ..) hle)
                  have hh_le : h' ≤ outB := Int64.le_trans (nk48_int64_le_max_right ..) (Int64.le_trans (nk48_int64_le_max_left ..) hle)
                  exact ⟨hc_le, fun pair hp => by
                    rcases List.mem_cons.mp hp with rfl | hr
                    · exact hsplitRed _ _ _ _ _ hgeI hs outB (hmono hh_le (hleaf curBound b' h' hl))
                    · exact hrest pair hr⟩
                · rw [ite_eq_right hlim] at h; cases h
              | none =>
                rw [ht] at h; dsimp only at h
                by_cases hlim : max curBound h' ≤ Iv48Core.LIM48
                · rw [ite_eq_left hlim] at h
                  have hnb : (max curBound h').toInt ≤ 2305843009213693952 := by
                    rw [← nk48_LIM48_toInt]; exact Int64.le_iff_toInt_le.mp hlim
                  obtain ⟨hle, hrest⟩ := ih _ _ _ _ (Int64.le_trans hgeI (nk48_int64_le_max_left ..)) hnb h
                  exact ⟨Int64.le_trans (nk48_int64_le_max_left ..) hle, fun pair hp => by
                    rcases List.mem_cons.mp hp with rfl | hr
                    · exact hsplitRed _ _ _ _ _ hgeI hs outB (hmono (Int64.le_trans (nk48_int64_le_max_right ..) hle) (hleaf curBound b' h' hl))
                    · exact hrest pair hr⟩
                · rw [ite_eq_right hlim] at h; cases h
        · rw [ite_eq_right hleafC] at h
          set chosen :=
            if ax == 0 && wx > (1 : Int64) then 0
            else if ax == 1 && wy > (1 : Int64) then 1
            else if ax == 2 && wz > (1 : Int64) then 2
            else if wx ≥ wy && wx ≥ wz then 0
            else if wy ≥ wz then 1 else 2
          let bpair : Iv48Core.Box3_48 × Iv48Core.Box3_48 :=
            if chosen == 0 then let (x1, x2) := b'.x.split; (⟨x1, b'.y, b'.z⟩, ⟨x2, b'.y, b'.z⟩)
            else if chosen == 1 then let (y1, y2) := b'.y.split; (⟨b'.x, y1, b'.z⟩, ⟨b'.x, y2, b'.z⟩)
            else let (z1, z2) := b'.z.split; (⟨b'.x, b'.y, z1⟩, ⟨b'.x, b'.y, z2⟩)
          obtain ⟨hle, hih⟩ := ih _ _ _ _ hgeI hcb h
          have h1 : BoxOk outB bpair.1 := hih _ (List.mem_cons_self ..)
          have h2 : BoxOk outB bpair.2 := hih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hb' : BoxOk outB b' := by
            by_cases hc0 : (chosen == 0) = true
            · simp only [bpair, hc0, ↓reduceIte] at h1 h2; exact hsplitX outB b' h1 h2
            · by_cases hc1 : (chosen == 1) = true
              · simp only [bpair, hc0, hc1, Bool.false_eq_true, ↓reduceIte] at h1 h2; exact hsplitY outB b' h1 h2
              · simp only [bpair, hc0, hc1, Bool.false_eq_true, ↓reduceIte] at h1 h2; exact hsplitZ outB b' h1 h2
          exact ⟨hle, fun pair hp => by
            rcases List.mem_cons.mp hp with rfl | hr
            · exact hsplitRed _ _ _ _ _ hgeI hs outB hb'
            · exact hih pair (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))⟩

private theorem nk48_expandHi48Aux_sound {chk : Int64 → UInt8} :
    ∀ fuel cur step lo hi,
      Iv48Core.expandHi48Aux chk cur step fuel = some (lo, hi) →
      chk hi = 0 := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ f ih =>
    intro cur step lo hi h
    unfold Iv48Core.expandHi48Aux at h
    by_cases hlim : Iv48Core.LIM48 - step < cur
    · rw [ite_eq_left hlim] at h
      by_cases hc : (chk Iv48Core.LIM48 == 0) = true
      · rw [ite_eq_left hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact beq_iff_eq.mp hc
      · rw [ite_eq_right hc] at h; cases h
    · rw [ite_eq_right hlim] at h; dsimp only at h
      by_cases hc : (chk (cur + step) == 0) = true
      · rw [ite_eq_left hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact beq_iff_eq.mp hc
      · rw [ite_eq_right hc] at h; exact ih _ _ _ _ h

private theorem nk48_bisectBound48Aux_sound {chk : Int64 → UInt8} :
    ∀ fuel lo hi tol out,
      chk hi = 0 →
      Iv48Core.bisectBound48Aux chk lo hi tol fuel = some out →
      chk out = 0 := by
  intro fuel; induction fuel with
  | zero =>
    intro lo hi tol out _ h
    unfold Iv48Core.bisectBound48Aux at h
    by_cases hc : (chk hi == 0) = true
    · rw [ite_eq_left hc] at h; simp only [Option.some.injEq] at h; rw [← h]; exact beq_iff_eq.mp hc
    · rw [ite_eq_right hc] at h; cases h
  | succ f ih =>
    intro lo hi tol out hhi h
    unfold Iv48Core.bisectBound48Aux at h
    by_cases ht : hi - lo ≤ tol
    · rw [ite_eq_left ht] at h; simp only [Option.some.injEq] at h; rw [← h]; exact hhi
    · rw [ite_eq_right ht] at h; dsimp only at h
      by_cases hm : (chk (lo + Iv48Core.fdivPos64 (hi - lo) 2) == 0) = true
      · rw [ite_eq_left hm] at h; exact ih _ _ _ _ (beq_iff_eq.mp hm) h
      · rw [ite_eq_right hm] at h; exact ih _ _ _ _ hhi h

private theorem nk48_expandHiAux_sound {chk : Int → Bool} :
    ∀ fuel cur step lo hi,
      VoronoiK2.expandHiAux chk cur step fuel = some (lo, hi) →
      chk hi = true := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ f ih =>
    intro cur step lo hi h
    unfold VoronoiK2.expandHiAux at h; dsimp only at h
    by_cases hc : chk (cur + step) = true
    · rw [ite_eq_left hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rwa [← h.2]
    · rw [ite_eq_right hc] at h; exact ih _ _ _ _ h

private theorem nk48_bisectBoundAux_sound {chk : Int → Bool} :
    ∀ fuel lo hi tol out,
      chk hi = true →
      VoronoiK2.bisectBoundAux chk lo hi tol fuel = some out →
      chk out = true := by
  intro fuel; induction fuel with
  | zero =>
    intro lo hi tol out _ h
    unfold VoronoiK2.bisectBoundAux at h
    by_cases hc : chk hi = true
    · rw [ite_eq_left hc] at h; simp only [Option.some.injEq] at h; rwa [← h]
    · rw [ite_eq_right hc] at h; cases h
  | succ f ih =>
    intro lo hi tol out hhi h
    unfold VoronoiK2.bisectBoundAux at h
    by_cases ht : hi - lo ≤ tol
    · rw [ite_eq_left ht] at h; simp only [Option.some.injEq] at h; rwa [← h]
    · rw [ite_eq_right ht] at h; dsimp only at h
      by_cases hm : chk (VoronoiK2.fdivPos (lo + hi) 2) = true
      · rw [ite_eq_left hm] at h; exact ih _ _ _ _ hm h
      · rw [ite_eq_right hm] at h; exact ih _ _ _ _ hhi h

private theorem nk48_sum2_toReal {a b : Int64}
    (ha : -2305843009213693952 ≤ a.toInt ∧ a.toInt ≤ 2305843009213693952)
    (hb : 0 ≤ b.toInt ∧ b.toInt ≤ 2305843009213693952) :
    ((a + b).toInt : ℝ) / S48R = (a.toInt : ℝ) / S48R + (b.toInt : ℝ) / S48R := by
  have h := int64_toInt_add (a := a) (b := b) (by omega) (by omega)
  rw [h, Int.cast_add, add_div]

private theorem nk48_sum3_toReal {a b c : Int64}
    (ha : -2305843009213693952 ≤ a.toInt ∧ a.toInt ≤ 2305843009213693952)
    (hb : 0 ≤ b.toInt ∧ b.toInt ≤ 2305843009213693952)
    (hc : 0 ≤ c.toInt ∧ c.toInt ≤ 2305843009213693952) :
    ((a + b + c).toInt : ℝ) / S48R = (a.toInt : ℝ) / S48R + (b.toInt : ℝ) / S48R + (c.toInt : ℝ) / S48R := by
  have h1 := int64_toInt_add (a := a) (b := b) (by omega) (by omega)
  have h2 := int64_toInt_add (a := a + b) (b := c) (by omega) (by omega)
  rw [h2, h1, Int.cast_add, Int.cast_add, add_div, add_div]

private theorem nk48_sum4Le48_sound {a b c d bound : Int64}
    (h : Iv48.sum4Le48 a b c d bound = true) :
    (a.toInt : ℝ) / S48R + (b.toInt : ℝ) / S48R + (c.toInt : ℝ) / S48R + (d.toInt : ℝ) / S48R ≤
      (bound.toInt : ℝ) / S48R := by
  have hL : Iv48Core.LIM48.toInt = 2305843009213693952 := nk48_LIM48_toInt
  have hNL : Iv48Core.NEG_LIM48.toInt = -2305843009213693952 := nk48_NEG_LIM48_toInt
  have h0 : (0 : Int64).toInt = 0 := Int64.toInt_zero
  unfold Iv48.sum4Le48 at h
  dsimp only at h
  have ⟨h, htail⟩ := Bool.and_eq_true_iff.mp h
  have ⟨hs1c', htail⟩ := Bool.and_eq_true_iff.mp htail
  have ⟨hs2d', hle'⟩ := Bool.and_eq_true_iff.mp htail
  have ⟨h, hab'⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h, hd1'⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h, hd0'⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h, hc1'⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h, hc0'⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h, hb1'⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h, hb0'⟩ := Bool.and_eq_true_iff.mp h
  have ⟨ha0', ha1'⟩ := Bool.and_eq_true_iff.mp h
  have ha0 : -2305843009213693952 ≤ a.toInt := hNL ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp ha0')
  have ha1 : a.toInt ≤ 2305843009213693952 := hL ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp ha1')
  have hb0 : 0 ≤ b.toInt := h0 ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hb0')
  have hb1 : b.toInt ≤ 2305843009213693952 := hL ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hb1')
  have hc0 : 0 ≤ c.toInt := h0 ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hc0')
  have hc1 : c.toInt ≤ 2305843009213693952 := hL ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hc1')
  have hd0 : 0 ≤ d.toInt := h0 ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hd0')
  have hd1 : d.toInt ≤ 2305843009213693952 := hL ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hd1')
  have hab := Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hab')
  have hs1c := Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hs1c')
  have hs2d := Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hs2d')
  have hle := Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hle')
  have hLb := int64_toInt_sub (a := Iv48Core.LIM48) (b := b) (by rw [hL]; linarith) (by rw [hL]; linarith)
  have hLc := int64_toInt_sub (a := Iv48Core.LIM48) (b := c) (by rw [hL]; linarith) (by rw [hL]; linarith)
  have hLd := int64_toInt_sub (a := Iv48Core.LIM48) (b := d) (by rw [hL]; linarith) (by rw [hL]; linarith)
  rw [hLb, hL] at hab; rw [hLc, hL] at hs1c; rw [hLd, hL] at hs2d
  have h1 := int64_toInt_add (a := a) (b := b) (by linarith) (by linarith)
  rw [h1] at hs1c
  have h2 := int64_toInt_add (a := a + b) (b := c) (by linarith) (by linarith)
  rw [h2, h1] at hs2d
  have h3 := int64_toInt_add (a := a + b + c) (b := d) (by linarith) (by linarith)
  rw [h3, h2, h1] at hle
  have hR : ((a.toInt + b.toInt + c.toInt + d.toInt : Int) : ℝ) / S48R ≤ (bound.toInt : ℝ) / S48R :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) S48R_pos.le
  push_cast at hR
  rwa [add_div, add_div, add_div] at hR

private theorem nk48_checkedSum4_sound {a b c d s : Int64}
    (h : Iv48.checkedSum4 a b c d = some s) :
    (a.toInt : ℝ) / S48R + (b.toInt : ℝ) / S48R + (c.toInt : ℝ) / S48R + (d.toInt : ℝ) / S48R =
      (s.toInt : ℝ) / S48R := by
  have hL : Iv48Core.LIM48.toInt = 2305843009213693952 := nk48_LIM48_toInt
  have hNL : Iv48Core.NEG_LIM48.toInt = -2305843009213693952 := nk48_NEG_LIM48_toInt
  have h0 : (0 : Int64).toInt = 0 := Int64.toInt_zero
  unfold Iv48.checkedSum4 at h
  by_cases h1 : (Iv48Core.NEG_LIM48 ≤ a && a ≤ Iv48Core.LIM48 &&
      (0 : Int64) ≤ b && b ≤ Iv48Core.LIM48 &&
      (0 : Int64) ≤ c && c ≤ Iv48Core.LIM48 &&
      (0 : Int64) ≤ d && d ≤ Iv48Core.LIM48 &&
      a ≤ Iv48Core.LIM48 - b) = true
  · rw [ite_eq_left h1] at h
    by_cases h2 : a + b ≤ Iv48Core.LIM48 - c
    · rw [ite_eq_left h2] at h
      by_cases h3 : a + b + c ≤ Iv48Core.LIM48 - d
      · rw [ite_eq_left h3] at h; simp only [Option.some.injEq] at h; subst h
        have ⟨h1, hab'⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨h1, hd1'⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨h1, hd0'⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨h1, hc1'⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨h1, hc0'⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨h1, hb1'⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨h1, hb0'⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨ha0', ha1'⟩ := Bool.and_eq_true_iff.mp h1
        have ha0 : -2305843009213693952 ≤ a.toInt := hNL ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp ha0')
        have ha1 : a.toInt ≤ 2305843009213693952 := hL ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp ha1')
        have hb0 : 0 ≤ b.toInt := h0 ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hb0')
        have hb1 : b.toInt ≤ 2305843009213693952 := hL ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hb1')
        have hc0 : 0 ≤ c.toInt := h0 ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hc0')
        have hc1 : c.toInt ≤ 2305843009213693952 := hL ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hc1')
        have hd0 : 0 ≤ d.toInt := h0 ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hd0')
        have hd1 : d.toInt ≤ 2305843009213693952 := hL ▸ Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hd1')
        have hab := Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hab')
        have hs1c := Int64.le_iff_toInt_le.mp h2
        have hs2d := Int64.le_iff_toInt_le.mp h3
        have hLb := int64_toInt_sub (a := Iv48Core.LIM48) (b := b) (by rw [hL]; linarith) (by rw [hL]; linarith)
        have hLc := int64_toInt_sub (a := Iv48Core.LIM48) (b := c) (by rw [hL]; linarith) (by rw [hL]; linarith)
        have hLd := int64_toInt_sub (a := Iv48Core.LIM48) (b := d) (by rw [hL]; linarith) (by rw [hL]; linarith)
        rw [hLb, hL] at hab; rw [hLc, hL] at hs1c; rw [hLd, hL] at hs2d
        have ha1' := int64_toInt_add (a := a) (b := b) (by linarith) (by linarith)
        rw [ha1'] at hs1c
        have ha2' := int64_toInt_add (a := a + b) (b := c) (by linarith) (by linarith)
        rw [ha2', ha1'] at hs2d
        have ha3' := int64_toInt_add (a := a + b + c) (b := d) (by linarith) (by linarith)
        rw [ha3', ha2', ha1']; push_cast; simp only [add_div]
      · rw [ite_eq_right h3] at h; cases h
    · rw [ite_eq_right h2] at h; cases h
  · rw [ite_eq_right h1] at h; cases h

private theorem nk48_mvtRem_bounds {iv g : Iv48Core.Iv48} {a : Int64}
    (ha : iv.lo ≤ a ∧ a ≤ iv.hi) (hv : iv.isValid = true) (hg : g.isValid = true)
    (hnof : Iv48.mvtRem iv g a ≠ Iv48Core.OVERFLOW48) :
    0 ≤ (Iv48.mvtRem iv g a).toInt ∧
    (Iv48.mvtRem iv g a).toInt ≤ 2305843009213693952 := by
  rw [nk48_mvtRem_eq] at hnof ⊢
  rw [nk48_OVERFLOW48_eq] at hnof
  have hv' : (trIv48 iv).isValid = true := by rw [← trIv48_isValid]; exact hv
  have hg' : (trIv48 g).isValid = true := by rw [← trIv48_isValid]; exact hg
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem_sound hv' hg' ha hnof
  exact ⟨hs.1, hs.2.1⟩

private theorem nk48_if_worklist1UB48 {p48 : Iv48Core.BoundaryIv48}
    {negMinPPi48 : Iv48Core.Iv48} {tol48 init diagHi : Int64}
    (h : (if init ≤ Iv48Core.LIM48 then
      Iv48Core.worklist1UB48 p48 negMinPPi48 tol48 1024 init init
        [(32, ⟨⟨0, p48.dMax.hi⟩⟩)] else none) = some diagHi) :
    init.toInt ≤ 2305843009213693952 ∧
    Iv48Core.worklist1UB48 p48 negMinPPi48 tol48 1024 init init
      [(32, ⟨⟨0, p48.dMax.hi⟩⟩)] = some diagHi := by
  by_cases hlim : init ≤ Iv48Core.LIM48
  · rw [ite_eq_left hlim] at h
    exact ⟨by rw [← nk48_LIM48_toInt]; exact Int64.le_iff_toInt_le.mp hlim, h⟩
  · rw [ite_eq_right hlim] at h; cases h

private theorem nk48_evalDiagUpperRaw_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {c2Ok : Bool} {tol48 diagHi : Int64}
    (hpV : BoundaryIv48Valid sp p (Iv48Core.toBoundaryIv48 p c2Ok) c2Ok)
    (htol0 : 0 < tol48.toInt) (htol1 : tol48.toInt ≤ 2305843009213693952)
    (hdiag : Iv48Core.evalDiagUpperRaw (toNKBoundarySpec sp) p
      (Iv48Core.toBoundaryIv48 p c2Ok) tol48 = some diagHi) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    ∀ {s etaI : ℝ}, Q - 1 ≤ s → s ≤ Real.sqrt (Q ^ 2 - 1) → 0 ≤ etaI → etaI ≤ Real.pi →
      boundaryObj sp s s (betaOfS Q s) (betaOfS Q s) 0 etaI ≤ (diagHi.toInt : ℝ) / S48R := by
  set p48 := Iv48Core.toBoundaryIv48 p c2Ok
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hpV.hp_src]; rfl)
  unfold Iv48Core.evalDiagUpperRaw at hdiag; dsimp only [toNKBoundarySpec] at hdiag
  dsimp only
  intro s etaI hs0 hs1 he0 he1
  by_cases hw0 : ((VoronoiK2.ratAdd sp.wi sp.wj).num == 0) = true
  · rw [ite_eq_left hw0] at hdiag
    have h0 := DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64.nk_checkBoundaryDiag_w0_hi hpV.hp_src hw0 hs0 hs1 he0 he1
    dsimp only at h0 hdiag
    set dp1 := VoronoiK2.ratSub sp.p1i sp.p1j
    set dp2 := VoronoiK2.ratSub sp.p2i sp.p2j
    set q := mkRat sp.qNum sp.qDen.toNat
    set s0 := VoronoiK2.ratSub q (mkRat 1 1)
    set v0 := VoronoiK2.FixedIv.add p.negMinPPi (VoronoiK2.FixedIv.ofRat (VoronoiK2.ratAdd (VoronoiK2.ratMul dp1 s0) (VoronoiK2.ratMul dp2 (VoronoiK2.ratMul s0 s0))))
    set v1 := VoronoiK2.FixedIv.add p.negMinPPi (VoronoiK2.FixedIv.add (VoronoiK2.FixedIv.mul (VoronoiK2.FixedIv.ofRat dp1) p.sMax) (VoronoiK2.FixedIv.mul (VoronoiK2.FixedIv.ofRat dp2) (VoronoiK2.FixedIv.sq p.sMax)))
    set hi64 : Int :=
      (if 0 ≤ dp2.num then max v0.hi v1.hi
      else
        let vStarQ := VoronoiK2.ratDiv (VoronoiK2.ratNeg (VoronoiK2.ratMul dp1 dp1)) (VoronoiK2.ratMul (mkRat 4 1) dp2)
        let vStar := VoronoiK2.FixedIv.add p.negMinPPi (VoronoiK2.FixedIv.ofRat vStarQ)
        let g0 := VoronoiK2.ratAdd dp1 (VoronoiK2.ratMul (mkRat 2 1) (VoronoiK2.ratMul dp2 s0))
        if g0.num ≤ 0 then v0.hi
        else
          let g1 := VoronoiK2.FixedIv.add (VoronoiK2.FixedIv.ofRat dp1) (VoronoiK2.FixedIv.mul (VoronoiK2.FixedIv.ofRat (VoronoiK2.ratMul (mkRat 2 1) dp2)) p.sMax)
          if 0 ≤ g1.lo then v1.hi else vStar.hi)
    generalize hh48_eq : VoronoiK2.cdivPos hi64 65536 = h48 at hdiag
    by_cases hbd : (decide ((-2305843009213693952 : Int) ≤ h48) && decide (h48 ≤ (2305843009213693952 : Int))) = true
    · rw [ite_eq_left hbd] at hdiag
      have hdiag' := Option.some.inj hdiag; subst hdiag'
      have ⟨hbd1, hbd2⟩ := Bool.and_eq_true_iff.mp hbd
      have hbd1' := decide_eq_true_eq.mp hbd1
      have hbd2' := decide_eq_true_eq.mp hbd2
      refine h0.trans ?_
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by omega) (by omega),
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S_eq_S48R_mul]
      rw [div_le_div_iff₀ (mul_pos S48R_pos (by norm_num)) S48R_pos]
      have hmul : hi64 ≤ h48 * 65536 := by
        rw [← hh48_eq]; unfold VoronoiK2.cdivPos
        have hd := Int.ediv_mul_le (-hi64) (by norm_num : (65536 : Int) ≠ 0)
        linarith
      have hmulR : (hi64 : ℝ) ≤ (h48 : ℝ) * 65536 := by exact_mod_cast hmul
      nlinarith [S48R_pos]
    · rw [ite_eq_right hbd] at hdiag; cases hdiag
  · rw [ite_eq_right hw0] at hdiag
    set negMinPPi48 := Iv48.ofFixedIv p.negMinPPi
    by_cases hnv : (!negMinPPi48.isValid) = true
    · rw [ite_eq_left hnv] at hdiag; cases hdiag
    · rw [ite_eq_right hnv] at hdiag
      have hnegV : negMinPPi48.isValid = true := by
        by_cases hv : negMinPPi48.isValid = true
        · exact hv
        · exfalso; rw [Bool.eq_false_iff.mpr hv] at hnv; exact hnv rfl
      have hnegC : nk48Encloses negMinPPi48 (-(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi) :=
        nk48_ofFixedIv (by exact hfp.cNegMinPPi)
      have hdp1C := nk48_sub (nk48_encloses_of_contains hpV.cP1i) (nk48_encloses_of_contains hpV.cP1j)
      have hdp2C := nk48_sub (nk48_encloses_of_contains hpV.cP2i) (nk48_encloses_of_contains hpV.cP2j)
      have hwSC := nk48_add (nk48_encloses_of_contains hpV.cWi) (nk48_encloses_of_contains hpV.cWj)
      set diagF : ℝ → ℝ := fun x =>
        -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi +
          ((sp.p1i : ℝ) - (sp.p1j : ℝ)) * sOfX Q x +
          ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q x ^ 2 +
          ((sp.wi : ℝ) + (sp.wj : ℝ)) * (betaOfX Q x - alphaMax Q)
      let BoxOk : Int64 → Iv48Core.Box1_48 → Prop := fun b bx =>
        ∀ x : ℝ, 0 ≤ x → x ≤ xMax Q → nk48Contains bx.x x → diagF x ≤ (b.toInt : ℝ) / S48R
      have hmono : ∀ {a b : Int64} {bx}, a ≤ b → BoxOk a bx → BoxOk b bx :=
        fun hle ha x hx0 hx1 hx => (ha x hx0 hx1 hx).trans (nk48_int64_toReal_le hle)
      have hsplitX : ∀ (b : Int64) bx, BoxOk b ⟨bx.x.split.1⟩ → BoxOk b ⟨bx.x.split.2⟩ → BoxOk b bx :=
        fun b bx h1 h2 x hx0 hx1 hx => (nk48_split_cover hx).elim (h1 x hx0 hx1) (h2 x hx0 hx1)
      have hnat_leaf : ∀ (bx : Iv48Core.Box1_48) (bh : Iv48Core.SBetaIv48),
          Iv48Core.evalSBetaIv48 p48 bx.x = some bh →
          let sCl : Iv48Core.Iv48 := ⟨bh.s.lo, min bh.s.hi p48.sMax.hi⟩
          let nat := Iv48.add
            (Iv48.add negMinPPi48
              (Iv48.quadRange (Iv48.sub p48.p2i p48.p2j)
                (Iv48.sub p48.p1i p48.p1j) sCl))
            (Iv48.mul (Iv48.add p48.wi p48.wj)
              (Iv48.sub bh.beta p48.alpha))
          nat.isValid = true → BoxOk nat.hi bx := by
        intro bx bh hev sCl nat hnatV x hx0 hx1 hx
        have hS := nk48_evalSBetaIv48_sound hpV hev
        have hxc := hS.2.2.2.2.2.2.2.2 hx
        have hs_le_max : sOfX Q x ≤ Real.sqrt (Q ^ 2 - 1) := by
          have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by unfold xMax; exact Real.arccos_le_pi _) hx1
          have hQpos : 0 < Q := by linarith [hpV.hQ]
          have hcos_lb : -1 ≤ 1 / Q := by linarith [div_pos one_pos hQpos]
          have hcos_ub : 1 / Q ≤ 1 := (div_le_one hQpos).mpr hpV.hQ.le
          rw [show xMax Q = Real.arccos (1 / Q) from rfl, Real.cos_arccos hcos_lb hcos_ub] at hcos
          have hsq := sOfX_sq (x := x) hpV.hQ
          refine Real.le_sqrt_of_sq_le ?_
          rw [hsq]; nlinarith [hpV.hQ, show (1 : ℝ) / Q * Q = 1 by field_simp [hQpos.ne']]
        have hsClE : nk48Encloses sCl (sOfX Q x) := nk48_encloses_of_contains
          ⟨(nk48_contains_of_valid hxc.1 hS.2.2.2.2.1).1, by
            dsimp only [sCl, trIv48]; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg S48R_pos.le]
            exact le_min (nk48_contains_of_valid hxc.1 hS.2.2.2.2.1).2 (hs_le_max.trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cSMax) hpV.vSMax).2)⟩
        have hqC := nk48_quadRange hdp2C hdp1C hsClE
        have hnatC := nk48_add (nk48_add hnegC hqC) (nk48_mul hwSC (nk48_sub hxc.2.1 (nk48_encloses_of_contains hpV.cAlpha)))
        have hbd := (nk48_contains_of_valid hnatC hnatV).2
        dsimp only [diagF, Q, nat, trIv48] at hbd ⊢; linarith
      have hmvt_pt : ∀ (bx : Iv48Core.Box1_48) (bh : Iv48Core.SBetaIv48)
          (gx : Iv48Core.Iv48) (ax : Int64) (pt : Iv48Core.SBetaPt48)
          (va : Iv48Core.Iv48),
          Iv48Core.evalSBetaIv48 p48 bx.x = some bh →
          gx.isValid = true →
          (∀ u : ℝ, nk48Contains bx.x u →
            nk48Encloses gx ((((sp.p1i : ℝ) - (sp.p1j : ℝ)) + 2 * ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q u) * (Q * Real.sin u / sOfX Q u) +
              ((sp.wi : ℝ) + (sp.wj : ℝ)) * ((Q * Real.cos u - 1) / sOfX Q u ^ 2))) →
          ax = Iv48.mvtAnchor bx.x gx →
          Iv48.mvtRem bx.x gx ax ≠ Iv48Core.OVERFLOW48 →
          Iv48Core.evalSBetaPt48 p48 ax = some pt →
          va.isValid = true →
          nk48Encloses va (diagF ((ax.toInt : ℝ) / S48R)) →
          BoxOk (va.hi + Iv48.mvtRem bx.x gx ax) bx := by
        intro bx bh gx ax pt va hev hgxV hgxC hax_eq hnof _ hvaV hvaC x _ _ hx
        have hS := nk48_evalSBetaIv48_sound hpV hev
        have haxM := nk48_mvtAnchor_mem (g := gx) hS.2.2.1; rw [← hax_eq] at haxM
        have hva_hi := (nk48_contains_of_valid hvaC hvaV).2
        have hrx_bd := nk48_mvtRem_bound haxM hS.2.2.2.1 hgxV hnof
        have hrx_lim := nk48_mvtRem_bounds haxM hS.2.2.2.1 hgxV hnof
        let diagF' : ℝ → ℝ := fun u =>
          (((sp.p1i : ℝ) - (sp.p1j : ℝ)) + 2 * ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q u) * (Q * Real.sin u / sOfX Q u) +
            ((sp.wi : ℝ) + (sp.wj : ℝ)) * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)
        have hcont : ContinuousOn diagF (Set.Icc ((bx.x.lo.toInt : ℝ) / S48R) ((bx.x.hi.toInt : ℝ) / S48R)) := by
          have hs := DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64.bnd_cont_sOfX (Q := Q)
          have hb := DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64.bnd_cont_betaOfX hpV.hQ
          exact ((((continuous_const.add (continuous_const.mul hs)).add (continuous_const.mul (hs.pow 2))).add (continuous_const.mul (hb.sub continuous_const)))).continuousOn
        have hderiv : ∀ u ∈ Set.Ioo ((bx.x.lo.toInt : ℝ) / S48R) ((bx.x.hi.toInt : ℝ) / S48R), HasDerivAt diagF (diagF' u) u := by
          intro u _
          have hs := hasDerivAt_sOfX (x := u) hpV.hQ
          have hb := hasDerivAt_betaOfX (x := u) hpV.hQ
          have hd1 := ((hasDerivAt_const u (-(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi)).add (hs.const_mul ((sp.p1i : ℝ) - (sp.p1j : ℝ)))).add
            ((hs.pow 2).const_mul ((sp.p2i : ℝ) - (sp.p2j : ℝ)))
          have hd2 := (hb.sub_const (alphaMax Q)).const_mul ((sp.wi : ℝ) + (sp.wj : ℝ))
          convert hd1.add hd2 using 1; dsimp only [diagF']; ring
        have hbd_g : ∀ u ∈ Set.Ioo ((bx.x.lo.toInt : ℝ) / S48R) ((bx.x.hi.toInt : ℝ) / S48R),
            (gx.lo.toInt : ℝ) / S48R ≤ diagF' u ∧ diagF' u ≤ (gx.hi.toInt : ℝ) / S48R :=
          fun u hu => nk48_contains_of_valid (hgxC u ⟨hu.1.le, hu.2.le⟩) hgxV
        dsimp only [nk48Contains, trIv48] at hx
        have hmvt := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d_Ioo
          (div_le_div_of_nonneg_right (Int.cast_le.mpr (Int64.le_iff_toInt_le.mp haxM.1)) S48R_pos.le)
          (div_le_div_of_nonneg_right (Int.cast_le.mpr (Int64.le_iff_toInt_le.mp haxM.2)) S48R_pos.le)
          hx.1 hx.2 hcont hderiv hbd_g
        have hvaB := nk48_isValid_bounds hvaV
        rw [nk48_sum2_toReal ⟨hvaB.1.trans hvaB.2.1, hvaB.2.2⟩ hrx_lim]
        have hS48_eq : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R = S48R := rfl
        rw [hS48_eq] at hmvt hva_hi
        dsimp only [diagF, trIv48] at hva_hi ⊢
        linarith only [hmvt, hva_hi, hrx_bd]
      have hgx_enc : ∀ (bx : Iv48Core.Box1_48) (bh : Iv48Core.SBetaIv48),
          Iv48Core.evalSBetaIv48 p48 bx.x = some bh →
          ∀ u : ℝ, nk48Contains bx.x u →
            nk48Encloses
              (Iv48.add
                (Iv48.mul
                  (Iv48.add (p48.p1i.sub p48.p1j)
                    (Iv48.mul (p48.p2i.sub p48.p2j).scale2 bh.s)) bh.dsdx)
                (Iv48.mul (p48.wi.add p48.wj) bh.dbdx))
              ((((sp.p1i : ℝ) - (sp.p1j : ℝ)) + 2 * ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q u) * (Q * Real.sin u / sOfX Q u) +
                ((sp.wi : ℝ) + (sp.wj : ℝ)) * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)) := by
        intro bx bh hev u hu
        have huc := (nk48_evalSBetaIv48_sound hpV hev).2.2.2.2.2.2.2.2 hu
        exact nk48_add (nk48_mul (nk48_add hdp1C (nk48_mul (nk48_scale2 hdp2C) huc.1)) huc.2.2.1) (nk48_mul hwSC huc.2.2.2)
      have hva_enc : ∀ (bx : Iv48Core.Box1_48) (bh : Iv48Core.SBetaIv48)
          (ax : Int64) (pt : Iv48Core.SBetaPt48),
          Iv48Core.evalSBetaIv48 p48 bx.x = some bh →
          bx.x.lo ≤ ax ∧ ax ≤ bx.x.hi →
          Iv48Core.evalSBetaPt48 p48 ax = some pt →
          nk48Encloses
            (Iv48.add
              (Iv48.add negMinPPi48
                (Iv48.add (Iv48.mul (p48.p2i.sub p48.p2j) pt.s.sq)
                  (Iv48.mul (p48.p1i.sub p48.p1j) pt.s)))
              (Iv48.mul (p48.wi.add p48.wj) (pt.beta.sub p48.alpha)))
            (diagF ((ax.toInt : ℝ) / S48R)) := by
        intro bx bh ax pt hev haxM hep
        have hS := nk48_evalSBetaIv48_sound hpV hev
        have hpt := nk48_evalSBetaPt48_sound hpV (hS.1.trans (Int64.le_iff_toInt_le.mp haxM.1))
          ((Int64.le_iff_toInt_le.mp haxM.2).trans hS.2.1) hep
        exact nk48_encloses_of_eq
          (nk48_add (nk48_add hnegC (nk48_add (nk48_mul hdp2C (nk48_sq hpt.2.2.1)) (nk48_mul hdp1C hpt.2.2.1)))
            (nk48_mul hwSC (nk48_sub hpt.2.2.2.1 (nk48_encloses_of_contains hpV.cAlpha))))
          (by dsimp only [diagF, Q]; ring)
      have hstep_ok : ∀ (b h : Int64) bx,
          Iv48Core.boundaryDiagStepUB48 p48 negMinPPi48 b h bx = .ok → BoxOk b bx := by
        intro b h bx hs
        unfold Iv48Core.boundaryDiagStepUB48 at hs
        by_cases h0 : bx.x.hi < bx.x.lo
        · intro x _ _ hx; exfalso
          have := (div_le_div_iff_of_pos_right S48R_pos).mp (hx.1.trans hx.2)
          exact not_le.mpr (Int64.lt_iff_toInt_lt.mp h0) (by exact_mod_cast this)
        · rw [ite_eq_right h0] at hs
          cases hev : Iv48Core.evalSBetaIv48 p48 bx.x with
          | none => rw [hev] at hs; cases hs
          | some bh =>
            rw [hev] at hs; dsimp only at hs
            let dp1 := Iv48.sub p48.p1i p48.p1j
            let dp2 := Iv48.sub p48.p2i p48.p2j
            let wSum := Iv48.add p48.wi p48.wj
            let sCl : Iv48Core.Iv48 := ⟨bh.s.lo, min bh.s.hi p48.sMax.hi⟩
            let nat := Iv48.add (Iv48.add negMinPPi48 (Iv48.quadRange dp2 dp1 sCl)) (Iv48.mul wSum (Iv48.sub bh.beta p48.alpha))
            by_cases h1 : (!nat.isValid) = true
            · rw [ite_eq_left h1] at hs; cases hs
            · rw [ite_eq_right h1] at hs
              have hnatV : nat.isValid = true := by
                by_cases hv : nat.isValid = true; · exact hv
                · exfalso; rw [Bool.eq_false_iff.mpr hv] at h1; exact h1 rfl
              by_cases h2 : nat.hi ≤ b
              · exact hmono h2 (hnat_leaf bx bh hev hnatV)
              · rw [ite_eq_right h2] at hs
                let gS := Iv48.add dp1 (Iv48.mul (Iv48.scale2 dp2) bh.s)
                let gx := Iv48.add (Iv48.mul gS bh.dsdx) (Iv48.mul wSum bh.dbdx)
                by_cases h3 : (!gx.isValid) = true
                · rw [ite_eq_left h3] at hs; cases hs
                · rw [ite_eq_right h3] at hs
                  have hgxV : gx.isValid = true := by
                    by_cases hv : gx.isValid = true; · exact hv
                    · exfalso; rw [Bool.eq_false_iff.mpr hv] at h3; exact h3 rfl
                  let ax := Iv48.mvtAnchor bx.x gx
                  cases hp : Iv48Core.evalSBetaPt48 p48 ax with
                  | none => rw [hp] at hs; cases hs
                  | some pt =>
                    rw [hp] at hs; dsimp only at hs
                    generalize hrx_g : Iv48.mvtRem bx.x gx ax = rx at hs
                    generalize hva_g : (Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq pt.s)) (Iv48.mul dp1 pt.s))) (Iv48.mul wSum (Iv48.sub pt.beta p48.alpha))) = va at hs
                    by_cases h4 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ b)) = true
                    · have ⟨h41, hle'⟩ := Bool.and_eq_true_iff.mp h4
                      have ⟨hnof', hvaV⟩ := Bool.and_eq_true_iff.mp h41
                      have hS0 := nk48_evalSBetaIv48_sound hpV hev
                      have haxM := nk48_mvtAnchor_mem (g := gx) hS0.2.2.1
                      have hnof := bne_iff_ne.mp hnof'; rw [← hrx_g] at hnof hle'
                      exact hmono (decide_eq_true_eq.mp hle')
                        (hmvt_pt bx bh gx ax pt va hev hgxV (hgx_enc bx bh hev) rfl hnof hp hvaV (hva_g ▸ hva_enc bx bh ax pt hev haxM hp))
                    · rw [ite_eq_right h4] at hs
                      by_cases h5 : (decide ((0 : Int64) ≤ ax) && decide (ax ≤ p48.dMax.lo) && va.isValid && decide (b + (2 : Int64) < va.lo)) = true
                      · rw [ite_eq_left h5] at hs; cases hs
                      · rw [ite_eq_right h5] at hs
                        by_cases h6 : (decide ((0 : Int64) ≤ ax) && decide (ax ≤ p48.dMax.hi) && va.isValid && decide (b + (2 : Int64) < va.lo)) = true
                        · rw [ite_eq_left h6] at hs
                          cases hf : Iv48Core.evalSBetaPt48 p48 (min ax p48.dMax.lo) with
                          | none => rw [hf] at hs; cases hs
                          | some pf =>
                            rw [hf] at hs; dsimp only at hs
                            generalize (Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq pf.s)) (Iv48.mul dp1 pf.s))) (Iv48.mul wSum (Iv48.sub pf.beta p48.alpha))) = vf at hs
                            by_cases h7 : (vf.isValid && decide (b + (2 : Int64) < vf.lo)) = true
                            · rw [ite_eq_left h7] at hs; cases hs
                            · rw [ite_eq_right h7] at hs
                              by_cases h8 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ h)) = true <;>
                                [rw [ite_eq_left h8] at hs; rw [ite_eq_right h8] at hs] <;> cases hs
                        · rw [ite_eq_right h6] at hs
                          by_cases h8 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ h)) = true <;>
                            [rw [ite_eq_left h8] at hs; rw [ite_eq_right h8] at hs] <;> cases hs
      have hstep_hi : ∀ (b h h' : Int64) bx,
          Iv48Core.boundaryDiagStepUB48 p48 negMinPPi48 b h bx = .raiseHi h' → BoxOk h' bx := by
        intro b h h' bx hs
        unfold Iv48Core.boundaryDiagStepUB48 at hs
        by_cases h0 : bx.x.hi < bx.x.lo
        · rw [ite_eq_left h0] at hs; cases hs
        · rw [ite_eq_right h0] at hs
          cases hev : Iv48Core.evalSBetaIv48 p48 bx.x with
          | none => rw [hev] at hs; cases hs
          | some bh =>
            rw [hev] at hs; dsimp only at hs
            let dp1 := Iv48.sub p48.p1i p48.p1j
            let dp2 := Iv48.sub p48.p2i p48.p2j
            let wSum := Iv48.add p48.wi p48.wj
            let sCl : Iv48Core.Iv48 := ⟨bh.s.lo, min bh.s.hi p48.sMax.hi⟩
            let nat := Iv48.add (Iv48.add negMinPPi48 (Iv48.quadRange dp2 dp1 sCl)) (Iv48.mul wSum (Iv48.sub bh.beta p48.alpha))
            by_cases h1 : (!nat.isValid) = true
            · rw [ite_eq_left h1] at hs; cases hs
            · rw [ite_eq_right h1] at hs
              by_cases h2 : nat.hi ≤ b
              · rw [ite_eq_left h2] at hs; cases hs
              · rw [ite_eq_right h2] at hs
                let gS := Iv48.add dp1 (Iv48.mul (Iv48.scale2 dp2) bh.s)
                let gx := Iv48.add (Iv48.mul gS bh.dsdx) (Iv48.mul wSum bh.dbdx)
                by_cases h3 : (!gx.isValid) = true
                · rw [ite_eq_left h3] at hs; cases hs
                · rw [ite_eq_right h3] at hs
                  have hgxV : gx.isValid = true := by
                    by_cases hv : gx.isValid = true; · exact hv
                    · exfalso; rw [Bool.eq_false_iff.mpr hv] at h3; exact h3 rfl
                  let ax := Iv48.mvtAnchor bx.x gx
                  cases hp : Iv48Core.evalSBetaPt48 p48 ax with
                  | none => rw [hp] at hs; cases hs
                  | some pt =>
                    rw [hp] at hs; dsimp only at hs
                    generalize hrx_g : Iv48.mvtRem bx.x gx ax = rx at hs
                    generalize hva_g : (Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq pt.s)) (Iv48.mul dp1 pt.s))) (Iv48.mul wSum (Iv48.sub pt.beta p48.alpha))) = va at hs
                    by_cases h4 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ b)) = true
                    · rw [ite_eq_left h4] at hs; cases hs
                    · rw [ite_eq_right h4] at hs
                      by_cases h5 : (decide ((0 : Int64) ≤ ax) && decide (ax ≤ p48.dMax.lo) && va.isValid && decide (b + (2 : Int64) < va.lo)) = true
                      · rw [ite_eq_left h5] at hs; cases hs
                      · rw [ite_eq_right h5] at hs
                        by_cases h6 : (decide ((0 : Int64) ≤ ax) && decide (ax ≤ p48.dMax.hi) && va.isValid && decide (b + (2 : Int64) < va.lo)) = true
                        · rw [ite_eq_left h6] at hs
                          cases hf : Iv48Core.evalSBetaPt48 p48 (min ax p48.dMax.lo) with
                          | none => rw [hf] at hs; cases hs
                          | some pf =>
                            rw [hf] at hs; dsimp only at hs
                            generalize (Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq pf.s)) (Iv48.mul dp1 pf.s))) (Iv48.mul wSum (Iv48.sub pf.beta p48.alpha))) = vf at hs
                            by_cases h7 : (vf.isValid && decide (b + (2 : Int64) < vf.lo)) = true
                            · rw [ite_eq_left h7] at hs; cases hs
                            · rw [ite_eq_right h7] at hs
                              by_cases h8 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ h)) = true
                              · rw [ite_eq_left h8] at hs; injection hs with hh; subst hh
                                have ⟨h81, _⟩ := Bool.and_eq_true_iff.mp h8
                                have ⟨hnof', hvaV⟩ := Bool.and_eq_true_iff.mp h81
                                have hS0 := nk48_evalSBetaIv48_sound hpV hev
                                have haxM := nk48_mvtAnchor_mem (g := gx) hS0.2.2.1
                                have hnof := bne_iff_ne.mp hnof'; rw [← hrx_g] at hnof ⊢
                                exact hmvt_pt bx bh gx ax pt va hev hgxV (hgx_enc bx bh hev) rfl hnof hp hvaV (hva_g ▸ hva_enc bx bh ax pt hev haxM hp)
                              · rw [ite_eq_right h8] at hs; cases hs
                        · rw [ite_eq_right h6] at hs
                          by_cases h8 : (rx != Iv48Core.OVERFLOW48 && va.isValid && decide (va.hi + rx ≤ h)) = true
                          · rw [ite_eq_left h8] at hs; injection hs with hh; subst hh
                            have ⟨h81, _⟩ := Bool.and_eq_true_iff.mp h8
                            have ⟨hnof', hvaV⟩ := Bool.and_eq_true_iff.mp h81
                            have hS0 := nk48_evalSBetaIv48_sound hpV hev
                            have haxM := nk48_mvtAnchor_mem (g := gx) hS0.2.2.1
                            have hnof := bne_iff_ne.mp hnof'; rw [← hrx_g] at hnof ⊢
                            exact hmvt_pt bx bh gx ax pt va hev hgxV (hgx_enc bx bh hev) rfl hnof hp hvaV (hva_g ▸ hva_enc bx bh ax pt hev haxM hp)
                          · rw [ite_eq_right h8] at hs; cases hs
      have hfin : ∀ init : Int64,
          (if init ≤ Iv48Core.LIM48 then
            Iv48Core.worklist1UB48 p48 negMinPPi48 tol48 1024 init init
              [(32, ⟨⟨0, p48.dMax.hi⟩⟩)] else none) = some diagHi →
          boundaryObj sp s s (betaOfS Q s) (betaOfS Q s) 0 etaI ≤ (diagHi.toInt : ℝ) / S48R := by
        intro init hi
        obtain ⟨hinit_le, hwl_eq⟩ := nk48_if_worklist1UB48 hi
        have hwl := nk48_worklist1UB48_sound (p48 := p48) (negMinPPi48 := negMinPPi48) (BoxOk := BoxOk)
          htol0 htol1 hmono hstep_ok hstep_hi hsplitX
          (fun _ bx bh hev hnv => hnat_leaf bx bh hev hnv)
          1024 init init [(32, ⟨⟨0, p48.dMax.hi⟩⟩)] diagHi hinit_le hwl_eq
        obtain ⟨x, hxI, hs_eq, hb_eq⟩ := exists_x_of_s hpV.hQ hs0 hs1
        have hbx : nk48Contains ⟨0, p48.dMax.hi⟩ x :=
          ⟨by change ((0 : Int64).toInt : ℝ) / S48R ≤ x; simp [hxI.1], hxI.2.trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cDMax) hpV.vDMax).2⟩
        have hdiag_le := hwl.2 (32, ⟨⟨0, p48.dMax.hi⟩⟩) (List.mem_cons_self ..) x hxI.1 hxI.2 hbx
        have hup := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.boundary_diag_upper sp (s := s) (b := betaOfS Q s) he0 he1
        dsimp only [Q, diagF] at hup hdiag_le ⊢; rw [hs_eq, hb_eq] at hdiag_le; exact hup.trans hdiag_le
      exact hfin _ hdiag

private theorem nk48_boundaryLeafHi48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {c2Ok : Bool} {bx : Iv48Core.Box3_48} {h' : Int64}
    (hpV : BoundaryIv48Valid sp p (Iv48Core.toBoundaryIv48 p c2Ok) c2Ok)
    (hU : AtScaleU30 sp) (hzV : bx.z.isValid = true)
    (hl : Iv48Core.boundaryLeafHi48 (Iv48Core.toBoundaryIv48 p c2Ok) bx = some h') :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    ∀ {xi xj d : ℝ}, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d →
      nk48Contains bx.x xi → nk48Contains bx.y xj → nk48Contains bx.z d →
      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d
        (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (h'.toInt : ℝ) / S48R := by
  set p48 := Iv48Core.toBoundaryIv48 p c2Ok
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  dsimp only
  intro xi xj d hdom hxi hxj hz
  rcases hdom with ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, henf, _, hlmax, hr2p⟩
  have hsi_pos := sOfX_pos (x := xi) hpV.hQ
  have hsj_pos := sOfX_pos (x := xj) hpV.hQ
  have hbx : nk48Contains ⟨bx.x.lo, min bx.x.hi p48.dMax.hi⟩ xi :=
    ⟨hxi.1, by dsimp only [trIv48]; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg S48R_pos.le]; exact le_min hxi.2 (hxi1.trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cDMax) hpV.vDMax).2)⟩
  have hby : nk48Contains ⟨bx.y.lo, min bx.y.hi p48.dMax.hi⟩ xj :=
    ⟨hxj.1, by dsimp only [trIv48]; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg S48R_pos.le]; exact le_min hxj.2 (hxj1.trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cDMax) hpV.vDMax).2)⟩
  unfold Iv48Core.boundaryLeafHi48 at hl; dsimp only at hl
  cases hbi : Iv48Core.evalSBetaIv48 p48 ⟨bx.x.lo, min bx.x.hi p48.dMax.hi⟩ with
  | none => rw [hbi] at hl; cases hl
  | some bi =>
    cases hbj : Iv48Core.evalSBetaIv48 p48 ⟨bx.y.lo, min bx.y.hi p48.dMax.hi⟩ with
    | none => rw [hbi, hbj] at hl; cases hl
    | some bj =>
      rw [hbi, hbj] at hl; dsimp only at hl
      have hSi := nk48_evalSBetaIv48_sound hpV hbi
      have hSj := nk48_evalSBetaIv48_sound hpV hbj
      have hBsi := nk48_evalSBetaIv48_s_bounds hpV hU hbi
      have hBsj := nk48_evalSBetaIv48_s_bounds hpV hU hbj
      have hci := hSi.2.2.2.2.2.2.2.2 hbx
      have hcj := hSj.2.2.2.2.2.2.2.2 hby
      have hsd := nk48_sin (nk48_encloses_of_contains hz)
      have hsd2sq := nk48_sq (nk48_sin (nk48_half (nk48_encloses_of_contains hz)))
      have hds := nk48_sub hci.1 hcj.1
      have hr2E : nk48Encloses (Iv48.add (Iv48.sq (Iv48.sub bi.s bj.s)) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq (Iv48.sin (Iv48.half bx.z)))))) (chordSq (sOfX Q xi) (sOfX Q xj) d) :=
        nk48_encloses_of_eq (nk48_add (nk48_sq hds) (nk48_scale4 (nk48_mul (nk48_mul hci.1 hcj.1) hsd2sq))) (by unfold chordSq; ring)
      split at hl; · cases hl
      rename_i hr2V
      have hr2V' : (Iv48.add (Iv48.sq (Iv48.sub bi.s bj.s)) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq (Iv48.sin (Iv48.half bx.z)))))).isValid = true := by
        cases hv : (Iv48.add (Iv48.sq (Iv48.sub bi.s bj.s)) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq (Iv48.sin (Iv48.half bx.z)))))).isValid <;> simp_all
      by_cases hlm_lt : p48.lMaxSq.hi < (Iv48.add (Iv48.sq (Iv48.sub bi.s bj.s)) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq (Iv48.sin (Iv48.half bx.z)))))).lo
      · exfalso
        have h1 : (sp.lMaxSq : ℝ) ≤ (p48.lMaxSq.hi.toInt : ℝ) / S48R :=
          (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cLMaxSq) hpV.vLMaxSq).2
        have h2 : ((Iv48.add (Iv48.sq (Iv48.sub bi.s bj.s)) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq (Iv48.sin (Iv48.half bx.z)))))).lo.toInt : ℝ) / S48R ≤ chordSq (sOfX Q xi) (sOfX Q xj) d :=
          (nk48_contains_of_valid hr2E hr2V').1
        have h3 : (p48.lMaxSq.hi.toInt : ℝ) / S48R < ((Iv48.add (Iv48.sq (Iv48.sub bi.s bj.s)) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq (Iv48.sin (Iv48.half bx.z)))))).lo.toInt : ℝ) / S48R :=
          div_lt_div_of_pos_right (by exact_mod_cast Int64.lt_iff_toInt_lt.mp hlm_lt) S48R_pos
        linarith
      · rw [ite_eq_right hlm_lt] at hl
        have hr2clE := nk48_clamp (lo := (0 : Int64)) (hi := p48.lMaxSq.hi) hr2E
          (by rw [Int64.toInt_zero, Int.cast_zero, zero_div]; exact hr2p.le)
          (hlmax.trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cLMaxSq) hpV.vLMaxSq).2)
        cases hsq : Iv48.sqrt (Iv48.quarter _) with
        | none => rw [hsq] at hl; cases hl
        | some ell =>
          rw [hsq] at hl; dsimp only at hl
          have hellE := (nk48_sqrt (nk48_quarter hr2clE) hsq).1
          have hellV := nk48_sqrt_isValid hsq
          have hdxi : nk48Encloses (Iv48.add (Iv48.sub bi.s bj.s) (Iv48.scale2 (Iv48.mul bj.s (Iv48.sq (Iv48.sin (Iv48.half bx.z)))))) (dxI (sOfX Q xi) (sOfX Q xj) d) :=
            nk48_encloses_of_eq (nk48_add hds (nk48_scale2 (nk48_mul hcj.1 hsd2sq))) (by unfold dxI; ring)
          have hdxj : nk48Encloses (Iv48.add (Iv48.neg (Iv48.sub bi.s bj.s)) (Iv48.scale2 (Iv48.mul bi.s (Iv48.sq (Iv48.sin (Iv48.half bx.z)))))) (dxJ (sOfX Q xi) (sOfX Q xj) d) :=
            nk48_encloses_of_eq (nk48_add (nk48_neg hds) (nk48_scale2 (nk48_mul hci.1 hsd2sq))) (by unfold dxJ; ring)
          have hdyi := nk48_mul hcj.1 hsd
          have hdyj := nk48_mul hci.1 hsd
          have hbrS := DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64.evalEtaBranch48_sound hsi_pos.le hsj_pos.le hd0 hd1 hdxi hdxj hdyi hdyj hr2E
          dsimp only at hbrS
          generalize hbr_eq : Iv48Core.evalEtaBranch48
            (Iv48.add (Iv48.sub bi.s bj.s) (Iv48.scale2 (Iv48.mul bj.s (Iv48.sq (Iv48.sin (Iv48.half bx.z))))))
            (Iv48.add (Iv48.neg (Iv48.sub bi.s bj.s)) (Iv48.scale2 (Iv48.mul bi.s (Iv48.sq (Iv48.sin (Iv48.half bx.z))))))
            (Iv48.mul bj.s (Iv48.sin bx.z))
            (Iv48.mul bi.s (Iv48.sin bx.z))
            (Iv48.add (Iv48.sq (Iv48.sub bi.s bj.s)) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq (Iv48.sin (Iv48.half bx.z)))))) = brRes at hl hbrS
          generalize hea_eq : (if (brRes.1 == 0) = true then (Iv48Core.diagEtaClamp48 p48 ⟨bx.x.lo, min bx.x.hi p48.dMax.hi⟩ ⟨bx.y.lo, min bx.y.hi p48.dMax.hi⟩ (min bi.s.lo bj.s.lo) bx.z.hi).getD brRes.2 else brRes.2) = ea at hl
          have heta : if brRes.1 = 2 then nk48Encloses ea (Real.pi - d - geomEtaI (sOfX Q xi) (sOfX Q xj) d)
              else nk48Encloses ea (geomEtaI (sOfX Q xi) (sOfX Q xj) d) := by
            by_cases hb0 : (brRes.1 == 0) = true
            · have hne : brRes.1 ≠ 2 := by rw [beq_iff_eq.mp hb0]; decide
              rw [ite_eq_right hne, ← hea_eq, ite_eq_left hb0]
              cases hcl : Iv48Core.diagEtaClamp48 p48 ⟨bx.x.lo, min bx.x.hi p48.dMax.hi⟩ ⟨bx.y.lo, min bx.y.hi p48.dMax.hi⟩ (min bi.s.lo bj.s.lo) bx.z.hi with
              | some cl =>
                rw [Option.getD_some]
                have hsm_le : ((min bi.s.lo bj.s.lo).toInt : ℝ) / S48R ≤ min (sOfX Q xi) (sOfX Q xj) := by
                  rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg S48R_pos.le]
                  exact min_le_min (nk48_contains_of_valid hci.1 hSi.2.2.2.2.1).1 (nk48_contains_of_valid hcj.1 hSj.2.2.2.2.1).1
                exact nk48_diagEtaClamp48_sound hpV hcl hbx hby hd0 hz.2 (hsm_le.trans (min_le_right _ _)) henf hr2p
              | none =>
                rw [Option.getD_none]; exact (hbrS.2.2 hne).1 hr2p
            · rw [← hea_eq, ite_eq_right hb0]
              by_cases hb2 : brRes.1 = 2
              · rw [ite_eq_left hb2]; exact hbrS.2.1 hb2
              · rw [ite_eq_right hb2]; exact (hbrS.2.2 hb2).1 hr2p
          exact nk48_boundaryNatHi48_sound hpV hsi_pos.le hsj_pos.le hd0 hd1 hci.1 hcj.1 hci.2.1 hcj.2.1 hz hzV hr2clE hellE hellV heta hl

/-! ### Part B2: `boundaryStepBox48`, `boundaryStepBoxUB48`, Online Solvers & Public Exports -/

section BoundaryPartB2

private lemma nk48_bool_true_of_not {b : Bool} (h : (!b) ≠ true) : b = true := by
  cases b with
  | true => rfl
  | false => exact absurd rfl h

private lemma nk48_isValid_split {a : Iv48Core.Iv48} (hv : a.isValid = true) :
    a.split.1.isValid = true ∧ a.split.2.isValid = true := by
  have hb := nk48_isValid_bounds hv
  have hsum : (a.lo + a.hi).toInt = a.lo.toInt + a.hi.toInt :=
    int64_toInt_add (by omega) (by omega)
  have hf := fdivPos64_spec (a := a.lo + a.hi) (d := 2) (by rw [hsum]; omega) (by decide)
  change (a.midpoint).toInt * 2 ≤ (a.lo + a.hi).toInt ∧ (a.lo + a.hi).toInt < (a.midpoint.toInt + 1) * 2 ∧ _ at hf
  have hlo : a.lo.toInt ≤ a.midpoint.toInt := by rw [hsum] at hf; omega
  have hhi : a.midpoint.toInt ≤ a.hi.toInt := by rw [hsum] at hf; omega
  exact ⟨nk48_isValid_mk hb.1 hlo (hhi.trans hb.2.2), nk48_isValid_mk (hb.1.trans hlo) hhi hb.2.2⟩

private lemma nk48_inv_pos_lo {a r : Iv48Core.Iv48} (h : Iv48.inv a = some r)
    (hhi : 0 ≤ a.hi.toInt) :
    (0 : Int64) < a.lo := by
  unfold Iv48.inv at h
  by_cases hv : (!a.isValid) = true
  · rw [ite_eq_left hv] at h; cases h
  · rw [ite_eq_right hv] at h
    by_cases hp : (0 : Int64) < a.lo
    · exact hp
    · rw [ite_eq_right hp] at h
      by_cases hn : a.hi < (0 : Int64)
      · exact absurd (Int64.lt_iff_toInt_lt.mp hn) (by rw [Int64.toInt_zero]; omega)
      · rw [ite_eq_right hn] at h; cases h

private lemma nk48_sOfX_xMax {Q : ℝ} (hQ : 1 < Q) : sOfX Q (xMax Q) = Real.sqrt (Q ^ 2 - 1) := by
  have hQ0 : 0 < Q := by linarith
  unfold sOfX xMax
  rw [Real.cos_arccos (by linarith [div_pos one_pos hQ0]) ((div_le_one hQ0).mpr hQ.le)]
  congr 1; field_simp [hQ0.ne']; ring

private lemma nk48_betaOfX_xMax {Q : ℝ} (hQ : 1 < Q) : betaOfX Q (xMax Q) = alphaMax Q := by
  have hQ0 : 0 < Q := by linarith
  have h1Q : 0 ≤ 1 / Q := (div_pos one_pos hQ0).le
  have h1Q1 : 1 / Q ≤ 1 := (div_le_one hQ0).mpr hQ.le
  rw [betaOfX_eq_betaOfS hQ (by unfold xMax; exact Real.arccos_nonneg _) (by unfold xMax; exact le_rfl), nk48_sOfX_xMax hQ]
  unfold betaOfS alphaMax
  have hsq : Real.sqrt (Q ^ 2 - 1) / Q = Real.sqrt (1 - (1 / Q) ^ 2) := by
    calc Real.sqrt (Q ^ 2 - 1) / Q = Real.sqrt (Q ^ 2 - 1) / Real.sqrt (Q ^ 2) := by rw [Real.sqrt_sq hQ0.le]
      _ = Real.sqrt ((Q ^ 2 - 1) / Q ^ 2) := (Real.sqrt_div (by nlinarith) _).symm
      _ = Real.sqrt (1 - (1 / Q) ^ 2) := by congr 1; field_simp [hQ0.ne']
  have harg : (Real.sqrt (Q ^ 2 - 1) ^ 2 + Q ^ 2 - 1) / (2 * Q * Real.sqrt (Q ^ 2 - 1)) = Real.sqrt (1 - (1 / Q) ^ 2) := by
    have hp : 0 < Real.sqrt (Q ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hs : Real.sqrt (Q ^ 2 - 1) ^ 2 = Q ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    rw [hs, ← hsq]; field_simp [hQ0.ne', hp.ne']; rw [hs]; ring
  rw [harg, ← Real.cos_arcsin (1 / Q)]
  exact Real.arccos_cos (Real.arcsin_nonneg.mpr h1Q) ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos]))

private lemma nk48_sOfX_le_sMax {Q x : ℝ} (hQ : 1 < Q) (hx0 : 0 ≤ x) (hx1 : x ≤ xMax Q) :
    sOfX Q x ≤ Real.sqrt (Q ^ 2 - 1) := by
  have hQ0 : 0 < Q := by linarith
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by unfold xMax; exact Real.arccos_le_pi _) hx1
  rw [show xMax Q = Real.arccos (1 / Q) from rfl,
      Real.cos_arccos (by linarith [div_pos one_pos hQ0]) ((div_le_one hQ0).mpr hQ.le)] at hcos
  refine Real.le_sqrt_of_sq_le ?_
  rw [sOfX_sq hQ]; nlinarith [show (1 : ℝ) / Q * Q = 1 by field_simp [hQ0.ne']]

private lemma nk48_dCap48_spec {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    (hcut : p.cutMult = p48.cutMult) :
    let dCap48 := min Iv48Core.piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)
    (⟨0, dCap48⟩ : Iv48Core.Iv48).isValid = true ∧
    ∀ {xi xj d : ℝ}, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d →
      nk48Contains ⟨0, dCap48⟩ d := by
  have hQ := hpV.hQ
  have hcl : p48.cutMult ≤ 1000 := hpV.hCutLe
  have h2c : (Int64.ofInt (2 + Int.ofNat p.cutMult)).toInt = Int.ofNat (2 + p48.cutMult) := by
    rw [hcut, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)]
    simp only [Int.ofNat_eq_natCast]; omega
  have hal_nn : 0 ≤ p48.alpha.hi.toInt :=
    (Int64.le_iff_toInt_le.mp hpV.hAlphaNn).trans (nk48_isValid_bounds hpV.vAlpha).2.1
  have hprod_le : Int.ofNat (2 + p48.cutMult) * p48.alpha.hi.toInt ≤ 2305843009213693952 := hpV.hCutBd
  have hprod_nn : 0 ≤ Int.ofNat (2 + p48.cutMult) * p48.alpha.hi.toInt := mul_nonneg (Int.natCast_nonneg _) hal_nn
  have hmul : (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi).toInt =
      Int.ofNat (2 + p48.cutMult) * p48.alpha.hi.toInt := by
    have hm := Int64.toInt_mul (Int64.ofInt (2 + Int.ofNat p.cutMult)) p48.alpha.hi
    rw [hm, h2c, Int.bmod_eq_of_le (by omega) (by omega)]
  have hpi := pi48_bounds
  have hpi_nn : 0 ≤ Iv48Core.piHi48.toInt := by
    have := div_nonneg (Int.cast_nonneg_iff.mpr (by linarith : (0 : Int) ≤ 0)) S48R_pos.le
    have h1 : (0 : ℝ) ≤ (Iv48Core.piHi48.toInt : ℝ) / S48R := Real.pi_pos.le.trans hpi.2
    have h2 : (0 : ℝ) ≤ (Iv48Core.piHi48.toInt : ℝ) := (div_nonneg_iff.mp h1).elim (·.1) (fun h => by linarith [S48R_pos, h.2])
    exact_mod_cast h2
  have hpi_lim : Iv48Core.piHi48.toInt ≤ 2305843009213693952 := by decide
  refine ⟨nk48_isValid_mk (by rw [Int64.toInt_zero]; norm_num)
    (by rw [Int64.toInt_zero, nk48_int64_toInt_min, hmul]; exact le_min hpi_nn hprod_nn)
    (by rw [nk48_int64_toInt_min, hmul]; exact min_le_of_left_le hpi_lim), ?_⟩
  intro xi xj d hdom
  rcases hdom with ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, _, hdAng, _, _⟩
  refine ⟨by change ((0 : Int64).toInt : ℝ) / S48R ≤ d; simp [hd0], ?_⟩
  change d ≤ ((min Iv48Core.piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)).toInt : ℝ) / S48R
  rw [nk48_int64_toInt_min, hmul, Int.cast_min, min_div_of_nonneg S48R_pos.le]
  refine le_min (hd1.trans hpi.2) ?_
  have hbi := betaOfX_mem hQ hxi0 hxi1
  have hbj := betaOfX_mem hQ hxj0 hxj1
  have hal := (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cAlpha) hpV.vAlpha).2
  have hcast : ((Int.ofNat (2 + p48.cutMult) * p48.alpha.hi.toInt : Int) : ℝ) / S48R =
      (2 + (sp.cutMult : ℝ)) * ((p48.alpha.hi.toInt : ℝ) / S48R) := by
    rw [hpV.hCutEq]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  rw [hcast]
  calc d ≤ betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi + (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) +
          betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj := hdAng
    _ ≤ alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) + (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) +
          alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) := by linarith [hbi.2, hbj.2]
    _ = (2 + (sp.cutMult : ℝ)) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) := by ring
    _ ≤ (2 + (sp.cutMult : ℝ)) * ((p48.alpha.hi.toInt : ℝ) / S48R) :=
        mul_le_mul_of_nonneg_left hal (by positivity)

private lemma nk48_tryMargins48_lo_nn {cLo cHi : Int64 → Bool} {est loD hiD lo hi : Int64}
    (hloD : 0 ≤ loD.toInt) :
    ∀ ms, Iv48.tryMargins48 cLo cHi est loD hiD ms = some (lo, hi) → 0 ≤ lo.toInt
  | [], h => by cases h
  | m :: ms, h => by
    unfold Iv48.tryMargins48 at h; dsimp only at h
    by_cases hc : (cLo (max loD (est - m)) && cHi (min hiD (est + m))) = true
    · rw [ite_eq_left hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, nk48_int64_toInt_max]; exact le_max_of_le_left hloD
    · rw [ite_eq_right hc] at h; exact nk48_tryMargins48_lo_nn hloD ms h

private lemma nk48_bisect48_lo_nn {cLo cHi : Int64 → Bool} :
    ∀ n (lo hi : Int64), 0 ≤ lo.toInt → lo.toInt ≤ hi.toInt → hi.toInt ≤ 2305843009213693952 →
      0 ≤ (Iv48.bisect48 cLo cHi n lo hi).1.toInt
  | 0, _, _, h0, _, _ => h0
  | n + 1, lo, hi, h0, hle, hhi => by
    unfold Iv48.bisect48
    by_cases hd : hi - lo ≤ (1 : Int64)
    · rw [ite_eq_left hd]; exact h0
    · rw [ite_eq_right hd]; dsimp only
      have hsum : (lo + hi).toInt = lo.toInt + hi.toInt := int64_toInt_add (by omega) (by omega)
      have hf := fdivPos64_spec (a := lo + hi) (d := 2) (by rw [hsum]; omega) (by decide)
      change (Iv48Core.fdivPos64 (lo + hi) 2).toInt * 2 ≤ _ ∧ _ < ((Iv48Core.fdivPos64 (lo + hi) 2).toInt + 1) * 2 ∧ _ at hf
      have hm0 : lo.toInt ≤ (Iv48Core.fdivPos64 (lo + hi) 2).toInt := by rw [hsum] at hf; omega
      have hm1 : (Iv48Core.fdivPos64 (lo + hi) 2).toInt ≤ hi.toInt := by rw [hsum] at hf; omega
      by_cases h1 : cLo (Iv48Core.fdivPos64 (lo + hi) 2) = true
      · rw [ite_eq_left h1]; exact nk48_bisect48_lo_nn n _ _ (h0.trans hm0) hm1 hhi
      · rw [ite_eq_right h1]
        by_cases h2 : cHi (Iv48Core.fdivPos64 (lo + hi) 2) = true
        · rw [ite_eq_left h2]; exact nk48_bisect48_lo_nn n _ _ h0 hm0 (hm1.trans hhi)
        · rw [ite_eq_right h2]; exact h0

private lemma nk48_acos_body_lo_nn (cLo cHi : Int64 → Bool) (est : Int64) :
    0 ≤ (match (match Iv48.tryMargins48 cLo cHi est 0 Iv48Core.piHi48 [2048, 65536] with
                | some pr => pr | none => Iv48.bisect48 cLo cHi 52 0 Iv48Core.piHi48) with
         | (lo, hi) => if (cLo lo && cHi hi) = true then ({ lo := lo, hi := hi } : Iv48) else ⟨0, Iv48Core.piHi48⟩).lo.toInt := by
  have hpr : 0 ≤ (match Iv48.tryMargins48 cLo cHi est 0 Iv48Core.piHi48 [2048, 65536] with
                  | some pr => pr | none => Iv48.bisect48 cLo cHi 52 0 Iv48Core.piHi48).1.toInt := by
    cases ht : Iv48.tryMargins48 cLo cHi est 0 Iv48Core.piHi48 [2048, 65536] with
    | some pr => exact nk48_tryMargins48_lo_nn (by rw [Int64.toInt_zero]) _ ht
    | none => exact nk48_bisect48_lo_nn 52 0 Iv48Core.piHi48 (by rw [Int64.toInt_zero]) (by decide) (by decide)
  cases hres : (match Iv48.tryMargins48 cLo cHi est 0 Iv48Core.piHi48 [2048, 65536] with
                | some pr => pr | none => Iv48.bisect48 cLo cHi 52 0 Iv48Core.piHi48) with
  | mk lo hi =>
    rw [hres] at hpr; dsimp only at hpr ⊢
    split_ifs
    · exact hpr
    · rw [Int64.toInt_zero]

private lemma nk48_acos_lo_nn {a r : Iv48} (h : Iv48.acos a = some r) : 0 ≤ r.lo.toInt := by
  have hpt : ∀ y : Int64, 0 ≤ (Iv48.acosPt y).lo.toInt := fun y => by
    unfold Iv48.acosPt
    by_cases h1 : Iv48Core.S48 ≤ y
    · rw [ite_eq_left h1]; change 0 ≤ (0 : Int64).toInt; simp
    · rw [ite_eq_right h1]
      by_cases h2 : y ≤ -Iv48Core.S48
      · rw [ite_eq_left h2]; exact by decide
      · rw [ite_eq_right h2]
        by_cases h3 : (y == (0 : Int64)) = true
        · rw [ite_eq_left h3]; exact by decide
        · rw [ite_eq_right h3]
          generalize Iv48.certAcosLo y = cLo
          generalize Iv48.certAcosHi y = cHi
          apply nk48_acos_body_lo_nn
  unfold Iv48.acos at h
  by_cases hbad : (!a.isValid || a.lo < -Iv48Core.S48 || Iv48Core.S48 < a.hi) = true
  · rw [ite_eq_left hbad] at h; cases h
  · rw [ite_eq_right hbad] at h
    by_cases heq : (a.lo == a.hi) = true
    · rw [ite_eq_left heq, Option.some.injEq] at h; rw [← h]; exact hpt _
    · rw [ite_eq_right heq, Option.some.injEq] at h; rw [← h]; exact hpt _

private lemma nk48_bnd_r2Est_ok {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p (Iv48Core.toBoundaryIv48 p c2Ok) c2Ok)
    (hU : AtScaleU30 sp) {bx by_ : Iv48} {bi bj : Iv48Core.SBetaIv48} {zHi0 : Int64}
    (hbi : Iv48Core.evalSBetaIv48 (Iv48Core.toBoundaryIv48 p c2Ok) bx = some bi) (hbj : Iv48Core.evalSBetaIv48 (Iv48Core.toBoundaryIv48 p c2Ok) by_ = some bj)
    (hz0 : 0 ≤ zHi0.toInt) (hz1 : zHi0.toInt ≤ Iv48Core.piHi48.toInt)
    {xi xj : ℝ} (hxi : nk48Contains bx xi) (hxj : nk48Contains by_ xj)
    (hr2V : (Iv48.add
      (Iv48.sq ⟨max (Iv48Core.absU64 (bi.s.hi - bj.s.lo)).toInt64 (Iv48Core.absU64 (bj.s.hi - bi.s.lo)).toInt64,
        max (Iv48Core.absU64 (bi.s.hi - bj.s.lo)).toInt64 (Iv48Core.absU64 (bj.s.hi - bi.s.lo)).toInt64⟩)
      (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s)
        (Iv48.sq ⟨min Iv48Core.S48 (Iv48Core.cdivPos64 zHi0 2), min Iv48Core.S48 (Iv48Core.cdivPos64 zHi0 2)⟩)))).isValid = true)
    (hr2le : (Iv48.add
      (Iv48.sq ⟨max (Iv48Core.absU64 (bi.s.hi - bj.s.lo)).toInt64 (Iv48Core.absU64 (bj.s.hi - bi.s.lo)).toInt64,
        max (Iv48Core.absU64 (bi.s.hi - bj.s.lo)).toInt64 (Iv48Core.absU64 (bj.s.hi - bi.s.lo)).toInt64⟩)
      (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s)
        (Iv48.sq ⟨min Iv48Core.S48 (Iv48Core.cdivPos64 zHi0 2), min Iv48Core.S48 (Iv48Core.cdivPos64 zHi0 2)⟩)))).hi ≤ (Iv48Core.toBoundaryIv48 p c2Ok).lMaxSq.lo) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    ∀ t : ℝ, 0 ≤ t → t ≤ (zHi0.toInt : ℝ) / S48R → chordSq (sOfX Q xi) (sOfX Q xj) t ≤ (sp.lMaxSq : ℝ) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hSpos := S48R_pos
  have hSi := nk48_evalSBetaIv48_sound hpV hbi
  have hSj := nk48_evalSBetaIv48_sound hpV hbj
  have hBsi := nk48_evalSBetaIv48_s_bounds hpV hU hbi
  have hBsj := nk48_evalSBetaIv48_s_bounds hpV hU hbj
  have hci := nk48_contains_of_valid (hSi.2.2.2.2.2.2.2.2 hxi).1 hSi.2.2.2.2.1
  have hcj := nk48_contains_of_valid (hSj.2.2.2.2.2.2.2.2 hxj).1 hSj.2.2.2.2.1
  have hsi_ord := (nk48_isValid_bounds hSi.2.2.2.2.1).2.1
  have hsj_ord := (nk48_isValid_bounds hSj.2.2.2.2.1).2.1
  have hsub1 : (bi.s.hi - bj.s.lo).toInt = bi.s.hi.toInt - bj.s.lo.toInt :=
    int64_toInt_sub (by omega) (by omega)
  have hsub2 : (bj.s.hi - bi.s.lo).toInt = bj.s.hi.toInt - bi.s.lo.toInt :=
    int64_toInt_sub (by omega) (by omega)
  have ha1 : (Iv48Core.absU64 (bi.s.hi - bj.s.lo)).toNat = (bi.s.hi.toInt - bj.s.lo.toInt).natAbs := by
    rw [nk48_absU64_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (by rw [hsub1]; omega), hsub1]
  have ha2 : (Iv48Core.absU64 (bj.s.hi - bi.s.lo)).toNat = (bj.s.hi.toInt - bi.s.lo.toInt).natAbs := by
    rw [nk48_absU64_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (by rw [hsub2]; omega), hsub2]
  have hi1 : (Iv48Core.absU64 (bi.s.hi - bj.s.lo)).toInt64.toInt = (bi.s.hi.toInt - bj.s.lo.toInt).natAbs := by
    rw [uint64_toInt64_toInt (by omega), ha1]
  have hi2 : (Iv48Core.absU64 (bj.s.hi - bi.s.lo)).toInt64.toInt = (bj.s.hi.toInt - bi.s.lo.toInt).natAbs := by
    rw [uint64_toInt64_toInt (by omega), ha2]
  set dsMax := max (Iv48Core.absU64 (bi.s.hi - bj.s.lo)).toInt64 (Iv48Core.absU64 (bj.s.hi - bi.s.lo)).toInt64
  dsimp only [Q, nk48Contains, trIv48] at hci hcj
  have hdsMax : |sOfX Q xi - sOfX Q xj| ≤ (dsMax.toInt : ℝ) / S48R := by
    rw [abs_le]; constructor
    · have h1 : bj.s.hi.toInt - bi.s.lo.toInt ≤ dsMax.toInt := by rw [nk48_int64_toInt_max, hi1, hi2]; exact le_trans (by omega) (le_max_right _ _)
      have h2 : (bj.s.hi.toInt : ℝ) / S48R - (bi.s.lo.toInt : ℝ) / S48R ≤ (dsMax.toInt : ℝ) / S48R := by rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hSpos.le
      linarith [hci.1, hcj.2, h2]
    · have h1 : bi.s.hi.toInt - bj.s.lo.toInt ≤ dsMax.toInt := by rw [nk48_int64_toInt_max, hi1, hi2]; exact le_trans (by omega) (le_max_left _ _)
      have h2 : (bi.s.hi.toInt : ℝ) / S48R - (bj.s.lo.toInt : ℝ) / S48R ≤ (dsMax.toInt : ℝ) / S48R := by rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hSpos.le
      linarith [hci.2, hcj.1, h2]
  have hds_nn : 0 ≤ (dsMax.toInt : ℝ) / S48R := by
    rw [nk48_int64_toInt_max, hi1, hi2]; exact div_nonneg (Int.cast_nonneg_iff.mpr (le_max_of_le_left (Int.natCast_nonneg _))) hSpos.le
  set sd2Hi := min Iv48Core.S48 (Iv48Core.cdivPos64 zHi0 2)
  have hpi_lim : Iv48Core.piHi48.toInt ≤ 4 * 281474976710656 := by decide
  have hcd_ge : (zHi0.toInt : ℝ) / (2 * S48R) ≤ ((Iv48Core.cdivPos64 zHi0 2).toInt : ℝ) / S48R := by
    rw [nk48_cdivPos64_eq]
    have hc := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64_spec (a := zHi0) (d := 2) (by omega) (by decide)).1
    have hcR : (zHi0.toInt : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 zHi0 2).toInt : ℝ) * 2 := by exact_mod_cast hc
    rw [div_le_div_iff₀ (by positivity) hSpos]; nlinarith [hSpos]
  dsimp only
  intro t ht0 ht1
  have hsd2_bd : 0 ≤ Real.sin (t / 2) ∧ Real.sin (t / 2) ≤ (sd2Hi.toInt : ℝ) / S48R := by
    have ht_le_pi : t / 2 ≤ Real.pi := by
      have h1 : (zHi0.toInt : ℝ) / S48R ≤ 4 := by
        calc (zHi0.toInt : ℝ) / S48R ≤ (Iv48Core.piHi48.toInt : ℝ) / S48R := div_le_div_of_nonneg_right (by exact_mod_cast hz1) hSpos.le
          _ ≤ 4 := by rw [div_le_iff₀ hSpos]; change (Iv48Core.piHi48.toInt : ℝ) ≤ 4 * S48R; rw [nk48_S48R_eq]; exact_mod_cast hpi_lim
      linarith [Real.pi_gt_three]
    refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) ht_le_pi, ?_⟩
    rw [show (sd2Hi.toInt : ℝ) / S48R = min ((Iv48Core.S48.toInt : ℝ) / S48R) (((Iv48Core.cdivPos64 zHi0 2).toInt : ℝ) / S48R) by
      rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg hSpos.le]]
    refine le_min ?_ ((Real.sin_le (by linarith)).trans ((by
      have := div_le_div_of_nonneg_right ht1 (by norm_num : (0 : ℝ) ≤ 2)
      rw [div_div, mul_comm S48R 2] at this; exact this : t / 2 ≤ (zHi0.toInt : ℝ) / (2 * S48R)).trans hcd_ge))
    rw [nk48_S48_toInt, nk48_S48R_eq]; norm_num; exact Real.sin_le_one _
  have hr2E := nk48_add (nk48_sq (nk48_encloses_of_contains (a := ⟨dsMax, dsMax⟩) ⟨le_rfl, le_rfl⟩))
    (nk48_scale4 (nk48_mul (nk48_mul (hSi.2.2.2.2.2.2.2.2 hxi).1 (hSj.2.2.2.2.2.2.2.2 hxj).1)
      (nk48_sq (nk48_encloses_of_contains (a := ⟨sd2Hi, sd2Hi⟩) ⟨le_rfl, le_rfl⟩))))
  have hr2_ub := (nk48_contains_of_valid hr2E hr2V).2
  have hds_sq : (sOfX Q xi - sOfX Q xj) ^ 2 ≤ ((dsMax.toInt : ℝ) / S48R) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hds_nn])
  have hsin_sq : Real.sin (t / 2) ^ 2 ≤ ((sd2Hi.toInt : ℝ) / S48R) ^ 2 := pow_le_pow_left₀ hsd2_bd.1 hsd2_bd.2 2
  have hlmax_lo := (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cLMaxSq) hpV.vLMaxSq).1
  have hr2_le' := nk48_int64_toReal_le hr2le
  dsimp only [nk48Contains, trIv48] at hr2_ub hlmax_lo
  calc chordSq (sOfX Q xi) (sOfX Q xj) t
      = (sOfX Q xi - sOfX Q xj) ^ 2 + 4 * (sOfX Q xi * sOfX Q xj * Real.sin (t / 2) ^ 2) := by unfold chordSq; ring
    _ ≤ ((dsMax.toInt : ℝ) / S48R) ^ 2 + 4 * (sOfX Q xi * sOfX Q xj * ((sd2Hi.toInt : ℝ) / S48R) ^ 2) := by
        nlinarith [hds_sq, hsin_sq, mul_nonneg (sOfX_pos (x := xi) hpV.hQ).le (sOfX_pos (x := xj) hpV.hQ).le]
    _ ≤ (sp.lMaxSq : ℝ) := by linarith only [hr2_ub, hr2_le', hlmax_lo]

private lemma nk48_bnd_zTrim_dom {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {zLo0 zHi dAngLo dLenLo dLoHi : Int64} {gd : Iv48Core.Iv48} {xi xj d : ℝ}
    (hz0 : 0 ≤ zLo0.toInt) (hzLoHi : zLo0 ≤ zHi) (hzHiPi : zHi.toInt ≤ Iv48Core.piLo48.toInt)
    (hdom : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d)
    (hd : nk48Contains ⟨zLo0, zHi⟩ d)
    (hdAng_ge : (dAngLo.toInt : ℝ) / S48R ≤ betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi +
      (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) + betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
    (hdLen_ok : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → t ≤ (zHi.toInt : ℝ) / S48R → t ≤ (dLenLo.toInt : ℝ) / S48R →
      chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t ≤ (sp.lMaxSq : ℝ))
    (hdLo_le : sp.enforceLo = true →
      |betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi - betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj| ≤ (dLoHi.toInt : ℝ) / S48R)
    (hr2_all : ∀ t : ℝ, nk48Contains ⟨zLo0, zHi⟩ t →
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t)
    (hgd_all : ∀ t : ℝ, nk48Contains ⟨zLo0, zHi⟩ t →
      nk48Contains gd (dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t)) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let zTrim : Iv48Core.Iv48 :=
      if (0 : Int64) ≤ gd.lo then ⟨max zLo0 (min zHi (min dAngLo dLenLo)), zHi⟩
      else if gd.hi ≤ (0 : Int64) then ⟨zLo0, min zHi (max zLo0 dLoHi)⟩
      else ⟨zLo0, zHi⟩
    zTrim.isValid = true ∧ zLo0 ≤ zTrim.lo ∧ zTrim.hi ≤ zHi ∧
    ∃ d' : ℝ, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d' ∧ nk48Contains zTrim d' ∧
      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d' (geomEtaI (sOfX Q xi) (sOfX Q xj) d') := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hSpos := S48R_pos
  have hpi_lim : Iv48Core.piLo48.toInt ≤ 2305843009213693952 := by
    have h1 := bnd_piLo48_lt_pi.le.trans Real.pi_lt_four.le
    have h2 := (div_le_iff₀ hSpos).mp h1
    exact (by decide : Iv48Core.piLo48.toInt ≤ 2305843009213693952)
  have hzHi_pi : (zHi.toInt : ℝ) / S48R ≤ Real.pi :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hzHiPi) hSpos.le).trans bnd_piLo48_lt_pi.le
  have hz0_R : 0 ≤ (zLo0.toInt : ℝ) / S48R := div_nonneg (by exact_mod_cast hz0) hSpos.le
  have hord : zLo0.toInt ≤ zHi.toInt := Int64.le_iff_toInt_le.mp hzLoHi
  rcases hdom with ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, henf, hdAng, hlmax, hr2p⟩
  by_cases hgpos : (0 : Int64) ≤ gd.lo
  · dsimp only; rw [ite_eq_left hgpos]
    set loN := max zLo0 (min zHi (min dAngLo dLenLo))
    have hlo_ge : zLo0.toInt ≤ loN.toInt := Int64.le_iff_toInt_le.mp (nk48_int64_le_max_left _ _)
    have hlo_le : loN.toInt ≤ zHi.toInt := by dsimp only [loN]; rw [nk48_int64_toInt_max]; exact max_le hord (by rw [nk48_int64_toInt_min]; exact min_le_left _ _)
    refine ⟨nk48_isValid_mk (by linarith only [hz0, hlo_ge]) hlo_le (hzHiPi.trans hpi_lim),
      Int64.le_iff_toInt_le.mpr hlo_ge, Int64.le_refl _, ?_⟩
    by_cases hdi : (loN.toInt : ℝ) / S48R ≤ d
    · exact ⟨d, ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, henf, hdAng, hlmax, hr2p⟩, ⟨hdi, hd.2⟩, le_rfl⟩
    · push Not at hdi
      set d' := (loN.toInt : ℝ) / S48R
      have hd'_le_hi : d' ≤ (zHi.toInt : ℝ) / S48R := div_le_div_of_nonneg_right (by exact_mod_cast hlo_le) hSpos.le
      have hd'_ge_lo : (zLo0.toInt : ℝ) / S48R ≤ d' := div_le_div_of_nonneg_right (by exact_mod_cast hlo_ge) hSpos.le
      have hlo_min : loN.toInt = min zHi.toInt (min dAngLo.toInt dLenLo.toInt) := by
        rw [nk48_int64_toInt_max, nk48_int64_toInt_min, nk48_int64_toInt_min]
        have hlt : zLo0.toInt < min zHi.toInt (min dAngLo.toInt dLenLo.toInt) := by
          by_contra hc; push Not at hc
          have : loN.toInt = zLo0.toInt := by rw [nk48_int64_toInt_max, nk48_int64_toInt_min, nk48_int64_toInt_min]; exact max_eq_left hc
          have : d' = (zLo0.toInt : ℝ) / S48R := by dsimp only [d']; rw [this]
          dsimp only [nk48Contains, trIv48] at hd
          linarith only [hd.1, hdi, this]
        exact max_eq_right hlt.le
      have hd'_ang : d' ≤ (dAngLo.toInt : ℝ) / S48R := by
        refine div_le_div_of_nonneg_right ?_ hSpos.le; exact_mod_cast (by rw [hlo_min]; exact (min_le_right _ _).trans (min_le_left _ _))
      have hd'_len : d' ≤ (dLenLo.toInt : ℝ) / S48R := by
        refine div_le_div_of_nonneg_right ?_ hSpos.le; exact_mod_cast (by rw [hlo_min]; exact (min_le_right _ _).trans (min_le_right _ _))
      have hmono := bnd_mono_up_d hpV.hQ (div_le_div_of_nonneg_right (by exact_mod_cast hord) hSpos.le)
        hd ⟨hd'_ge_lo, hd'_le_hi⟩ hdi.le hz0_R hzHi_pi hz0_R hzHi_pi hr2_all hr2_all
        (fun t ht => (nk48_int64_toReal_nonneg hgpos).trans (hgd_all t ht).1)
        (fun t ht => (nk48_int64_toReal_nonneg hgpos).trans (hgd_all t ht).1)
      exact ⟨d', ⟨hxi0, hxi1, hxj0, hxj1, hz0_R.trans hd'_ge_lo, hd'_le_hi.trans hzHi_pi,
        fun h => (henf h).trans hdi.le, hd'_ang.trans hdAng_ge,
        hdLen_ok d' (hz0_R.trans hd'_ge_lo) (hd'_le_hi.trans hzHi_pi) hd'_le_hi hd'_len,
        hr2_all d' ⟨hd'_ge_lo, hd'_le_hi⟩⟩, ⟨le_rfl, hd'_le_hi⟩, hmono⟩
  · dsimp only; rw [ite_eq_right hgpos]
    by_cases hgneg : gd.hi ≤ (0 : Int64)
    · rw [ite_eq_left hgneg]
      set hiN := min zHi (max zLo0 dLoHi)
      have hhi_ge : zLo0.toInt ≤ hiN.toInt := by rw [nk48_int64_toInt_min, nk48_int64_toInt_max]; exact le_min hord (le_max_left _ _)
      have hhi_le : hiN.toInt ≤ zHi.toInt := by rw [nk48_int64_toInt_min]; exact min_le_left _ _
      refine ⟨nk48_isValid_mk (by linarith) hhi_ge (hhi_le.trans (hzHiPi.trans hpi_lim)),
        Int64.le_refl _, Int64.le_iff_toInt_le.mpr hhi_le, ?_⟩
      by_cases hdi : d ≤ (hiN.toInt : ℝ) / S48R
      · exact ⟨d, ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, henf, hdAng, hlmax, hr2p⟩, ⟨hd.1, hdi⟩, le_rfl⟩
      · push Not at hdi
        set d' := (hiN.toInt : ℝ) / S48R
        have hd'_ge_lo : (zLo0.toInt : ℝ) / S48R ≤ d' := div_le_div_of_nonneg_right (by exact_mod_cast hhi_ge) hSpos.le
        have hd'_le_hi : d' ≤ (zHi.toInt : ℝ) / S48R := div_le_div_of_nonneg_right (by exact_mod_cast hhi_le) hSpos.le
        have hhi_max : hiN.toInt = max zLo0.toInt dLoHi.toInt := by
          rw [nk48_int64_toInt_min, nk48_int64_toInt_max]
          have hlt : max zLo0.toInt dLoHi.toInt < zHi.toInt := by
            by_contra hc; push Not at hc
            have : d' = (zHi.toInt : ℝ) / S48R := by dsimp only [d']; rw [nk48_int64_toInt_min, nk48_int64_toInt_max, min_eq_left hc]
            dsimp only [nk48Contains, trIv48] at hd
            linarith only [hd.2, hdi, this]
          exact min_eq_right hlt.le
        have hd'_lo : sp.enforceLo = true → |betaOfX Q xi - betaOfX Q xj| ≤ d' := fun he =>
          (hdLo_le he).trans (div_le_div_of_nonneg_right (by exact_mod_cast (by rw [hhi_max]; exact le_max_right _ _)) hSpos.le)
        have hcos_le : Real.cos d ≤ Real.cos d' :=
          Real.cos_le_cos_of_nonneg_of_le_pi (hz0_R.trans hd'_ge_lo) hd1 hdi.le
        have hch_le : chordSq (sOfX Q xi) (sOfX Q xj) d' ≤ chordSq (sOfX Q xi) (sOfX Q xj) d := by
          rw [chordSq_eq_cos, chordSq_eq_cos]
          nlinarith [mul_nonneg (sOfX_pos (x := xi) hpV.hQ).le (sOfX_pos (x := xj) hpV.hQ).le, hcos_le]
        have hanti := bnd_mono_down_d hpV.hQ (div_le_div_of_nonneg_right (by exact_mod_cast hord) hSpos.le)
          ⟨hd'_ge_lo, hd'_le_hi⟩ hd hdi.le hz0_R hzHi_pi hz0_R hzHi_pi hr2_all hr2_all
          (fun t ht => (hgd_all t ht).2.trans (nk48_int64_toReal_nonpos hgneg))
          (fun t ht => (hgd_all t ht).2.trans (nk48_int64_toReal_nonpos hgneg))
        exact ⟨d', ⟨hxi0, hxi1, hxj0, hxj1, hz0_R.trans hd'_ge_lo, hd'_le_hi.trans hzHi_pi,
          hd'_lo, hdi.le.trans hdAng, hch_le.trans hlmax, hr2_all d' ⟨hd'_ge_lo, hd'_le_hi⟩⟩,
          ⟨hd'_ge_lo, le_rfl⟩, hanti⟩
    · rw [ite_eq_right hgneg]
      exact ⟨nk48_isValid_mk (by linarith) hord (hzHiPi.trans hpi_lim), Int64.le_refl _, Int64.le_refl _,
        ⟨d, ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, henf, hdAng, hlmax, hr2p⟩, hd, le_rfl⟩⟩

private lemma nk48_mvt_slack_hi {iv g : Iv48Core.Iv48} {a : Int64} {r : Int64}
    (ha : iv.lo ≤ a ∧ a ≤ iv.hi) (hv : iv.isValid = true) (hg : g.isValid = true)
    (hnof : Iv48.mvtRem iv g a ≠ Iv48Core.OVERFLOW48) (hr : r = Iv48.mvtRem iv g a) :
    max (max 0 ((g.hi.toInt : ℝ) / S48R) * ((iv.hi.toInt : ℝ) / S48R - (a.toInt : ℝ) / S48R))
        (max 0 (-((g.lo.toInt : ℝ) / S48R)) * ((a.toInt : ℝ) / S48R - (iv.lo.toInt : ℝ) / S48R))
      ≤ (r.toInt : ℝ) / S48R ∧
    0 ≤ r.toInt ∧ r.toInt ≤ 2305843009213693952 := by
  subst hr; exact ⟨nk48_mvtRem_bound ha hv hg hnof, nk48_mvtRem_bounds ha hv hg hnof⟩

private lemma nk48_bnd_c2_slack_zero {bx g : Iv48Core.Iv48} {xM : ℝ} {dMaxHi : Int64}
    (hv : bx.isValid = true) (hg : g.isValid = true)
    (hhi : bx.hi = dMaxHi) (hrem : Iv48.mvtRem bx g dMaxHi = 0)
    (hlo_xM : (bx.lo.toInt : ℝ) / S48R ≤ xM) (hxM_hi : xM ≤ (dMaxHi.toInt : ℝ) / S48R) :
    max (max 0 ((g.hi.toInt : ℝ) / S48R) * (xM - xM))
        (max 0 (-((g.lo.toInt : ℝ) / S48R)) * (xM - (bx.lo.toInt : ℝ) / S48R)) = 0 := by
  rw [sub_self, mul_zero]
  have h2 : max 0 (-((g.lo.toInt : ℝ) / S48R)) * (xM - (bx.lo.toInt : ℝ) / S48R) = 0 := by
    by_cases hlt : bx.lo.toInt < dMaxHi.toInt
    · have hg0 : 0 ≤ g.lo.toInt := nk48_mvtRem_zero_lo_ge_zero
        ⟨Int64.le_iff_toInt_le.mpr hlt.le, hhi ▸ Int64.le_refl _⟩ hv hg hrem hlt
      have hng : -((g.lo.toInt : ℝ) / S48R) ≤ 0 := by linarith [div_nonneg (Int.cast_nonneg_iff.mpr hg0) S48R_pos.le]
      rw [max_eq_left hng, zero_mul]
    · push Not at hlt
      have hle := (div_le_div_of_nonneg_right (Int.cast_le.mpr hlt) S48R_pos.le)
      have heq : xM = (bx.lo.toInt : ℝ) / S48R := le_antisymm (hxM_hi.trans hle) hlo_xM
      rw [heq, sub_self, mul_zero]
  rw [h2, max_self]

private lemma nk48_bnd_step_leaf_le {va : Iv48} {rx ry bound48 : Int64} (hvaV : va.isValid = true)
    (hrx : 0 ≤ rx.toInt ∧ rx.toInt ≤ 2305843009213693952)
    (hry : 0 ≤ ry.toInt ∧ ry.toInt ≤ 2305843009213693952)
    (hle : va.hi + rx + ry ≤ bound48) :
    (va.hi.toInt : ℝ) / S48R + (rx.toInt : ℝ) / S48R + (ry.toInt : ℝ) / S48R ≤ (bound48.toInt : ℝ) / S48R := by
  have hb := nk48_isValid_bounds hvaV
  rw [← nk48_sum3_toReal ⟨hb.1.trans hb.2.1, hb.2.2⟩ hrx hry]
  exact nk48_int64_toReal_le hle

private theorem nk48_bnd_dzA1_encloses {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bi bj : Iv48Core.SBetaIv48} {pti ptj : Iv48Core.SBetaPt48} {ax ay : Int64}
    (hbiB : 0 ≤ bi.beta.lo.toInt ∧ bi.beta.hi.toInt ≤ p48.alpha.hi.toInt)
    (hbjB : 0 ≤ bj.beta.lo.toInt ∧ bj.beta.hi.toInt ≤ p48.alpha.hi.toInt)
    (hptiB : 0 ≤ pti.beta.lo.toInt ∧ pti.beta.hi.toInt ≤ p48.alpha.hi.toInt)
    (hptjB : 0 ≤ ptj.beta.lo.toInt ∧ ptj.beta.hi.toInt ≤ p48.alpha.hi.toInt)
    (hpti : nk48Encloses pti.beta (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((ax.toInt : ℝ) / S48R)))
    (hptj : nk48Encloses ptj.beta (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((ay.toInt : ℝ) / S48R)))
    (hptiV : pti.beta.isValid = true) (hptjV : ptj.beta.isValid = true)
    (hbi_ax : nk48Encloses bi.beta (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((ax.toInt : ℝ) / S48R)))
    (hbj_ay : nk48Encloses bj.beta (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((ay.toInt : ℝ) / S48R)))
    (hbiV : bi.beta.isValid = true) (hbjV : bj.beta.isValid = true)
    (hdAngHi_pi : min Iv48Core.piHi48 (bi.beta.hi + p48.cutTermHi + bj.beta.hi) ≤ Iv48Core.piLo48) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let δA := betaOfX Q ((ax.toInt : ℝ) / S48R) + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q ((ay.toInt : ℝ) / S48R)
    let dzA : Iv48Core.Iv48 := ⟨pti.beta.lo + p48.cutTermLo + ptj.beta.lo,
      min Iv48Core.piLo48 (pti.beta.hi + p48.cutTermHi + ptj.beta.hi)⟩
    nk48Encloses dzA δA ∧ 0 ≤ δA ∧ δA ≤ Real.pi := by
  have hSpos := S48R_pos
  have hal_le : p48.alpha.hi.toInt ≤ 2305843009213693952 / 2 := by
    have h1 := hpV.hCutBd
    have h2 : (2 : Int) ≤ Int.ofNat (2 + p48.cutMult) := Int.ofNat_le.mpr (Nat.le_add_right 2 _)
    have h3 : 0 ≤ p48.alpha.hi.toInt := hptiB.1.trans ((nk48_isValid_bounds hptiV).2.1.trans hptiB.2)
    have h4 : 2 * p48.alpha.hi.toInt ≤ Int.ofNat (2 + p48.cutMult) * p48.alpha.hi.toInt :=
      mul_le_mul_of_nonneg_right h2 h3
    omega
  have hLval : (2305843009213693952 : Int) / 2 = 1152921504606846976 := by norm_num
  have hloS := nk48_sum3_toReal (a := pti.beta.lo) (b := p48.cutTermLo) (c := ptj.beta.lo)
    ⟨by linarith [hptiB.1], by linarith [(nk48_isValid_bounds hptiV).2.1, hptiB.2, hal_le, hLval]⟩ hpV.hCutLoBd
    ⟨by linarith [hptjB.1],
      by linarith [(nk48_isValid_bounds hptjV).2.1, hptjB.2, hal_le, hLval]⟩
  have hhiS := nk48_sum3_toReal (a := pti.beta.hi) (b := p48.cutTermHi) (c := ptj.beta.hi)
    ⟨by linarith [hptiB.1, (nk48_isValid_bounds hptiV).2.1, hLval], by linarith [hptiB.2, hal_le, hLval]⟩ hpV.hCutHiBd
    ⟨by linarith [hptjB.1, (nk48_isValid_bounds hptjV).2.1, hLval], by linarith [hptjB.2, hal_le, hLval]⟩
  have hbhS := nk48_sum3_toReal (a := bi.beta.hi) (b := p48.cutTermHi) (c := bj.beta.hi)
    ⟨by linarith [hbiB.1, (nk48_isValid_bounds hbiV).2.1, hLval], by linarith [hbiB.2, hal_le, hLval]⟩ hpV.hCutHiBd
    ⟨by linarith [hbjB.1, (nk48_isValid_bounds hbjV).2.1, hLval], by linarith [hbjB.2, hal_le, hLval]⟩
  have hpi_lt : Iv48Core.piLo48.toInt < Iv48Core.piHi48.toInt := by decide
  have hbh_pi : bi.beta.hi + p48.cutTermHi + bj.beta.hi ≤ Iv48Core.piLo48 := by
    have hm := Int64.le_iff_toInt_le.mp hdAngHi_pi; rw [nk48_int64_toInt_min] at hm
    exact Int64.le_iff_toInt_le.mpr (by omega)
  have hda_le_piLo : betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((ax.toInt : ℝ) / S48R) +
      (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) +
      betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((ay.toInt : ℝ) / S48R) ≤ (Iv48Core.piLo48.toInt : ℝ) / S48R := by
    have h1 := (nk48_contains_of_valid hbi_ax hbiV).2
    have h2 := (nk48_contains_of_valid hbj_ay hbjV).2
    have h3 := nk48_int64_toReal_le hbh_pi
    rw [hbhS] at h3
    dsimp only [nk48Contains, trIv48] at h1 h2
    linarith [hpV.hCutHi, h1, h2, h3]
  have hda_nn : 0 ≤ betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((ax.toInt : ℝ) / S48R) +
      (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) +
      betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((ay.toInt : ℝ) / S48R) := by
    have h1 := (div_nonneg (Int.cast_nonneg_iff.mpr hptiB.1) hSpos.le).trans (nk48_contains_of_valid hpti hptiV).1
    have h2 := (div_nonneg (Int.cast_nonneg_iff.mpr hptjB.1) hSpos.le).trans (nk48_contains_of_valid hptj hptjV).1
    have h3 := (div_nonneg (Int.cast_nonneg_iff.mpr hpV.hCutLoBd.1) hSpos.le).trans hpV.hCutLo
    linarith
  refine ⟨nk48_encloses_of_contains ⟨?_, ?_⟩, hda_nn, hda_le_piLo.trans bnd_piLo48_lt_pi.le⟩
  · change ((pti.beta.lo + p48.cutTermLo + ptj.beta.lo).toInt : ℝ) / S48R ≤ _
    rw [hloS]
    have h1 := (nk48_contains_of_valid hpti hptiV).1
    have h2 := (nk48_contains_of_valid hptj hptjV).1
    dsimp only [nk48Contains, trIv48] at h1 h2
    linarith [h1, h2, hpV.hCutLo]
  · change _ ≤ ((min Iv48Core.piLo48 (pti.beta.hi + p48.cutTermHi + ptj.beta.hi)).toInt : ℝ) / S48R
    rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg hSpos.le]
    refine le_min hda_le_piLo ?_
    rw [hhiS]
    have h1 := (nk48_contains_of_valid hpti hptiV).2
    have h2 := (nk48_contains_of_valid hptj hptjV).2
    dsimp only [nk48Contains, trIv48] at h1 h2
    linarith [h1, h2, hpV.hCutHi]

private theorem nk48_bnd_step_c2_ok {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bound : ℝ} {bx by_ : Iv48Core.Iv48} {zIv zSurf : Iv48Core.Iv48} {tgx tgy : Iv48Core.Iv48}
    (hQ_c2 : p48.corner2AlphaOk = true → sp.cutMult = 0 ∧
      boundaryObj sp (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1)) (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
        (alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ))) (alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
        (2 * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
        (geomEtaI (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1)) (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
          (2 * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))) ≤ bound)
    (hc2 : p48.corner2AlphaOk = true)
    (hbxV : bx.isValid = true) (hbyV : by_.isValid = true) (htgxV : tgx.isValid = true) (htgyV : tgy.isValid = true)
    (hbxHi : bx.hi ≤ p48.dMax.hi) (hbyHi : by_.hi ≤ p48.dMax.hi)
    (hax : Iv48.mvtAnchor bx tgx = p48.dMax.hi) (hay : Iv48.mvtAnchor by_ tgy = p48.dMax.hi)
    (hrx : Iv48.mvtRem bx tgx p48.dMax.hi = 0) (hry : Iv48.mvtRem by_ tgy p48.dMax.hi = 0)
    (hov : zSurf.lo ≤ zIv.hi) (hz0 : 0 ≤ zIv.lo.toInt) (hz1 : zIv.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hu0 : 0 ≤ zSurf.lo.toInt) (hu1 : zSurf.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hδ_in : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u + (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) +
          betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v ∈ Set.Icc ((zSurf.lo.toInt : ℝ) / S48R) ((zSurf.hi.toInt : ℝ) / S48R))
    (hr2_z : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zIv t →
        0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hr2_u : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zSurf t →
        0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_z : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zIv t →
        0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_u : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zSurf t →
        0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (htgx : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
        let δ := betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v
        nk48Contains tgx (dSmoothBoundaryDxi sp u v δ + dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)))
    (htgy : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
        let δ := betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v
        nk48Contains tgy (dSmoothBoundaryDxj sp u v δ + dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos v - 1) / sOfX Q v ^ 2)))
    {xi xj d : ℝ} (hdom : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d)
    (hxi : nk48Contains bx xi) (hxj : nk48Contains by_ xj) (hd : nk48Contains zIv d) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hSpos := S48R_pos
  have haxM := nk48_mvtAnchor_mem (g := tgx) (Int64.le_iff_toInt_le.mpr (nk48_isValid_bounds hbxV).2.1); rw [hax] at haxM
  have hayM := nk48_mvtAnchor_mem (g := tgy) (Int64.le_iff_toInt_le.mpr (nk48_isValid_bounds hbyV).2.1); rw [hay] at hayM
  have hbxEq : bx.hi = p48.dMax.hi := Int64.le_antisymm hbxHi haxM.2
  have hbyEq : by_.hi = p48.dMax.hi := Int64.le_antisymm hbyHi hayM.2
  have hdm_hi : xMax Q ≤ (p48.dMax.hi.toInt : ℝ) / S48R := (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cDMax) hpV.vDMax).2
  have hsubX : Set.Icc ((bx.lo.toInt : ℝ) / S48R) (xMax Q) ⊆ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R) :=
    fun _ hu => ⟨hu.1, hu.2.trans (hbxEq ▸ hdm_hi)⟩
  have hsubY : Set.Icc ((by_.lo.toInt : ℝ) / S48R) (xMax Q) ⊆ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R) :=
    fun _ hv => ⟨hv.1, hv.2.trans (hbyEq ▸ hdm_hi)⟩
  have hloX : (bx.lo.toInt : ℝ) / S48R ≤ xMax Q := hxi.1.trans hdom.2.1
  have hloY : (by_.lo.toInt : ℝ) / S48R ≤ xMax Q := hxj.1.trans hdom.2.2.2.1
  have hup := bnd_ang_2d_upper hpV.hQ (nk48_int64_toReal_le hov)
    (div_nonneg (Int.cast_nonneg_iff.mpr hz0) hSpos.le) ((div_le_div_of_nonneg_right (Int.cast_le.mpr hz1) hSpos.le).trans bnd_piLo48_lt_pi.le)
    (div_nonneg (Int.cast_nonneg_iff.mpr hu0) hSpos.le) ((div_le_div_of_nonneg_right (Int.cast_le.mpr hu1) hSpos.le).trans_lt bnd_piLo48_lt_pi)
    (fun u hu v hv => hδ_in u (hsubX hu) v (hsubY hv))
    ⟨hloX, le_rfl⟩ ⟨hloY, le_rfl⟩
    (fun u hu v hv t ht => hr2_z u (hsubX hu) v (hsubY hv) t ht)
    (fun u hu v hv t ht => hr2_u u (hsubX hu) v (hsubY hv) t ht)
    (fun u hu v hv t ht => hgd_z u (hsubX hu) v (hsubY hv) t ht)
    (fun u hu v hv t ht => hgd_u u (hsubX hu) v (hsubY hv) t ht)
    (fun u hu v hv => htgx u (hsubX hu) v (hsubY hv))
    (fun u hu v hv => htgy u (hsubX hu) v (hsubY hv))
    ⟨hxi.1, hdom.2.1⟩ ⟨hxj.1, hdom.2.2.2.1⟩ hd hdom.2.2.2.2.2.2.2.1
  have hslX := nk48_bnd_c2_slack_zero hbxV htgxV hbxEq hrx hloX hdm_hi
  have hslY := nk48_bnd_c2_slack_zero hbyV htgyV hbyEq hry hloY hdm_hi
  obtain ⟨hcm0, hc2_bd⟩ := hQ_c2 hc2
  dsimp only [Q, trIv48, S48R] at hslX hslY hup ⊢
  rw [hslX, hslY, add_zero, add_zero, hcm0, Nat.cast_zero, zero_mul, add_zero,
      nk48_sOfX_xMax hpV.hQ, nk48_betaOfX_xMax hpV.hQ, ← two_mul] at hup
  exact hup.trans hc2_bd

private lemma nk48_computeDLenBounds48_smooth_all {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bi bj : Iv48Core.SBetaIv48} {dlLo dlHi : Int64} {si sj : ℝ}
    (_hsi0 : 0 < si) (_hsj0 : 0 < sj) (hsi : nk48Encloses bi.s si) (hsj : nk48Encloses bj.s sj)
    (hcd : Iv48Core.computeDLenBounds48 p48 bi bj = some (dlLo, dlHi, true)) :
    let c := (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj);
    (⟨dlLo, dlHi⟩ : Iv48).isValid = true ∧ 0 ≤ dlLo.toInt ∧ -1 < c ∧ c < 1 ∧ nk48Contains ⟨dlLo, dlHi⟩ (Real.arccos c) := by
  unfold Iv48Core.computeDLenBounds48 at hcd
  by_cases hrh : p48.lMaxSq.hi - (Iv48.sq ⟨max (0 : Int64) (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi)), max (0 : Int64) (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi))⟩).lo < (0 : Int64)
  · rw [ite_eq_left hrh] at hcd; cases hcd
  · rw [ite_eq_right hrh] at hcd; dsimp only at hcd
    cases hd0' : Iv48.div (Iv48.sub (Iv48.add (Iv48.sq bi.s) (Iv48.sq bj.s)) p48.lMaxSq) (Iv48.scale2 (Iv48.mul bi.s bj.s)) with
    | none => rw [hd0'] at hcd; simp only [Option.some.injEq, Prod.mk.injEq] at hcd; cases hcd.2.2
    | some cIv =>
      rw [hd0'] at hcd; dsimp only at hcd
      by_cases hgt : Iv48Core.S48 < cIv.lo
      · rw [ite_eq_left hgt] at hcd; cases hcd
      · rw [ite_eq_right hgt] at hcd
        by_cases hlt : cIv.hi ≤ -Iv48Core.S48
        · rw [ite_eq_left hlt] at hcd; simp only [Option.some.injEq, Prod.mk.injEq] at hcd; cases hcd.2.2
        · rw [ite_eq_right hlt] at hcd
          cases ha0 : Iv48.acos (Iv48.clampUnit cIv) with
          | none => rw [ha0] at hcd; simp only [Option.some.injEq, Prod.mk.injEq] at hcd; cases hcd.2.2
          | some dIv =>
            rw [ha0] at hcd; simp only [Option.some.injEq, Prod.mk.injEq] at hcd
            obtain ⟨hdL, hdH, hsm⟩ := hcd
            have ⟨hgt', hlt'⟩ := Bool.and_eq_true_iff.mp hsm
            have hcV := nk48_div_isValid hd0'
            have hcE := nk48_div (nk48_sub (nk48_add (nk48_sq hsi) (nk48_sq hsj)) (nk48_encloses_of_contains hpV.cLMaxSq))
              (nk48_scale2 (nk48_mul hsi hsj)) hd0' |>.1
            have hcC := nk48_contains_of_valid (nk48_encloses_of_mem hcE) hcV
            have hcm1 : -1 < (cIv.lo.toInt : ℝ) / S48R := by
              have h := div_lt_div_of_pos_right (Int.cast_lt.mpr (Int64.lt_iff_toInt_lt.mp (decide_eq_true_eq.mp hgt'))) S48R_pos
              have hn : ((-Iv48Core.S48).toInt : ℝ) / S48R = -1 := by
                rw [int64_toInt_neg (by rw [nk48_S48_toInt]; norm_num), nk48_S48_toInt, nk48_S48R_eq]; norm_num
              linarith
            have hcp1 : (cIv.hi.toInt : ℝ) / S48R < 1 := by
              have h := div_lt_div_of_pos_right (Int.cast_lt.mpr (Int64.lt_iff_toInt_lt.mp (decide_eq_true_eq.mp hlt'))) S48R_pos
              have hp : (Iv48Core.S48.toInt : ℝ) / S48R = 1 := by rw [nk48_S48_toInt, nk48_S48R_eq]; norm_num
              linarith
            have hcE' := nk48_encloses_of_mem hcE
            rw [← mul_assoc] at hcE'
            have hcm1_c : -1 < (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj) := by
              have h := hcm1.trans_le hcC.1; rwa [← mul_assoc] at h
            have hcp1_c : (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj) < 1 := by
              have h := hcC.2.trans_lt hcp1; rwa [← mul_assoc] at h
            have hac := (nk48_acos (nk48_clampUnit hcE' hcm1_c.le hcp1_c.le) ha0).1
            have hdeq : dIv = ⟨dlLo, dlHi⟩ := by cases hdL; cases hdH; rfl
            have hnn : 0 ≤ (⟨dlLo, dlHi⟩ : Iv48).lo.toInt := by rw [← hdeq]; exact nk48_acos_lo_nn ha0
            exact ⟨hdeq ▸ hac.1, hnn, hcm1_c, hcp1_c, hdeq ▸ ⟨hac.2.1, hac.2.2⟩⟩

private lemma nk48_bnd_case0_ok {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bound48 : Int64} {bound : ℝ} (hb48 : (bound48.toInt : ℝ) / S48R ≤ bound)
    {branch : Nat} {bx by_ zTrim : Iv48} {gxiS gxjS : Iv48} {va : Iv48}
    {xi xj d dT : ℝ} (hSi0 : 0 ≤ bx.lo.toInt) (hSi1 : bx.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hSj0 : 0 ≤ by_.lo.toInt) (hSj1 : by_.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hbxV : bx.isValid = true) (hbyV : by_.isValid = true) (hgxiV : gxiS.isValid = true) (hgxjV : gxjS.isValid = true)
    (hbx : nk48Contains bx xi) (hby : nk48Contains by_ xj) (hdomT : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj dT)
    (hdT : nk48Contains zTrim dT) (_hzF : zTrim.lo = zTrim.hi) (hzPi : zTrim.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hleT : boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
        (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) dT
        (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) dT) ≥
      boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
        (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d
        (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hS : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) dT ∧
        nk48Contains gxiS (dSmoothBoundaryDxi sp u v dT) ∧ nk48Contains gxjS (dSmoothBoundaryDxj sp u v dT))
    {r2a : Iv48} (hea : Iv48Core.evalBoundaryAnchor48 p48 branch (Iv48.mvtAnchor bx gxiS) (Iv48.mvtAnchor by_ gxjS) zTrim = some (va, r2a))
    (hokc : (Iv48.mvtRem bx gxiS (Iv48.mvtAnchor bx gxiS) != OVERFLOW48 &&
      Iv48.mvtRem by_ gxjS (Iv48.mvtAnchor by_ gxjS) != OVERFLOW48 &&
      decide (va.hi + Iv48.mvtRem bx gxiS (Iv48.mvtAnchor bx gxiS) + Iv48.mvtRem by_ gxjS (Iv48.mvtAnchor by_ gxjS) ≤ bound48)) = true) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound := by
  have h12 := Bool.and_eq_true_iff.mp hokc; have ⟨hnx, hny⟩ := Bool.and_eq_true_iff.mp h12.1; have hle := decide_eq_true_eq.mp h12.2
  have haxM := nk48_mvtAnchor_mem (g := gxiS) (Int64.le_iff_toInt_le.mpr (nk48_isValid_bounds hbxV).2.1)
  have hayM := nk48_mvtAnchor_mem (g := gxjS) (Int64.le_iff_toInt_le.mpr (nk48_isValid_bounds hbyV).2.1)
  have haS := nk48_evalBoundaryAnchor48_sound hpV
    (hSi0.trans (Int64.le_iff_toInt_le.mp haxM.1)) ((Int64.le_iff_toInt_le.mp haxM.2).trans hSi1)
    (hSj0.trans (Int64.le_iff_toInt_le.mp hayM.1)) ((Int64.le_iff_toInt_le.mp hayM.2).trans hSj1)
    (nk48_encloses_of_contains hdT) hdomT.2.2.2.2.1 hdomT.2.2.2.2.2.1 hea
  have hsx := nk48_mvt_slack_hi haxM hbxV hgxiV (bne_iff_ne.mp hnx) rfl
  have hsy := nk48_mvt_slack_hi hayM hbyV hgxjV (bne_iff_ne.mp hny) rfl
  have hmvt := bnd_flat_2d_upper hpV.hQ hdomT.2.2.2.2.1
    (hdT.2.trans_lt ((div_le_div_of_nonneg_right (Int.cast_le.mpr hzPi) S48R_pos.le).trans_lt bnd_piLo48_lt_pi))
    ⟨nk48_int64_toReal_le haxM.1, nk48_int64_toReal_le haxM.2⟩
    ⟨nk48_int64_toReal_le hayM.1, nk48_int64_toReal_le hayM.2⟩
    (fun u hu v hv => (hS u hu v hv).1)
    (fun u hu v hv => (hS u hu v hv).2.1)
    (fun u hu v hv => (hS u hu v hv).2.2) hbx hby
  have hlb := nk48_bnd_step_leaf_le haS.1 hsx.2 hsy.2 hle
  have ha_hi := haS.2.2.2.2.2
  dsimp only [nk48Contains, trIv48, S48R] at ha_hi hmvt hsx hsy hlb hb48
  linarith only [hleT, hmvt, ha_hi, hsx.1, hsy.1, hlb, hb48]

private lemma nk48_bnd_case1_ok {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bound48 : Int64} {bound : ℝ} (hb48 : (bound48.toInt : ℝ) / S48R ≤ bound)
    {branch : Nat} {bx by_ zIv zSurf tgx tgy : Iv48} {bi bj : Iv48Core.SBetaIv48}
    {pti ptj : Iv48Core.SBetaPt48} {va r2a : Iv48} {xi xj d : ℝ}
    (hbi : Iv48Core.evalSBetaIv48 p48 bx = some bi) (hbj : Iv48Core.evalSBetaIv48 p48 by_ = some bj)
    (htgxV : tgx.isValid = true) (htgyV : tgy.isValid = true)
    (hdAL_le : bi.beta.lo + p48.cutTermLo + bj.beta.lo ≤ zIv.hi)
    (hdAH_pi : min Iv48Core.piHi48 (bi.beta.hi + p48.cutTermHi + bj.beta.hi) ≤ Iv48Core.piLo48)
    (hzIv0 : 0 ≤ zIv.lo.toInt) (hzIv1 : zIv.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (_hzSV : zSurf.isValid = true)
    (hδ_in : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u + (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) +
          betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v ∈ Set.Icc ((zSurf.lo.toInt : ℝ) / S48R) ((zSurf.hi.toInt : ℝ) / S48R))
    (hr2_z : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zIv t →
        0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hr2_u : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zSurf t →
        0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_z : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zIv t →
        0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_u : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zSurf t →
        0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (htgx : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
        let δ := betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v
        nk48Contains tgx (dSmoothBoundaryDxi sp u v δ + dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)))
    (htgy : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
        let δ := betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v
        nk48Contains tgy (dSmoothBoundaryDxj sp u v δ + dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos v - 1) / sOfX Q v ^ 2)))
    (hzS_lo : zSurf.lo = bi.beta.lo + p48.cutTermLo + bj.beta.lo)
    (hzS_hi : zSurf.hi = min Iv48Core.piHi48 (bi.beta.hi + p48.cutTermHi + bj.beta.hi))
    (hbx : nk48Contains bx xi) (hby : nk48Contains by_ xj) (hd_z : nk48Contains zIv d)
    (hdAng : d ≤ betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi + (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) + betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
    (hpi : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor bx tgx) = some pti)
    (hpj : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor by_ tgy) = some ptj)
    (hea : Iv48Core.evalBoundaryAnchorPts48 p48 branch pti ptj
      ⟨pti.beta.lo + p48.cutTermLo + ptj.beta.lo, min Iv48Core.piLo48 (pti.beta.hi + p48.cutTermHi + ptj.beta.hi)⟩ = some (va, r2a))
    (hokc : (Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) != OVERFLOW48 &&
      Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) != OVERFLOW48 &&
      decide (va.hi + Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) + Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) ≤ bound48)) = true) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound := by
  have hSi := nk48_evalSBetaIv48_sound hpV hbi; have hSj := nk48_evalSBetaIv48_sound hpV hbj
  have h12 := Bool.and_eq_true_iff.mp hokc; have ⟨hnx, hny⟩ := Bool.and_eq_true_iff.mp h12.1; have hle := decide_eq_true_eq.mp h12.2
  have haxM := nk48_mvtAnchor_mem (g := tgx) hSi.2.2.1; have hayM := nk48_mvtAnchor_mem (g := tgy) hSj.2.2.1
  have hptiS := nk48_evalSBetaPt48_sound hpV (hSi.1.trans (Int64.le_iff_toInt_le.mp haxM.1)) ((Int64.le_iff_toInt_le.mp haxM.2).trans hSi.2.1) hpi
  have hptjS := nk48_evalSBetaPt48_sound hpV (hSj.1.trans (Int64.le_iff_toInt_le.mp hayM.1)) ((Int64.le_iff_toInt_le.mp hayM.2).trans hSj.2.1) hpj
  have haxR : ((Iv48.mvtAnchor bx tgx).toInt : ℝ) / S48R ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R) := ⟨nk48_int64_toReal_le haxM.1, nk48_int64_toReal_le haxM.2⟩
  have hayR : ((Iv48.mvtAnchor by_ tgy).toInt : ℝ) / S48R ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R) := ⟨nk48_int64_toReal_le hayM.1, nk48_int64_toReal_le hayM.2⟩
  have hdz := nk48_bnd_dzA1_encloses hpV ⟨hSi.2.2.2.2.2.2.1, hSi.2.2.2.2.2.2.2.1⟩ ⟨hSj.2.2.2.2.2.2.1, hSj.2.2.2.2.2.2.2.1⟩
    ⟨hptiS.2.2.2.2.2.2.2.2.1, hptiS.2.2.2.2.2.2.2.2.2⟩ ⟨hptjS.2.2.2.2.2.2.2.2.1, hptjS.2.2.2.2.2.2.2.2.2⟩
    hptiS.2.2.2.1 hptjS.2.2.2.1 hptiS.2.2.2.2.2.2.2.1 hptjS.2.2.2.2.2.2.2.1
    (hSi.2.2.2.2.2.2.2.2 haxR).2.1 (hSj.2.2.2.2.2.2.2.2 hayR).2.1 hSi.2.2.2.2.2.1 hSj.2.2.2.2.2.1 hdAH_pi
  have haS := nk48_evalBoundaryAnchorPts48_sound hpV hptiS.2.2.1 hptjS.2.2.1 hptiS.2.2.2.1 hptjS.2.2.2.1 hdz.1 hdz.2.1 hdz.2.2 hea
  have hsx := nk48_mvt_slack_hi haxM hSi.2.2.2.1 htgxV (bne_iff_ne.mp hnx) rfl
  have hsy := nk48_mvt_slack_hi hayM hSj.2.2.2.1 htgyV (bne_iff_ne.mp hny) rfl
  have hu0 : 0 ≤ (zSurf.lo.toInt : ℝ) / S48R := by
    have hbi_le : bi.beta.lo.toInt ≤ 2305843009213693952 :=
      (nk48_isValid_bounds hSi.2.2.2.2.2.1).2.1.trans (hSi.2.2.2.2.2.2.2.1.trans (nk48_isValid_bounds hpV.vAlpha).2.2)
    have hbj_le : bj.beta.lo.toInt ≤ 2305843009213693952 :=
      (nk48_isValid_bounds hSj.2.2.2.2.2.1).2.1.trans (hSj.2.2.2.2.2.2.2.1.trans (nk48_isValid_bounds hpV.vAlpha).2.2)
    rw [hzS_lo, nk48_sum3_toReal ⟨by linarith [hSi.2.2.2.2.2.2.1], hbi_le⟩ hpV.hCutLoBd ⟨by linarith [hSj.2.2.2.2.2.2.1], hbj_le⟩]
    linarith [div_nonneg (Int.cast_nonneg_iff.mpr hSi.2.2.2.2.2.2.1) S48R_pos.le,
      div_nonneg (Int.cast_nonneg_iff.mpr hpV.hCutLoBd.1) S48R_pos.le,
      div_nonneg (Int.cast_nonneg_iff.mpr hSj.2.2.2.2.2.2.1) S48R_pos.le]
  have hmvt := bnd_ang_2d_upper hpV.hQ (hzS_lo ▸ nk48_int64_toReal_le hdAL_le)
    (div_nonneg (Int.cast_nonneg_iff.mpr hzIv0) S48R_pos.le) ((div_le_div_of_nonneg_right (Int.cast_le.mpr hzIv1) S48R_pos.le).trans bnd_piLo48_lt_pi.le)
    hu0 ((hzS_hi ▸ nk48_int64_toReal_le hdAH_pi).trans_lt bnd_piLo48_lt_pi) hδ_in haxR hayR
    hr2_z hr2_u hgd_z hgd_u htgx htgy hbx hby hd_z hdAng
  have hlb := nk48_bnd_step_leaf_le haS.1 hsx.2 hsy.2 hle
  have ha_hi := haS.2.2.2.2.2
  dsimp only [nk48Contains, trIv48, S48R] at ha_hi hmvt hsx hsy hlb hb48
  linarith only [hmvt, ha_hi, hsx.1, hsy.1, hlb, hb48]

private lemma nk48_bnd_case2_ok {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bound48 : Int64} {bound : ℝ} (hb48 : (bound48.toInt : ℝ) / S48R ≤ bound)
    {branch : Nat} {bx by_ zIv zSurf tgx tgy : Iv48} {bi bj : Iv48Core.SBetaIv48}
    {pti ptj : Iv48Core.SBetaPt48} {cA dzA va r2a : Iv48} {xi xj d : ℝ}
    (hbi : Iv48Core.evalSBetaIv48 p48 bx = some bi) (hbj : Iv48Core.evalSBetaIv48 p48 by_ = some bj)
    (htgxV : tgx.isValid = true) (htgyV : tgy.isValid = true)
    (hdLL_le : zSurf.lo ≤ zIv.hi) (hzIv0 : 0 ≤ zIv.lo.toInt) (hzIv1 : zIv.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hzS0 : 0 ≤ zSurf.lo.toInt) (hzS1 : zSurf.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hc_bd : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
        let c := (sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v);
        -1 < c ∧ c < 1 ∧ nk48Contains zSurf (Real.arccos c))
    (hr2_z : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zIv t →
        0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hr2_u : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zSurf t →
        0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_z : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zIv t →
        0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_u : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zSurf t →
        0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (htgx : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ); let si := sOfX Q u; let sj := sOfX Q v
        let δ := Real.arccos ((si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj))
        nk48Contains tgx (dSmoothBoundaryDxi sp u v δ + dBoundaryDd sp si sj δ *
          (-(si ^ 2 - sj ^ 2 + (sp.lMaxSq : ℝ)) / (2 * si ^ 2 * sj * Real.sin δ)) * (Q * Real.sin u / si)))
    (htgy : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ); let si := sOfX Q u; let sj := sOfX Q v
        let δ := Real.arccos ((si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj))
        nk48Contains tgy (dSmoothBoundaryDxj sp u v δ + dBoundaryDd sp si sj δ *
          (-(sj ^ 2 - si ^ 2 + (sp.lMaxSq : ℝ)) / (2 * sj ^ 2 * si * Real.sin δ)) * (Q * Real.sin v / sj)))
    (hbx : nk48Contains bx xi) (hby : nk48Contains by_ xj) (hd_z : nk48Contains zIv d)
    (hdLen : d ≤ Real.arccos ((sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi ^ 2 + sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj ^ 2 - (sp.lMaxSq : ℝ)) /
      (2 * sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi * sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)))
    (hpi : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor bx tgx) = some pti)
    (hpj : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor by_ tgy) = some ptj)
    (hcdiv : Iv48.div (Iv48.sub (Iv48.add (Iv48.sq pti.s) (Iv48.sq ptj.s)) p48.lMaxSq) (Iv48.scale2 (Iv48.mul pti.s ptj.s)) = some cA)
    (hacos : Iv48.acos (Iv48.clampUnit cA) = some dzA)
    (hea : Iv48Core.evalBoundaryAnchorPts48 p48 branch pti ptj dzA = some (va, r2a))
    (hokc : (Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) != OVERFLOW48 &&
      Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) != OVERFLOW48 &&
      decide (va.hi + Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) + Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) ≤ bound48)) = true) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hSi := nk48_evalSBetaIv48_sound hpV hbi; have hSj := nk48_evalSBetaIv48_sound hpV hbj
  have h12 := Bool.and_eq_true_iff.mp hokc; have ⟨hnx, hny⟩ := Bool.and_eq_true_iff.mp h12.1; have hle := decide_eq_true_eq.mp h12.2
  have haxM := nk48_mvtAnchor_mem (g := tgx) hSi.2.2.1; have hayM := nk48_mvtAnchor_mem (g := tgy) hSj.2.2.1
  have hptiS := nk48_evalSBetaPt48_sound hpV (hSi.1.trans (Int64.le_iff_toInt_le.mp haxM.1)) ((Int64.le_iff_toInt_le.mp haxM.2).trans hSi.2.1) hpi
  have hptjS := nk48_evalSBetaPt48_sound hpV (hSj.1.trans (Int64.le_iff_toInt_le.mp hayM.1)) ((Int64.le_iff_toInt_le.mp hayM.2).trans hSj.2.1) hpj
  have haxR : ((Iv48.mvtAnchor bx tgx).toInt : ℝ) / S48R ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R) := ⟨nk48_int64_toReal_le haxM.1, nk48_int64_toReal_le haxM.2⟩
  have hayR : ((Iv48.mvtAnchor by_ tgy).toInt : ℝ) / S48R ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R) := ⟨nk48_int64_toReal_le hayM.1, nk48_int64_toReal_le hayM.2⟩
  have hcbA := hc_bd _ haxR _ hayR
  have hden_pos : 0 < 2 * sOfX Q ((Iv48.mvtAnchor bx tgx).toInt / S48R) * sOfX Q ((Iv48.mvtAnchor by_ tgy).toInt / S48R) := by
    have := sOfX_pos (x := (Iv48.mvtAnchor bx tgx).toInt / S48R) hpV.hQ
    have := sOfX_pos (x := (Iv48.mvtAnchor by_ tgy).toInt / S48R) hpV.hQ; positivity
  have hcE := (nk48_div (nk48_sub (nk48_add (nk48_sq hptiS.2.2.1) (nk48_sq hptjS.2.2.1)) (nk48_encloses_of_contains hpV.cLMaxSq))
    (nk48_scale2 (nk48_mul hptiS.2.2.1 hptjS.2.2.1)) hcdiv).1
  have hcE' := nk48_encloses_of_mem hcE
  rw [← mul_assoc] at hcE'
  have hdzM := (nk48_acos (nk48_clampUnit hcE' hcbA.1.le hcbA.2.1.le) hacos).1
  have haS := nk48_evalBoundaryAnchorPts48_sound hpV hptiS.2.2.1 hptjS.2.2.1 hptiS.2.2.2.1 hptjS.2.2.2.1
    (nk48_encloses_of_mem hdzM) (Real.arccos_nonneg _) (Real.arccos_le_pi _) hea
  have hsx := nk48_mvt_slack_hi haxM hSi.2.2.2.1 htgxV (bne_iff_ne.mp hnx) rfl
  have hsy := nk48_mvt_slack_hi hayM hSj.2.2.2.1 htgyV (bne_iff_ne.mp hny) rfl
  have hmvt := bnd_len_2d_upper hpV.hQ (nk48_int64_toReal_le hdLL_le)
    (div_nonneg (Int.cast_nonneg_iff.mpr hzIv0) S48R_pos.le) ((div_le_div_of_nonneg_right (Int.cast_le.mpr hzIv1) S48R_pos.le).trans bnd_piLo48_lt_pi.le)
    (div_nonneg (Int.cast_nonneg_iff.mpr hzS0) S48R_pos.le) ((div_le_div_of_nonneg_right (Int.cast_le.mpr hzS1) S48R_pos.le).trans bnd_piLo48_lt_pi.le)
    hc_bd haxR hayR hr2_z hr2_u hgd_z hgd_u htgx htgy hbx hby hd_z hdLen
  have hlb := nk48_bnd_step_leaf_le haS.1 hsx.2 hsy.2 hle
  have ha_hi := haS.2.2.2.2.2
  dsimp only [nk48Contains, trIv48, S48R, Q] at ha_hi hmvt hsx hsy hlb hb48 ⊢
  linarith only [hmvt, ha_hi, hsx.1, hsy.1, hlb, hb48]

private lemma nk48_bnd_case3_ok {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bound48 : Int64} {bound : ℝ} (hb48 : (bound48.toInt : ℝ) / S48R ≤ bound)
    {branch : Nat} {sgn : Int} {sgn64 : Int64} {bx by_ zIv zSurf tgx tgy : Iv48}
    {bi bj : Iv48Core.SBetaIv48} {pti ptj : Iv48Core.SBetaPt48} {va r2a : Iv48} {xi xj d : ℝ}
    (hbi : Iv48Core.evalSBetaIv48 p48 bx = some bi) (hbj : Iv48Core.evalSBetaIv48 p48 by_ = some bj)
    (htgxV : tgx.isValid = true) (htgyV : tgy.isValid = true)
    (hov : zIv.lo ≤ zSurf.hi) (hzIv0 : 0 ≤ zIv.lo.toInt) (hzIv1 : zIv.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hzS0 : 0 ≤ zSurf.lo.toInt) (hzS1 : zSurf.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hδ_in : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        (sgn : ℝ) * (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u - betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) ∈
          Set.Icc ((zSurf.lo.toInt : ℝ) / S48R) ((zSurf.hi.toInt : ℝ) / S48R))
    (hr2_z : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zIv t →
        0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hr2_u : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zSurf t →
        0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_z : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zIv t →
        dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t ≤ 0)
    (hgd_u : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zSurf t →
        dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t ≤ 0)
    (htgx : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ); let δ := (sgn : ℝ) * (betaOfX Q u - betaOfX Q v)
        nk48Contains tgx (dSmoothBoundaryDxi sp u v δ + (sgn : ℝ) * (dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos u - 1) / sOfX Q u ^ 2))))
    (htgy : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
        let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ); let δ := (sgn : ℝ) * (betaOfX Q u - betaOfX Q v)
        nk48Contains tgy (dSmoothBoundaryDxj sp u v δ + (-(sgn : ℝ)) * (dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos v - 1) / sOfX Q v ^ 2))))
    (hsgn_eq : (sgn = 1 ∧ (0 : Int64) < sgn64) ∨ (sgn = -1 ∧ ¬((0 : Int64) < sgn64)))
    (hbx : nk48Contains bx xi) (hby : nk48Contains by_ xj) (hd_z : nk48Contains zIv d)
    (hdLo : (sgn : ℝ) * (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi - betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) ≤ d)
    (hpi : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor bx tgx) = some pti)
    (hpj : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor by_ tgy) = some ptj)
    (hea : Iv48Core.evalBoundaryAnchorPts48 p48 branch pti ptj
      (Iv48.clampNonneg (if (0 : Int64) < sgn64 then Iv48.sub pti.beta ptj.beta else Iv48.sub ptj.beta pti.beta)) = some (va, r2a))
    (hokc : (Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) != OVERFLOW48 &&
      Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) != OVERFLOW48 &&
      decide (va.hi + Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) + Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) ≤ bound48)) = true) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound := by
  have hSi := nk48_evalSBetaIv48_sound hpV hbi; have hSj := nk48_evalSBetaIv48_sound hpV hbj
  have h12 := Bool.and_eq_true_iff.mp hokc; have ⟨hnx, hny⟩ := Bool.and_eq_true_iff.mp h12.1; have hle := decide_eq_true_eq.mp h12.2
  have haxM := nk48_mvtAnchor_mem (g := tgx) hSi.2.2.1; have hayM := nk48_mvtAnchor_mem (g := tgy) hSj.2.2.1
  have hptiS := nk48_evalSBetaPt48_sound hpV (hSi.1.trans (Int64.le_iff_toInt_le.mp haxM.1)) ((Int64.le_iff_toInt_le.mp haxM.2).trans hSi.2.1) hpi
  have hptjS := nk48_evalSBetaPt48_sound hpV (hSj.1.trans (Int64.le_iff_toInt_le.mp hayM.1)) ((Int64.le_iff_toInt_le.mp hayM.2).trans hSj.2.1) hpj
  have haxR : ((Iv48.mvtAnchor bx tgx).toInt : ℝ) / S48R ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R) := ⟨nk48_int64_toReal_le haxM.1, nk48_int64_toReal_le haxM.2⟩
  have hayR : ((Iv48.mvtAnchor by_ tgy).toInt : ℝ) / S48R ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R) := ⟨nk48_int64_toReal_le hayM.1, nk48_int64_toReal_le hayM.2⟩
  have hδA_in := hδ_in _ haxR _ hayR
  have hδA_0 : 0 ≤ (sgn : ℝ) * (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((Iv48.mvtAnchor bx tgx).toInt / S48R) - betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((Iv48.mvtAnchor by_ tgy).toInt / S48R)) :=
    (div_nonneg (Int.cast_nonneg_iff.mpr hzS0) S48R_pos.le).trans hδA_in.1
  have hδA_1 : (sgn : ℝ) * (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((Iv48.mvtAnchor bx tgx).toInt / S48R) - betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((Iv48.mvtAnchor by_ tgy).toInt / S48R)) ≤ Real.pi :=
    hδA_in.2.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr hzS1) S48R_pos.le).trans bnd_piLo48_lt_pi.le)
  have hdzE : nk48Encloses (Iv48.clampNonneg (if (0 : Int64) < sgn64 then Iv48.sub pti.beta ptj.beta else Iv48.sub ptj.beta pti.beta))
      ((sgn : ℝ) * (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((Iv48.mvtAnchor bx tgx).toInt / S48R) - betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((Iv48.mvtAnchor by_ tgy).toInt / S48R))) := by
    refine nk48_clampNonneg ?_ hδA_0
    rcases hsgn_eq with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
    · rw [ite_eq_left hp]; exact nk48_encloses_of_eq (nk48_sub hptiS.2.2.2.1 hptjS.2.2.2.1) (by push_cast; ring)
    · rw [ite_eq_right hn]; exact nk48_encloses_of_eq (nk48_sub hptjS.2.2.2.1 hptiS.2.2.2.1) (by push_cast; ring)
  have haS := nk48_evalBoundaryAnchorPts48_sound hpV hptiS.2.2.1 hptjS.2.2.1 hptiS.2.2.2.1 hptjS.2.2.2.1 hdzE hδA_0 hδA_1 hea
  have hsx := nk48_mvt_slack_hi haxM hSi.2.2.2.1 htgxV (bne_iff_ne.mp hnx) rfl
  have hsy := nk48_mvt_slack_hi hayM hSj.2.2.2.1 htgyV (bne_iff_ne.mp hny) rfl
  have hmvt := bnd_lo_2d_upper hpV.hQ (nk48_int64_toReal_le hov)
    (div_nonneg (Int.cast_nonneg_iff.mpr hzIv0) S48R_pos.le) ((div_le_div_of_nonneg_right (Int.cast_le.mpr hzIv1) S48R_pos.le).trans bnd_piLo48_lt_pi.le)
    (div_nonneg (Int.cast_nonneg_iff.mpr hzS0) S48R_pos.le) ((div_le_div_of_nonneg_right (Int.cast_le.mpr hzS1) S48R_pos.le).trans_lt bnd_piLo48_lt_pi)
    hδ_in haxR hayR hr2_z hr2_u hgd_z hgd_u htgx htgy hbx hby hd_z hdLo
  have hlb := nk48_bnd_step_leaf_le haS.1 hsx.2 hsy.2 hle
  have ha_hi := haS.2.2.2.2.2
  dsimp only [nk48Contains, trIv48, S48R] at ha_hi hmvt hsx hsy hlb hb48
  linarith only [hmvt, ha_hi, hsx.1, hsy.1, hlb, hb48]

private lemma nk48_bnd_case4_ok {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {p48 : Iv48Core.BoundaryIv48} {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p p48 c2Ok)
    {bound : ℝ} {branch : Nat} {bx by_ zTrim gxi gxj gd va r2a : Iv48}
    {xi xj d dT : ℝ}
    (hSi0 : 0 ≤ bx.lo.toInt) (hSi1 : bx.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hSj0 : 0 ≤ by_.lo.toInt) (hSj1 : by_.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hbxV : bx.isValid = true) (hbyV : by_.isValid = true) (hzTV : zTrim.isValid = true)
    (hgxiV : gxi.isValid = true) (hgxjV : gxj.isValid = true) (hgdV : gd.isValid = true)
    (hzT0 : 0 ≤ zTrim.lo.toInt) (hzT1 : zTrim.hi.toInt ≤ Iv48Core.piLo48.toInt)
    (hbx : nk48Contains bx xi) (hby : nk48Contains by_ xj) (hdT : nk48Contains zTrim dT)
    (hleT : boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
        (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) dT
        (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) dT) ≥
      boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
        (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d
        (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hall : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zTrim t →
        SmoothBranchCond branch (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t ∧
        nk48Contains gxi (dSmoothBoundaryDxi sp u v t) ∧
        nk48Contains gxj (dSmoothBoundaryDxj sp u v t) ∧
        nk48Contains gd (dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t))
    (hea : Iv48Core.evalBoundaryAnchor48 p48 branch (Iv48.mvtAnchor bx gxi) (Iv48.mvtAnchor by_ gxj) ⟨Iv48.mvtAnchor zTrim gd, Iv48.mvtAnchor zTrim gd⟩ = some (va, r2a))
    (hnx : Iv48.mvtRem bx gxi (Iv48.mvtAnchor bx gxi) ≠ OVERFLOW48)
    (hny : Iv48.mvtRem by_ gxj (Iv48.mvtAnchor by_ gxj) ≠ OVERFLOW48)
    (hnz : Iv48.mvtRem zTrim gd (Iv48.mvtAnchor zTrim gd) ≠ OVERFLOW48)
    (hsum : (va.hi.toInt : ℝ) / S48R + ((Iv48.mvtRem bx gxi (Iv48.mvtAnchor bx gxi)).toInt : ℝ) / S48R +
      ((Iv48.mvtRem by_ gxj (Iv48.mvtAnchor by_ gxj)).toInt : ℝ) / S48R +
      ((Iv48.mvtRem zTrim gd (Iv48.mvtAnchor zTrim gd)).toInt : ℝ) / S48R ≤ bound) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound := by
  have haxM := nk48_mvtAnchor_mem (g := gxi) (Int64.le_iff_toInt_le.mpr (nk48_isValid_bounds hbxV).2.1)
  have hayM := nk48_mvtAnchor_mem (g := gxj) (Int64.le_iff_toInt_le.mpr (nk48_isValid_bounds hbyV).2.1)
  have hazM := nk48_mvtAnchor_mem (g := gd) (Int64.le_iff_toInt_le.mpr (nk48_isValid_bounds hzTV).2.1)
  have hz0R : 0 ≤ (zTrim.lo.toInt : ℝ) / S48R := div_nonneg (Int.cast_nonneg_iff.mpr hzT0) S48R_pos.le
  have hz1R : (zTrim.hi.toInt : ℝ) / S48R ≤ Real.pi := (div_le_div_of_nonneg_right (Int.cast_le.mpr hzT1) S48R_pos.le).trans bnd_piLo48_lt_pi.le
  have haS := nk48_evalBoundaryAnchor48_sound hpV
    (hSi0.trans (Int64.le_iff_toInt_le.mp haxM.1)) ((Int64.le_iff_toInt_le.mp haxM.2).trans hSi1)
    (hSj0.trans (Int64.le_iff_toInt_le.mp hayM.1)) ((Int64.le_iff_toInt_le.mp hayM.2).trans hSj1)
    (nk48_encloses_of_contains (a := ⟨Iv48.mvtAnchor zTrim gd, Iv48.mvtAnchor zTrim gd⟩) ⟨le_rfl, le_rfl⟩)
    (hz0R.trans (nk48_int64_toReal_le hazM.1)) ((nk48_int64_toReal_le hazM.2).trans hz1R) hea
  have hsx := nk48_mvt_slack_hi haxM hbxV hgxiV hnx rfl
  have hsy := nk48_mvt_slack_hi hayM hbyV hgxjV hny rfl
  have hsz := nk48_mvt_slack_hi hazM hzTV hgdV hnz rfl
  have hmvt := bnd_3d_upper hpV.hQ hz0R hz1R
    ⟨nk48_int64_toReal_le haxM.1, nk48_int64_toReal_le haxM.2⟩
    ⟨nk48_int64_toReal_le hayM.1, nk48_int64_toReal_le hayM.2⟩
    ⟨nk48_int64_toReal_le hazM.1, nk48_int64_toReal_le hazM.2⟩
    (fun u hu v hv t ht => (hall u hu v hv t ht).1)
    (fun u hu v hv t ht => (hall u hu v hv t ht).2.1)
    (fun u hu v hv t ht => (hall u hu v hv t ht).2.2.1)
    (fun u hu v hv t ht => (hall u hu v hv t ht).2.2.2) hbx hby hdT
  have ha_hi := haS.2.2.2.2.2
  dsimp only [nk48Contains, trIv48, S48R] at ha_hi hmvt hsx hsy hsz hsum
  linarith only [hleT, hmvt, ha_hi, hsx.1, hsy.1, hsz.1, hsum]

private abbrev Nk48DualOk (sp : BoundarySpec) (bound xi xj d : ℝ)
    (r1 : VoronoiK2.StepRes Iv48Core.Box3_48) (r2 : Iv48Core.UBStepRes Iv48Core.Box3_48) : Prop :=
  let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  let obj := boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d)
  let BoxOk := fun (bd : ℝ) (bx : Iv48Core.Box3_48) =>
    bx.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains bx.x u → nk48Contains bx.y v → nk48Contains bx.z w →
      boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd
  (r1 = .ok → obj ≤ bound) ∧
  (∀ ax b', r1 = .split ax b' → BoxOk bound b' → obj ≤ bound) ∧
  (r2 = .ok → obj ≤ bound) ∧
  (∀ h', r2 = .raiseHi h' → obj ≤ (h'.toInt : ℝ) / S48R) ∧
  (∀ lo b', r2 = .raiseLo lo b' → ∀ bd, BoxOk bd b' → obj ≤ bd) ∧
  (∀ ax b', r2 = .split ax b' → ∀ bd, BoxOk bd b' → obj ≤ bd)

private lemma nk48_dual_ite {sp : BoundarySpec} {bound xi xj d : ℝ}
    (c : Bool) (t1 e1 : VoronoiK2.StepRes Iv48Core.Box3_48) (t2 e2 : Iv48Core.UBStepRes Iv48Core.Box3_48)
    (ht : c = true → Nk48DualOk sp bound xi xj d t1 t2)
    (he : c = false → Nk48DualOk sp bound xi xj d e1 e2) :
    Nk48DualOk sp bound xi xj d (if c = true then t1 else e1) (if c = true then t2 else e2) := by
  cases c
  · exact he rfl
  · exact ht rfl

private lemma nk48_dual_ok {sp : BoundarySpec} {bound xi xj d : ℝ}
    (h : boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
      (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d
      (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ bound) :
    Nk48DualOk sp bound xi xj d .ok .ok :=
  ⟨fun _ => h, fun _ _ h' _ => (by cases h'), fun _ => h, fun _ h' => (by cases h'), fun _ _ h' _ _ => (by cases h'), fun _ _ h' _ _ => (by cases h')⟩

private lemma nk48_bool_true_of_not_bang {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private lemma nk48_bool_of_bang_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b
  · cases h
  · rfl

private lemma nk48_step_leaf {sp : BoundarySpec} {bound xi xj d : ℝ}
    {okC refC : Bool} {splitAx : Nat} {bNext : Iv48Core.Box3_48}
    (hokL : okC = true →
      boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
        (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d
        (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ bound)
    (hred : ∀ bd, (bNext.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w →
        nk48Contains bNext.x u → nk48Contains bNext.y v → nk48Contains bNext.z w →
        boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v)
          (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w
          (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w) ≤ bd) →
      boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
        (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d
        (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ bd) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let res : VoronoiK2.StepRes Iv48Core.Box3_48 := if okC = true then .ok else if refC = true then .refute else .split splitAx bNext
    (res = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) ∧
    (∀ ax b', res = .split ax b' →
      (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w →
        nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w →
        boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bound) →
      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) := by
  cases okC <;> cases refC
  · exact ⟨fun h => (by cases h), fun _ _ h hok => (by cases h; exact hred bound hok)⟩
  · exact ⟨fun h => (by cases h), fun _ _ h _ => (by cases h)⟩
  · exact ⟨fun _ => hokL rfl, fun _ _ h _ => (by cases h)⟩
  · exact ⟨fun _ => hokL rfl, fun _ _ h _ => (by cases h)⟩

private abbrev nk48OptOk (bound48 : Int64) (o : Option Int64) : Bool :=
  match o with | some h => decide (h ≤ bound48) | none => false

private abbrev nk48OptTail (hiCap48 : Int64) (splitAx : Nat) (bNext : Iv48Core.Box3_48) (o : Option Int64) : Iv48Core.UBStepRes Iv48Core.Box3_48 :=
  match o with | some h => if h ≤ hiCap48 then .raiseHi h else .split splitAx bNext | none => .split splitAx bNext

private lemma nk48_ub_leaf_opt {sp : BoundarySpec} {bound xi xj d : ℝ} {bound48 hiCap48 : Int64}
    {bNext : Iv48Core.Box3_48} {va : Iv48} {leafHiOpt : Option Int64} {splitAx : Nat} {feas : Bool} {loAlt : Option Int64}
    (hb48 : (bound48.toInt : ℝ) / S48R ≤ bound)
    (hred : ∀ bd, (bNext.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w →
        nk48Contains bNext.x u → nk48Contains bNext.y v → nk48Contains bNext.z w →
        boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v)
          (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w
          (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w) ≤ bd) →
      boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
        (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d
        (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ bd)
    (hok_leaf : ∀ h, leafHiOpt = some h →
      boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
        (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d
        (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ (h.toInt : ℝ) / S48R) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let ubRes : Iv48Core.UBStepRes Iv48Core.Box3_48 :=
      if nk48OptOk bound48 leafHiOpt = true then .ok
      else if (feas && decide (bound48 + (2 : Int64) < va.lo)) = true then .raiseLo va.lo bNext
      else if bound48 + (2 : Int64) < va.lo then
        match loAlt with
        | some lo => .raiseLo lo bNext
        | none => nk48OptTail hiCap48 splitAx bNext leafHiOpt
      else nk48OptTail hiCap48 splitAx bNext leafHiOpt
    (ubRes = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) ∧
    (∀ h', ubRes = .raiseHi h' → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (h'.toInt : ℝ) / S48R) ∧
    (∀ lo b', ubRes = .raiseLo lo b' → ∀ bd, (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w → boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) ∧
    (∀ ax b', ubRes = .split ax b' → ∀ bd, (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w → boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) := by
  have htail : ∀ (o : Option Int64), (∀ h, o = some h → boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ (h.toInt : ℝ) / S48R) →
      let u := nk48OptTail hiCap48 splitAx bNext o
      (u = .ok → boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ bound) ∧
      (∀ h', u = .raiseHi h' → boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ (h'.toInt : ℝ) / S48R) ∧
      (∀ lo b', u = .raiseLo lo b' → ∀ bd, (b'.z.isValid = true → ∀ u' v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u' v w → nk48Contains b'.x u' → nk48Contains b'.y v → nk48Contains b'.z w → boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u') (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u') (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u') (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w) ≤ bd) → boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ bd) ∧
      (∀ ax b', u = .split ax b' → ∀ bd, (b'.z.isValid = true → ∀ u' v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u' v w → nk48Contains b'.x u' → nk48Contains b'.y v → nk48Contains b'.z w → boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u') (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u') (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u') (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w) ≤ bd) → boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ bd) := by
    intro o ho; cases o with
    | none => exact ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h bd hok => (by cases h; exact hred bd hok)⟩
    | some h =>
      dsimp only [nk48OptTail]
      by_cases hc : h ≤ hiCap48
      · rw [ite_eq_left hc]; exact ⟨fun h' => (by cases h'), fun _ h' => (by cases h'; exact ho h rfl), fun _ _ h' => (by cases h'), fun _ _ h' => (by cases h')⟩
      · rw [ite_eq_right hc]; exact ⟨fun h' => (by cases h'), fun _ h' => (by cases h'), fun _ _ h' => (by cases h'), fun _ _ h' bd hok => (by cases h'; exact hred bd hok)⟩
  have h1 : ∀ (o : Option Int64), (∀ h, o = some h → boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ (h.toInt : ℝ) / S48R) →
      nk48OptOk bound48 o = true → boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) ≤ bound := by
    intro o ho; cases o with
    | none => intro h; cases h
    | some h => intro hle; exact (ho h rfl).trans ((nk48_int64_toReal_le (decide_eq_true_eq.mp hle)).trans hb48)
  dsimp only
  by_cases hokL : nk48OptOk bound48 leafHiOpt = true
  · rw [ite_eq_left hokL]; exact ⟨fun _ => h1 leafHiOpt hok_leaf hokL, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  · rw [ite_eq_right hokL]
    by_cases h2 : (feas && decide (bound48 + (2 : Int64) < va.lo)) = true
    · rw [ite_eq_left h2]; exact ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ h bd hok => (by cases h; exact hred bd hok), fun _ _ h => (by cases h)⟩
    · rw [ite_eq_right h2]
      by_cases h3 : bound48 + (2 : Int64) < va.lo
      · rw [ite_eq_left h3]; cases loAlt with
        | some lo => exact ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ h bd hok => (by cases h; exact hred bd hok), fun _ _ h => (by cases h)⟩
        | none => exact htail leafHiOpt hok_leaf
      · rw [ite_eq_right h3]; exact htail leafHiOpt hok_leaf

set_option maxHeartbeats 1600000 in
private theorem nk48_bnd_step_cases {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {c2Ok : Bool} (hpV : BoundaryIv48Valid sp p (Iv48Core.toBoundaryIv48 p c2Ok) c2Ok)
    (hU : AtScaleU30 sp) {bound48 : Int64} {bound : ℝ} (hb48 : (bound48.toInt : ℝ) / S48R ≤ bound)
    (hdiag : ∀ {s etaI : ℝ}, (sp.qNum : ℝ) / (sp.qDen : ℝ) - 1 ≤ s →
      s ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1) → 0 ≤ etaI → etaI ≤ Real.pi →
      boundaryObj sp s s (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) 0 etaI ≤ bound)
    (hc2 : (Iv48Core.toBoundaryIv48 p c2Ok).corner2AlphaOk = true → sp.cutMult = 0 ∧
      boundaryObj sp (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1)) (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
        (alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ))) (alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
        (2 * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
        (geomEtaI (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1)) (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
          (2 * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))) ≤ bound)
    {b : Iv48Core.Box3_48} {hiCap48 : Int64} :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let BoxOk : ℝ → Iv48Core.Box3_48 → Prop := fun bd bx =>
      bx.z.isValid = true → ∀ xi xj d, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d →
        nk48Contains bx.x xi → nk48Contains bx.y xj → nk48Contains bx.z d →
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd
    (Iv48Core.boundaryStepBox48 (Iv48Core.toBoundaryIv48 p c2Ok) bound48 b = .ok → BoxOk bound b) ∧
    (∀ ax b', Iv48Core.boundaryStepBox48 (Iv48Core.toBoundaryIv48 p c2Ok) bound48 b = .split ax b' → BoxOk bound b' → BoxOk bound b) ∧
    (Iv48Core.boundaryStepBoxUB48 (Iv48Core.toBoundaryIv48 p c2Ok) bound48 hiCap48 b = .ok → BoxOk bound b) ∧
    (∀ h', Iv48Core.boundaryStepBoxUB48 (Iv48Core.toBoundaryIv48 p c2Ok) bound48 hiCap48 b = .raiseHi h' → BoxOk ((h'.toInt : ℝ) / S48R) b) ∧
    (∀ lo b', Iv48Core.boundaryStepBoxUB48 (Iv48Core.toBoundaryIv48 p c2Ok) bound48 hiCap48 b = .raiseLo lo b' → ∀ bd, BoxOk bd b' → BoxOk bd b) ∧
    (∀ ax b', Iv48Core.boundaryStepBoxUB48 (Iv48Core.toBoundaryIv48 p c2Ok) bound48 hiCap48 b = .split ax b' → ∀ bd, BoxOk bd b' → BoxOk bd b) := by
  set p48 := Iv48Core.toBoundaryIv48 p c2Ok
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hSpos := S48R_pos; have hQ := hpV.hQ
  have hdiag_dm : ∀ e : ℝ, 0 ≤ e → e ≤ Real.pi →
      boundaryObj sp (sOfX Q (xMax Q)) (sOfX Q (xMax Q)) (alphaMax Q) (alphaMax Q) 0 e ≤ bound := fun e he0 he1 => by
    have hsm := nk48_sOfX_xMax hQ
    have hbm : betaOfS Q (Real.sqrt (Q ^ 2 - 1)) = alphaMax Q := by
      rw [← hsm, ← betaOfX_eq_betaOfS hQ (by unfold xMax; exact Real.arccos_nonneg _) (by unfold xMax; exact le_rfl), nk48_betaOfX_xMax hQ]
    rw [hsm, ← hbm]; exact hdiag (by refine Real.le_sqrt_of_sq_le ?_; nlinarith) le_rfl he0 he1
  have hall : ∀ (xi xj d : ℝ) (hzV : b.z.isValid = true) (hdom : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d)
      (hxi : nk48Contains b.x xi) (hxj : nk48Contains b.y xj) (hd : nk48Contains b.z d),
      (Iv48Core.boundaryStepBox48 p48 bound48 b = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) ∧
      (∀ ax b', Iv48Core.boundaryStepBox48 p48 bound48 b = .split ax b' →
        (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w →
          boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bound) →
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) ∧
      (Iv48Core.boundaryStepBoxUB48 p48 bound48 hiCap48 b = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) ∧
      (∀ h', Iv48Core.boundaryStepBoxUB48 p48 bound48 hiCap48 b = .raiseHi h' → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (h'.toInt : ℝ) / S48R) ∧
      (∀ lo b', Iv48Core.boundaryStepBoxUB48 p48 bound48 hiCap48 b = .raiseLo lo b' → ∀ bd,
        (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w →
          boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) →
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) ∧
      (∀ ax b', Iv48Core.boundaryStepBoxUB48 p48 bound48 hiCap48 b = .split ax b' → ∀ bd,
        (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w →
          boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) →
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) := by
    intro xi xj d hzV hdom hxi hxj hd
    rcases hdom with ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, henf, hdAng, hlmax, hr2p⟩
    have hdom' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d := ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, henf, hdAng, hlmax, hr2p⟩
    have hsi_pos := sOfX_pos (x := xi) hQ; have hsj_pos := sOfX_pos (x := xj) hQ
    have hdm_hi := (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cDMax) hpV.vDMax).2
    have hb_ok : (b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo) = false := by
      have h1 : ¬(b.x.hi < b.x.lo) := fun h => absurd (Int64.lt_iff_toInt_lt.mp h) (not_lt.mpr (by exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp (hxi.1.trans hxi.2)))
      have h2 : ¬(b.y.hi < b.y.lo) := fun h => absurd (Int64.lt_iff_toInt_lt.mp h) (not_lt.mpr (by exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp (hxj.1.trans hxj.2)))
      have h3 : ¬(b.z.hi < b.z.lo) := fun h => absurd (Int64.lt_iff_toInt_lt.mp h) (not_lt.mpr (by exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp (hd.1.trans hd.2)))
      simp [h1, h2, h3]
    have hd_ok : (b.z.hi < (0 : Int64) || p48.dMax.hi < b.x.lo || p48.dMax.hi < b.y.lo) = false := by
      have h1 : (0 : Int) ≤ b.z.hi.toInt := by exact_mod_cast (div_nonneg_iff.mp (hd0.trans hd.2)).elim (·.1) (fun h => by linarith [hSpos])
      have h1' : ¬(b.z.hi < (0 : Int64)) := fun h => absurd (Int64.lt_iff_toInt_lt.mp h) (not_lt.mpr (by rw [Int64.toInt_zero]; exact h1))
      have h2' : ¬(p48.dMax.hi < b.x.lo) := fun h => absurd (Int64.lt_iff_toInt_lt.mp h) (not_lt.mpr (by exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp (hxi.1.trans (hxi1.trans hdm_hi))))
      have h3' : ¬(p48.dMax.hi < b.y.lo) := fun h => absurd (Int64.lt_iff_toInt_lt.mp h) (not_lt.mpr (by exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp (hxj.1.trans (hxj1.trans hdm_hi))))
      simp [h1', h2', h3']
    set bx : Iv48 := ⟨b.x.lo, min b.x.hi p48.dMax.hi⟩
    set by_ : Iv48 := ⟨b.y.lo, min b.y.hi p48.dMax.hi⟩
    have hbx : nk48Contains bx xi := ⟨hxi.1, by dsimp only [bx, nk48Contains, trIv48]; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg hSpos.le]; exact le_min hxi.2 (hxi1.trans hdm_hi)⟩
    have hby : nk48Contains by_ xj := ⟨hxj.1, by dsimp only [by_, nk48Contains, trIv48]; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg hSpos.le]; exact le_min hxj.2 (hxj1.trans hdm_hi)⟩
    rw [Iv48Core.boundaryStepBox48.eq_def, Iv48Core.boundaryStepBoxUB48.eq_def]
    dsimp only
    rw [show (b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo) = false from hb_ok,
        show (b.z.hi < (0 : Int64) || p48.dMax.hi < b.x.lo || p48.dMax.hi < b.y.lo) = false from hd_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfail : ∀ {bOut : Iv48Core.Box3_48} (_hred : ∀ bd,
        (bOut.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains bOut.x u → nk48Contains bOut.y v → nk48Contains bOut.z w →
          boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) →
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd)
        (a1 a2 : Nat),
      (VoronoiK2.StepRes.split a1 bOut = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) ∧
      (∀ ax b', VoronoiK2.StepRes.split a1 bOut = .split ax b' →
        (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w →
          boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bound) →
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) ∧
      (Iv48Core.UBStepRes.split a2 bOut = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) ∧
      (∀ h', Iv48Core.UBStepRes.split a2 bOut = .raiseHi h' → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (h'.toInt : ℝ) / S48R) ∧
      (∀ lo b', Iv48Core.UBStepRes.split a2 bOut = .raiseLo lo b' → ∀ bd,
        (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w →
          boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) →
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) ∧
      (∀ ax b', Iv48Core.UBStepRes.split a2 bOut = .split ax b' → ∀ bd,
        (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w →
          boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) →
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) :=
      fun hred _ _ =>
      ⟨by rintro ⟨⟩,
       by rintro _ _ ⟨⟩ hok; exact hred _ hok,
       by rintro ⟨⟩,
       by rintro _ ⟨⟩,
       by rintro _ _ ⟨⟩ _ _,
       by rintro _ _ ⟨⟩ bd hok; exact hred bd hok⟩
    cases hbi : Iv48Core.evalSBetaIv48 p48 bx with
    | none => exact hfail (fun _ hok => hok hzV xi xj d hdom' hxi hxj hd) _ _
    | some bi =>
      cases hbj : Iv48Core.evalSBetaIv48 p48 by_ with
      | none => exact hfail (fun _ hok => hok hzV xi xj d hdom' hxi hxj hd) _ _
      | some bj =>
        dsimp only
        have hSi := nk48_evalSBetaIv48_sound hpV hbi; have hSj := nk48_evalSBetaIv48_sound hpV hbj
        have hBsi := nk48_evalSBetaIv48_s_bounds hpV hU hbi; have hBsj := nk48_evalSBetaIv48_s_bounds hpV hU hbj
        have hci := hSi.2.2.2.2.2.2.2.2 hbx; have hcj := hSj.2.2.2.2.2.2.2.2 hby
        have hbi_c := nk48_contains_of_valid hci.2.1 hSi.2.2.2.2.2.1
        have hbj_c := nk48_contains_of_valid hcj.2.1 hSj.2.2.2.2.2.1
        have hal_le : p48.alpha.hi.toInt ≤ 2305843009213693952 / 2 := by
          have h1 := hpV.hCutBd
          have h2 : (2 : Int) ≤ Int.ofNat (2 + p48.cutMult) := Int.ofNat_le.mpr (Nat.le_add_right 2 _)
          have h3 : 0 ≤ p48.alpha.hi.toInt := hSi.2.2.2.2.2.2.1.trans ((nk48_isValid_bounds hSi.2.2.2.2.2.1).2.1.trans hSi.2.2.2.2.2.2.2.1)
          have h4 := mul_le_mul_of_nonneg_right h2 h3
          omega
        have hbi_lo0 := hSi.2.2.2.2.2.2.1
        have hbi_hiA := hSi.2.2.2.2.2.2.2.1
        have hbi_ord := (nk48_isValid_bounds hSi.2.2.2.2.2.1).2.1
        have hbj_lo0 := hSj.2.2.2.2.2.2.1
        have hbj_hiA := hSj.2.2.2.2.2.2.2.1
        have hbj_ord := (nk48_isValid_bounds hSj.2.2.2.2.2.1).2.1
        set dAngLo := bi.beta.lo + p48.cutTermLo + bj.beta.lo
        set dAngHi := min Iv48Core.piHi48 (bi.beta.hi + p48.cutTermHi + bj.beta.hi)
        have hAngLoS := nk48_sum3_toReal (a := bi.beta.lo) (b := p48.cutTermLo) (c := bj.beta.lo)
          ⟨by omega, by omega⟩ hpV.hCutLoBd ⟨by omega, by omega⟩
        have hAngHiS := nk48_sum3_toReal (a := bi.beta.hi) (b := p48.cutTermHi) (c := bj.beta.hi)
          ⟨by omega, by omega⟩ hpV.hCutHiBd ⟨by omega, by omega⟩
        have hdAng_lo_le : ∀ u v, nk48Contains bx u → nk48Contains by_ v →
            (dAngLo.toInt : ℝ) / S48R ≤ betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v := fun u v hu hv => by
          rw [hAngLoS]
          have h1 := (nk48_contains_of_valid (hSi.2.2.2.2.2.2.2.2 hu).2.1 hSi.2.2.2.2.2.1).1
          have h2 := (nk48_contains_of_valid (hSj.2.2.2.2.2.2.2.2 hv).2.1 hSj.2.2.2.2.2.1).1
          dsimp only [nk48Contains, trIv48] at h1 h2
          linarith only [h1, h2, hpV.hCutLo]
        have hdAng_hi_ge : ∀ u v, nk48Contains bx u → nk48Contains by_ v →
            betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v ≤ ((bi.beta.hi + p48.cutTermHi + bj.beta.hi).toInt : ℝ) / S48R := fun u v hu hv => by
          rw [hAngHiS]
          have h1 := (nk48_contains_of_valid (hSi.2.2.2.2.2.2.2.2 hu).2.1 hSi.2.2.2.2.2.1).2
          have h2 := (nk48_contains_of_valid (hSj.2.2.2.2.2.2.2.2 hv).2.1 hSj.2.2.2.2.2.1).2
          dsimp only [nk48Contains, trIv48] at h1 h2
          linarith only [h1, h2, hpV.hCutHi]
        have hd_le_angHi : d ≤ (dAngHi.toInt : ℝ) / S48R := by
          dsimp only [dAngHi]; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg hSpos.le]
          exact le_min (hd1.trans pi48_bounds.2) (hdAng.trans (hdAng_hi_ge xi xj hbx hby))
        set dLoAng := if p48.enforceLo then max (0 : Int64) (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi)) else (0 : Int64)
        set dLoHi := if p48.enforceLo then max (0 : Int64) (max (bi.beta.hi - bj.beta.lo) (bj.beta.hi - bi.beta.lo)) else (0 : Int64)
        have hbb1 : (bi.beta.lo - bj.beta.hi).toInt = bi.beta.lo.toInt - bj.beta.hi.toInt :=
          int64_toInt_sub (by omega) (by omega)
        have hbb2 : (bj.beta.lo - bi.beta.hi).toInt = bj.beta.lo.toInt - bi.beta.hi.toInt :=
          int64_toInt_sub (by omega) (by omega)
        have hbb3 : (bi.beta.hi - bj.beta.lo).toInt = bi.beta.hi.toInt - bj.beta.lo.toInt :=
          int64_toInt_sub (by omega) (by omega)
        have hbb4 : (bj.beta.hi - bi.beta.lo).toInt = bj.beta.hi.toInt - bi.beta.lo.toInt :=
          int64_toInt_sub (by omega) (by omega)
        have hdLo_nn : 0 ≤ dLoAng.toInt := by
          dsimp only [dLoAng]; cases p48.enforceLo
          · simp [Int64.toInt_zero]
          · rw [ite_eq_left rfl, nk48_int64_toInt_max, Int64.toInt_zero]; exact le_max_left _ _
        have hdLo_le_d : (dLoAng.toInt : ℝ) / S48R ≤ d := by
          dsimp only [dLoAng]; cases hE : p48.enforceLo
          · simp [Int64.toInt_zero, hd0]
          · rw [ite_eq_left rfl, nk48_int64_toInt_max, nk48_int64_toInt_max, Int64.toInt_zero, Int.cast_max, Int.cast_max, max_div_of_nonneg hSpos.le, max_div_of_nonneg hSpos.le]
            refine max_le (by simpa using hd0) (max_le ?_ ?_)
            · rw [hbb1, Int.cast_sub, sub_div]; dsimp only [nk48Contains, trIv48, S48R] at hbi_c hbj_c ⊢; linarith only [hbi_c.1, hbj_c.2, (abs_le.mp (henf (hpV.hEnf.symm.trans hE))).2]
            · rw [hbb2, Int.cast_sub, sub_div]; dsimp only [nk48Contains, trIv48, S48R] at hbi_c hbj_c ⊢; linarith only [hbj_c.1, hbi_c.2, (abs_le.mp (henf (hpV.hEnf.symm.trans hE))).1]
        have hdLoHi_ge : ∀ u v, nk48Contains bx u → nk48Contains by_ v → sp.enforceLo = true →
            |betaOfX Q u - betaOfX Q v| ≤ (dLoHi.toInt : ℝ) / S48R := fun u v hu hv hE => by
          dsimp only [dLoHi]; rw [hpV.hEnf, hE, ite_eq_left rfl, nk48_int64_toInt_max, nk48_int64_toInt_max, Int64.toInt_zero, Int.cast_max, Int.cast_max, max_div_of_nonneg hSpos.le, max_div_of_nonneg hSpos.le]
          refine abs_le.mpr ⟨?_, ?_⟩
          · have h3 : (bj.beta.hi.toInt : ℝ) / S48R - (bi.beta.lo.toInt : ℝ) / S48R ≤
                max (0 : ℝ) (max (((bi.beta.hi - bj.beta.lo).toInt : ℝ) / S48R) (((bj.beta.hi - bi.beta.lo).toInt : ℝ) / S48R)) := by
              rw [hbb4, ← sub_div, ← Int.cast_sub]; exact (le_max_right _ _).trans (le_max_right _ _)
            have hu1 := (nk48_contains_of_valid (hSi.2.2.2.2.2.2.2.2 hu).2.1 hSi.2.2.2.2.2.1).1
            have hv2 := (nk48_contains_of_valid (hSj.2.2.2.2.2.2.2.2 hv).2.1 hSj.2.2.2.2.2.1).2
            dsimp only [nk48Contains, trIv48, S48R, Q] at hu1 hv2 h3 ⊢; simp only [Int.cast_zero, zero_div]; linarith only [hu1, hv2, h3]
          · have h3 : (bi.beta.hi.toInt : ℝ) / S48R - (bj.beta.lo.toInt : ℝ) / S48R ≤
                max (0 : ℝ) (max (((bi.beta.hi - bj.beta.lo).toInt : ℝ) / S48R) (((bj.beta.hi - bi.beta.lo).toInt : ℝ) / S48R)) := by
              rw [hbb3, ← sub_div, ← Int.cast_sub]; exact (le_max_left _ _).trans (le_max_right _ _)
            have hu2 := (nk48_contains_of_valid (hSi.2.2.2.2.2.2.2.2 hu).2.1 hSi.2.2.2.2.2.1).2
            have hv1 := (nk48_contains_of_valid (hSj.2.2.2.2.2.2.2.2 hv).2.1 hSj.2.2.2.2.2.1).1
            dsimp only [nk48Contains, trIv48, S48R, Q] at hu2 hv1 h3 ⊢; simp only [Int.cast_zero, zero_div]; linarith only [hu2, hv1, h3]
        set zLo0 := max b.z.lo dLoAng; set zHi0 := min b.z.hi dAngHi
        have hz0_ge_nn : 0 ≤ zLo0.toInt := by rw [nk48_int64_toInt_max]; exact le_trans hdLo_nn (le_max_right _ _)
        have hd_z0 : nk48Contains ⟨zLo0, zHi0⟩ d :=
          ⟨by dsimp only [nk48Contains, trIv48, zLo0]; rw [nk48_int64_toInt_max, Int.cast_max, max_div_of_nonneg hSpos.le]; exact max_le hd.1 hdLo_le_d,
           by dsimp only [nk48Contains, trIv48, zHi0]; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg hSpos.le]; exact le_min hd.2 hd_le_angHi⟩
        have hnz0 : ¬(zHi0 < zLo0) := fun hlt => not_le.mpr (Int64.lt_iff_toInt_lt.mp hlt) (by exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp (hd_z0.1.trans hd_z0.2))
        simp only [hnz0, ↓reduceIte]
        set sd2HiVal : Int64 := min Iv48Core.S48 (Iv48Core.cdivPos64 zHi0 2)
        set dsMax : Int64 := max (Iv48Core.absU64 (bi.s.hi - bj.s.lo)).toInt64 (Iv48Core.absU64 (bj.s.hi - bi.s.lo)).toInt64
        set r2Est := Iv48.add (Iv48.sq ⟨dsMax, dsMax⟩) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq ⟨sd2HiVal, sd2HiVal⟩)))
        have hdLen_spec : ∃ dLenRes : Option (Int64 × Int64 × Bool),
            dLenRes = (if r2Est.isValid && decide (r2Est.hi ≤ p48.lMaxSq.lo) then some (Iv48Core.piHi48, Iv48Core.piHi48, false) else Iv48Core.computeDLenBounds48 p48 bi bj) ∧
            match dLenRes with
            | none => False
            | some (dlLo, dlHi, smooth) =>
              d ≤ (dlHi.toInt : ℝ) / S48R ∧
              (∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → t ≤ (min zHi0 dlHi).toInt / S48R → t ≤ (dlLo.toInt : ℝ) / S48R → chordSq (sOfX Q xi) (sOfX Q xj) t ≤ (sp.lMaxSq : ℝ)) ∧
              (smooth = true → (⟨dlLo, dlHi⟩ : Iv48).isValid = true ∧ 0 ≤ dlLo.toInt ∧
                let c := (sOfX Q xi ^ 2 + sOfX Q xj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q xi * sOfX Q xj);
                -1 < c ∧ c < 1 ∧ nk48Contains ⟨dlLo, dlHi⟩ (Real.arccos c) ∧ d ≤ Real.arccos c) := by
          by_cases hest : (r2Est.isValid && decide (r2Est.hi ≤ p48.lMaxSq.lo)) = true
          · obtain ⟨hrV, hrle⟩ := Bool.and_eq_true_iff.mp hest
            have hok := nk48_bnd_r2Est_ok hpV hU hbi hbj (hz0_ge_nn.trans (by_contra fun h => hnz0 (Int64.lt_iff_toInt_lt.mpr (lt_of_not_ge h))))
              (by dsimp only [zHi0]; rw [nk48_int64_toInt_min]; exact min_le_of_right_le (by dsimp only [dAngHi]; rw [nk48_int64_toInt_min]; exact min_le_left _ _))
              hbx hby hrV (decide_eq_true_eq.mp hrle)
            exact ⟨some (Iv48Core.piHi48, Iv48Core.piHi48, false), (ite_eq_left hest).symm, hd1.trans pi48_bounds.2,
              fun t ht0 _ htz _ => hok t ht0 (htz.trans (div_le_div_of_nonneg_right (by rw [nk48_int64_toInt_min]; exact Int.cast_le.mpr (min_le_left _ _)) hSpos.le)), fun h => by cases h⟩
          · have hdl := nk48_computeDLenBounds48_sound hpV hsi_pos hsj_pos hd0 hd1 hci.1 hcj.1 hSi.2.2.2.2.1 hSj.2.2.2.2.1 hBsi hBsj hlmax
            cases hcd : Iv48Core.computeDLenBounds48 p48 bi bj with
            | none => rw [hcd] at hdl; exact hdl.elim
            | some triple =>
              rcases triple with ⟨dlLo, dlHi, sm⟩; rw [hcd] at hdl
              refine ⟨some (dlLo, dlHi, sm), by rw [ite_eq_right hest], hdl.1, fun t ht0 ht1 _ htl => hdl.2.1 t ht0 ht1 htl, fun hsm => ?_⟩
              have hs := hdl.2.2 hsm
              have hval_lo : (⟨dlLo, dlHi⟩ : Iv48).isValid = true ∧ 0 ≤ dlLo.toInt := by
                unfold Iv48Core.computeDLenBounds48 at hcd
                by_cases hrh : p48.lMaxSq.hi - (Iv48.sq ⟨max (0 : Int64) (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi)), max (0 : Int64) (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi))⟩).lo < (0 : Int64)
                · rw [ite_eq_left hrh] at hcd; cases hcd
                · rw [ite_eq_right hrh] at hcd; dsimp only at hcd
                  cases hd0' : Iv48.div (Iv48.sub (Iv48.add (Iv48.sq bi.s) (Iv48.sq bj.s)) p48.lMaxSq) (Iv48.scale2 (Iv48.mul bi.s bj.s)) with
                  | none => rw [hd0'] at hcd; simp only [Option.some.injEq, Prod.mk.injEq] at hcd; rw [← hcd.2.2] at hsm; cases hsm
                  | some cIv =>
                    rw [hd0'] at hcd; dsimp only at hcd
                    by_cases hgt : Iv48Core.S48 < cIv.lo
                    · rw [ite_eq_left hgt] at hcd; cases hcd
                    · rw [ite_eq_right hgt] at hcd
                      by_cases hlt : cIv.hi ≤ -Iv48Core.S48
                      · rw [ite_eq_left hlt] at hcd; simp only [Option.some.injEq, Prod.mk.injEq] at hcd; rw [← hcd.2.2] at hsm; cases hsm
                      · rw [ite_eq_right hlt] at hcd
                        cases ha0 : Iv48.acos (Iv48.clampUnit cIv) with
                        | none => rw [ha0] at hcd; simp only [Option.some.injEq, Prod.mk.injEq] at hcd; rw [← hcd.2.2] at hsm; cases hsm
                        | some dIv =>
                          rw [ha0] at hcd; simp only [Option.some.injEq, Prod.mk.injEq] at hcd
                          have hcd_eq : dIv = ⟨dlLo, dlHi⟩ := by cases hcd.1; cases hcd.2.1; rfl
                          have hcV := nk48_div_isValid hd0'
                          have hcl_lo_le1 : (cIv.lo.toInt : ℝ) / S48R ≤ 1 := by
                            have h1 : cIv.lo.toInt ≤ Iv48Core.S48.toInt := by_contra fun h => hgt (Int64.lt_iff_toInt_lt.mpr (lt_of_not_ge h))
                            have h2 := nk48_int64_toReal_le (Int64.le_iff_toInt_le.mpr h1)
                            rw [nk48_S48_toInt, nk48_S48R_eq] at h2; norm_num at h2; exact h2
                          have hcl_hi_ge : (-1 : ℝ) ≤ (cIv.hi.toInt : ℝ) / S48R := by
                            have h1 : (-Iv48Core.S48).toInt ≤ cIv.hi.toInt := by_contra fun h => hlt (Int64.le_iff_toInt_le.mpr (le_of_lt (lt_of_not_ge h)))
                            have h2 := nk48_int64_toReal_le (Int64.le_iff_toInt_le.mpr h1)
                            rw [int64_toInt_neg (by rw [nk48_S48_toInt]; norm_num), nk48_S48_toInt, nk48_S48R_eq] at h2; norm_num at h2; exact h2
                          have hcl_ord := nk48_int64_toReal_le (Int64.le_iff_toInt_le.mpr (nk48_isValid_bounds hcV).2.1)
                          have hclE : nk48Encloses (Iv48.clampUnit cIv) (max (-1 : ℝ) ((cIv.lo.toInt : ℝ) / S48R)) :=
                            nk48_clampUnit (nk48_encloses_of_contains ⟨le_max_right _ _, max_le hcl_hi_ge hcl_ord⟩) (le_max_left _ _) (max_le (by norm_num) hcl_lo_le1)
                          exact ⟨hcd_eq ▸ (nk48_acos hclE ha0).1.1, by rw [← hcd.1]; exact nk48_acos_lo_nn ha0⟩
              exact ⟨hval_lo.1, hval_lo.2, hs⟩
        obtain ⟨dLenRes, hdLen_eq, hdLen_pf⟩ := hdLen_spec
        rw [show (if r2Est.isValid && decide (r2Est.hi ≤ p48.lMaxSq.lo) then some (Iv48Core.piHi48, Iv48Core.piHi48, false) else Iv48Core.computeDLenBounds48 p48 bi bj) = dLenRes from hdLen_eq.symm]
        cases dLenRes with
        | none => exact hdLen_pf.elim
        | some triple =>
          rcases triple with ⟨dLenLo, dLenHi, dLenSmooth⟩; dsimp only
          set zHi := min zHi0 dLenHi
          have hd_z : nk48Contains ⟨zLo0, zHi⟩ d :=
            ⟨hd_z0.1, by dsimp only [nk48Contains, trIv48, zHi]; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg hSpos.le]; exact le_min hd_z0.2 hdLen_pf.1⟩
          have hnz : ¬(zHi < zLo0) := fun hlt => not_le.mpr (Int64.lt_iff_toInt_lt.mp hlt) (by exact_mod_cast (div_le_div_iff_of_pos_right hSpos).mp (hd_z.1.trans hd_z.2))
          simp only [hnz, ↓reduceIte]
          let zIv : Iv48 := ⟨zLo0, zHi⟩
          have hzIv_le_z : zIv.hi ≤ b.z.hi := Int64.le_iff_toInt_le.mpr (by dsimp only [zIv, zHi, zHi0]; rw [nk48_int64_toInt_min, nk48_int64_toInt_min]; exact (min_le_left _ _).trans (min_le_left _ _))
          have hzIv_ge_z : b.z.lo ≤ zIv.lo := Int64.le_iff_toInt_le.mpr (by dsimp only [zIv, zLo0]; rw [nk48_int64_toInt_max]; exact le_max_left _ _)
          have hzIvV : zIv.isValid = true := nk48_isValid_mk ((nk48_isValid_bounds hzV).1.trans (Int64.le_iff_toInt_le.mp hzIv_ge_z))
            (by_contra fun h => hnz (Int64.lt_iff_toInt_lt.mpr (lt_of_not_ge h))) ((Int64.le_iff_toInt_le.mp hzIv_le_z).trans (nk48_isValid_bounds hzV).2.2)
          let b' : Iv48Core.Box3_48 := ⟨b.x, b.y, zIv⟩
          have hsd := nk48_sin (nk48_encloses_of_contains hd_z)
          have hsd2sq := nk48_sq (nk48_sin (nk48_half (nk48_encloses_of_contains hd_z)))
          let ds := Iv48.sub bi.s bj.s
          let r2 := Iv48.add (Iv48.sq ds) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq (Iv48.sin (Iv48.half zIv)))))
          have hr2E : nk48Encloses r2 (chordSq (sOfX Q xi) (sOfX Q xj) d) :=
            nk48_encloses_of_eq (nk48_add (nk48_sq (nk48_sub hci.1 hcj.1)) (nk48_scale4 (nk48_mul (nk48_mul hci.1 hcj.1) hsd2sq))) (by unfold chordSq; ring)
          by_cases hnr2 : (!r2.isValid) = true
          · have hnr2' := hnr2; dsimp only [r2, ds, zIv] at hnr2'
            simp only [hnr2', ↓reduceIte]; exact hfail (bOut := b') (fun _ hok => hok hzIvV xi xj d hdom' hxi hxj hd_z) _ _
          · have hnr2F : (!r2.isValid) = false := Bool.eq_false_iff.mpr hnr2
            dsimp only [r2, ds, zIv] at hnr2F
            simp only [hnr2F, Bool.false_eq_true, ↓reduceIte]
            have hr2V : r2.isValid = true := nk48_bool_true_of_not hnr2
            by_cases hlm : p48.lMaxSq.hi < r2.lo
            · exfalso
              have h1 := (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cLMaxSq) hpV.vLMaxSq).2
              have h2 := (nk48_contains_of_valid hr2E hr2V).1
              have h3 : (p48.lMaxSq.hi.toInt : ℝ) / S48R < (r2.lo.toInt : ℝ) / S48R := div_lt_div_of_pos_right (Int.cast_lt.mpr (Int64.lt_iff_toInt_lt.mp hlm)) hSpos
              dsimp only [nk48Contains, trIv48, S48R] at h1 h2 h3 hlmax
              linarith only [h1, h2, h3, hlmax]
            · have hlm' := hlm; dsimp only [r2, ds, zIv] at hlm'
              simp only [hlm', ↓reduceIte]
              let r2cl := Iv48.clamp r2 0 p48.lMaxSq.hi
              have hr2clE := nk48_clamp (lo := (0 : Int64)) (hi := p48.lMaxSq.hi) hr2E
                (by rw [Int64.toInt_zero, Int.cast_zero, zero_div]; exact hr2p.le)
                (hlmax.trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cLMaxSq) hpV.vLMaxSq).2)
              have hsd' : nk48Encloses (Iv48.sinCosIv zIv).1 (Real.sin d) := nk48_sin (nk48_encloses_of_contains hd_z)
              have hdyiE : nk48Encloses (Iv48.mul bj.s (Iv48.sinCosIv zIv).1) (sOfX Q xj * Real.sin d) := nk48_mul hcj.1 hsd'
              have hdyjE : nk48Encloses (Iv48.mul bi.s (Iv48.sinCosIv zIv).1) (sOfX Q xi * Real.sin d) := nk48_mul hci.1 hsd'
              cases hsq : Iv48.sqrt (Iv48.quarter r2cl) with
              | none => exact hfail (bOut := b') (fun _ hok => hok hzIvV xi xj d hdom' hxi hxj hd_z) _ _
              | some ell =>
                dsimp only
                have hellE := (nk48_sqrt (nk48_quarter hr2clE) hsq).1; have hellV := nk48_sqrt_isValid hsq
                let dxi := Iv48.add ds (Iv48.scale2 (Iv48.mul bj.s (Iv48.sq (Iv48.sin (Iv48.half zIv)))))
                let dxj := Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul bi.s (Iv48.sq (Iv48.sin (Iv48.half zIv)))))
                let dyi := Iv48.mul bj.s (Iv48.sinCosIv zIv).1; let dyj := Iv48.mul bi.s (Iv48.sinCosIv zIv).1
                have hdxi : nk48Encloses dxi (dxI (sOfX Q xi) (sOfX Q xj) d) :=
                  nk48_encloses_of_eq (nk48_add (nk48_sub hci.1 hcj.1) (nk48_scale2 (nk48_mul hcj.1 hsd2sq))) (by unfold dxI; ring)
                have hdxj : nk48Encloses dxj (dxJ (sOfX Q xi) (sOfX Q xj) d) :=
                  nk48_encloses_of_eq (nk48_add (nk48_neg (nk48_sub hci.1 hcj.1)) (nk48_scale2 (nk48_mul hci.1 hsd2sq))) (by unfold dxJ; ring)
                have hbrS := DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64.evalEtaBranch48_sound hsi_pos.le hsj_pos.le hd0 hd1 hdxi hdxj hdyiE hdyjE hr2E
                dsimp only at hbrS
                cases hbr_eq : Iv48Core.evalEtaBranch48 dxi dxj dyi dyj r2 with
                | mk branch etaAng0 =>
                  let etaAng := if (branch == 0) = true then match Iv48Core.diagEtaClamp48 p48 bx by_ (min bi.s.lo bj.s.lo) zIv.hi with | some cl => cl | none => etaAng0 else etaAng0
                  have hnat_or_dm : (Iv48Core.boundaryNatOk48 p48 bound48 bi.s bj.s bi.beta bj.beta zIv r2cl ell branch etaAng ||
                       Iv48Core.dMaxCornerDomOk48 p48 bx by_ bi bj zIv r2cl ell) = true →
                      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound := by
                    intro hor
                    rw [hbr_eq] at hbrS
                    rcases Bool.or_eq_true_iff.mp hor with hnat | hdm
                    · have heta : if branch = 2 then nk48Encloses etaAng (Real.pi - d - geomEtaI (sOfX Q xi) (sOfX Q xj) d)
                          else nk48Encloses etaAng (geomEtaI (sOfX Q xi) (sOfX Q xj) d) := by
                        by_cases hb0 : (branch == 0) = true
                        · have hne : branch ≠ 2 := by rw [beq_iff_eq.mp hb0]; decide
                          rw [ite_eq_right hne]; dsimp only [etaAng]; rw [ite_eq_left hb0]
                          cases hcl : Iv48Core.diagEtaClamp48 p48 bx by_ (min bi.s.lo bj.s.lo) zIv.hi with
                          | some cl =>
                            have hsm_le : ((min bi.s.lo bj.s.lo).toInt : ℝ) / S48R ≤ min (sOfX Q xi) (sOfX Q xj) := by
                              rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg hSpos.le]
                              exact min_le_min (nk48_contains_of_valid hci.1 hSi.2.2.2.2.1).1 (nk48_contains_of_valid hcj.1 hSj.2.2.2.2.1).1
                            exact nk48_diagEtaClamp48_sound hpV hcl hbx hby hd0 hd_z.2 (hsm_le.trans (min_le_right _ _)) henf hr2p
                          | none => exact (hbrS.2.2 hne).1 hr2p
                        · dsimp only [etaAng]; rw [ite_eq_right hb0]
                          by_cases hb2 : branch = 2
                          · rw [ite_eq_left hb2]; exact hbrS.2.1 hb2
                          · rw [ite_eq_right hb2]; exact (hbrS.2.2 hb2).1 hr2p
                      exact (nk48_boundaryNatOk48_sound hpV hsi_pos.le hsj_pos.le hd0 hd1 hci.1 hcj.1 hci.2.1 hcj.2.1 hd_z hzIvV hr2clE hellE hellV heta hnat).trans hb48
                    · have hsum := nk48_geomEtaI_add_d_le_pi hsi_pos hsj_pos hd0 hd1
                      exact nk48_dMaxCornerDomOk48_sound hpV hdiag_dm (nk48_sOfX_xMax hQ)
                        hsi_pos.le hsj_pos.le (nk48_sOfX_le_sMax hQ hxi0 hxi1) (nk48_sOfX_le_sMax hQ hxj0 hxj1)
                        (betaOfX_mem hQ hxi0 hxi1).2 (betaOfX_mem hQ hxj0 hxj1).2
                        hd0 hd1 (Real.arccos_nonneg _) (Real.arccos_le_pi _) hsum hci.1 hcj.1 hci.2.1 hcj.2.1 hSi.2.2.2.2.1 hSj.2.2.2.2.1
                        hd_z ((nk48_isValid_bounds hzIvV).2.2.trans (by norm_num)) hr2clE hellE hellV hdm
                  refine nk48_dual_ite _ _ _ _ _ (fun hnd => nk48_dual_ok (hnat_or_dm hnd)) (fun _ => ?_)
                  refine nk48_dual_ite _ _ _ _ _ (fun hsm => ?_) (fun _ => hfail (bOut := b') (fun _ hok => hok hzIvV xi xj d hdom' hxi hxj hd_z) _ _)
                  · obtain ⟨hsm12, hzIv_piB⟩ := Bool.and_eq_true_iff.mp hsm
                    obtain ⟨hbr_ne0, hzIv_nn⟩ := Bool.and_eq_true_iff.mp hsm12
                    have hzIv_pi := decide_eq_true_eq.mp hzIv_piB
                    have hzIv0 : 0 ≤ zIv.lo.toInt := by rw [← Int64.toInt_zero]; exact Int64.le_iff_toInt_le.mp (decide_eq_true_eq.mp hzIv_nn)
                    have hzIv1 : zIv.hi.toInt ≤ Iv48Core.piLo48.toInt := Int64.le_iff_toInt_le.mp hzIv_pi
                    cases hrIvOpt : (if r2.hi ≤ p48.lMaxSq.hi then some (Iv48.scale2 ell) else Iv48.sqrt r2) with
                    | none => exact hfail (bOut := b') (fun _ hok => hok hzIvV xi xj d hdom' hxi hxj hd_z) _ _
                    | some rIv =>
                      dsimp only
                      cases hgr : Iv48Core.evalGrad3_48 p48 bi bj (Iv48.sinCosIv zIv).1 (Iv48.sinCosIv zIv).2 dxi dxj dyi dyj r2 rIv with
                      | none => exact hfail (bOut := b') (fun _ hok => hok hzIvV xi xj d hdom' hxi hxj hd_z) _ _
                      | some g3 =>
                        rcases g3 with ⟨gxi, gxj, gd⟩; dsimp only
                        have hgv := nk48_evalGrad3_48_isValid hgr
                        have hr2_pos_lo : (0 : Int64) < r2.lo := by
                          cases hi : Iv48.inv r2 with
                          | none => rw [hi] at hgv; cases hgv.1
                          | some _ =>
                            have hr2hi : 0 ≤ r2.hi.toInt := by
                              have hpos : (0 : ℝ) < (r2.hi.toInt : ℝ) / S48R := hr2p.trans_le (nk48_contains_of_valid hr2E hr2V).2
                              have hpos' : (0 : ℝ) < (r2.hi.toInt : ℝ) := (div_pos_iff.mp hpos).elim (·.1) (fun h => by linarith [hSpos, h.2])
                              exact_mod_cast hpos'.le
                            exact nk48_inv_pos_lo hi hr2hi
                        have hrIvSrc : (∃ l, Iv48.sqrt (Iv48.quarter r2) = some l ∧ rIv = Iv48.scale2 l) ∨ Iv48.sqrt r2 = some rIv := by
                          by_cases hcl : r2.hi ≤ p48.lMaxSq.hi
                          · rw [ite_eq_left hcl, Option.some.injEq] at hrIvOpt
                            have hcl_eq : r2cl = r2 := by
                              have hb := nk48_isValid_bounds hr2V
                              have h0le : (0 : Int64) ≤ r2.lo := Int64.le_iff_toInt_le.mpr (Int64.lt_iff_toInt_lt.mp hr2_pos_lo).le
                              have hlo0 : max (0 : Int64) r2.lo = r2.lo := by
                                change (if (0 : Int64) ≤ r2.lo then r2.lo else 0) = r2.lo
                                exact ite_eq_left h0le
                              have hhi0 : min p48.lMaxSq.hi r2.hi = r2.hi := by
                                change (if p48.lMaxSq.hi ≤ r2.hi then p48.lMaxSq.hi else r2.hi) = r2.hi
                                by_cases he : p48.lMaxSq.hi ≤ r2.hi
                                · rw [ite_eq_left he]
                                  exact Int64.le_antisymm he hcl
                                · rw [ite_eq_right he]
                              dsimp only [r2cl, Iv48.clamp]
                              rw [ite_eq_left hr2V, hlo0, hhi0]
                              unfold Iv48.mkChecked
                              have hmk : (Iv48Core.NEG_LIM48 ≤ r2.lo && r2.lo ≤ r2.hi && r2.hi ≤ Iv48Core.LIM48) = true := by
                                simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
                                have hnl : Iv48Core.NEG_LIM48.toInt = -2305843009213693952 := by decide
                                have hpl : Iv48Core.LIM48.toInt = 2305843009213693952 := by decide
                                exact ⟨⟨by omega, by omega⟩, by omega⟩
                              rw [ite_eq_left hmk]
                            exact Or.inl ⟨ell, hcl_eq ▸ hsq, hrIvOpt.symm⟩
                          · rw [ite_eq_right hcl] at hrIvOpt; exact Or.inr hrIvOpt
                        have hrIv_lo := nk48_rIv_lo_ge_2pow41 hr2_pos_lo hgv.1 hrIvSrc
                        have hbr_all : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                            ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R), ∀ t, nk48Contains zIv t →
                              0 < chordSq (sOfX Q u) (sOfX Q v) t ∧ SmoothBranchCond branch (sOfX Q u) (sOfX Q v) t ∧
                              nk48Encloses (Iv48.sinCosIv zIv).1 (Real.sin t) ∧ nk48Encloses r2 (chordSq (sOfX Q u) (sOfX Q v) t) ∧
                              nk48Contains gxi (dSmoothBoundaryDxi sp u v t) ∧ nk48Contains gxj (dSmoothBoundaryDxj sp u v t) ∧
                              nk48Contains gd (dBoundaryDd sp (sOfX Q u) (sOfX Q v) t) := fun u hu v hv t ht => by
                          have ht0 : 0 ≤ t := (div_nonneg (Int.cast_nonneg_iff.mpr hzIv0) hSpos.le).trans ht.1
                          have ht1 : t ≤ Real.pi := ht.2.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr hzIv1) hSpos.le).trans bnd_piLo48_lt_pi.le)
                          have hcu := hSi.2.2.2.2.2.2.2.2 hu; have hcv := hSj.2.2.2.2.2.2.2.2 hv
                          have hscM := nk48_sinCosIv (nk48_encloses_of_contains ht)
                          have hsdt := nk48_sin (nk48_encloses_of_contains ht); have hsd2t := nk48_sq (nk48_sin (nk48_half (nk48_encloses_of_contains ht)))
                          have hr2t : nk48Encloses r2 (chordSq (sOfX Q u) (sOfX Q v) t) := nk48_encloses_of_eq (nk48_add (nk48_sq (nk48_sub hcu.1 hcv.1)) (nk48_scale4 (nk48_mul (nk48_mul hcu.1 hcv.1) hsd2t))) (by unfold chordSq; ring)
                          have hdxit : nk48Encloses dxi (dxI (sOfX Q u) (sOfX Q v) t) := nk48_encloses_of_eq (nk48_add (nk48_sub hcu.1 hcv.1) (nk48_scale2 (nk48_mul hcv.1 hsd2t))) (by unfold dxI; ring)
                          have hdxjt : nk48Encloses dxj (dxJ (sOfX Q u) (sOfX Q v) t) := nk48_encloses_of_eq (nk48_add (nk48_neg (nk48_sub hcu.1 hcv.1)) (nk48_scale2 (nk48_mul hcu.1 hsd2t))) (by unfold dxJ; ring)
                          have hbrt := DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64.evalEtaBranch48_sound (sOfX_pos hQ).le (sOfX_pos hQ).le ht0 ht1 hdxit hdxjt (nk48_mul hcv.1 (nk48_encloses_of_mem hscM.1)) (nk48_mul hcu.1 (nk48_encloses_of_mem hscM.1)) hr2t
                          dsimp only at hbrt; rw [hbr_eq] at hbrt
                          have hgrt := nk48_evalGrad3_48_sound hpV hgr ht0 ht1 hSj.2.2.2.2.1 (Int64.le_iff_toInt_le.mpr hBsj.1) hBsj.2 hrIv_lo
                            hcu.1 hcv.1 hcu.2.2.1 hcv.2.2.1 hcu.2.2.2 hcv.2.2.2 (nk48_encloses_of_mem hscM.1) (nk48_encloses_of_mem hscM.2)
                            hdxit hdxjt (nk48_mul hcv.1 hsdt) (nk48_mul hcu.1 hsdt) hr2t
                            (by rcases hrIvSrc with ⟨l, hs', hr'⟩ | hr'
                                · rw [hr']; exact nk48_encloses_of_eq (nk48_scale2 (nk48_sqrt (nk48_quarter hr2t) hs').1) (by rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by norm_num]; ring)
                                · exact (nk48_sqrt hr2t hr').1)
                          exact ⟨(nk48_int64_toReal_pos hr2_pos_lo).trans_le (nk48_contains_of_valid hr2t hr2V).1,
                            (hbrt.1 (bne_iff_ne.mp hbr_ne0)).2, nk48_encloses_of_mem hscM.1, hr2t, hgrt.2.2.2.1, hgrt.2.2.2.2.1, hgrt.2.2.2.2.2⟩
                        have hzt := nk48_bnd_zTrim_dom hpV hz0_ge_nn (Int64.le_iff_toInt_le.mpr (not_lt.mp (fun h => hnz (Int64.lt_iff_toInt_lt.mpr h)))) hzIv1 hdom' hd_z (hdAng_lo_le xi xj hbx hby)
                          (fun t ht0 ht1 htz htl => hdLen_pf.2.1 t ht0 ht1 htz htl)
                          (hdLoHi_ge xi xj hbx hby) (fun t ht => (hbr_all xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).1)
                          (fun t ht => (hbr_all xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).2.2.2.2.2.2)
                        obtain ⟨hzTV, hzT_ge, hzT_le, dT, hdomT, hdT, hleT⟩ := hzt
                        set zTrim : Iv48 := if (0 : Int64) ≤ gd.lo then ⟨max zLo0 (min zHi (min dAngLo dLenLo)), zHi⟩ else if gd.hi ≤ (0 : Int64) then ⟨zLo0, min zHi (max zLo0 dLoHi)⟩ else zIv
                        set bTrim : Iv48Core.Box3_48 := ⟨b.x, b.y, zTrim⟩
                        have hs_all : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                            ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                              nk48Encloses bi.s (sOfX Q u) ∧ nk48Encloses bj.s (sOfX Q v) ∧
                              nk48Encloses bi.dsdx (Q * Real.sin u / sOfX Q u) ∧ nk48Encloses bj.dsdx (Q * Real.sin v / sOfX Q v) ∧
                              nk48Encloses bi.dbdx ((Q * Real.cos u - 1) / sOfX Q u ^ 2) ∧ nk48Encloses bj.dbdx ((Q * Real.cos v - 1) / sOfX Q v ^ 2) :=
                          fun u hu v hv => let cu := hSi.2.2.2.2.2.2.2.2 hu; let cv := hSj.2.2.2.2.2.2.2.2 hv; ⟨cu.1, cv.1, cu.2.2.1, cv.2.2.1, cu.2.2.2, cv.2.2.2⟩
                        have hds_all : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                            ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                              nk48Encloses ds (sOfX Q u - sOfX Q v) :=
                          fun u hu v hv => nk48_sub (hSi.2.2.2.2.2.2.2.2 hu).1 (hSj.2.2.2.2.2.2.2.2 hv).1
                        have htrim_red : ∀ bd,
                            (bTrim.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains bTrim.x u → nk48Contains bTrim.y v → nk48Contains bTrim.z w →
                              boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) →
                            boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd :=
                          fun _ hok => hleT.trans (hok hzTV xi xj dT hdomT hxi hxj hdT)
                      -- Helper to handle the UBStepRes tail with common `ok`/`raiseHi`/`raiseLo`/`split`
                        have hub_leaf : ∀ {bNext : Iv48Core.Box3_48} {va : Iv48} {okRem : Bool} {leafHi : Int64} {splitAx : Nat} {feas : Bool} {loAlt : Option Int64},
                            (∀ bd, (bNext.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains bNext.x u → nk48Contains bNext.y v → nk48Contains bNext.z w →
                              boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) →
                              boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) →
                            (∀ (bd48 : Int64) (bd : ℝ), (bd48.toInt : ℝ) / S48R ≤ bd → (okRem && decide (leafHi ≤ bd48)) = true →
                              boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) →
                            let ubRes : Iv48Core.UBStepRes Iv48Core.Box3_48 :=
                              if okRem && decide (leafHi ≤ bound48) then .ok
                              else if feas && decide (bound48 + (2 : Int64) < va.lo) then .raiseLo va.lo bNext
                              else if bound48 + (2 : Int64) < va.lo then
                                match loAlt with
                                | some lo => .raiseLo lo bNext
                                | none => if okRem && decide (leafHi ≤ hiCap48) then .raiseHi leafHi else .split splitAx bNext
                              else if okRem && decide (leafHi ≤ hiCap48) then .raiseHi leafHi
                              else .split splitAx bNext
                            (ubRes = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) ∧
                            (∀ h', ubRes = .raiseHi h' → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (h'.toInt : ℝ) / S48R) ∧
                            (∀ lo b', ubRes = .raiseLo lo b' → ∀ bd, (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w → boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) ∧
                            (∀ ax b', ubRes = .split ax b' → ∀ bd, (b'.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains b'.x u → nk48Contains b'.y v → nk48Contains b'.z w → boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) := by
                          intro bNext va okRem leafHi splitAx feas loAlt hred hok_leaf
                          dsimp only
                          by_cases h1 : (okRem && decide (leafHi ≤ bound48)) = true
                          · rw [ite_eq_left h1]; exact ⟨fun _ => hok_leaf bound48 bound hb48 h1, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
                          · rw [ite_eq_right h1]
                            by_cases h2 : (feas && decide (bound48 + (2 : Int64) < va.lo)) = true
                            · rw [ite_eq_left h2]; exact ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ h bd hok => (by cases h; exact hred bd hok), fun _ _ h => (by cases h)⟩
                            · rw [ite_eq_right h2]
                              have hrt : let u : Iv48Core.UBStepRes Iv48Core.Box3_48 := if okRem && decide (leafHi ≤ hiCap48) then .raiseHi leafHi else .split splitAx bNext
                                  (u = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound) ∧
                                  (∀ h', u = .raiseHi h' → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (h'.toInt : ℝ) / S48R) ∧
                                  (∀ lo b', u = .raiseLo lo b' → ∀ bd, (b'.z.isValid = true → ∀ u' v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u' v w → nk48Contains b'.x u' → nk48Contains b'.y v → nk48Contains b'.z w → boundaryObj sp (sOfX Q u') (sOfX Q v) (betaOfX Q u') (betaOfX Q v) w (geomEtaI (sOfX Q u') (sOfX Q v) w) ≤ bd) → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) ∧
                                  (∀ ax b', u = .split ax b' → ∀ bd, (b'.z.isValid = true → ∀ u' v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u' v w → nk48Contains b'.x u' → nk48Contains b'.y v → nk48Contains b'.z w → boundaryObj sp (sOfX Q u') (sOfX Q v) (betaOfX Q u') (betaOfX Q v) w (geomEtaI (sOfX Q u') (sOfX Q v) w) ≤ bd) → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd) := by
                                by_cases hr : (okRem && decide (leafHi ≤ hiCap48)) = true
                                · dsimp only; rw [ite_eq_left hr]
                                  exact ⟨fun h => (by cases h), fun _ h => (by cases h; exact hok_leaf leafHi _ le_rfl (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hr).1, decide_eq_true (Int64.le_refl _)⟩)), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
                                · dsimp only; rw [ite_eq_right hr]
                                  exact ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h bd hok => (by cases h; exact hred bd hok)⟩
                              by_cases h3 : bound48 + (2 : Int64) < va.lo
                              · rw [ite_eq_left h3]; cases loAlt with
                                | some lo => exact ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ h bd hok => (by cases h; exact hred bd hok), fun _ _ h => (by cases h)⟩
                                | none => exact hrt
                              · rw [ite_eq_right h3]; exact hrt
                      -- Case 0: Flat face
                        refine nk48_dual_ite _ _ _ _ _ (fun hc0 => ?_) (fun _ => ?_)
                        · cases hrs : Iv48Core.resolveSurfGrad48 p48 branch bi bj ds zIv zTrim gxi gxj gd (Iv48.sinCosIv zIv).1 r2 (zIv.lo < zIv.hi) with
                          | none => exact hfail htrim_red _ _
                          | some rs =>
                            rcases rs with ⟨gxiS, gxjS, gdS, sdS, r2S⟩; dsimp only
                            have hS_ok := nk48_resolveSurfGrad48_sound hpV hrs hs_all hds_all hSi.2.2.2.2.1 hBsi.1 hBsi.2 hSj.2.2.2.2.1 hBsj.1 hBsj.2 hzTV rfl hzIv1
                              (fun hsub => ⟨hgv.2.1, hgv.2.2.1, hgv.2.2.2, hr2V, fun u hu v hv t ht =>
                                hbr_all u hu v hv t ⟨(nk48_int64_toReal_le (Bool.and_eq_true_iff.mp hsub).1).trans ht.1, ht.2.trans (nk48_int64_toReal_le (Bool.and_eq_true_iff.mp hsub).2)⟩⟩)
                            refine nk48_dual_ite _ _ _ _ _ (fun _ => hfail htrim_red _ _) (fun hgvS => ?_)
                            · obtain ⟨hgxiV, hgxjV⟩ := Bool.and_eq_true_iff.mp (nk48_bool_of_bang_false hgvS)
                              cases hea : Iv48Core.evalBoundaryAnchor48 p48 branch (Iv48.mvtAnchor bx gxiS) (Iv48.mvtAnchor by_ gxjS) zTrim with
                              | none => exact hfail htrim_red _ _
                              | some ar =>
                                rcases ar with ⟨va, r2a⟩; dsimp only
                                have hc0_leaf : ∀ (bd48 : Int64) (bd : ℝ), (bd48.toInt : ℝ) / S48R ≤ bd →
                                    (Iv48.mvtRem bx gxiS (Iv48.mvtAnchor bx gxiS) != Iv48Core.OVERFLOW48 && Iv48.mvtRem by_ gxjS (Iv48.mvtAnchor by_ gxjS) != Iv48Core.OVERFLOW48 &&
                                      decide (va.hi + Iv48.mvtRem bx gxiS (Iv48.mvtAnchor bx gxiS) + Iv48.mvtRem by_ gxjS (Iv48.mvtAnchor by_ gxjS) ≤ bd48)) = true →
                                    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd :=
                                  fun bd48 bd hbd hok => nk48_bnd_case0_ok hpV hbd hSi.1 hSi.2.1 hSj.1 hSj.2.1 hSi.2.2.2.1 hSj.2.2.2.1 hgxiV hgxjV hbx hby hdomT hdT (beq_iff_eq.mp hc0) hS_ok.1 hleT
                                    (fun u hu v hv => let r := hS_ok.2.2.2.2.2 u hu v hv dT hdT; ⟨r.1, r.2.2.2.2.1, r.2.2.2.2.2.1⟩) hea hok
                                exact ⟨(nk48_step_leaf (fun hok => hc0_leaf bound48 bound hb48 (by simpa only [bx, by_, Bool.and_assoc] using hok)) htrim_red).1,
                                  (nk48_step_leaf (fun hok => hc0_leaf bound48 bound hb48 (by simpa only [bx, by_, Bool.and_assoc] using hok)) htrim_red).2,
                                  hub_leaf (va := va) (okRem := Iv48.mvtRem bx gxiS (Iv48.mvtAnchor bx gxiS) != Iv48Core.OVERFLOW48 && Iv48.mvtRem by_ gxjS (Iv48.mvtAnchor by_ gxjS) != Iv48Core.OVERFLOW48)
                                    (leafHi := va.hi + Iv48.mvtRem bx gxiS (Iv48.mvtAnchor bx gxiS) + Iv48.mvtRem by_ gxjS (Iv48.mvtAnchor by_ gxjS))
                                    (splitAx := if Iv48Core.le128U (Iv48.splitScore by_ gxjS) (Iv48.splitScore bx gxiS) then 0 else 1)
                                    htrim_red (fun bd48 bd hbd hok => hc0_leaf bd48 bd hbd (by simpa only [bx, by_, Bool.and_assoc] using hok))⟩
                        · -- Case 1: Angle-surface collapse
                          refine nk48_dual_ite _ _ _ _ _ (fun hc1 => ?_) (fun _ => ?_)
                          · obtain ⟨h1_1, _⟩ := Bool.and_eq_true_iff.mp hc1
                            obtain ⟨h1_2, hdAH_piB⟩ := Bool.and_eq_true_iff.mp h1_1
                            obtain ⟨hgd_nn, hdAL_leB⟩ := Bool.and_eq_true_iff.mp h1_2
                            have hdAL_le := decide_eq_true_eq.mp hdAL_leB
                            have hdAH_pi := decide_eq_true_eq.mp hdAH_piB
                            set zSurf : Iv48 := ⟨dAngLo, dAngHi⟩
                            have hAngLo_nn : 0 ≤ dAngLo.toInt := by
                              have hbiB := nk48_isValid_bounds hSi.2.2.2.2.2.1
                              have hbjB := nk48_isValid_bounds hSj.2.2.2.2.2.1
                              have hbi0 := hSi.2.2.2.2.2.2.2.1
                              have hbj0 := hSj.2.2.2.2.2.2.2.1
                              have hbiA := hSi.2.2.2.2.2.2.1
                              have hbjA := hSj.2.2.2.2.2.2.1
                              have hcL := hpV.hCutLoBd
                              have h1 := int64_toInt_add (a := bi.beta.lo) (b := p48.cutTermLo) (by omega) (by omega)
                              have h2 := int64_toInt_add (a := bi.beta.lo + p48.cutTermLo) (b := bj.beta.lo) (by omega) (by omega)
                              dsimp only [dAngLo]; omega
                            have hzSV : zSurf.isValid = true := nk48_isValid_mk
                              (by dsimp only [zSurf]; omega)
                              ((Int64.le_iff_toInt_le.mp hdAL_le).trans (by dsimp only [zHi, zHi0]; rw [nk48_int64_toInt_min, nk48_int64_toInt_min]; exact (min_le_left _ _).trans (min_le_right _ _)))
                              ((Int64.le_iff_toInt_le.mp hdAH_pi).trans (by decide : Iv48Core.piLo48.toInt ≤ 2305843009213693952))
                            cases hrs : Iv48Core.resolveSurfGrad48 p48 branch bi bj ds zIv zSurf gxi gxj gd (Iv48.sinCosIv zIv).1 r2 false with
                            | none => exact hfail htrim_red _ _
                            | some rs =>
                              rcases rs with ⟨gxiS, gxjS, gdS, sdS, r2S⟩; dsimp only
                              have hS_ok := nk48_resolveSurfGrad48_sound hpV hrs hs_all hds_all hSi.2.2.2.2.1 hBsi.1 hBsi.2 hSj.2.2.2.2.1 hBsj.1 hBsj.2 hzSV rfl hzIv1
                                (fun hsub => ⟨hgv.2.1, hgv.2.2.1, hgv.2.2.2, hr2V, fun u hu v hv t ht =>
                                  hbr_all u hu v hv t ⟨(nk48_int64_toReal_le (Bool.and_eq_true_iff.mp hsub).1).trans ht.1, ht.2.trans (nk48_int64_toReal_le (Bool.and_eq_true_iff.mp hsub).2)⟩⟩)
                              refine nk48_dual_ite _ _ _ _ _ (fun _ => hfail htrim_red _ _) (fun hgdS_nn => ?_)
                              · have hgdS0 : (0 : Int64) ≤ gdS.lo := decide_eq_true_eq.mp (nk48_bool_of_bang_false hgdS_nn)
                                set bNext : Iv48Core.Box3_48 := if r2S.isValid && decide (r2S.hi ≤ p48.lMaxSq.lo) then ⟨b.x, b.y, zSurf⟩ else bTrim
                                have hδ_in : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                                    ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                                      betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v ∈ Set.Icc ((zSurf.lo.toInt : ℝ) / S48R) ((zSurf.hi.toInt : ℝ) / S48R) := fun u hu v hv => by
                                  have hpi_lt : Iv48Core.piLo48.toInt < Iv48Core.piHi48.toInt := by decide
                                  have hbh_pi : bi.beta.hi + p48.cutTermHi + bj.beta.hi ≤ Iv48Core.piLo48 :=
                                    Int64.le_iff_toInt_le.mpr (by have hm := Int64.le_iff_toInt_le.mp hdAH_pi; dsimp only [dAngHi] at hm; rw [nk48_int64_toInt_min] at hm; omega)
                                  refine ⟨hdAng_lo_le u v hu hv, (hdAng_hi_ge u v hu hv).trans ?_⟩
                                  dsimp only [zSurf, dAngHi]; rw [nk48_int64_toInt_min, Int.cast_min, min_div_of_nonneg hSpos.le]
                                  exact le_min ((nk48_int64_toReal_le hbh_pi).trans (nk48_int64_toReal_le (Int64.le_iff_toInt_le.mpr hpi_lt.le))) le_rfl
                                have hnext_red : ∀ bd,
                                    (bNext.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains bNext.x u → nk48Contains bNext.y v → nk48Contains bNext.z w →
                                      boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) →
                                    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd := fun bd hok => by
                                  dsimp only [bNext] at hok
                                  by_cases hrS : (r2S.isValid && decide (r2S.hi ≤ p48.lMaxSq.lo)) = true
                                  · rw [ite_eq_left hrS] at hok; obtain ⟨hrSV, hrSle⟩ := Bool.and_eq_true_iff.mp hrS
                                    set dA := betaOfX Q xi + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q xj
                                    have hdA_in := hδ_in xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩
                                    have hu0 : 0 ≤ (zSurf.lo.toInt : ℝ) / S48R := div_nonneg (Int.cast_nonneg_iff.mpr hAngLo_nn) hSpos.le
                                    have hdA0 : 0 ≤ dA := hu0.trans hdA_in.1
                                    have hdA_le := (nk48_contains_of_valid (hS_ok.2.2.2.2.2 xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ dA hdA_in).2.2.2.1 hrSV).2.trans
                                      ((nk48_int64_toReal_le (decide_eq_true_eq.mp hrSle)).trans (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cLMaxSq) hpV.vLMaxSq).1)
                                    have hdomA : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj dA :=
                                      ⟨hxi0, hxi1, hxj0, hxj1, hd0.trans hdAng, hdA_in.2.trans ((nk48_int64_toReal_le hdAH_pi).trans bnd_piLo48_lt_pi.le),
                                        fun h => (henf h).trans hdAng, le_rfl, hdA_le, (hS_ok.2.2.2.2.2 xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ dA hdA_in).1⟩
                                    have hup := bnd_mono_up_d hQ (nk48_int64_toReal_le hdAL_le) hd_z hdA_in hdAng
                                      (div_nonneg (Int.cast_nonneg_iff.mpr hzIv0) hSpos.le) ((nk48_int64_toReal_le hzIv_pi).trans bnd_piLo48_lt_pi.le)
                                      hu0
                                      ((nk48_int64_toReal_le hdAH_pi).trans bnd_piLo48_lt_pi.le)
                                      (fun t ht => (hbr_all xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).1)
                                      (fun t ht => (hS_ok.2.2.2.2.2 xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).1)
                                      (fun t ht => (nk48_int64_toReal_nonneg (decide_eq_true_eq.mp hgd_nn)).trans (hbr_all xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).2.2.2.2.2.2.1)
                                      (fun t ht => (nk48_int64_toReal_nonneg hgdS0).trans (hS_ok.2.2.2.2.2 xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).2.2.2.2.2.2.1)
                                    exact hup.trans (hok hzSV xi xj dA hdomA hxi hxj hdA_in)
                                  · rw [ite_eq_right hrS] at hok; exact htrim_red bd hok
                                set tgx := Iv48.add gxiS (Iv48.mul gdS bi.dbdx)
                                set tgy := Iv48.add gxjS (Iv48.mul gdS bj.dbdx)
                                refine nk48_dual_ite _ _ _ _ _ (fun _ => hfail hnext_red _ _) (fun htv => ?_)
                                · obtain ⟨htgxV, htgyV⟩ := Bool.and_eq_true_iff.mp (nk48_bool_of_bang_false htv)
                                  have htgx_all : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                                      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                                        let δ := betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v
                                        nk48Contains tgx (dSmoothBoundaryDxi sp u v δ + dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)) :=
                                    fun u hu v hv => let r := hS_ok.2.2.2.2.2 u hu v hv _ (hδ_in u hu v hv)
                                      nk48_contains_of_valid (nk48_add (nk48_encloses_of_contains r.2.2.2.2.1) (nk48_mul (nk48_encloses_of_contains r.2.2.2.2.2.2) (hs_all u hu v hv).2.2.2.2.1)) htgxV
                                  have htgy_all : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                                      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                                        let δ := betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v
                                        nk48Contains tgy (dSmoothBoundaryDxj sp u v δ + dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos v - 1) / sOfX Q v ^ 2)) :=
                                    fun u hu v hv => let r := hS_ok.2.2.2.2.2 u hu v hv _ (hδ_in u hu v hv)
                                      nk48_contains_of_valid (nk48_add (nk48_encloses_of_contains r.2.2.2.2.2.1) (nk48_mul (nk48_encloses_of_contains r.2.2.2.2.2.2) (hs_all u hu v hv).2.2.2.2.2)) htgyV
                                  refine nk48_dual_ite _ _ _ _ _ (fun hc2g => ?_) (fun _ => ?_)
                                  · obtain ⟨hc2g_1, hryE⟩ := Bool.and_eq_true_iff.mp hc2g
                                    obtain ⟨hc2g_2, hrxE⟩ := Bool.and_eq_true_iff.mp hc2g_1
                                    obtain ⟨hc2g_3, hayE⟩ := Bool.and_eq_true_iff.mp hc2g_2
                                    obtain ⟨hc2b, haxE⟩ := Bool.and_eq_true_iff.mp hc2g_3
                                    have hbxHi : bx.hi ≤ p48.dMax.hi := Int64.le_iff_toInt_le.mpr (by dsimp only [bx]; rw [nk48_int64_toInt_min]; exact min_le_right _ _)
                                    have hbyHi : by_.hi ≤ p48.dMax.hi := Int64.le_iff_toInt_le.mpr (by dsimp only [by_]; rw [nk48_int64_toInt_min]; exact min_le_right _ _)
                                    have hok2 := nk48_bnd_step_c2_ok hpV (zIv := zIv) (zSurf := zSurf) (tgx := tgx) (tgy := tgy) hc2 hc2b hSi.2.2.2.1 hSj.2.2.2.1 htgxV htgyV
                                      hbxHi hbyHi (beq_iff_eq.mp haxE) (beq_iff_eq.mp hayE)
                                      (by rw [← beq_iff_eq.mp haxE]; exact beq_iff_eq.mp hrxE)
                                      (by rw [← beq_iff_eq.mp hayE]; exact beq_iff_eq.mp hryE)
                                      hdAL_le hzIv0 hzIv1 hAngLo_nn hS_ok.1 hδ_in
                                      (fun u hu v hv t ht => (hbr_all u hu v hv t ht).1)
                                      (fun u hu v hv t ht => (hS_ok.2.2.2.2.2 u hu v hv t ht).1)
                                      (fun u hu v hv t ht => (nk48_int64_toReal_nonneg (decide_eq_true_eq.mp hgd_nn)).trans (hbr_all u hu v hv t ht).2.2.2.2.2.2.1)
                                      (fun u hu v hv t ht => (nk48_int64_toReal_nonneg hgdS0).trans (hS_ok.2.2.2.2.2 u hu v hv t ht).2.2.2.2.2.2.1)
                                      htgx_all htgy_all hdom' hbx hby hd_z
                                    exact nk48_dual_ok hok2
                                  · cases hpi : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor bx tgx) with
                                    | none => exact hfail hnext_red _ _
                                    | some pti =>
                                      cases hpj : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor by_ tgy) with
                                      | none => exact hfail hnext_red _ _
                                      | some ptj =>
                                        dsimp only
                                        cases hea : Iv48Core.evalBoundaryAnchorPts48 p48 branch pti ptj
                                            ⟨pti.beta.lo + p48.cutTermLo + ptj.beta.lo, min Iv48Core.piLo48 (pti.beta.hi + p48.cutTermHi + ptj.beta.hi)⟩ with
                                        | none => exact hfail hnext_red _ _
                                        | some ar =>
                                          rcases ar with ⟨va, r2a⟩; dsimp only
                                          have hc1_leaf : ∀ (bd48 : Int64) (bd : ℝ), (bd48.toInt : ℝ) / S48R ≤ bd →
                                              (Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) != Iv48Core.OVERFLOW48 && Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) != Iv48Core.OVERFLOW48 &&
                                                decide (va.hi + Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) + Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) ≤ bd48)) = true →
                                              boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd :=
                                            fun bd48 bd hbd hok => nk48_bnd_case1_ok (bx := bx) (by_ := by_) (zIv := zIv) (zSurf := zSurf) (tgx := tgx) (tgy := tgy) (bi := bi) (bj := bj) (pti := pti) (ptj := ptj) (va := va) (r2a := r2a)
                                              hpV hbd hbi hbj htgxV htgyV hdAL_le hdAH_pi hzIv0 hzIv1 hzSV hδ_in
                                              (fun u hu v hv t ht => (hbr_all u hu v hv t ht).1)
                                              (fun u hu v hv t ht => (hS_ok.2.2.2.2.2 u hu v hv t ht).1)
                                              (fun u hu v hv t ht => (nk48_int64_toReal_nonneg (decide_eq_true_eq.mp hgd_nn)).trans (hbr_all u hu v hv t ht).2.2.2.2.2.2.1)
                                              (fun u hu v hv t ht => (nk48_int64_toReal_nonneg hgdS0).trans (hS_ok.2.2.2.2.2 u hu v hv t ht).2.2.2.2.2.2.1)
                                              htgx_all htgy_all rfl rfl hbx hby hd_z hdAng hpi hpj hea hok
                                          exact ⟨(nk48_step_leaf (fun hok => hc1_leaf bound48 bound hb48 (by simpa only [bx, by_, Bool.and_assoc] using hok)) hnext_red).1,
                                            (nk48_step_leaf (fun hok => hc1_leaf bound48 bound hb48 (by simpa only [bx, by_, Bool.and_assoc] using hok)) hnext_red).2,
                                            hub_leaf (va := va) (okRem := Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) != Iv48Core.OVERFLOW48 && Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) != Iv48Core.OVERFLOW48)
                                              (leafHi := va.hi + Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) + Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy))
                                              (splitAx := if Iv48Core.le128U (Iv48.splitScore by_ tgy) (Iv48.splitScore bx tgx) then 0 else 1)
                                              hnext_red (fun bd48 bd hbd hok => hc1_leaf bd48 bd hbd (by simpa only [bx, by_, Bool.and_assoc] using hok))⟩
                          · -- Case 2: Chord-length surface collapse
                            refine nk48_dual_ite _ _ _ _ _ (fun hc2c => ?_) (fun _ => ?_)
                            · obtain ⟨hc2c_1, _⟩ := Bool.and_eq_true_iff.mp hc2c
                              obtain ⟨hc2c_2, hdLL_leB⟩ := Bool.and_eq_true_iff.mp hc2c_1
                              obtain ⟨hgd_nn, hdLSm⟩ := Bool.and_eq_true_iff.mp hc2c_2
                              have hdLL_le := decide_eq_true_eq.mp hdLL_leB
                              obtain ⟨hzSV, hzS0, hcxi⟩ := hdLen_pf.2.2 hdLSm
                              set zSurf : Iv48 := ⟨dLenLo, dLenHi⟩
                              cases hrs : Iv48Core.resolveSurfGrad48 p48 branch bi bj ds zIv zSurf gxi gxj gd (Iv48.sinCosIv zIv).1 r2 false with
                              | none => exact hfail htrim_red _ _
                              | some rs =>
                                rcases rs with ⟨gxiS, gxjS, gdS, sdS, r2S⟩; dsimp only
                                have hS_ok := nk48_resolveSurfGrad48_sound hpV hrs hs_all hds_all hSi.2.2.2.2.1 hBsi.1 hBsi.2 hSj.2.2.2.2.1 hBsj.1 hBsj.2 hzSV rfl hzIv1
                                  (fun hsub => ⟨hgv.2.1, hgv.2.2.1, hgv.2.2.2, hr2V, fun u hu v hv t ht =>
                                    hbr_all u hu v hv t ⟨(nk48_int64_toReal_le (Bool.and_eq_true_iff.mp hsub).1).trans ht.1, ht.2.trans (nk48_int64_toReal_le (Bool.and_eq_true_iff.mp hsub).2)⟩⟩)
                                refine nk48_dual_ite _ _ _ _ _ (fun _ => hfail htrim_red _ _) (fun hgdsd => ?_)
                                · obtain ⟨hgdS0, hsdS0⟩ := Bool.and_eq_true_iff.mp (nk48_bool_of_bang_false hgdsd)
                                  have hcd_sm : Iv48Core.computeDLenBounds48 p48 bi bj = some (dLenLo, dLenHi, true) := by
                                    by_cases hest : (r2Est.isValid && decide (r2Est.hi ≤ p48.lMaxSq.lo)) = true
                                    · exfalso; rw [ite_eq_left hest] at hdLen_eq; cases hdLen_eq; cases hdLSm
                                    · rw [ite_eq_right hest] at hdLen_eq; exact (hdLSm ▸ hdLen_eq).symm
                                  have hc_bd : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                                      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                                        let c := (sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v);
                                        -1 < c ∧ c < 1 ∧ nk48Contains zSurf (Real.arccos c) := fun u hu v hv =>
                                    let r := nk48_computeDLenBounds48_smooth_all hpV (sOfX_pos hQ) (sOfX_pos hQ)
                                      (hSi.2.2.2.2.2.2.2.2 hu).1 (hSj.2.2.2.2.2.2.2.2 hv).1 hcd_sm
                                    ⟨r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩
                                  set bNext : Iv48Core.Box3_48 := if dLenHi ≤ dAngLo then ⟨b.x, b.y, zSurf⟩ else bTrim
                                  have hnext_red : ∀ bd,
                                      (bNext.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains bNext.x u → nk48Contains bNext.y v → nk48Contains bNext.z w →
                                        boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) →
                                      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd := fun bd hok => by
                                    dsimp only [bNext] at hok
                                    by_cases hda : dLenHi ≤ dAngLo
                                    · rw [ite_eq_left hda] at hok
                                      set dL := Real.arccos ((sOfX Q xi ^ 2 + sOfX Q xj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q xi * sOfX Q xj))
                                      have hchL : chordSq (sOfX Q xi) (sOfX Q xj) dL = (sp.lMaxSq : ℝ) := by
                                        rw [chordSq_eq_cos, Real.cos_arccos hcxi.1.le hcxi.2.1.le]
                                        have h2 : 2 * sOfX Q xi * sOfX Q xj ≠ 0 := by positivity
                                        have hmul := mul_div_cancel₀ (sOfX Q xi ^ 2 + sOfX Q xj ^ 2 - (sp.lMaxSq : ℝ)) h2
                                        linarith only [hmul]
                                      have hdomL : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj dL :=
                                        ⟨hxi0, hxi1, hxj0, hxj1, hd0.trans hcxi.2.2.2, (Real.arccos_le_pi _),
                                          fun h => (henf h).trans hcxi.2.2.2, hcxi.2.2.1.2.trans ((nk48_int64_toReal_le hda).trans (hdAng_lo_le xi xj hbx hby)),
                                          hchL.le, (hS_ok.2.2.2.2.2 xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ dL hcxi.2.2.1).1⟩
                                      have hup := bnd_mono_up_d hQ (nk48_int64_toReal_le hdLL_le) hd_z hcxi.2.2.1 hcxi.2.2.2
                                        (div_nonneg (Int.cast_nonneg_iff.mpr hzIv0) hSpos.le) ((nk48_int64_toReal_le hzIv_pi).trans bnd_piLo48_lt_pi.le)
                                        (div_nonneg (Int.cast_nonneg_iff.mpr hzS0) hSpos.le) ((nk48_int64_toReal_le (Int64.le_iff_toInt_le.mpr hS_ok.1)).trans bnd_piLo48_lt_pi.le)
                                        (fun t ht => (hbr_all xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).1)
                                        (fun t ht => (hS_ok.2.2.2.2.2 xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).1)
                                        (fun t ht => (nk48_int64_toReal_nonneg (decide_eq_true_eq.mp hgd_nn)).trans (hbr_all xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).2.2.2.2.2.2.1)
                                        (fun t ht => (nk48_int64_toReal_nonneg (decide_eq_true_eq.mp hgdS0)).trans (hS_ok.2.2.2.2.2 xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).2.2.2.2.2.2.1)
                                      exact hup.trans (hok hzSV xi xj dL hdomL hxi hxj hcxi.2.2.1)
                                    · rw [ite_eq_right hda] at hok; exact htrim_red bd hok
                                  cases hdi : Iv48.div (Iv48.neg (Iv48.add (Iv48.sub (Iv48.sq bi.s) (Iv48.sq bj.s)) p48.lMaxSq)) (Iv48.scale2 (Iv48.mul (Iv48.mul (Iv48.sq bi.s) bj.s) sdS)) with
                                  | none => exact hfail hnext_red _ _
                                  | some ddi =>
                                    cases hdj : Iv48.div (Iv48.neg (Iv48.add (Iv48.sub (Iv48.sq bj.s) (Iv48.sq bi.s)) p48.lMaxSq)) (Iv48.scale2 (Iv48.mul (Iv48.mul (Iv48.sq bj.s) bi.s) sdS)) with
                                    | none => exact hfail hnext_red _ _
                                    | some ddj =>
                                      dsimp only
                                      set tgx := Iv48.add gxiS (Iv48.mul (Iv48.mul gdS ddi) bi.dsdx)
                                      set tgy := Iv48.add gxjS (Iv48.mul (Iv48.mul gdS ddj) bj.dsdx)
                                      refine nk48_dual_ite _ _ _ _ _ (fun _ => hfail hnext_red _ _) (fun htv => ?_)
                                      · obtain ⟨htgxV, htgyV⟩ := Bool.and_eq_true_iff.mp (nk48_bool_of_bang_false htv)
                                        cases hpi : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor bx tgx) with
                                        | none => exact hfail hnext_red _ _
                                        | some pti =>
                                          cases hpj : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor by_ tgy) with
                                          | none => exact hfail hnext_red _ _
                                          | some ptj =>
                                            dsimp only
                                            cases hcdiv : Iv48.div (Iv48.sub (Iv48.add (Iv48.sq pti.s) (Iv48.sq ptj.s)) p48.lMaxSq) (Iv48.scale2 (Iv48.mul pti.s ptj.s)) with
                                            | none => exact hfail hnext_red _ _
                                            | some cA =>
                                              dsimp only
                                              cases hacos : Iv48.acos (Iv48.clampUnit cA) with
                                              | none => exact hfail hnext_red _ _
                                              | some dzA =>
                                                dsimp only
                                                cases hea : Iv48Core.evalBoundaryAnchorPts48 p48 branch pti ptj dzA with
                                                | none => exact hfail hnext_red _ _
                                                | some ar =>
                                                  rcases ar with ⟨va, r2a⟩; dsimp only
                                                  have htgx_all : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                                                      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                                                        let si := sOfX Q u; let sj := sOfX Q v; let δ := Real.arccos ((si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj))
                                                        nk48Contains tgx (dSmoothBoundaryDxi sp u v δ + dBoundaryDd sp si sj δ * (-(si ^ 2 - sj ^ 2 + (sp.lMaxSq : ℝ)) / (2 * si ^ 2 * sj * Real.sin δ)) * (Q * Real.sin u / si)) := fun u hu v hv => by
                                                    have hcb := hc_bd u hu v hv; have hsu := hs_all u hu v hv; have hr := hS_ok.2.2.2.2.2 u hu v hv _ hcb.2.2
                                                    have hsin_pos : 0 < Real.sin (Real.arccos ((sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v))) := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hcb.2.1) (Real.arccos_lt_pi.mpr hcb.1)
                                                    have hden_ne : 2 * sOfX Q u ^ 2 * sOfX Q v * Real.sin (Real.arccos ((sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v))) ≠ 0 := by have := sOfX_pos (x := u) hQ; have := sOfX_pos (x := v) hQ; positivity
                                                    have hddi : nk48Encloses ddi (-(sOfX Q u ^ 2 - sOfX Q v ^ 2 + (sp.lMaxSq : ℝ)) / (2 * sOfX Q u ^ 2 * sOfX Q v * Real.sin (Real.arccos ((sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v))))) :=
                                                      nk48_encloses_of_eq (nk48_encloses_of_mem (nk48_div (nk48_neg (nk48_add (nk48_sub (nk48_sq hsu.1) (nk48_sq hsu.2.1)) (nk48_encloses_of_contains hpV.cLMaxSq)))
                                                        (nk48_scale2 (nk48_mul (nk48_mul (nk48_sq hsu.1) hsu.2.1) hr.2.2.1)) hdi).1) (by ring)
                                                    exact nk48_contains_of_valid (nk48_add (nk48_encloses_of_contains hr.2.2.2.2.1) (nk48_mul (nk48_mul (nk48_encloses_of_contains hr.2.2.2.2.2.2) hddi) hsu.2.2.1)) htgxV
                                                  have htgy_all : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                                                      ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                                                        let si := sOfX Q u; let sj := sOfX Q v; let δ := Real.arccos ((si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj))
                                                        nk48Contains tgy (dSmoothBoundaryDxj sp u v δ + dBoundaryDd sp si sj δ * (-(sj ^ 2 - si ^ 2 + (sp.lMaxSq : ℝ)) / (2 * sj ^ 2 * si * Real.sin δ)) * (Q * Real.sin v / sj)) := fun u hu v hv => by
                                                    have hcb := hc_bd u hu v hv; have hsu := hs_all u hu v hv; have hr := hS_ok.2.2.2.2.2 u hu v hv _ hcb.2.2
                                                    have hsin_pos : 0 < Real.sin (Real.arccos ((sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v))) := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hcb.2.1) (Real.arccos_lt_pi.mpr hcb.1)
                                                    have hden_ne : 2 * sOfX Q v ^ 2 * sOfX Q u * Real.sin (Real.arccos ((sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v))) ≠ 0 := by have := sOfX_pos (x := u) hQ; have := sOfX_pos (x := v) hQ; positivity
                                                    have hddj : nk48Encloses ddj (-(sOfX Q v ^ 2 - sOfX Q u ^ 2 + (sp.lMaxSq : ℝ)) / (2 * sOfX Q v ^ 2 * sOfX Q u * Real.sin (Real.arccos ((sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v))))) :=
                                                      nk48_encloses_of_eq (nk48_encloses_of_mem (nk48_div (nk48_neg (nk48_add (nk48_sub (nk48_sq hsu.2.1) (nk48_sq hsu.1)) (nk48_encloses_of_contains hpV.cLMaxSq)))
                                                        (nk48_scale2 (nk48_mul (nk48_mul (nk48_sq hsu.2.1) hsu.1) hr.2.2.1)) hdj).1) (by ring)
                                                    exact nk48_contains_of_valid (nk48_add (nk48_encloses_of_contains hr.2.2.2.2.2.1) (nk48_mul (nk48_mul (nk48_encloses_of_contains hr.2.2.2.2.2.2) hddj) hsu.2.2.2.1)) htgyV
                                                  have hc2_leaf : ∀ (bd48 : Int64) (bd : ℝ), (bd48.toInt : ℝ) / S48R ≤ bd →
                                                      (Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) != Iv48Core.OVERFLOW48 && Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) != Iv48Core.OVERFLOW48 &&
                                                        decide (va.hi + Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) + Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) ≤ bd48)) = true →
                                                      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd :=
                                                    fun bd48 bd hbd hok => nk48_bnd_case2_ok (bx := bx) (by_ := by_) (zIv := zIv) (zSurf := zSurf) (tgx := tgx) (tgy := tgy) (bi := bi) (bj := bj) (pti := pti) (ptj := ptj) (va := va) (r2a := r2a)
                                                      hpV hbd hbi hbj htgxV htgyV hdLL_le hzIv0 hzIv1 hzS0 hS_ok.1 hc_bd
                                                      (fun u hu v hv t ht => (hbr_all u hu v hv t ht).1)
                                                      (fun u hu v hv t ht => (hS_ok.2.2.2.2.2 u hu v hv t ht).1)
                                                      (fun u hu v hv t ht => (nk48_int64_toReal_nonneg (decide_eq_true_eq.mp hgd_nn)).trans (hbr_all u hu v hv t ht).2.2.2.2.2.2.1)
                                                      (fun u hu v hv t ht => (nk48_int64_toReal_nonneg (decide_eq_true_eq.mp hgdS0)).trans (hS_ok.2.2.2.2.2 u hu v hv t ht).2.2.2.2.2.2.1)
                                                      htgx_all htgy_all hbx hby hd_z hcxi.2.2.2 hpi hpj hcdiv hacos hea hok
                                                  exact ⟨(nk48_step_leaf (fun hok => hc2_leaf bound48 bound hb48 (by simpa only [bx, by_, Bool.and_assoc] using hok)) hnext_red).1,
                                                    (nk48_step_leaf (fun hok => hc2_leaf bound48 bound hb48 (by simpa only [bx, by_, Bool.and_assoc] using hok)) hnext_red).2,
                                                    hub_leaf (va := va) (okRem := Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) != Iv48Core.OVERFLOW48 && Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) != Iv48Core.OVERFLOW48)
                                                      (leafHi := va.hi + Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) + Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy))
                                                      (splitAx := if Iv48Core.le128U (Iv48.splitScore by_ tgy) (Iv48.splitScore bx tgx) then 0 else 1)
                                                      hnext_red (fun bd48 bd hbd hok => hc2_leaf bd48 bd hbd (by simpa only [bx, by_, Bool.and_assoc] using hok))⟩
                            · -- Case 3: Lower angle-surface collapse
                              refine nk48_dual_ite _ _ _ _ _ (fun hc3c => ?_) (fun _ => ?_)
                              · obtain ⟨hc3c_1, hzLo_dLHB⟩ := Bool.and_eq_true_iff.mp hc3c
                                obtain ⟨hc3c_2, hordB⟩ := Bool.and_eq_true_iff.mp hc3c_1
                                obtain ⟨hE48, hgd_np⟩ := Bool.and_eq_true_iff.mp hc3c_2
                                have hzLo_dLH := decide_eq_true_eq.mp hzLo_dLHB
                                have hEsp : sp.enforceLo = true := hpV.hEnf.symm.trans hE48
                                set zSurf : Iv48 := ⟨dLoAng, dLoHi⟩
                                have hlo_nn : 0 ≤ dLoHi.toInt := by
                                  dsimp only [dLoHi]; rw [hE48, ite_eq_left rfl, nk48_int64_toInt_max]; exact le_max_left _ _
                                have hdLo_ord : dLoAng.toInt ≤ dLoHi.toInt := by
                                  dsimp only [dLoAng, dLoHi]; rw [hE48, ite_eq_left rfl, ite_eq_left rfl, nk48_int64_toInt_max, nk48_int64_toInt_max, nk48_int64_toInt_max, nk48_int64_toInt_max, hbb1, hbb2, hbb3, hbb4]
                                  have := (nk48_isValid_bounds hSi.2.2.2.2.2.1).2.1; have := (nk48_isValid_bounds hSj.2.2.2.2.2.1).2.1; omega
                                have hlo_lim : dLoHi.toInt ≤ 2305843009213693952 := by
                                  dsimp only [dLoHi]; rw [hE48, ite_eq_left rfl, nk48_int64_toInt_max, nk48_int64_toInt_max, Int64.toInt_zero, hbb3, hbb4]
                                  have := hSi.2.2.2.2.2.2.1; have := hSj.2.2.2.2.2.2.1; have := hSi.2.2.2.2.2.2.2.1; have := hSj.2.2.2.2.2.2.2.1
                                  have := (nk48_isValid_bounds hSi.2.2.2.2.2.1).2.1; have := (nk48_isValid_bounds hSj.2.2.2.2.2.1).2.1; omega
                                have hzSV : zSurf.isValid = true := nk48_isValid_mk (by dsimp only [zSurf]; omega) hdLo_ord hlo_lim
                                cases hrs : Iv48Core.resolveSurfGrad48 p48 branch bi bj ds zIv zSurf gxi gxj gd (Iv48.sinCosIv zIv).1 r2 false with
                                | none => exact hfail htrim_red _ _
                                | some rs =>
                                  rcases rs with ⟨gxiS, gxjS, gdS, sdS, r2S⟩; dsimp only
                                  have hS_ok := nk48_resolveSurfGrad48_sound hpV hrs hs_all hds_all hSi.2.2.2.2.1 hBsi.1 hBsi.2 hSj.2.2.2.2.1 hBsj.1 hBsj.2 hzSV rfl hzIv1
                                    (fun hsub => ⟨hgv.2.1, hgv.2.2.1, hgv.2.2.2, hr2V, fun u hu v hv t ht =>
                                      hbr_all u hu v hv t ⟨(nk48_int64_toReal_le (Bool.and_eq_true_iff.mp hsub).1).trans ht.1, ht.2.trans (nk48_int64_toReal_le (Bool.and_eq_true_iff.mp hsub).2)⟩⟩)
                                  refine nk48_dual_ite _ _ _ _ _ (fun _ => hfail htrim_red _ _) (fun hgdS_np => ?_)
                                  · have hgdS0 : gdS.hi ≤ (0 : Int64) := decide_eq_true_eq.mp (nk48_bool_of_bang_false hgdS_np)
                                    set cond1 := decide (by_.hi ≤ bx.lo) && (decide (bx.hi ≤ p48.dMax.lo) || decide (bj.beta.hi ≤ bi.beta.lo))
                                    set sgn64 : Int64 := if cond1 then (1 : Int64) else (-1 : Int64)
                                    set sgn : Int := if cond1 then 1 else -1
                                    have hdm_lo : (p48.dMax.lo.toInt : ℝ) / S48R ≤ xMax Q := (nk48_contains_of_valid (nk48_encloses_of_contains hpV.cDMax) hpV.vDMax).1
                                    have hδ_in : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                                        ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                                          (sgn : ℝ) * (betaOfX Q u - betaOfX Q v) ∈ Set.Icc ((zSurf.lo.toInt : ℝ) / S48R) ((zSurf.hi.toInt : ℝ) / S48R) ∧
                                          0 ≤ (sgn : ℝ) * (betaOfX Q u - betaOfX Q v) ∧
                                          (sgn : ℝ) * (betaOfX Q u - betaOfX Q v) = |betaOfX Q u - betaOfX Q v| := fun u hu v hv => by
                                      have hbu := nk48_contains_of_valid (hSi.2.2.2.2.2.2.2.2 hu).2.1 hSi.2.2.2.2.2.1
                                      have hbv := nk48_contains_of_valid (hSj.2.2.2.2.2.2.2.2 hv).2.1 hSj.2.2.2.2.2.1
                                      by_cases hc : cond1 = true
                                      · have ⟨hxy, hopt⟩ := Bool.and_eq_true_iff.mp hc
                                        have hge : betaOfX Q v ≤ betaOfX Q u := by
                                          rcases Bool.or_eq_true_iff.mp hopt with hdm | hbt
                                          · exact nk_boundary_betaOfX_mono hQ ((div_nonneg (Int.cast_nonneg_iff.mpr hSj.1) hSpos.le).trans hv.1) (hv.2.trans ((nk48_int64_toReal_le (decide_eq_true_eq.mp hxy)).trans hu.1)) (hu.2.trans ((nk48_int64_toReal_le (decide_eq_true_eq.mp hdm)).trans hdm_lo))
                                          · dsimp only [nk48Contains, trIv48, S48R] at hbu hbv; linarith only [hbu.1, hbv.2, nk48_int64_toReal_le (decide_eq_true_eq.mp hbt)]
                                        have heq : (sgn : ℝ) * (betaOfX Q u - betaOfX Q v) = betaOfX Q u - betaOfX Q v := by dsimp only [sgn]; rw [ite_eq_left hc]; norm_num
                                        rw [heq]; refine ⟨⟨?_, ?_⟩, by linarith only [hge], (abs_of_nonneg (by linarith only [hge])).symm⟩
                                        · dsimp only [zSurf, dLoAng]; rw [hE48, ite_eq_left rfl, nk48_int64_toInt_max, nk48_int64_toInt_max, Int64.toInt_zero, Int.cast_max, Int.cast_max, max_div_of_nonneg hSpos.le, max_div_of_nonneg hSpos.le]
                                          dsimp only [nk48Contains, trIv48, S48R] at hbu hbv ⊢
                                          exact max_le (by simp; linarith only [hge]) (max_le (by rw [hbb1, Int.cast_sub, sub_div]; linarith only [hbu.1, hbv.2]) (by rw [hbb2, Int.cast_sub, sub_div]; linarith only [hbu.1, hbu.2, hbv.1, hbv.2, hge]))
                                        · dsimp only [zSurf, dLoHi]; rw [hE48, ite_eq_left rfl, nk48_int64_toInt_max, nk48_int64_toInt_max, Int64.toInt_zero, Int.cast_max, Int.cast_max, max_div_of_nonneg hSpos.le, max_div_of_nonneg hSpos.le]
                                          dsimp only [nk48Contains, trIv48, S48R] at hbu hbv ⊢
                                          exact le_trans (by rw [hbb3, Int.cast_sub, sub_div]; linarith only [hbu.2, hbv.1]) (le_trans (le_max_left _ _) (le_max_right _ _))
                                      · have hc2' : (decide (bx.hi ≤ by_.lo) && (decide (by_.hi ≤ p48.dMax.lo) || decide (bi.beta.hi ≤ bj.beta.lo))) = true := by
                                          rcases Bool.or_eq_true_iff.mp hordB with h1 | h2
                                          · exact absurd h1 hc
                                          · exact h2
                                        have ⟨hxy, hopt⟩ := Bool.and_eq_true_iff.mp hc2'
                                        have hle : betaOfX Q u ≤ betaOfX Q v := by
                                          rcases Bool.or_eq_true_iff.mp hopt with hdm | hbt
                                          · exact nk_boundary_betaOfX_mono hQ ((div_nonneg (Int.cast_nonneg_iff.mpr hSi.1) hSpos.le).trans hu.1) (hu.2.trans ((nk48_int64_toReal_le (decide_eq_true_eq.mp hxy)).trans hv.1)) (hv.2.trans ((nk48_int64_toReal_le (decide_eq_true_eq.mp hdm)).trans hdm_lo))
                                          · dsimp only [nk48Contains, trIv48, S48R] at hbu hbv; linarith only [hbu.2, hbv.1, nk48_int64_toReal_le (decide_eq_true_eq.mp hbt)]
                                        have heq : (sgn : ℝ) * (betaOfX Q u - betaOfX Q v) = betaOfX Q v - betaOfX Q u := by dsimp only [sgn]; rw [ite_eq_right hc]; norm_num
                                        rw [heq]; refine ⟨⟨?_, ?_⟩, by linarith only [hle], by rw [abs_sub_comm, abs_of_nonneg (by linarith only [hle])]⟩
                                        · dsimp only [zSurf, dLoAng]; rw [hE48, ite_eq_left rfl, nk48_int64_toInt_max, nk48_int64_toInt_max, Int64.toInt_zero, Int.cast_max, Int.cast_max, max_div_of_nonneg hSpos.le, max_div_of_nonneg hSpos.le]
                                          dsimp only [nk48Contains, trIv48, S48R] at hbu hbv ⊢
                                          exact max_le (by simp; linarith only [hle]) (max_le (by rw [hbb1, Int.cast_sub, sub_div]; linarith only [hbu.1, hbu.2, hbv.1, hbv.2, hle]) (by rw [hbb2, Int.cast_sub, sub_div]; linarith only [hbv.1, hbu.2]))
                                        · dsimp only [zSurf, dLoHi]; rw [hE48, ite_eq_left rfl, nk48_int64_toInt_max, nk48_int64_toInt_max, Int64.toInt_zero, Int.cast_max, Int.cast_max, max_div_of_nonneg hSpos.le, max_div_of_nonneg hSpos.le]
                                          dsimp only [nk48Contains, trIv48, S48R] at hbu hbv ⊢
                                          exact le_trans (by rw [hbb4, Int.cast_sub, sub_div]; linarith only [hbv.2, hbu.1]) (le_trans (le_max_right _ _) (le_max_right _ _))
                                    set bNext : Iv48Core.Box3_48 := ⟨b.x, b.y, zSurf⟩
                                    have hnext_red : ∀ bd,
                                        (bNext.z.isValid = true → ∀ u v w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp u v w → nk48Contains bNext.x u → nk48Contains bNext.y v → nk48Contains bNext.z w →
                                          boundaryObj sp (sOfX Q u) (sOfX Q v) (betaOfX Q u) (betaOfX Q v) w (geomEtaI (sOfX Q u) (sOfX Q v) w) ≤ bd) →
                                        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd := fun bd hok => by
                                      set dL := (sgn : ℝ) * (betaOfX Q xi - betaOfX Q xj)
                                      have hδ := hδ_in xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩
                                      have hdL_le_d : dL ≤ d := by rw [show dL = |betaOfX Q xi - betaOfX Q xj| from hδ.2.2]; exact henf hEsp
                                      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hδ.2.1 hd1 hdL_le_d
                                      have hch : chordSq (sOfX Q xi) (sOfX Q xj) dL ≤ chordSq (sOfX Q xi) (sOfX Q xj) d := by
                                        rw [chordSq_eq_cos, chordSq_eq_cos]; nlinarith [mul_nonneg hsi_pos.le hsj_pos.le, hcos]
                                      have hdomL : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj dL :=
                                        ⟨hxi0, hxi1, hxj0, hxj1, hδ.2.1, hdL_le_d.trans hd1, fun _ => hδ.2.2.symm.le, hdL_le_d.trans hdAng,
                                          hch.trans hlmax, (hS_ok.2.2.2.2.2 xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ dL hδ.1).1⟩
                                      have hdn := bnd_mono_down_d hQ (nk48_int64_toReal_le hzLo_dLH) hδ.1 hd_z hdL_le_d
                                        (div_nonneg (Int.cast_nonneg_iff.mpr hzIv0) hSpos.le) ((nk48_int64_toReal_le hzIv_pi).trans bnd_piLo48_lt_pi.le)
                                        (div_nonneg (Int.cast_nonneg_iff.mpr hdLo_nn) hSpos.le) ((nk48_int64_toReal_le (Int64.le_iff_toInt_le.mpr hS_ok.1)).trans bnd_piLo48_lt_pi.le)
                                        (fun t ht => (hbr_all xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).1)
                                        (fun t ht => (hS_ok.2.2.2.2.2 xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).1)
                                        (fun t ht => (hbr_all xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).2.2.2.2.2.2.2.trans (nk48_int64_toReal_nonpos (decide_eq_true_eq.mp hgd_np)))
                                        (fun t ht => (hS_ok.2.2.2.2.2 xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩ t ht).2.2.2.2.2.2.2.trans (nk48_int64_toReal_nonpos hgdS0))
                                      exact hdn.trans (hok hzSV xi xj dL hdomL hxi hxj hδ.1)
                                    set tgx := Iv48.add gxiS (Iv48.scaleInt sgn64 (Iv48.mul gdS bi.dbdx))
                                    set tgy := Iv48.add gxjS (Iv48.scaleInt (-sgn64) (Iv48.mul gdS bj.dbdx))
                                    refine nk48_dual_ite _ _ _ _ _ (fun _ => hfail hnext_red _ _) (fun htv => ?_)
                                    · obtain ⟨htgxV, htgyV⟩ := Bool.and_eq_true_iff.mp (nk48_bool_of_bang_false htv)
                                      have hsgn_eq : (sgn = 1 ∧ (0 : Int64) < sgn64) ∨ (sgn = -1 ∧ ¬((0 : Int64) < sgn64)) := by
                                        by_cases hc : cond1 = true
                                        · left; dsimp only [sgn, sgn64]; rw [ite_eq_left hc, ite_eq_left hc]; exact ⟨rfl, by decide⟩
                                        · right; dsimp only [sgn, sgn64]; rw [ite_eq_right hc, ite_eq_right hc]; exact ⟨rfl, by decide⟩
                                      have hsc1 : (sgn64.toInt : ℝ) = (sgn : ℝ) := by dsimp only [sgn, sgn64]; split <;> norm_num
                                      have hsc2 : ((-sgn64).toInt : ℝ) = -(sgn : ℝ) := by dsimp only [sgn, sgn64]; split <;> norm_num
                                      have htgx_all : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                                          ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                                            let δ := (sgn : ℝ) * (betaOfX Q u - betaOfX Q v)
                                            nk48Contains tgx (dSmoothBoundaryDxi sp u v δ + (sgn : ℝ) * (dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos u - 1) / sOfX Q u ^ 2))) := fun u hu v hv => by
                                        have r := hS_ok.2.2.2.2.2 u hu v hv _ (hδ_in u hu v hv).1
                                        have hsc := nk48_scaleInt (k := sgn64) (by dsimp only [sgn64]; split <;> decide) (nk48_mul (nk48_encloses_of_contains r.2.2.2.2.2.2) (hs_all u hu v hv).2.2.2.2.1)
                                        rw [hsc1] at hsc
                                        exact nk48_contains_of_valid (nk48_add (nk48_encloses_of_contains r.2.2.2.2.1) hsc) htgxV
                                      have htgy_all : ∀ u ∈ Set.Icc ((bx.lo.toInt : ℝ) / S48R) ((bx.hi.toInt : ℝ) / S48R),
                                          ∀ v ∈ Set.Icc ((by_.lo.toInt : ℝ) / S48R) ((by_.hi.toInt : ℝ) / S48R),
                                            let δ := (sgn : ℝ) * (betaOfX Q u - betaOfX Q v)
                                            nk48Contains tgy (dSmoothBoundaryDxj sp u v δ + (-(sgn : ℝ)) * (dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos v - 1) / sOfX Q v ^ 2))) := fun u hu v hv => by
                                        have r := hS_ok.2.2.2.2.2 u hu v hv _ (hδ_in u hu v hv).1
                                        have hsc := nk48_scaleInt (k := -sgn64) (by dsimp only [sgn64]; split <;> decide) (nk48_mul (nk48_encloses_of_contains r.2.2.2.2.2.2) (hs_all u hu v hv).2.2.2.2.2)
                                        rw [hsc2] at hsc
                                        exact nk48_contains_of_valid (nk48_add (nk48_encloses_of_contains r.2.2.2.2.2.1) hsc) htgyV
                                      cases hpi : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor bx tgx) with
                                      | none => exact hfail hnext_red _ _
                                      | some pti =>
                                        cases hpj : Iv48Core.evalSBetaPt48 p48 (Iv48.mvtAnchor by_ tgy) with
                                        | none => exact hfail hnext_red _ _
                                        | some ptj =>
                                          dsimp only
                                          cases hea : Iv48Core.evalBoundaryAnchorPts48 p48 branch pti ptj
                                              (Iv48.clampNonneg (if (0 : Int64) < sgn64 then Iv48.sub pti.beta ptj.beta else Iv48.sub ptj.beta pti.beta)) with
                                          | none => exact hfail hnext_red _ _
                                          | some ar =>
                                            rcases ar with ⟨va, r2a⟩; dsimp only
                                            have hc3_leaf : ∀ (bd48 : Int64) (bd : ℝ), (bd48.toInt : ℝ) / S48R ≤ bd →
                                                (Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) != Iv48Core.OVERFLOW48 && Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) != Iv48Core.OVERFLOW48 &&
                                                  decide (va.hi + Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) + Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) ≤ bd48)) = true →
                                                boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd :=
                                              fun bd48 bd hbd hok => nk48_bnd_case3_ok (bx := bx) (by_ := by_) (zIv := zIv) (zSurf := zSurf) (tgx := tgx) (tgy := tgy) (bi := bi) (bj := bj) (pti := pti) (ptj := ptj) (va := va) (r2a := r2a)
                                                hpV hbd hbi hbj htgxV htgyV hzLo_dLH hzIv0 hzIv1 hdLo_nn hS_ok.1
                                                (fun u hu v hv => (hδ_in u hu v hv).1)
                                                (fun u hu v hv t ht => (hbr_all u hu v hv t ht).1)
                                                (fun u hu v hv t ht => (hS_ok.2.2.2.2.2 u hu v hv t ht).1)
                                                (fun u hu v hv t ht => (hbr_all u hu v hv t ht).2.2.2.2.2.2.2.trans (nk48_int64_toReal_nonpos (decide_eq_true_eq.mp hgd_np)))
                                                (fun u hu v hv t ht => (hS_ok.2.2.2.2.2 u hu v hv t ht).2.2.2.2.2.2.2.trans (nk48_int64_toReal_nonpos hgdS0))
                                                htgx_all htgy_all hsgn_eq hbx hby hd_z ((hδ_in xi ⟨hbx.1, hbx.2⟩ xj ⟨hby.1, hby.2⟩).2.2 ▸ henf hEsp) hpi hpj hea hok
                                            exact ⟨(nk48_step_leaf (fun hok => hc3_leaf bound48 bound hb48 (by simpa only [bx, by_, Bool.and_assoc] using hok)) hnext_red).1,
                                              (nk48_step_leaf (fun hok => hc3_leaf bound48 bound hb48 (by simpa only [bx, by_, Bool.and_assoc] using hok)) hnext_red).2,
                                              hub_leaf (va := va) (okRem := Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) != Iv48Core.OVERFLOW48 && Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy) != Iv48Core.OVERFLOW48)
                                                (leafHi := va.hi + Iv48.mvtRem bx tgx (Iv48.mvtAnchor bx tgx) + Iv48.mvtRem by_ tgy (Iv48.mvtAnchor by_ tgy))
                                                (splitAx := if Iv48Core.le128U (Iv48.splitScore by_ tgy) (Iv48.splitScore bx tgx) then 0 else 1)
                                                hnext_red (fun bd48 bd hbd hok => hc3_leaf bd48 bd hbd (by simpa only [bx, by_, Bool.and_assoc] using hok))⟩
                              · -- Case 4: General 3D signed MVT
                                set ax := Iv48.mvtAnchor bx gxi; set ay := Iv48.mvtAnchor by_ gxj; set az := Iv48.mvtAnchor zTrim gd
                                set rx := Iv48.mvtRem bx gxi ax; set ry := Iv48.mvtRem by_ gxj ay; set rz := Iv48.mvtRem zTrim gd az
                                have hzT0 : 0 ≤ zTrim.lo.toInt := hzIv0.trans (Int64.le_iff_toInt_le.mp hzT_ge)
                                have hzT1 : zTrim.hi.toInt ≤ Iv48Core.piLo48.toInt := (Int64.le_iff_toInt_le.mp hzT_le).trans hzIv1
                                have hc4_call : ∀ {va r2a : Iv48} {bd : ℝ},
                                    Iv48Core.evalBoundaryAnchor48 p48 branch ax ay ⟨az, az⟩ = some (va, r2a) →
                                    rx ≠ OVERFLOW48 → ry ≠ OVERFLOW48 → rz ≠ OVERFLOW48 →
                                    (va.hi.toInt : ℝ) / S48R + (rx.toInt : ℝ) / S48R + (ry.toInt : ℝ) / S48R + (rz.toInt : ℝ) / S48R ≤ bd →
                                    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bd :=
                                  fun hea hnx hny hnz hsum => nk48_bnd_case4_ok hpV hSi.1 hSi.2.1 hSj.1 hSj.2.1 hSi.2.2.2.1 hSj.2.2.2.1 hzTV hgv.2.1 hgv.2.2.1 hgv.2.2.2 hzT0 hzT1 hbx hby hdT hleT
                                    (fun u hu v hv t ht => let r := hbr_all u hu v hv t ⟨(nk48_int64_toReal_le hzT_ge).trans ht.1, ht.2.trans (nk48_int64_toReal_le hzT_le)⟩; ⟨r.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2⟩)
                                    hea hnx hny hnz hsum
                                cases hea : Iv48Core.evalBoundaryAnchor48 p48 branch ax ay ⟨az, az⟩ with
                                | none => exact hfail htrim_red _ _
                                | some ar =>
                                  rcases ar with ⟨va, r2a⟩; dsimp only
                                  have hc4_ok : (rx != Iv48Core.OVERFLOW48 && ry != Iv48Core.OVERFLOW48 && rz != Iv48Core.OVERFLOW48 && Iv48.sum4Le48 va.hi rx ry rz bound48) = true →
                                      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ bound := by
                                    intro h4
                                    obtain ⟨h4_1, hs4⟩ := Bool.and_eq_true_iff.mp h4
                                    obtain ⟨h4_2, hnz⟩ := Bool.and_eq_true_iff.mp h4_1
                                    obtain ⟨hnx, hny⟩ := Bool.and_eq_true_iff.mp h4_2
                                    exact hc4_call hea (bne_iff_ne.mp hnx) (bne_iff_ne.mp hny) (bne_iff_ne.mp hnz) ((nk48_sum4Le48_sound hs4).trans hb48)
                                  have hc4_opt : ∀ h, (if (rx != Iv48Core.OVERFLOW48 && ry != Iv48Core.OVERFLOW48 && rz != Iv48Core.OVERFLOW48) = true then Iv48.checkedSum4 va.hi rx ry rz else none) = some h →
                                      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (h.toInt : ℝ) / S48R := by
                                    intro h hlo
                                    by_cases hokR : (rx != Iv48Core.OVERFLOW48 && ry != Iv48Core.OVERFLOW48 && rz != Iv48Core.OVERFLOW48) = true
                                    · rw [ite_eq_left hokR] at hlo
                                      obtain ⟨hokR_1, hnz⟩ := Bool.and_eq_true_iff.mp hokR
                                      obtain ⟨hnx, hny⟩ := Bool.and_eq_true_iff.mp hokR_1
                                      exact hc4_call hea (bne_iff_ne.mp hnx) (bne_iff_ne.mp hny) (bne_iff_ne.mp hnz) (nk48_checkedSum4_sound hlo).le
                                    · rw [ite_eq_right hokR] at hlo; cases hlo
                                  exact ⟨(nk48_step_leaf hc4_ok htrim_red).1, (nk48_step_leaf hc4_ok htrim_red).2,
                                    nk48_ub_leaf_opt hb48 htrim_red hc4_opt⟩

  exact ⟨fun hok hzV xi xj d hd hx hy hz => (hall xi xj d hzV hd hx hy hz).1 hok,
    fun ax b' hsp hok hzV xi xj d hd hx hy hz => (hall xi xj d hzV hd hx hy hz).2.1 ax b' hsp hok,
    fun hok hzV xi xj d hd hx hy hz => (hall xi xj d hzV hd hx hy hz).2.2.1 hok,
    fun h' hr hzV xi xj d hd hx hy hz => (hall xi xj d hzV hd hx hy hz).2.2.2.1 h' hr,
    fun lo b' hr bd hok hzV xi xj d hd hx hy hz => (hall xi xj d hzV hd hx hy hz).2.2.2.2.1 lo b' hr bd hok,
    fun ax b' hsp bd hok hzV xi xj d hd hx hy hz => (hall xi xj d hzV hd hx hy hz).2.2.2.2.2 ax b' hsp bd hok⟩

private lemma nk48_c2HiOpt_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv} {c2Ok : Bool}
    {diagHi c2Hi : Int64} (hpV : BoundaryIv48Valid sp p (Iv48Core.toBoundaryIv48 p c2Ok) c2Ok)
    (_hdiag : ∀ {s etaI : ℝ}, (sp.qNum : ℝ) / (sp.qDen : ℝ) - 1 ≤ s →
      s ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1) → 0 ≤ etaI → etaI ≤ Real.pi →
      boundaryObj sp s s (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) 0 etaI ≤ (diagHi.toInt : ℝ) / S48R)
    (hc2o : (if (Iv48Core.toBoundaryIv48 p c2Ok).corner2AlphaOk then
        match VoronoiK2.n30Corner2AlphaIv (toNKBoundarySpec sp) with
        | some civ => let h48 := VoronoiK2.cdivPos civ.hi 65536
          if -2305843009213693952 ≤ h48 && h48 ≤ 2305843009213693952 then some (max diagHi (Int64.ofInt h48)) else none
        | none => none
      else some diagHi) = some c2Hi) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    diagHi ≤ c2Hi ∧
    ((Iv48Core.toBoundaryIv48 p c2Ok).corner2AlphaOk = true → sp.cutMult = 0 ∧
      boundaryObj sp (Real.sqrt (Q ^ 2 - 1)) (Real.sqrt (Q ^ 2 - 1)) (alphaMax Q) (alphaMax Q) (2 * alphaMax Q)
        (geomEtaI (Real.sqrt (Q ^ 2 - 1)) (Real.sqrt (Q ^ 2 - 1)) (2 * alphaMax Q)) ≤ (c2Hi.toInt : ℝ) / S48R) := by
  by_cases hc : (Iv48Core.toBoundaryIv48 p c2Ok).corner2AlphaOk = true
  · rw [ite_eq_left hc] at hc2o
    cases hciv : VoronoiK2.n30Corner2AlphaIv (toNKBoundarySpec sp) with
    | none => rw [hciv] at hc2o; cases hc2o
    | some civ =>
      rw [hciv] at hc2o; dsimp only at hc2o
      by_cases hb : (-2305843009213693952 ≤ VoronoiK2.cdivPos civ.hi 65536 && VoronoiK2.cdivPos civ.hi 65536 ≤ 2305843009213693952) = true
      · rw [ite_eq_left hb, Option.some.injEq] at hc2o; subst hc2o
        have ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp hb
        have hcs := nk_n30Corner2AlphaIv_sound hciv
        have hSpos := S48R_pos
        have hcd : (civ.hi : ℝ) / (S : ℝ) ≤ ((Int64.ofInt (VoronoiK2.cdivPos civ.hi 65536)).toInt : ℝ) / S48R := by
          rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by linarith [decide_eq_true_eq.mp hlo]) (by linarith [decide_eq_true_eq.mp hhi])]
          unfold VoronoiK2.cdivPos
          have hd : civ.hi ≤ (-((-civ.hi) / 65536)) * 65536 := by
            have := Int.ediv_mul_le (-civ.hi) (by norm_num : (65536 : Int) ≠ 0); linarith
          have hdR : (civ.hi : ℝ) ≤ ((-((-civ.hi) / 65536) : Int) : ℝ) * 65536 := by exact_mod_cast hd
          have hS_eq : (S : ℝ) = S48R * 65536 := by rw [nk48_S48R_eq]; unfold S; norm_num
          rw [hS_eq, div_le_div_iff₀ (by positivity) hSpos]; nlinarith [hSpos]
        refine ⟨nk48_int64_le_max_left .., fun _ => ⟨hcs.2.2.1, ?_⟩⟩
        have hsm := nk48_sOfX_xMax hpV.hQ
        have h2 := hcs.2.2.2.2; rw [hsm] at h2
        exact h2.trans (hcd.trans (nk48_int64_toReal_le (nk48_int64_le_max_right ..)))
      · rw [ite_eq_right hb] at hc2o; cases hc2o
  · rw [ite_eq_right hc, Option.some.injEq] at hc2o; subst hc2o
    exact ⟨Int64.le_refl _, fun h => absurd h hc⟩

private theorem nk48_solveBoundaryUpper48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {c2Ok : Bool} {tol48 outB : Int64} {maxDepth maxBoxes : Nat}
    (hpV : BoundaryIv48Valid sp p (Iv48Core.toBoundaryIv48 p c2Ok) c2Ok) (hU : AtScaleU30 sp)
    (htol0 : 0 < tol48.toInt) (htol1 : tol48.toInt ≤ 2305843009213693952)
    (hres : Iv48Core.solveBoundaryUpper48 (toNKBoundarySpec sp) p (Iv48Core.toBoundaryIv48 p c2Ok) tol48 maxDepth maxBoxes = some outB)
    {si sj d etaI : ℝ} (hdom : BoundaryDomain sp si sj d etaI) :
    boundaryObj sp si sj (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) si) (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) sj) d etaI ≤
      (outB.toInt : ℝ) / S48R := by
  set p48 := Iv48Core.toBoundaryIv48 p c2Ok; set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  unfold Iv48Core.solveBoundaryUpper48 at hres
  have hbad : (!p48.valid || decide (tol48 ≤ (0 : Int64))) = false := by
    have hnot : ¬(tol48 ≤ (0 : Int64)) := fun h => absurd (Int64.le_iff_toInt_le.mp h) (by rw [Int64.toInt_zero]; omega)
    simp [hpV.hvalid, hnot]
  rw [hbad] at hres; dsimp only at hres
  cases hdg : Iv48Core.evalDiagUpperRaw (toNKBoundarySpec sp) p p48 tol48 with
  | none => rw [hdg] at hres; cases hres
  | some diagHi =>
    rw [hdg] at hres; dsimp only at hres
    have hdiag : ∀ {s etaI : ℝ}, (sp.qNum : ℝ) / (sp.qDen : ℝ) - 1 ≤ s →
        s ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1) → 0 ≤ etaI → etaI ≤ Real.pi →
        boundaryObj sp s s (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) 0 etaI ≤ (diagHi.toInt : ℝ) / S48R :=
      fun h0 h1 e0 e1 => nk48_evalDiagUpperRaw_sound hpV htol0 htol1 hdg h0 h1 e0 e1
    let c2OptTerm : Option Int64 := if p48.corner2AlphaOk then match VoronoiK2.n30Corner2AlphaIv (toNKBoundarySpec sp) with | some civ => let h48 := VoronoiK2.cdivPos civ.hi 65536; if -2305843009213693952 ≤ h48 && h48 ≤ 2305843009213693952 then some (max diagHi (Int64.ofInt h48)) else none | none => none else some diagHi
    change (if false = true then none else match c2OptTerm with
      | none => none
      | some c2Hi =>
        let xs := [0, Iv48Core.fdivPos64 p48.dMax.lo 4, Iv48Core.fdivPos64 p48.dMax.lo 2, Iv48Core.fdivPos64 (p48.dMax.lo * 3) 4, p48.dMax.lo]
        let pts := List.foldl (fun acc x => match Iv48Core.evalSBetaPt48 p48 x with | some pt => acc.push pt | none => acc) #[] xs
        let seedLo := Iv48Core.seedBoundaryLo48Aux p48 pts pts.size 0 c2Hi
        let initBound := max c2Hi (seedLo + tol48)
        if initBound ≤ Iv48Core.LIM48 then
          let dCap48 := min Iv48Core.piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)
          let root48 : Iv48Core.Box3_48 := ⟨⟨0, p48.dMaxGrid⟩, ⟨0, p48.dMaxGrid⟩, ⟨0, dCap48⟩⟩
          Iv48Core.worklist3UB48 p48 tol48 maxBoxes initBound initBound [(maxDepth, root48)]
        else none) = some outB at hres
    rw [ite_eq_right (by decide)] at hres
    cases hc2_eq : c2OptTerm with
    | none => rw [hc2_eq] at hres; cases hres
    | some c2Hi =>
      rw [hc2_eq] at hres; dsimp only at hres
      obtain ⟨hd_le, hc2_bd⟩ := nk48_c2HiOpt_sound hpV hdiag hc2_eq
      have hfin : ∀ init : Int64, c2Hi ≤ init →
          (if init ≤ Iv48Core.LIM48 then
            let dCap48 := min Iv48Core.piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)
            Iv48Core.worklist3UB48 p48 tol48 maxBoxes init init [(maxDepth, ⟨⟨0, p48.dMaxGrid⟩, ⟨0, p48.dMaxGrid⟩, ⟨0, dCap48⟩⟩)]
           else none) = some outB →
          boundaryObj sp si sj (betaOfS Q si) (betaOfS Q sj) d etaI ≤ (outB.toInt : ℝ) / S48R := by
        intro init hinit hwl
        by_cases hlim : init ≤ Iv48Core.LIM48
        · rw [ite_eq_left hlim] at hwl
          have hcb : init.toInt ≤ 2305843009213693952 := by rw [← nk48_LIM48_toInt]; exact Int64.le_iff_toInt_le.mp hlim
          have hwlS := nk48_worklist3UB48_sound (p48 := p48) (tol48 := tol48)
            (BoxOk := fun bd bx => bx.z.isValid = true → ∀ xi xj w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj w →
              nk48Contains bx.x xi → nk48Contains bx.y xj → nk48Contains bx.z w →
              boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) w (geomEtaI (sOfX Q xi) (sOfX Q xj) w) ≤ (bd.toInt : ℝ) / S48R)
            htol0 htol1
            (fun hle hb hzV xi xj w hw hx hy hz => (hb hzV xi xj w hw hx hy hz).trans (nk48_int64_toReal_le hle))
            init
            (fun b h bx hge hok => (nk48_bnd_step_cases hpV hU (bound48 := b) (bound := (b.toInt : ℝ) / S48R) le_rfl
              (fun h0 h1 e0 e1 => (hdiag h0 h1 e0 e1).trans (nk48_int64_toReal_le (Int64.le_trans hd_le (Int64.le_trans hinit hge))))
              (fun hc => ⟨(hc2_bd hc).1, (hc2_bd hc).2.trans (nk48_int64_toReal_le (Int64.le_trans hinit hge))⟩)).2.2.1 hok)
            (fun b h h' bx hge hr => (nk48_bnd_step_cases hpV hU (bound48 := b) (bound := (b.toInt : ℝ) / S48R) le_rfl
              (fun h0 h1 e0 e1 => (hdiag h0 h1 e0 e1).trans (nk48_int64_toReal_le (Int64.le_trans hd_le (Int64.le_trans hinit hge))))
              (fun hc => ⟨(hc2_bd hc).1, (hc2_bd hc).2.trans (nk48_int64_toReal_le (Int64.le_trans hinit hge))⟩)).2.2.2.1 h' hr)
            (fun b h lo b' bx hge hr bo hok => (nk48_bnd_step_cases hpV hU (bound48 := b) (bound := (b.toInt : ℝ) / S48R) le_rfl
              (fun h0 h1 e0 e1 => (hdiag h0 h1 e0 e1).trans (nk48_int64_toReal_le (Int64.le_trans hd_le (Int64.le_trans hinit hge))))
              (fun hc => ⟨(hc2_bd hc).1, (hc2_bd hc).2.trans (nk48_int64_toReal_le (Int64.le_trans hinit hge))⟩)).2.2.2.2.1 lo b' hr ((bo.toInt : ℝ) / S48R) hok)
            (fun b h ax b' bx hge hr bo hok => (nk48_bnd_step_cases hpV hU (bound48 := b) (bound := (b.toInt : ℝ) / S48R) le_rfl
              (fun h0 h1 e0 e1 => (hdiag h0 h1 e0 e1).trans (nk48_int64_toReal_le (Int64.le_trans hd_le (Int64.le_trans hinit hge))))
              (fun hc => ⟨(hc2_bd hc).1, (hc2_bd hc).2.trans (nk48_int64_toReal_le (Int64.le_trans hinit hge))⟩)).2.2.2.2.2 ax b' hr ((bo.toInt : ℝ) / S48R) hok)
            (fun _ bx h' hl hzV xi xj w hw hx hy hz => nk48_boundaryLeafHi48_sound hpV hU hzV hl hw hx hy hz)
            (fun _ bx h1 h2 hzV xi xj w hw hx hy hz => (nk48_split_cover hx).elim (h1 hzV xi xj w hw · hy hz) (h2 hzV xi xj w hw · hy hz))
            (fun _ bx h1 h2 hzV xi xj w hw hx hy hz => (nk48_split_cover hy).elim (h1 hzV xi xj w hw hx · hz) (h2 hzV xi xj w hw hx · hz))
            (fun _ bx h1 h2 hzV xi xj w hw hx hy hz =>
              let hs := nk48_isValid_split hzV
              (nk48_split_cover hz).elim (h1 hs.1 xi xj w hw hx hy) (h2 hs.2 xi xj w hw hx hy))
            maxBoxes init init _ outB (Int64.le_refl _) hcb hwl
          rcases hdom with ⟨hsi0, hsi1, hsj0, hsj1, hd0, hd1, henf, hdAng, hlmax, he0, he1, heEq⟩
          by_cases hr2_0 : chordSq si sj d = 0
          · obtain ⟨rfl, rfl⟩ := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.boundary_diag_r2_zero_iff (by linarith [hpV.hQ]) (by linarith [hpV.hQ]) hd0 hd1).mp hr2_0
            exact (hdiag hsi0 hsi1 he0 he1).trans (nk48_int64_toReal_le (Int64.le_trans hd_le (Int64.le_trans hinit hwlS.1)))
          · have hr2p : 0 < chordSq si sj d := lt_of_le_of_ne (by
              have hsi_nn : 0 ≤ si := by linarith [hpV.hQ]
              have hsj_nn : 0 ≤ sj := by linarith [hpV.hQ]
              unfold chordSq; positivity) (Ne.symm hr2_0)
            obtain ⟨xi, hxiI, hsi_eq, hbi_eq⟩ := exists_x_of_s hpV.hQ hsi0 hsi1
            obtain ⟨xj, hxjI, hsj_eq, hbj_eq⟩ := exists_x_of_s hpV.hQ hsj0 hsj1
            have hxdom : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d := ⟨hxiI.1, hxiI.2, hxjI.1, hxjI.2, hd0, hd1,
              fun h => by rw [hbi_eq, hbj_eq]; exact henf h, by rw [hbi_eq, hbj_eq]; exact hdAng,
              by rw [hsi_eq, hsj_eq]; exact hlmax, by rw [hsi_eq, hsj_eq]; exact hr2p⟩
            have hdCap := nk48_dCap48_spec hpV rfl
            have hroot := hwlS.2 _ (List.mem_cons_self ..) hdCap.1 xi xj d hxdom
              ⟨by change ((0 : Int64).toInt : ℝ) / S48R ≤ xi; simp [hxiI.1], hxiI.2.trans hpV.hDMaxGridGe⟩
              ⟨by change ((0 : Int64).toInt : ℝ) / S48R ≤ xj; simp [hxjI.1], hxjI.2.trans hpV.hDMaxGridGe⟩ (hdCap.2 hxdom)
            rwa [hsi_eq, hsj_eq, hbi_eq, hbj_eq, ← heEq] at hroot
        · rw [ite_eq_right hlim] at hwl; cases hwl
      exact hfin _ (nk48_int64_le_max_left ..) hres

private theorem nk48_solveBoundaryBisect48_sound {sp : BoundarySpec} {p : VoronoiK2.BoundaryIv}
    {c2Ok : Bool} {tol48 outB : Int64}
    (hpV : BoundaryIv48Valid sp p (Iv48Core.toBoundaryIv48 p c2Ok) c2Ok) (hU : AtScaleU30 sp)
    (htol0 : 0 < tol48.toInt) (htol1 : tol48.toInt ≤ 2305843009213693952)
    (hres : Iv48Core.solveBoundaryBisect48 (toNKBoundarySpec sp) p (Iv48Core.toBoundaryIv48 p c2Ok) tol48 = some outB)
    {si sj d etaI : ℝ} (hdom : BoundaryDomain sp si sj d etaI) :
    boundaryObj sp si sj (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) si) (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) sj) d etaI ≤
      (outB.toInt : ℝ) / S48R := by
  set p48 := Iv48Core.toBoundaryIv48 p c2Ok; set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  unfold Iv48Core.solveBoundaryBisect48 at hres
  have hbad : (!p48.valid || decide (tol48 ≤ (0 : Int64))) = false := by
    have hnot : ¬(tol48 ≤ (0 : Int64)) := fun h => absurd (Int64.le_iff_toInt_le.mp h) (by rw [Int64.toInt_zero]; omega)
    simp [hpV.hvalid, hnot]
  rw [hbad] at hres; dsimp only at hres
  cases hdg : Iv48Core.evalDiagUpperRaw (toNKBoundarySpec sp) p p48 tol48 with
  | none => rw [hdg] at hres; cases hres
  | some diagHi =>
    rw [hdg] at hres; dsimp only at hres
    have hdiag : ∀ {s etaI : ℝ}, (sp.qNum : ℝ) / (sp.qDen : ℝ) - 1 ≤ s →
        s ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1) → 0 ≤ etaI → etaI ≤ Real.pi →
        boundaryObj sp s s (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) 0 etaI ≤ (diagHi.toInt : ℝ) / S48R :=
      fun h0 h1 e0 e1 => nk48_evalDiagUpperRaw_sound hpV htol0 htol1 hdg h0 h1 e0 e1
    let c2OptTerm : Option Int64 := if p48.corner2AlphaOk then match VoronoiK2.n30Corner2AlphaIv (toNKBoundarySpec sp) with | some civ => let h48 := VoronoiK2.cdivPos civ.hi 65536; if -2305843009213693952 ≤ h48 && h48 ≤ 2305843009213693952 then some (max diagHi (Int64.ofInt h48)) else none | none => none else some diagHi
    change (if false = true then none else match c2OptTerm with
      | none => none
      | some c2Hi =>
        let xs := [0, Iv48Core.fdivPos64 p48.dMax.lo 4, Iv48Core.fdivPos64 p48.dMax.lo 2, Iv48Core.fdivPos64 (p48.dMax.lo * 3) 4, p48.dMax.lo]
        let pts := List.foldl (fun acc x => match Iv48Core.evalSBetaPt48 p48 x with | some pt => acc.push pt | none => acc) #[] xs
        let lo0 := Iv48Core.seedBoundaryLo48Aux p48 pts pts.size 0 c2Hi
        let dCap48 := min Iv48Core.piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)
        let root48 : Iv48Core.Box3_48 := ⟨⟨0, p48.dMaxGrid⟩, ⟨0, p48.dMaxGrid⟩, ⟨0, dCap48⟩⟩
        let chk : Int64 → UInt8 := fun b => if b < c2Hi then 1 else Iv48Core.worklist3_48 (Iv48Core.boundaryStepBox48 p48 b) 131072 [(64, root48)]
        if chk lo0 == 0 then some lo0
        else match Iv48Core.expandHi48Aux chk lo0 (max tol48 (Iv48Core.fdivPos64 Iv48Core.S48 1000)) 24 with
          | some (lo, hi) => Iv48Core.bisectBound48Aux chk lo hi (max 1 tol48) 32
          | none => none) = some outB at hres
    rw [ite_eq_right (by decide)] at hres
    cases hc2_eq : c2OptTerm with
    | none => rw [hc2_eq] at hres; cases hres
    | some c2Hi =>
      rw [hc2_eq] at hres; dsimp only at hres
      obtain ⟨hd_le, hc2_bd⟩ := nk48_c2HiOpt_sound hpV hdiag hc2_eq
      set dCap48 := min Iv48Core.piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)
      set root48 : Iv48Core.Box3_48 := ⟨⟨0, p48.dMaxGrid⟩, ⟨0, p48.dMaxGrid⟩, ⟨0, dCap48⟩⟩
      set chk : Int64 → UInt8 := fun b => if b < c2Hi then 1 else Iv48Core.worklist3_48 (Iv48Core.boundaryStepBox48 p48 b) 131072 [(64, root48)]
      have hchk_sound : ∀ b : Int64, chk b = 0 →
          boundaryObj sp si sj (betaOfS Q si) (betaOfS Q sj) d etaI ≤ (b.toInt : ℝ) / S48R := fun b hb => by
        dsimp only [chk] at hb
        by_cases hlt : b < c2Hi
        · rw [ite_eq_left hlt] at hb; cases hb
        · rw [ite_eq_right hlt] at hb
          have hge : c2Hi ≤ b := Int64.le_iff_toInt_le.mpr (by_contra fun h => hlt (Int64.lt_iff_toInt_lt.mpr (lt_of_not_ge h)))
          have hwl := nk48_worklist3_48_sound
            (BoxOk := fun bx => bx.z.isValid = true → ∀ xi xj w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj w →
              nk48Contains bx.x xi → nk48Contains bx.y xj → nk48Contains bx.z w →
              boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) w (geomEtaI (sOfX Q xi) (sOfX Q xj) w) ≤ (b.toInt : ℝ) / S48R)
            (fun bx hok => (nk48_bnd_step_cases (b := bx) (hiCap48 := 0) hpV hU (bound48 := b) (bound := (b.toInt : ℝ) / S48R) le_rfl
              (fun h0 h1 e0 e1 => (hdiag h0 h1 e0 e1).trans (nk48_int64_toReal_le (Int64.le_trans hd_le hge)))
              (fun hc => ⟨(hc2_bd hc).1, (hc2_bd hc).2.trans (nk48_int64_toReal_le hge)⟩)).1 hok)
            (fun bx ax b' hsp hok => (nk48_bnd_step_cases (b := bx) (hiCap48 := 0) hpV hU (bound48 := b) (bound := (b.toInt : ℝ) / S48R) le_rfl
              (fun h0 h1 e0 e1 => (hdiag h0 h1 e0 e1).trans (nk48_int64_toReal_le (Int64.le_trans hd_le hge)))
              (fun hc => ⟨(hc2_bd hc).1, (hc2_bd hc).2.trans (nk48_int64_toReal_le hge)⟩)).2.1 ax b' hsp hok)
            (fun bx h1 h2 hzV xi xj w hw hx hy hz => (nk48_split_cover hx).elim (h1 hzV xi xj w hw · hy hz) (h2 hzV xi xj w hw · hy hz))
            (fun bx h1 h2 hzV xi xj w hw hx hy hz => (nk48_split_cover hy).elim (h1 hzV xi xj w hw hx · hz) (h2 hzV xi xj w hw hx · hz))
            (fun bx h1 h2 hzV xi xj w hw hx hy hz => let hs := nk48_isValid_split hzV; (nk48_split_cover hz).elim (h1 hs.1 xi xj w hw hx hy) (h2 hs.2 xi xj w hw hx hy))
            131072 [(64, root48)] hb (64, root48) (List.mem_cons_self ..)
          rcases hdom with ⟨hsi0, hsi1, hsj0, hsj1, hd0, hd1, henf, hdAng, hlmax, he0, he1, heEq⟩
          by_cases hr2_0 : chordSq si sj d = 0
          · obtain ⟨rfl, rfl⟩ := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.boundary_diag_r2_zero_iff (by linarith [hpV.hQ]) (by linarith [hpV.hQ]) hd0 hd1).mp hr2_0
            exact (hdiag hsi0 hsi1 he0 he1).trans (nk48_int64_toReal_le (Int64.le_trans hd_le hge))
          · have hr2p : 0 < chordSq si sj d := lt_of_le_of_ne (by
              have hsi_nn : 0 ≤ si := by linarith [hpV.hQ]
              have hsj_nn : 0 ≤ sj := by linarith [hpV.hQ]
              unfold chordSq; positivity) (Ne.symm hr2_0)
            obtain ⟨xi, hxiI, hsi_eq, hbi_eq⟩ := exists_x_of_s hpV.hQ hsi0 hsi1
            obtain ⟨xj, hxjI, hsj_eq, hbj_eq⟩ := exists_x_of_s hpV.hQ hsj0 hsj1
            have hxdom : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d := ⟨hxiI.1, hxiI.2, hxjI.1, hxjI.2, hd0, hd1,
              fun h => by rw [hbi_eq, hbj_eq]; exact henf h, by rw [hbi_eq, hbj_eq]; exact hdAng,
              by rw [hsi_eq, hsj_eq]; exact hlmax, by rw [hsi_eq, hsj_eq]; exact hr2p⟩
            have hdCap := nk48_dCap48_spec hpV rfl
            have hr := hwl hdCap.1 xi xj d hxdom
              ⟨by change ((0 : Int64).toInt : ℝ) / S48R ≤ xi; simp [hxiI.1], hxiI.2.trans hpV.hDMaxGridGe⟩
              ⟨by change ((0 : Int64).toInt : ℝ) / S48R ≤ xj; simp [hxjI.1], hxjI.2.trans hpV.hDMaxGridGe⟩ (hdCap.2 hxdom)
            rwa [hsi_eq, hsj_eq, hbi_eq, hbj_eq, ← heEq] at hr
      have hfin : ∀ lo0 : Int64,
          (if (chk lo0 == 0) = true then some lo0
           else match Iv48Core.expandHi48Aux chk lo0 (max tol48 (Iv48Core.fdivPos64 Iv48Core.S48 1000)) 24 with
             | some (lo, hi) => Iv48Core.bisectBound48Aux chk lo hi (max (1 : Int64) tol48) 32
             | none => none) = some outB → chk outB = 0 := fun lo0 h => by
        by_cases h0 : (chk lo0 == 0) = true
        · rw [ite_eq_left h0, Option.some.injEq] at h; rw [← h]; exact beq_iff_eq.mp h0
        · rw [ite_eq_right h0] at h
          cases hex : Iv48Core.expandHi48Aux chk lo0 (max tol48 (Iv48Core.fdivPos64 Iv48Core.S48 1000)) 24 with
          | none => rw [hex] at h; cases h
          | some pr => rw [hex] at h; exact nk48_bisectBound48Aux_sound 32 pr.1 pr.2 _ outB (nk48_expandHi48Aux_sound 24 lo0 _ pr.1 pr.2 hex) h
      exact hchk_sound outB (hfin _ hres)

end BoundaryPartB2

/-! ### Public Exports -/

theorem native_autoCheckBoundaryBudget_sound (sp : BoundarySpec) (b : Int) (maxDepth maxBoxes : Nat)
    (hU : AtScaleU30 sp)
    (hchk : VoronoiK2.autoCheckBoundaryBudget (toNKBoundarySpec sp) b maxDepth maxBoxes = true)
    {si sj d etaI : ℝ} (hdom : BoundaryDomain sp si sj d etaI) :
    boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤ (b : ℝ) / (S : ℝ) := by
  have hQeq : Q0 = (sp.qNum : ℝ) / (sp.qDen : ℝ) := hU.symm
  rw [hQeq]
  unfold VoronoiK2.autoCheckBoundaryBudget at hchk
  cases hp : (toNKBoundarySpec sp).toIv with
  | none => rw [hp] at hchk; cases hchk
  | some p =>
    rw [hp] at hchk; dsimp only at hchk
    by_cases hdg : (!VoronoiK2.checkBoundaryDiag (toNKBoundarySpec sp) p b) = true
    · rw [ite_eq_left hdg] at hchk; cases hchk
    · rw [ite_eq_right hdg] at hchk
      have hdiag : VoronoiK2.checkBoundaryDiag (toNKBoundarySpec sp) p b = true := nk48_bool_true_of_not (by simpa using hdg)
      let c2pair0 : Bool × Bool := match VoronoiK2.n30Corner2AlphaIv (toNKBoundarySpec sp) with | some civ => (decide (civ.hi ≤ b), decide (b < civ.lo) && VoronoiK2.ratLe (mkRat 4 1) (toNKBoundarySpec sp).lMaxSq) | none => (false, false)
      change (if c2pair0.2 = true then false else
        let b48I := VoronoiK2.fdivPos b 65536
        let p48 := Iv48Core.toBoundaryIv48 p c2pair0.1
        if (p48.valid && decide (-2305843009213693952 ≤ b48I) && decide (b48I ≤ 2305843009213693952)) = true then
          let dCap48 := min Iv48Core.piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)
          let root48 : Iv48Core.Box3_48 := ⟨⟨0, p48.dMaxGrid⟩, ⟨0, p48.dMaxGrid⟩, ⟨0, dCap48⟩⟩
          let res := Iv48Core.worklist3_48 (Iv48Core.boundaryStepBox48 p48 (Int64.ofInt b48I)) maxBoxes [(maxDepth, root48)]
          if (res == 0) = true then true else if (res == 1) = true then false else VoronoiK2.autoCheckBoundaryBudget64 p b maxDepth (min maxBoxes 1024)
        else VoronoiK2.autoCheckBoundaryBudget64 p b maxDepth maxBoxes) = true at hchk
      generalize hc2p : c2pair0 = c2pair at hchk
      by_cases href : c2pair.2 = true
      · rw [ite_eq_left href] at hchk; cases hchk
      · rw [ite_eq_right href] at hchk
        have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp]; rfl)
        set b48I := VoronoiK2.fdivPos b 65536
        set p48 := Iv48Core.toBoundaryIv48 p c2pair.1
        by_cases hgate : (p48.valid && decide (-2305843009213693952 ≤ b48I) && decide (b48I ≤ 2305843009213693952)) = true
        · rw [ite_eq_left hgate] at hchk
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hgate
          obtain ⟨hval, hbLo⟩ := Bool.and_eq_true_iff.mp h1
          have hbHi := decide_eq_true_eq.mp h2
          have hpV := toBoundaryIv48_valid hp hval
          set dCap48 := min Iv48Core.piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)
          set root48 : Iv48Core.Box3_48 := ⟨⟨0, p48.dMaxGrid⟩, ⟨0, p48.dMaxGrid⟩, ⟨0, dCap48⟩⟩
          set b48 := Int64.ofInt b48I
          set res := Iv48Core.worklist3_48 (Iv48Core.boundaryStepBox48 p48 b48) maxBoxes [(maxDepth, root48)]
          by_cases hr0 : (res == 0) = true
          · have hb_le : (b48.toInt : ℝ) / S48R ≤ (b : ℝ) / (S : ℝ) :=
              nk48_bound_le_S (decide_eq_true_eq.mp hbLo) hbHi rfl
            have hc2_bd : p48.corner2AlphaOk = true → sp.cutMult = 0 ∧
                boundaryObj sp (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1)) (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
                  (alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ))) (alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ))) (2 * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
                  (geomEtaI (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1)) (Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1)) (2 * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))) ≤ (b : ℝ) / (S : ℝ) := by
              intro hc; rw [hpV.hC2Eq] at hc
              cases hciv : VoronoiK2.n30Corner2AlphaIv (toNKBoundarySpec sp) with
              | none => dsimp only [c2pair0] at hc2p; rw [hciv] at hc2p; rw [← hc2p] at hc; cases hc
              | some civ =>
                dsimp only [c2pair0] at hc2p; rw [hciv] at hc2p; have hle_civ : civ.hi ≤ b := decide_eq_true_eq.mp (by rw [← hc2p] at hc; exact hc)
                have hcs := nk_n30Corner2AlphaIv_sound hciv
                refine ⟨hcs.2.2.1, ?_⟩
                have h2 := hcs.2.2.2.2; rw [nk48_sOfX_xMax hpV.hQ] at h2
                exact h2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle_civ) FixedIv.S_pos_real.le)
            have hds : ∀ {s eta : ℝ}, (sp.qNum : ℝ) / (sp.qDen : ℝ) - 1 ≤ s → s ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1) →
                0 ≤ eta → eta ≤ Real.pi → boundaryObj sp s s (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) 0 eta ≤ (b : ℝ) / (S : ℝ) :=
              fun h0 h1 e0 e1 => nk_checkBoundaryDiag_sound hp hdiag h0 h1 e0 e1
            have hwl := nk48_worklist3_48_sound
              (BoxOk := fun bx => bx.z.isValid = true → ∀ xi xj w, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj w →
                nk48Contains bx.x xi → nk48Contains bx.y xj → nk48Contains bx.z w →
                boundaryObj sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
                  (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) w
                  (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) w) ≤ (b : ℝ) / (S : ℝ))
              (fun bx hok => (nk48_bnd_step_cases (b := bx) (hiCap48 := 0) hpV hU hb_le hds hc2_bd).1 hok)
              (fun bx ax b' hsp hok => (nk48_bnd_step_cases (b := bx) (hiCap48 := 0) hpV hU hb_le hds hc2_bd).2.1 ax b' hsp hok)
              (fun bx h1 h2 hzV xi xj w hw hx hy hz => (nk48_split_cover hx).elim (h1 hzV xi xj w hw · hy hz) (h2 hzV xi xj w hw · hy hz))
              (fun bx h1 h2 hzV xi xj w hw hx hy hz => (nk48_split_cover hy).elim (h1 hzV xi xj w hw hx · hz) (h2 hzV xi xj w hw hx · hz))
              (fun bx h1 h2 hzV xi xj w hw hx hy hz => let hs := nk48_isValid_split hzV; (nk48_split_cover hz).elim (h1 hs.1 xi xj w hw hx hy) (h2 hs.2 xi xj w hw hx hy))
              maxBoxes [(maxDepth, root48)] (beq_iff_eq.mp hr0) (maxDepth, root48) (List.mem_cons_self ..)
            rcases hdom with ⟨hsi0, hsi1, hsj0, hsj1, hd0, hd1, henf, hdAng, hlmax, he0, he1, heEq⟩
            by_cases hr2_0 : chordSq si sj d = 0
            · obtain ⟨rfl, rfl⟩ := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.boundary_diag_r2_zero_iff (by linarith [hpV.hQ]) (by linarith [hpV.hQ]) hd0 hd1).mp hr2_0
              exact hds hsi0 hsi1 he0 he1
            · have hr2p : 0 < chordSq si sj d := lt_of_le_of_ne (by
                have hsi_nn : 0 ≤ si := by linarith [hpV.hQ]
                have hsj_nn : 0 ≤ sj := by linarith [hpV.hQ]
                unfold chordSq; positivity) (Ne.symm hr2_0)
              obtain ⟨xi, hxiI, hsi_eq, hbi_eq⟩ := exists_x_of_s hpV.hQ hsi0 hsi1
              obtain ⟨xj, hxjI, hsj_eq, hbj_eq⟩ := exists_x_of_s hpV.hQ hsj0 hsj1
              have hxdom : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d := ⟨hxiI.1, hxiI.2, hxjI.1, hxjI.2, hd0, hd1,
                fun h => by rw [hbi_eq, hbj_eq]; exact henf h, by rw [hbi_eq, hbj_eq]; exact hdAng,
                by rw [hsi_eq, hsj_eq]; exact hlmax, by rw [hsi_eq, hsj_eq]; exact hr2p⟩
              have hdCap := nk48_dCap48_spec hpV rfl
              have hr := hwl hdCap.1 xi xj d hxdom
                ⟨by change ((0 : Int64).toInt : ℝ) / S48R ≤ xi; simp [hxiI.1], hxiI.2.trans hpV.hDMaxGridGe⟩
                ⟨by change ((0 : Int64).toInt : ℝ) / S48R ≤ xj; simp [hxjI.1], hxjI.2.trans hpV.hDMaxGridGe⟩ (hdCap.2 hxdom)
              rwa [hsi_eq, hsj_eq, hbi_eq, hbj_eq, ← heEq] at hr
          · rw [ite_eq_right hr0] at hchk
            by_cases hr1 : (res == 1) = true
            · rw [ite_eq_left hr1] at hchk; cases hchk
            · rw [ite_eq_right hr1] at hchk; exact nk_autoCheckBoundaryBudget64_sound hp hdiag hchk hdom
        · rw [ite_eq_right hgate] at hchk; exact nk_autoCheckBoundaryBudget64_sound hp hdiag hchk hdom

theorem native_autoCheckBoundary_sound (sp : BoundarySpec) (b : Int) (depth : Nat)
    (hU : AtScaleU30 sp)
    (hchk : VoronoiK2.autoCheckBoundary (toNKBoundarySpec sp) b depth = true)
    {si sj d etaI : ℝ} (hdom : BoundaryDomain sp si sj d etaI) :
    boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤ (b : ℝ) / (S : ℝ) :=
  native_autoCheckBoundaryBudget_sound sp b _ _ hU hchk hdom

theorem evalBoundaryUpperOnline_sound (sp : VoronoiK2.BoundarySpec) (tolRaw v : Int) (fb : Bool)
    (hU : AtScaleU30 (ofNKBoundarySpec sp))
    (hres : VoronoiK2.evalBoundaryUpperOnline sp tolRaw = some (v, fb))
    {si sj d etaI : ℝ} (hdom : BoundaryDomain (ofNKBoundarySpec sp) si sj d etaI) :
    boundaryObj (ofNKBoundarySpec sp) si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤ (v : ℝ) / (S : ℝ) := by
  have hQeq : Q0 = ((ofNKBoundarySpec sp).qNum : ℝ) / ((ofNKBoundarySpec sp).qDen : ℝ) := hU.symm
  rw [hQeq]
  unfold VoronoiK2.evalBoundaryUpperOnline at hres
  have hsp : toNKBoundarySpec (ofNKBoundarySpec sp) = sp := rfl
  cases hp : sp.toIv with
  | none => rw [hp] at hres; cases hres
  | some p =>
    rw [hp] at hres; dsimp only at hres
    set tol48I := max 1 (VoronoiK2.fdivPos tolRaw 65536)
    set c2Ok := match VoronoiK2.n30Corner2AlphaIv sp with | some _ => sp.cutMult == 0 | none => false
    set p48 := Iv48Core.toBoundaryIv48 p c2Ok
    let res48Term : Option Int64 := if p48.valid && decide (tol48I ≤ 2305843009213693952) then
      match Iv48Core.solveBoundaryUpper48 sp p p48 (Int64.ofInt tol48I) 60 32768 with
      | some w => some w | none => Iv48Core.solveBoundaryBisect48 sp p p48 (Int64.ofInt tol48I)
      else none
    change (match res48Term with
      | some b48 => some (b48.toInt * 65536, false)
      | none =>
        let chk : Int → Bool := fun b => VoronoiK2.checkBoundaryDiag sp p b && VoronoiK2.autoCheckBoundaryBudget64 p b 40 8192
        let lo0 := match VoronoiK2.n30Corner2AlphaIv sp with | some civ => civ.hi | none => p.negMinPPi.hi
        if chk lo0 then some (lo0, true)
        else match VoronoiK2.expandHiAux chk lo0 (max tolRaw (VoronoiK2.S / 1000)) 32 with
          | some (lo, hi) => (VoronoiK2.bisectBoundAux chk lo hi (max 1 tolRaw) 40).map (fun x => (x, true))
          | none => none) = some (v, fb) at hres
    cases hr48_eq : res48Term with
    | some b48 =>
      rw [hr48_eq] at hres; cases hres
      dsimp only [res48Term] at hr48_eq
      by_cases hg : (p48.valid && decide (tol48I ≤ 2305843009213693952)) = true
      · rw [ite_eq_left hg] at hr48_eq
        obtain ⟨hval, htHi⟩ := Bool.and_eq_true_iff.mp hg
        have hpV := toBoundaryIv48_valid (hsp.symm ▸ hp) hval
        have ht0 : 0 < (Int64.ofInt tol48I).toInt := by rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by omega) (by linarith [decide_eq_true_eq.mp htHi])]; omega
        have ht1 : (Int64.ofInt tol48I).toInt ≤ 2305843009213693952 := by rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by omega) (by linarith [decide_eq_true_eq.mp htHi])]; exact decide_eq_true_eq.mp htHi
        have hbd : boundaryObj (ofNKBoundarySpec sp) si sj (betaOfS (((ofNKBoundarySpec sp).qNum : ℝ) / ((ofNKBoundarySpec sp).qDen : ℝ)) si)
            (betaOfS (((ofNKBoundarySpec sp).qNum : ℝ) / ((ofNKBoundarySpec sp).qDen : ℝ)) sj) d etaI ≤ (b48.toInt : ℝ) / S48R := by
          cases hu : Iv48Core.solveBoundaryUpper48 sp p p48 (Int64.ofInt tol48I) 60 32768 with
          | some w => rw [hu, Option.some.injEq] at hr48_eq; subst hr48_eq; exact nk48_solveBoundaryUpper48_sound hpV hU ht0 ht1 hu hdom
          | none => rw [hu] at hr48_eq; exact nk48_solveBoundaryBisect48_sound hpV hU ht0 ht1 hr48_eq hdom
        have heq_S : (b48.toInt : ℝ) / S48R = ((b48.toInt * 65536 : Int) : ℝ) / (S : ℝ) := by
          have hS : (S : ℝ) = S48R * 65536 := by rw [nk48_S48R_eq]; unfold S; norm_num
          push_cast; rw [hS]; field_simp [S48R_pos.ne']
        rwa [← heq_S]
      · rw [ite_eq_right hg] at hr48_eq; cases hr48_eq
    | none =>
      rw [hr48_eq] at hres; dsimp only at hres
      set chk : Int → Bool := fun b => VoronoiK2.checkBoundaryDiag sp p b && VoronoiK2.autoCheckBoundaryBudget64 p b 40 8192
      have hchk_sound : ∀ b : Int, chk b = true →
          boundaryObj (ofNKBoundarySpec sp) si sj (betaOfS (((ofNKBoundarySpec sp).qNum : ℝ) / ((ofNKBoundarySpec sp).qDen : ℝ)) si)
            (betaOfS (((ofNKBoundarySpec sp).qNum : ℝ) / ((ofNKBoundarySpec sp).qDen : ℝ)) sj) d etaI ≤ (b : ℝ) / (S : ℝ) := fun b hb => by
        obtain ⟨hd, h3⟩ := Bool.and_eq_true_iff.mp hb
        exact nk_autoCheckBoundaryBudget64_sound (sp := ofNKBoundarySpec sp) (hsp.symm ▸ hp) hd h3 hdom
      set lo0 := match VoronoiK2.n30Corner2AlphaIv sp with | some civ => civ.hi | none => p.negMinPPi.hi
      by_cases h0 : chk lo0 = true
      · rw [ite_eq_left h0, Option.some.injEq, Prod.mk.injEq] at hres; rw [← hres.1]; exact hchk_sound lo0 h0
      · rw [ite_eq_right h0] at hres
        cases hex : VoronoiK2.expandHiAux chk lo0 (max tolRaw (VoronoiK2.S / 1000)) 32 with
        | none => rw [hex] at hres; cases hres
        | some pr =>
          rw [hex] at hres; simp only [Option.map] at hres
          cases hbi : VoronoiK2.bisectBoundAux chk pr.1 pr.2 (max 1 tolRaw) 40 with
          | none => rw [hbi] at hres; cases hres
          | some out =>
            rw [hbi, Option.some.injEq, Prod.mk.injEq] at hres; rw [← hres.1]
            exact hchk_sound out (nk48_bisectBoundAux_sound 40 pr.1 pr.2 _ out (nk48_expandHiAux_sound 32 lo0 _ pr.1 pr.2 hex) hbi)

theorem evalBoundaryUpperOnline_toK2BndCert (sp : VoronoiK2.BoundarySpec) (tolRaw v : Int) (fb : Bool)
    (hU : AtScaleU30 (ofNKBoundarySpec sp))
    (hres : VoronoiK2.evalBoundaryUpperOnline sp tolRaw = some (v, fb)) :
    K2BoundaryCert (ofNKBoundarySpec sp) v :=
  ⟨hU, evalBoundaryUpperOnline_sound sp tolRaw v fb hU hres⟩

theorem autoCheckBoundaryBudget_toK2BndCert (sp : BoundarySpec) (b : Int) (maxDepth maxBoxes : Nat)
    (hU : AtScaleU30 sp)
    (hchk : VoronoiK2.autoCheckBoundaryBudget (toNKBoundarySpec sp) b maxDepth maxBoxes = true) :
    K2BoundaryCert sp b :=
  ⟨hU, native_autoCheckBoundaryBudget_sound sp b maxDepth maxBoxes hU hchk⟩

end DiskCovering.N30.Lower.Residual.Oracles.FastBoundarySoundness
