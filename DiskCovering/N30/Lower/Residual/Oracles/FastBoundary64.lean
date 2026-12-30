module

public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Oracles.BetaCache48Lemmas
public import DiskCovering.N30.Lower.Residual.Oracles.FastSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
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

namespace DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64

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

/-! ## Section 1: Minimal `S64` & `Iv48` Structural Transport (`NativeKernel.VoronoiK2` ↔ `Oracles.FastSoundness`) -/

theorem nk_S_eq : NativeKernel.VoronoiK2.S = S := rfl
theorem array_map_emptyWithCapacity {α β : Type} (f : α → β) (n : Nat) :
    (Array.emptyWithCapacity n).map f = Array.emptyWithCapacity n := by
  simp [Array.emptyWithCapacity]

theorem nk_S2_eq : NativeKernel.VoronoiK2.S2 = S2 := rfl
theorem nk_piLo_eq : NativeKernel.VoronoiK2.piLo = piLo := rfl
theorem nk_piHi_eq : NativeKernel.VoronoiK2.piHi = piHi := rfl
theorem nk_halfPiLo_eq : NativeKernel.VoronoiK2.halfPiLo = halfPiLo := rfl
theorem nk_halfPiHi_eq : NativeKernel.VoronoiK2.halfPiHi = halfPiHi := rfl
theorem nk_fdivPos_eq : NativeKernel.VoronoiK2.fdivPos = fdivPos := rfl
theorem nk_cdivPos_eq : NativeKernel.VoronoiK2.cdivPos = cdivPos := rfl
theorem nk_fdivS_eq : NativeKernel.VoronoiK2.fdivS = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fdivS := rfl
theorem nk_cdivS_eq : NativeKernel.VoronoiK2.cdivS = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cdivS := rfl
theorem nk_sqrtHiAux_eq : NativeKernel.VoronoiK2.FixedIv.sqrtHiAux = FixedIv.sqrtHiAux := rfl
theorem nk_trigStep_eq : NativeKernel.VoronoiK2.FixedIv.trigStep = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep := rfl

@[simp] theorem trFIv_zero : trFIv NativeKernel.VoronoiK2.FixedIv.zero = FixedIv.zero := rfl
@[simp] theorem trFIv_one : trFIv NativeKernel.VoronoiK2.FixedIv.one = FixedIv.one := rfl
@[simp] theorem trFIv_pi : trFIv NativeKernel.VoronoiK2.FixedIv.pi = FixedIv.pi := rfl
@[simp] theorem trFIv_halfPi : trFIv NativeKernel.VoronoiK2.FixedIv.halfPi = FixedIv.halfPi := rfl
@[simp] theorem trFIv_twoPi : trFIv NativeKernel.VoronoiK2.FixedIv.twoPi = FixedIv.twoPi := rfl
@[simp] theorem trFIv_point (r : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.point r) = FixedIv.point r := rfl
@[simp] theorem trFIv_ofInt (k : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.ofInt k) = FixedIv.ofInt k := rfl
@[simp] theorem trFIv_ofFrac (n d : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.ofFrac n d) = FixedIv.ofFrac n d := by
  unfold NativeKernel.VoronoiK2.FixedIv.ofFrac FixedIv.ofFrac
  simp only [apply_ite trFIv]; rfl
@[simp] theorem trFIv_ofRat (q : Rat) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.ofRat q) = FixedIv.ofRat q :=
  trFIv_ofFrac q.num (Int.ofNat q.den)
@[simp] theorem trFIv_mulRatPi (q : Rat) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.mulRatPi q) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi q := by
  unfold NativeKernel.VoronoiK2.FixedIv.mulRatPi DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi
  simp only [apply_ite trFIv]; rfl
@[simp] theorem trFIv_add (a b : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.add a b) = FixedIv.add (trFIv a) (trFIv b) := rfl
@[simp] theorem trFIv_neg (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.neg a) = FixedIv.neg (trFIv a) := rfl
@[simp] theorem trFIv_sub (a b : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sub a b) = FixedIv.sub (trFIv a) (trFIv b) := rfl
@[simp] theorem trFIv_scaleInt (k : Int) (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.scaleInt k a) = FixedIv.scaleInt k (trFIv a) := by
  unfold NativeKernel.VoronoiK2.FixedIv.scaleInt FixedIv.scaleInt
  simp only [apply_ite trFIv]; rfl
@[simp] theorem trFIv_divPosInt (a : NativeKernel.VoronoiK2.FixedIv) (d : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.divPosInt a d) = FixedIv.divPosInt (trFIv a) d := rfl
@[simp] theorem trFIv_mul (a b : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.mul a b) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv a) (trFIv b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.FixedIv.mul DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast
  simp only [apply_ite trFIv]; rfl
@[simp] theorem trFIv_sq (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sq a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (trFIv a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.FixedIv.sq DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast
  simp only [apply_ite trFIv]; rfl
@[simp] theorem trFIv_absMax (a : NativeKernel.VoronoiK2.FixedIv) :
    NativeKernel.VoronoiK2.FixedIv.absMax a = FixedIv.absMax (trFIv a) := rfl
@[simp] theorem trFIv_hull (a b : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.hull a b) = FixedIv.hull (trFIv a) (trFIv b) := rfl
@[simp] theorem trFIv_inter (a b : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.inter a b) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast (trFIv a) (trFIv b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.FixedIv.inter DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast
  simp only [apply_ite trFIv]; rfl
@[simp] theorem trFIv_clampNonneg (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.clampNonneg a) = FixedIv.clampNonneg (trFIv a) := rfl
@[simp] theorem trFIv_clampUnit (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.clampUnit a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.clampUnitFast (trFIv a) := rfl
@[simp] theorem trFIv_clamp (a : NativeKernel.VoronoiK2.FixedIv) (lo hi : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.clamp a lo hi) = FixedIv.clamp (trFIv a) lo hi := rfl
@[simp] theorem trFIv_midpoint (a : NativeKernel.VoronoiK2.FixedIv) :
    NativeKernel.VoronoiK2.FixedIv.midpoint a = FixedIv.midpoint (trFIv a) := rfl
@[simp] theorem trFIv_halfWidth (a : NativeKernel.VoronoiK2.FixedIv) :
    NativeKernel.VoronoiK2.FixedIv.halfWidth a = FixedIv.halfWidth (trFIv a) := rfl
@[simp] theorem trFIv_split (a : NativeKernel.VoronoiK2.FixedIv) :
    let p := NativeKernel.VoronoiK2.FixedIv.split a
    let q := FixedIv.split (trFIv a)
    trFIv p.1 = q.1 ∧ trFIv p.2 = q.2 := ⟨rfl, rfl⟩

theorem mulFast_eq_mul_of_ordered {a b : FixedIv}
    (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast a b = FixedIv.mul a b := by
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast FixedIv.mul
  rw [show DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fdivS = fun x => fdivPos x S from funext DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fdivS_eq_fdivPos,
      show DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cdivS = fun x => cdivPos x S from funext DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cdivS_eq_cdivPos]
  have hle_min : ∀ p1 p2 p3 p4 m : Int,
      m ≤ p1 → m ≤ p2 → m ≤ p3 → m ≤ p4 →
      (m = p1 ∨ m = p2 ∨ m = p3 ∨ m = p4) →
      m = min (min p1 p2) (min p3 p4) := by
    intro p1 p2 p3 p4 m h1 h2 h3 h4 hor
    apply le_antisymm
    · exact le_min (le_min h1 h2) (le_min h3 h4)
    · rcases hor with rfl | rfl | rfl | rfl
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
  have hge_max : ∀ p1 p2 p3 p4 m : Int,
      p1 ≤ m → p2 ≤ m → p3 ≤ m → p4 ≤ m →
      (m = p1 ∨ m = p2 ∨ m = p3 ∨ m = p4) →
      m = max (max p1 p2) (max p3 p4) := by
    intro p1 p2 p3 p4 m h1 h2 h3 h4 hor
    apply le_antisymm
    · rcases hor with rfl | rfl | rfl | rfl
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact max_le (max_le h1 h2) (max_le h3 h4)
  by_cases ha0 : 0 ≤ a.lo
  · simp only [ha0, ↓reduceIte]; congr 1
    · congr 1
      by_cases hbl : 0 ≤ b.lo
      · simp only [hbl, ↓reduceIte]
        exact hle_min _ _ _ _ _ le_rfl (by nlinarith) (by nlinarith) (by nlinarith) (Or.inl rfl)
      · simp only [hbl, ↓reduceIte]
        exact hle_min _ _ _ _ _ (by nlinarith) (by nlinarith) le_rfl (by nlinarith) (Or.inr (Or.inr (Or.inl rfl)))
    · congr 1
      by_cases hbh : 0 ≤ b.hi
      · simp only [hbh, ↓reduceIte]
        exact hge_max _ _ _ _ _ (by nlinarith) (by nlinarith) (by nlinarith) le_rfl (Or.inr (Or.inr (Or.inr rfl)))
      · simp only [hbh, ↓reduceIte]
        exact hge_max _ _ _ _ _ (by nlinarith) le_rfl (by nlinarith) (by nlinarith) (Or.inr (Or.inl rfl))
  · simp only [ha0, ↓reduceIte]
    by_cases ha1 : a.hi ≤ 0
    · simp only [ha1, ↓reduceIte]; congr 1
      · congr 1
        by_cases hbh : 0 ≤ b.hi
        · simp only [hbh, ↓reduceIte]
          exact hle_min _ _ _ _ _ (by nlinarith) le_rfl (by nlinarith) (by nlinarith) (Or.inr (Or.inl rfl))
        · simp only [hbh, ↓reduceIte]
          exact hle_min _ _ _ _ _ (by nlinarith) (by nlinarith) (by nlinarith) le_rfl (Or.inr (Or.inr (Or.inr rfl)))
      · congr 1
        by_cases hbl : 0 ≤ b.lo
        · simp only [hbl, ↓reduceIte]
          exact hge_max _ _ _ _ _ (by nlinarith) (by nlinarith) le_rfl (by nlinarith) (Or.inr (Or.inr (Or.inl rfl)))
        · simp only [hbl, ↓reduceIte]
          exact hge_max _ _ _ _ _ le_rfl (by nlinarith) (by nlinarith) (by nlinarith) (Or.inl rfl)
    · simp only [ha1, ↓reduceIte]
      by_cases hb0 : 0 ≤ b.lo
      · simp only [hb0, ↓reduceIte]; congr 1
        · congr 1; exact hle_min _ _ _ _ _ (by nlinarith) le_rfl (by nlinarith) (by nlinarith) (Or.inr (Or.inl rfl))
        · congr 1; exact hge_max _ _ _ _ _ (by nlinarith) (by nlinarith) (by nlinarith) le_rfl (Or.inr (Or.inr (Or.inr rfl)))
      · simp only [hb0, ↓reduceIte]
        by_cases hb1 : b.hi ≤ 0
        · simp only [hb1, ↓reduceIte]; congr 1
          · congr 1; exact hle_min _ _ _ _ _ (by nlinarith) (by nlinarith) le_rfl (by nlinarith) (Or.inr (Or.inr (Or.inl rfl)))
          · congr 1; exact hge_max _ _ _ _ _ le_rfl (by nlinarith) (by nlinarith) (by nlinarith) (Or.inl rfl)
        · simp only [hb1, ↓reduceIte]; congr 1
          · congr 1
            have : a.lo < 0 := by omega
            have : 0 < a.hi := by omega
            have : b.lo < 0 := by omega
            have : 0 < b.hi := by omega
            apply le_antisymm
            · exact le_min (le_min (le_trans (min_le_left _ _) (by nlinarith)) (min_le_left _ _))
                (le_min (min_le_right _ _) (le_trans (min_le_left _ _) (by nlinarith)))
            · exact le_min ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _))
          · congr 1
            have : a.lo < 0 := by omega
            have : 0 < a.hi := by omega
            have : b.lo < 0 := by omega
            have : 0 < b.hi := by omega
            apply le_antisymm
            · exact max_le ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_right _ _))
            · exact max_le (max_le (le_max_left _ _) (le_trans (by nlinarith) (le_max_left _ _)))
                (max_le (le_trans (by nlinarith) (le_max_left _ _)) (le_max_right _ _))

theorem sqFast_eq_sq_of_ordered {a : FixedIv} (ha : a.lo ≤ a.hi) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast a = FixedIv.sq a := by
  rcases a with ⟨alo, ahi⟩
  dsimp only at ha
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast FixedIv.sq
  rw [show DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fdivS = fun x => fdivPos x S from funext DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fdivS_eq_fdivPos,
      show DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cdivS = fun x => cdivPos x S from funext DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cdivS_eq_cdivPos]
  by_cases ha0 : 0 ≤ alo
  · have hsq : alo * alo ≤ ahi * ahi := by nlinarith
    simp only [ha0, ↓reduceIte]
    by_cases h0 : alo = 0
    · subst h0
      have hcond : (decide ((0 : Int) ≤ 0) && decide (0 ≤ ahi)) = true := by simp [ha]
      simp only [hcond, ↓reduceIte, mul_zero, max_eq_right (mul_self_nonneg ahi)]
      rfl
    · have hcond : (decide (alo ≤ 0) && decide (0 ≤ ahi)) = false := by
        simp [show ¬(alo ≤ 0) by omega]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, min_eq_left hsq, max_eq_right hsq]
  · simp only [ha0, ↓reduceIte]
    by_cases ha1 : ahi ≤ 0
    · have hsq : ahi * ahi ≤ alo * alo := by nlinarith
      simp only [ha1, ↓reduceIte]
      by_cases h0 : ahi = 0
      · subst h0
        have hcond : (decide (alo ≤ 0) && decide ((0 : Int) ≤ 0)) = true := by simp [ha]
        simp only [hcond, ↓reduceIte, mul_zero, max_eq_left (mul_self_nonneg alo)]
        rfl
      · have hcond : (decide (alo ≤ 0) && decide (0 ≤ ahi)) = false := by
          simp [show ¬(0 ≤ ahi) by omega]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, min_eq_right hsq, max_eq_left hsq]
    · have hcond : (decide (alo ≤ 0) && decide (0 ≤ ahi)) = true := by
        simp [show alo ≤ 0 by omega, show 0 ≤ ahi by omega]
      simp only [ha1, hcond, ↓reduceIte]

@[simp] theorem trFIv_inv (a : NativeKernel.VoronoiK2.FixedIv) :
    Option.map trFIv (NativeKernel.VoronoiK2.FixedIv.inv a) = FixedIv.inv (trFIv a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.FixedIv.inv FixedIv.inv
  simp only [apply_ite (Option.map trFIv)]; rfl

theorem inv_ordered {a r : FixedIv} (h : FixedIv.inv a = some r) : r.lo ≤ r.hi := by
  unfold FixedIv.inv at h
  by_cases h1 : (0 < a.lo && a.lo ≤ a.hi) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have hf := FixedIv.fdivPos_mul_le S2 a.hi (by omega)
    have hc := FixedIv.le_cdivPos_mul S2 a.lo h1.1
    have hS2 : (0 : Int) < S2 := by decide
    have hnonneg : 0 ≤ fdivPos S2 a.hi := by
      unfold fdivPos; exact Int.ediv_nonneg hS2.le (by omega)
    nlinarith
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (a.hi < 0 && a.lo ≤ a.hi) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have hf := FixedIv.fdivPos_mul_le (-S2) (-a.hi) (by omega)
      have hc := FixedIv.le_cdivPos_mul (-S2) (-a.lo) (by omega)
      have hS2 : (0 : Int) < S2 := by decide
      have hneg : cdivPos (-S2) (-a.lo) ≤ 0 := by
        unfold cdivPos
        have : 0 ≤ (- -S2) / (-a.lo) := Int.ediv_nonneg (by omega) (by omega)
        omega
      nlinarith
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h

theorem trFIv_div_of_ordered {a b : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    Option.map trFIv (NativeKernel.VoronoiK2.FixedIv.div a b) = FixedIv.div (trFIv a) (trFIv b) := by
  unfold NativeKernel.VoronoiK2.FixedIv.div FixedIv.div
  have hinv := trFIv_inv b
  cases h1 : NativeKernel.VoronoiK2.FixedIv.inv b with
  | none => rw [h1] at hinv; simp [← hinv]
  | some bi =>
    rw [h1] at hinv; dsimp only [Option.map] at hinv; rw [← hinv]
    dsimp only [Option.map]
    congr 1
    rw [trFIv_mul]
    exact mulFast_eq_mul_of_ordered ha (inv_ordered hinv.symm)

theorem nat_shiftLeft64_eq_mul_S (n : Nat) : n <<< 64 = n * S.toNat := by
  have hS : S.toNat = 2 ^ 64 := by decide
  rw [Nat.shiftLeft_eq, hS]

@[simp] theorem trFIv_sqrt (a : NativeKernel.VoronoiK2.FixedIv) :
    Option.map trFIv (NativeKernel.VoronoiK2.FixedIv.sqrt a) = FixedIv.sqrt (trFIv a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.FixedIv.sqrt FixedIv.sqrt
  dsimp only [trFIv]
  rw [nk_sqrtHiAux_eq, nat_shiftLeft64_eq_mul_S, nat_shiftLeft64_eq_mul_S]
  simp only [apply_ite (Option.map trFIv)]; rfl

theorem ordered_mul {a b : FixedIv} (_ha : a.lo ≤ a.hi) (_hb : b.lo ≤ b.hi) :
    (FixedIv.mul a b).lo ≤ (FixedIv.mul a b).hi := by
  unfold FixedIv.mul
  have hmn : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤
      max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hf := FixedIv.fdivPos_mul_le (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) S FixedIv.S_pos
  have hc := FixedIv.le_cdivPos_mul (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) S FixedIv.S_pos
  nlinarith [FixedIv.S_pos]

theorem ordered_divPosInt {a : FixedIv} {d : Int} (ha : a.lo ≤ a.hi) (hd : 0 < d) :
    (FixedIv.divPosInt a d).lo ≤ (FixedIv.divPosInt a d).hi := by
  unfold FixedIv.divPosInt
  have hf := FixedIv.fdivPos_mul_le a.lo d hd
  have hc := FixedIv.le_cdivPos_mul a.hi d hd
  nlinarith

theorem ordered_sq_point (r : Int) :
    (FixedIv.sq (FixedIv.point r)).lo ≤ (FixedIv.sq (FixedIv.point r)).hi := by
  unfold FixedIv.sq FixedIv.point
  dsimp only
  have hf := FixedIv.fdivPos_mul_le (r * r) S FixedIv.S_pos
  have hc := FixedIv.le_cdivPos_mul (r * r) S FixedIv.S_pos
  by_cases h0 : (r ≤ 0 && 0 ≤ r) = true
  · simp only [h0, ↓reduceIte]
    have : r = 0 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h0; omega
    subst this; norm_num [cdivPos]
  · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte, min_self, max_self]
    nlinarith [FixedIv.S_pos]

theorem trFIv_sinHornerAux (x2 : NativeKernel.VoronoiK2.FixedIv) (hx2 : x2.lo ≤ x2.hi) :
    ∀ (k : Nat) (acc : NativeKernel.VoronoiK2.FixedIv), acc.lo ≤ acc.hi →
      trFIv (NativeKernel.VoronoiK2.FixedIv.sinHornerAux x2 k acc) =
        FixedIv.sinHornerAux (trFIv x2) k (trFIv acc) ∧
      (FixedIv.sinHornerAux (trFIv x2) k (trFIv acc)).lo ≤
        (FixedIv.sinHornerAux (trFIv x2) k (trFIv acc)).hi
  | 0, acc, hacc => ⟨rfl, hacc⟩
  | k + 1, acc, hacc => by
    unfold NativeKernel.VoronoiK2.FixedIv.sinHornerAux FixedIv.sinHornerAux
    have hd : (0 : Int) < Int.ofNat ((2 * k + 2) * (2 * k + 3)) := by
      have : 0 < (2 * k + 2) * (2 * k + 3) := Nat.mul_pos (by omega) (by omega)
      exact Int.natCast_pos.mpr this
    have hmul : trFIv (NativeKernel.VoronoiK2.FixedIv.mul acc x2) = FixedIv.mul (trFIv acc) (trFIv x2) := by
      rw [trFIv_mul]; exact mulFast_eq_mul_of_ordered hacc hx2
    have hterm_ord : (FixedIv.divPosInt (FixedIv.mul (trFIv acc) (trFIv x2))
        (Int.ofNat ((2 * k + 2) * (2 * k + 3)))).lo ≤
        (FixedIv.divPosInt (FixedIv.mul (trFIv acc) (trFIv x2))
        (Int.ofNat ((2 * k + 2) * (2 * k + 3)))).hi :=
      ordered_divPosInt (ordered_mul hacc hx2) hd
    set nxt := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
      (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.mul acc x2)
        (Int.ofNat ((2 * k + 2) * (2 * k + 3))))
    have hnext_eq : trFIv nxt =
        FixedIv.sub FixedIv.one
          (FixedIv.divPosInt (FixedIv.mul (trFIv acc) (trFIv x2))
            (Int.ofNat ((2 * k + 2) * (2 * k + 3)))) := by
      simp only [nxt, trFIv_sub, trFIv_one, trFIv_divPosInt, hmul]
    have hnext_ord : nxt.lo ≤ nxt.hi := by
      have h1 : (trFIv nxt).lo ≤ (trFIv nxt).hi := by
        rw [hnext_eq]; unfold FixedIv.sub FixedIv.one; dsimp only; omega
      exact h1
    have ih := trFIv_sinHornerAux x2 hx2 k nxt hnext_ord
    rw [hnext_eq] at ih
    exact ih

theorem trFIv_cosHornerAux (x2 : NativeKernel.VoronoiK2.FixedIv) (hx2 : x2.lo ≤ x2.hi) :
    ∀ (k : Nat) (acc : NativeKernel.VoronoiK2.FixedIv), acc.lo ≤ acc.hi →
      trFIv (NativeKernel.VoronoiK2.FixedIv.cosHornerAux x2 k acc) =
        FixedIv.cosHornerAux (trFIv x2) k (trFIv acc) ∧
      (FixedIv.cosHornerAux (trFIv x2) k (trFIv acc)).lo ≤
        (FixedIv.cosHornerAux (trFIv x2) k (trFIv acc)).hi
  | 0, acc, hacc => ⟨rfl, hacc⟩
  | k + 1, acc, hacc => by
    unfold NativeKernel.VoronoiK2.FixedIv.cosHornerAux FixedIv.cosHornerAux
    have hd : (0 : Int) < Int.ofNat ((2 * k + 1) * (2 * k + 2)) := by
      have : 0 < (2 * k + 1) * (2 * k + 2) := Nat.mul_pos (by omega) (by omega)
      exact Int.natCast_pos.mpr this
    have hmul : trFIv (NativeKernel.VoronoiK2.FixedIv.mul acc x2) = FixedIv.mul (trFIv acc) (trFIv x2) := by
      rw [trFIv_mul]; exact mulFast_eq_mul_of_ordered hacc hx2
    have hterm_ord : (FixedIv.divPosInt (FixedIv.mul (trFIv acc) (trFIv x2))
        (Int.ofNat ((2 * k + 1) * (2 * k + 2)))).lo ≤
        (FixedIv.divPosInt (FixedIv.mul (trFIv acc) (trFIv x2))
        (Int.ofNat ((2 * k + 1) * (2 * k + 2)))).hi :=
      ordered_divPosInt (ordered_mul hacc hx2) hd
    set nxt := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
      (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.mul acc x2)
        (Int.ofNat ((2 * k + 1) * (2 * k + 2))))
    have hnext_eq : trFIv nxt =
        FixedIv.sub FixedIv.one
          (FixedIv.divPosInt (FixedIv.mul (trFIv acc) (trFIv x2))
            (Int.ofNat ((2 * k + 1) * (2 * k + 2)))) := by
      simp only [nxt, trFIv_sub, trFIv_one, trFIv_divPosInt, hmul]
    have hnext_ord : nxt.lo ≤ nxt.hi := by
      have h1 : (trFIv nxt).lo ≤ (trFIv nxt).hi := by
        rw [hnext_eq]; unfold FixedIv.sub FixedIv.one; dsimp only; omega
      exact h1
    have ih := trFIv_cosHornerAux x2 hx2 k nxt hnext_ord
    rw [hnext_eq] at ih
    exact ih

theorem trFIv_lo_eq {a : NativeKernel.VoronoiK2.FixedIv} {b : FixedIv}
    (h : trFIv a = b) : a.lo = b.lo := congrArg FixedIv.lo h

theorem trFIv_hi_eq {a : NativeKernel.VoronoiK2.FixedIv} {b : FixedIv}
    (h : trFIv a = b) : a.hi = b.hi := congrArg FixedIv.hi h

theorem ite_btrue {α : Sort*} (a b : α) : (if (true = true) then a else b) = a := rfl
theorem ite_bfalse {α : Sort*} (a b : α) : (if (false = true) then a else b) = b := rfl

theorem array_map_getElem {α β : Type} (f : α → β) {a : Array α} {b : Array β}
    (h : a.map f = b) {k : Nat} (hk : k < a.size) (hk' : k < b.size) :
    f (a[k]'hk) = b[k]'hk' := by
  subst h; simp

@[simp] theorem trFIv_sinPtRaw (r : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r) = FixedIv.sinPtRaw r := by
  unfold NativeKernel.VoronoiK2.FixedIv.sinPtRaw FixedIv.sinPtRaw
    NativeKernel.VoronoiK2.FixedIv.sinTaylorIv FixedIv.sinTaylorIv
  rw [nk_S_eq]
  by_cases hr : (-7 * S ≤ r && r ≤ 7 * S) = true
  · simp only [hr, ↓reduceIte]
    have hsq_eq : trFIv (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r)) =
        FixedIv.sq (FixedIv.point r) := by
      rw [trFIv_sq, trFIv_point]; exact sqFast_eq_sq_of_ordered le_rfl
    have hsq_ord : (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r)).lo ≤
        (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r)).hi := by
      show (trFIv (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r))).lo ≤
        (trFIv (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r))).hi
      rw [hsq_eq]; exact ordered_sq_point r
    have ⟨hh_eq, hh_ord⟩ := trFIv_sinHornerAux
      (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r)) hsq_ord 24
      NativeKernel.VoronoiK2.FixedIv.one le_rfl
    rw [hsq_eq, trFIv_one] at hh_eq hh_ord
    have hmul : trFIv (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.point r)
        (NativeKernel.VoronoiK2.FixedIv.sinHornerAux
          (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r)) 24
          NativeKernel.VoronoiK2.FixedIv.one)) =
        FixedIv.mul (FixedIv.point r) (FixedIv.sinHornerAux (FixedIv.sq (FixedIv.point r)) 24 FixedIv.one) := by
      rw [trFIv_mul, trFIv_point, hh_eq]
      exact mulFast_eq_mul_of_ordered le_rfl hh_ord
    dsimp only [trFIv]
    rw [trFIv_lo_eq hmul, trFIv_hi_eq hmul]
  · simp only [Bool.eq_false_iff.mpr hr, Bool.false_eq_true, ↓reduceIte]; rfl

@[simp] theorem trFIv_cosPtRaw (r : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw r) = FixedIv.cosPtRaw r := by
  unfold NativeKernel.VoronoiK2.FixedIv.cosPtRaw FixedIv.cosPtRaw
    NativeKernel.VoronoiK2.FixedIv.cosTaylorIv FixedIv.cosTaylorIv
  rw [nk_S_eq]
  by_cases hr : (-7 * S ≤ r && r ≤ 7 * S) = true
  · simp only [hr, ↓reduceIte]
    have hsq_eq : trFIv (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r)) =
        FixedIv.sq (FixedIv.point r) := by
      rw [trFIv_sq, trFIv_point]; exact sqFast_eq_sq_of_ordered le_rfl
    have hsq_ord : (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r)).lo ≤
        (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r)).hi := by
      show (trFIv (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r))).lo ≤
        (trFIv (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r))).hi
      rw [hsq_eq]; exact ordered_sq_point r
    have ⟨hh_eq, _⟩ := trFIv_cosHornerAux
      (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r)) hsq_ord 24
      NativeKernel.VoronoiK2.FixedIv.one le_rfl
    rw [hsq_eq, trFIv_one] at hh_eq
    dsimp only [trFIv]
    rw [trFIv_lo_eq hh_eq, trFIv_hi_eq hh_eq]
  · simp only [Bool.eq_false_iff.mpr hr, Bool.false_eq_true, ↓reduceIte]; rfl

theorem trFIv_buildTrigTabAux :
    ∀ (rem k : Nat) (acc : Array (NativeKernel.VoronoiK2.FixedIv × NativeKernel.VoronoiK2.FixedIv)),
      (NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux rem k acc).map (fun p => (trFIv p.1, trFIv p.2)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.buildTrigTabAux rem k (acc.map (fun p => (trFIv p.1, trFIv p.2)))
  | 0, _, _ => rfl
  | rem + 1, k, acc => by
    unfold NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.buildTrigTabAux
    rw [trFIv_buildTrigTabAux rem (k + 1), Array.map_push, trFIv_sinPtRaw, trFIv_cosPtRaw, nk_trigStep_eq]

theorem trFIv_buildTrigTabAux_empty (n : Nat) :
    (NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux n 0 (Array.emptyWithCapacity n)).map
      (fun p => (trFIv p.1, trFIv p.2)) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.buildTrigTabAux n 0 (Array.emptyWithCapacity n) := by
  rw [trFIv_buildTrigTabAux, array_map_emptyWithCapacity]

theorem trFIv_trigTab :
    NativeKernel.VoronoiK2.FixedIv.trigTab.map (fun p => (trFIv p.1, trFIv p.2)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigTab := by
  rw [NativeKernel.VoronoiK2.FixedIv.trigTab.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigTab.eq_def]
  generalize (514 : Nat) = N
  exact trFIv_buildTrigTabAux_empty N

def nkSinCosPtFastPosT
    (t1 : Array (NativeKernel.VoronoiK2.FixedIv × NativeKernel.VoronoiK2.FixedIv)) (r : Int) :
    NativeKernel.VoronoiK2.FixedIv × NativeKernel.VoronoiK2.FixedIv :=
  let halfStep := NativeKernel.VoronoiK2.fdivPos NativeKernel.VoronoiK2.FixedIv.trigStep 2
  let k := (NativeKernel.VoronoiK2.fdivPos (r + halfStep) NativeKernel.VoronoiK2.FixedIv.trigStep).toNat
  if hk : k < t1.size then
    let (sk, ck) := t1[k]
    let h := r - Int.ofNat k * NativeKernel.VoronoiK2.FixedIv.trigStep
    if h == 0 then (sk, ck)
    else if -NativeKernel.VoronoiK2.FixedIv.trigStep ≤ h && h ≤ NativeKernel.VoronoiK2.FixedIv.trigStep then
      let hIv := NativeKernel.VoronoiK2.FixedIv.point h
      let h2 := NativeKernel.VoronoiK2.FixedIv.sq hIv
      let t3s := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one (NativeKernel.VoronoiK2.FixedIv.divPosInt h2 42)
      let t2s := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.mul t3s h2) 20)
      let t1s := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.mul t2s h2) 6)
      let sh0 := NativeKernel.VoronoiK2.FixedIv.mul hIv t1s
      let sh : NativeKernel.VoronoiK2.FixedIv := ⟨max (-NativeKernel.VoronoiK2.S) (sh0.lo - 1), min NativeKernel.VoronoiK2.S (sh0.hi + 1)⟩
      let t3c := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one (NativeKernel.VoronoiK2.FixedIv.divPosInt h2 30)
      let t2c := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.mul t3c h2) 12)
      let ch0 := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.mul t2c h2) 2)
      let ch : NativeKernel.VoronoiK2.FixedIv := ⟨max (-NativeKernel.VoronoiK2.S) (ch0.lo - 1), min NativeKernel.VoronoiK2.S (ch0.hi + 1)⟩
      let sRes := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul sk ch) (NativeKernel.VoronoiK2.FixedIv.mul ck sh)
      let cRes := NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.mul ck ch) (NativeKernel.VoronoiK2.FixedIv.mul sk sh)
      (⟨max (-NativeKernel.VoronoiK2.S) sRes.lo, min NativeKernel.VoronoiK2.S sRes.hi⟩,
       ⟨max (-NativeKernel.VoronoiK2.S) cRes.lo, min NativeKernel.VoronoiK2.S cRes.hi⟩)
    else (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r, NativeKernel.VoronoiK2.FixedIv.cosPtRaw r)
  else (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r, NativeKernel.VoronoiK2.FixedIv.cosPtRaw r)

def fkSinCosPtFastPosT (t2 : Array (FixedIv × FixedIv)) (r : Int) : FixedIv × FixedIv :=
  let halfStep := fdivPos DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep 2
  let k := (fdivPos (r + halfStep) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep).toNat
  if hk : k < t2.size then
    let (sk, ck) := t2[k]
    let h := r - Int.ofNat k * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep
    if h == 0 then (sk, ck)
    else if -DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep ≤ h && h ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep then
      let hIv := FixedIv.point h
      let h2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast hIv
      let t3s := FixedIv.sub FixedIv.one (FixedIv.divPosInt h2 42)
      let t2s := FixedIv.sub FixedIv.one (FixedIv.divPosInt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast t3s h2) 20)
      let t1s := FixedIv.sub FixedIv.one (FixedIv.divPosInt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast t2s h2) 6)
      let sh0 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast hIv t1s
      let sh : FixedIv := ⟨max (-S) (sh0.lo - 1), min S (sh0.hi + 1)⟩
      let t3c := FixedIv.sub FixedIv.one (FixedIv.divPosInt h2 30)
      let t2c := FixedIv.sub FixedIv.one (FixedIv.divPosInt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast t3c h2) 12)
      let ch0 := FixedIv.sub FixedIv.one (FixedIv.divPosInt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast t2c h2) 2)
      let ch : FixedIv := ⟨max (-S) (ch0.lo - 1), min S (ch0.hi + 1)⟩
      let sRes := FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast sk ch) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast ck sh)
      let cRes := FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast ck ch) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast sk sh)
      (⟨max (-S) sRes.lo, min S sRes.hi⟩, ⟨max (-S) cRes.lo, min S cRes.hi⟩)
    else (FixedIv.sinPtRaw r, FixedIv.cosPtRaw r)
  else (FixedIv.sinPtRaw r, FixedIv.cosPtRaw r)

theorem nkSinCosPtFastPos_eq_T (r : Int) :
    NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos r =
      nkSinCosPtFastPosT NativeKernel.VoronoiK2.FixedIv.trigTab r := by
  rw [NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos.eq_def, nkSinCosPtFastPosT.eq_def]

theorem fkSinCosPtFastPos_eq_T (r : Int) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFastPos r = fkSinCosPtFastPosT DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigTab r := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFastPos.eq_def, fkSinCosPtFastPosT.eq_def]

theorem trFIv_sinCosPtFastPosT (r : Int)
    (t1 : Array (NativeKernel.VoronoiK2.FixedIv × NativeKernel.VoronoiK2.FixedIv))
    (t2 : Array (FixedIv × FixedIv))
    (htab : t1.map (fun p => (trFIv p.1, trFIv p.2)) = t2) :
    (trFIv (nkSinCosPtFastPosT t1 r).1, trFIv (nkSinCosPtFastPosT t1 r).2) =
      fkSinCosPtFastPosT t2 r := by
  unfold nkSinCosPtFastPosT fkSinCosPtFastPosT
  have hsz : t1.size = t2.size := by rw [← htab, Array.size_map]
  dsimp only
  rw [nk_trigStep_eq, nk_fdivPos_eq]
  set k := (fdivPos (r + fdivPos DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep 2) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep).toNat
  by_cases hk : k < t1.size
  · have hk' : k < t2.size := hsz ▸ hk
    simp only [hk, hk', ↓reduceDIte]
    have hent : (trFIv (t1[k]'hk).1, trFIv (t1[k]'hk).2) = t2[k]'hk' :=
      array_map_getElem (fun p => (trFIv p.1, trFIv p.2)) htab hk hk'
    have hsk : trFIv (t1[k]'hk).1 = (t2[k]'hk').1 := congrArg Prod.fst hent
    have hck : trFIv (t1[k]'hk).2 = (t2[k]'hk').2 := congrArg Prod.snd hent
    set h := r - Int.ofNat k * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep
    cases hh0 : (h == 0)
    · rw [ite_bfalse, ite_bfalse]
      cases hhb : (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep ≤ h && h ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep)
      · rw [ite_bfalse, ite_bfalse]
        dsimp only; rw [trFIv_sinPtRaw, trFIv_cosPtRaw]
      · rw [ite_btrue, ite_btrue]
        rw [nk_S_eq]
        set sh0_2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.point h)
          (FixedIv.sub FixedIv.one
            (FixedIv.divPosInt
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast
                (FixedIv.sub FixedIv.one
                  (FixedIv.divPosInt
                    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast
                      (FixedIv.sub FixedIv.one
                        (FixedIv.divPosInt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.point h)) 42))
                      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.point h))) 20))
                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.point h))) 6))
        set ch0_2 := FixedIv.sub FixedIv.one
          (FixedIv.divPosInt
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast
              (FixedIv.sub FixedIv.one
                (FixedIv.divPosInt
                  (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast
                    (FixedIv.sub FixedIv.one
                      (FixedIv.divPosInt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.point h)) 30))
                    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.point h))) 12))
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.point h))) 2)
        have hsh0 : trFIv (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.point h)
            (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
              (NativeKernel.VoronoiK2.FixedIv.divPosInt
                (NativeKernel.VoronoiK2.FixedIv.mul
                  (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
                    (NativeKernel.VoronoiK2.FixedIv.divPosInt
                      (NativeKernel.VoronoiK2.FixedIv.mul
                        (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
                          (NativeKernel.VoronoiK2.FixedIv.divPosInt
                            (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h)) 42))
                        (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h))) 20))
                  (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h))) 6))) =
            sh0_2 := by
          simp only [sh0_2, trFIv_mul, trFIv_sub, trFIv_one, trFIv_divPosInt, trFIv_sq, trFIv_point]
        have hch0 : trFIv (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
            (NativeKernel.VoronoiK2.FixedIv.divPosInt
              (NativeKernel.VoronoiK2.FixedIv.mul
                (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
                  (NativeKernel.VoronoiK2.FixedIv.divPosInt
                    (NativeKernel.VoronoiK2.FixedIv.mul
                      (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
                        (NativeKernel.VoronoiK2.FixedIv.divPosInt
                          (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h)) 30))
                      (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h))) 12))
                (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h))) 2)) =
            ch0_2 := by
          simp only [ch0_2, trFIv_mul, trFIv_sub, trFIv_one, trFIv_divPosInt, trFIv_sq, trFIv_point]
        rw [trFIv_lo_eq hsh0, trFIv_hi_eq hsh0, trFIv_lo_eq hch0, trFIv_hi_eq hch0]
        set sh1 : NativeKernel.VoronoiK2.FixedIv := ⟨max (-S) (sh0_2.lo - 1), min S (sh0_2.hi + 1)⟩
        set ch1 : NativeKernel.VoronoiK2.FixedIv := ⟨max (-S) (ch0_2.lo - 1), min S (ch0_2.hi + 1)⟩
        have hsRes : trFIv (NativeKernel.VoronoiK2.FixedIv.add
            (NativeKernel.VoronoiK2.FixedIv.mul (t1[k]'hk).1 ch1)
            (NativeKernel.VoronoiK2.FixedIv.mul (t1[k]'hk).2 sh1)) =
            FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (t2[k]'hk').1 ⟨max (-S) (ch0_2.lo - 1), min S (ch0_2.hi + 1)⟩)
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (t2[k]'hk').2 ⟨max (-S) (sh0_2.lo - 1), min S (sh0_2.hi + 1)⟩) := by
          rw [trFIv_add, trFIv_mul, trFIv_mul, hsk, hck]; rfl
        have hcRes : trFIv (NativeKernel.VoronoiK2.FixedIv.sub
            (NativeKernel.VoronoiK2.FixedIv.mul (t1[k]'hk).2 ch1)
            (NativeKernel.VoronoiK2.FixedIv.mul (t1[k]'hk).1 sh1)) =
            FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (t2[k]'hk').2 ⟨max (-S) (ch0_2.lo - 1), min S (ch0_2.hi + 1)⟩)
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (t2[k]'hk').1 ⟨max (-S) (sh0_2.lo - 1), min S (sh0_2.hi + 1)⟩) := by
          rw [trFIv_sub, trFIv_mul, trFIv_mul, hsk, hck]; rfl
        dsimp only [trFIv]
        rw [trFIv_lo_eq hsRes, trFIv_hi_eq hsRes, trFIv_lo_eq hcRes, trFIv_hi_eq hcRes]
    · rw [ite_btrue, ite_btrue]; exact hent
  · have hk' : ¬(k < t2.size) := by omega
    simp only [hk, hk', ↓reduceDIte, trFIv_sinPtRaw, trFIv_cosPtRaw]

theorem trFIv_sinCosPtFastPos (r : Int) :
    (trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos r).1,
     trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos r).2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFastPos r := by
  rw [nkSinCosPtFastPos_eq_T, fkSinCosPtFastPos_eq_T]
  exact trFIv_sinCosPtFastPosT r _ _ trFIv_trigTab

theorem pair_eq_fst {α β : Type*} {a : α} {b : β} {p : α × β} (h : (a, b) = p) : a = p.1 := by
  cases p; exact (Prod.mk.inj h).1

theorem pair_eq_snd {α β : Type*} {a : α} {b : β} {p : α × β} (h : (a, b) = p) : b = p.2 := by
  cases p; exact (Prod.mk.inj h).2

@[simp] theorem trFIv_sinCosPtFast (r : Int) :
    (trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).1,
     trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast r := by
  rw [NativeKernel.VoronoiK2.FixedIv.sinCosPtFast.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast.eq_def]
  rw [nk_piHi_eq]
  cases hc1 : (0 ≤ r && r ≤ 2 * piHi)
  · rw [ite_bfalse, ite_bfalse]
    cases hc2 : (-2 * piHi ≤ r && r < 0)
    · rw [ite_bfalse, ite_bfalse]
      dsimp only; rw [trFIv_sinPtRaw, trFIv_cosPtRaw]
    · rw [ite_btrue, ite_btrue]
      have h := trFIv_sinCosPtFastPos (-r)
      rcases hp1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos (-r) with ⟨sp1, cp1⟩
      rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFastPos (-r) with ⟨sp2, cp2⟩
      rw [hp1, hp2] at h
      dsimp only at h ⊢
      rw [trFIv_neg, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  · rw [ite_btrue, ite_btrue]; exact trFIv_sinCosPtFastPos r

theorem trFIv_lo (a : NativeKernel.VoronoiK2.FixedIv) : (trFIv a).lo = a.lo := rfl
theorem trFIv_hi (a : NativeKernel.VoronoiK2.FixedIv) : (trFIv a).hi = a.hi := rfl

@[simp] theorem trFIv_sinCosIvFast (a : NativeKernel.VoronoiK2.FixedIv) :
    (trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).1,
     trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (trFIv a) := by
  rw [NativeKernel.VoronoiK2.FixedIv.sinCosIvFast.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast.eq_def, trFIv_lo, trFIv_hi]
  rw [nk_piHi_eq, nk_piLo_eq, nk_halfPiLo_eq, nk_halfPiHi_eq, nk_S_eq]
  cases hbad : (a.lo < -7 * S || 7 * S < a.hi || a.hi < a.lo)
  · rw [ite_bfalse, ite_bfalse]
    cases heq : (a.lo == a.hi)
    · rw [ite_bfalse, ite_bfalse]
      have ha := trFIv_sinCosPtFast a.lo
      have hb := trFIv_sinCosPtFast a.hi
      rcases hpa1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.lo with ⟨sa1, ca1⟩
      rcases hpa2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast a.lo with ⟨sa2, ca2⟩
      rcases hpb1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.hi with ⟨sb1, cb1⟩
      rcases hpb2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast a.hi with ⟨sb2, cb2⟩
      rw [hpa1, hpa2] at ha; rw [hpb1, hpb2] at hb
      dsimp only [trFIv] at ha hb ⊢
      rw [trFIv_lo_eq (Prod.mk.inj ha).1, trFIv_hi_eq (Prod.mk.inj ha).1,
          trFIv_lo_eq (Prod.mk.inj ha).2, trFIv_hi_eq (Prod.mk.inj ha).2,
          trFIv_lo_eq (Prod.mk.inj hb).1, trFIv_hi_eq (Prod.mk.inj hb).1,
          trFIv_lo_eq (Prod.mk.inj hb).2, trFIv_hi_eq (Prod.mk.inj hb).2]
    · rw [ite_btrue, ite_btrue]; exact trFIv_sinCosPtFast a.lo
  · rw [ite_btrue, ite_btrue]; rfl

@[simp] theorem trFIv_sin (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sin a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast (trFIv a) := by
  rw [NativeKernel.VoronoiK2.FixedIv.sin.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast.eq_def]
  exact pair_eq_fst (trFIv_sinCosIvFast a)

@[simp] theorem trFIv_cos (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.cos a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cosFast (trFIv a) := by
  rw [NativeKernel.VoronoiK2.FixedIv.cos.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cosFast.eq_def]
  exact pair_eq_snd (trFIv_sinCosIvFast a)


theorem nk48_S48_eq : NativeKernel.VoronoiK2.Iv48Core.S48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 := rfl
theorem nk48_S48U_eq : NativeKernel.VoronoiK2.Iv48Core.S48U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48U := rfl
theorem nk48_LIM48_eq : NativeKernel.VoronoiK2.Iv48Core.LIM48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48 := rfl
theorem nk48_LIM48U_eq : NativeKernel.VoronoiK2.Iv48Core.LIM48U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U := rfl
theorem nk48_NEG_LIM48_eq :
    NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48 := rfl
theorem nk48_piLo48_eq :
    NativeKernel.VoronoiK2.Iv48Core.piLo48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piLo48 := rfl
theorem nk48_piHi48_eq :
    NativeKernel.VoronoiK2.Iv48Core.piHi48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piHi48 := rfl
theorem nk48_halfPiLo48_eq :
    NativeKernel.VoronoiK2.Iv48Core.halfPiLo48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiLo48 := rfl
theorem nk48_halfPiHi48_eq :
    NativeKernel.VoronoiK2.Iv48Core.halfPiHi48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiHi48 := rfl
theorem nk48_OVERFLOW48_eq :
    NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 := rfl
theorem nk48_mul128U_eq :
    NativeKernel.VoronoiK2.Iv48Core.mul128U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U := rfl
theorem nk48_le128U_eq :
    NativeKernel.VoronoiK2.Iv48Core.le128U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.le128U := rfl
theorem nk48_lt128U_eq :
    NativeKernel.VoronoiK2.Iv48Core.lt128U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.lt128U := rfl
theorem nk48_sub128U_eq :
    NativeKernel.VoronoiK2.Iv48Core.sub128U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.sub128U := rfl
theorem nk48_shr128ToU64_eq :
    NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.shr128ToU64 := rfl
theorem nk48_bitLen64_eq :
    NativeKernel.VoronoiK2.Iv48Core.bitLen64 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.bitLen64 := rfl
theorem nk48_fdivPos64_eq :
    NativeKernel.VoronoiK2.Iv48Core.fdivPos64 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 := rfl
theorem nk48_cdivPos64_eq :
    NativeKernel.VoronoiK2.Iv48Core.cdivPos64 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 := rfl
theorem nk48_absU64_eq :
    NativeKernel.VoronoiK2.Iv48Core.absU64 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 := rfl
theorem nk48_mul48Floor_eq :
    NativeKernel.VoronoiK2.Iv48Core.mul48Floor = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor := rfl
theorem nk48_mul48Ceil_eq :
    NativeKernel.VoronoiK2.Iv48Core.mul48Ceil = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil := rfl
theorem nk48_trigStep48_eq :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48 := rfl
theorem nk48_leProd128_eq :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.leProd128 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.leProd128 := rfl

theorem trIv48_lo_eq {a : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {b : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48} (h : trIv48 a = b) : a.lo = b.lo :=
  congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.lo h

theorem trIv48_hi_eq {a : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {b : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48} (h : trIv48 a = b) : a.hi = b.hi :=
  congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hi h

@[simp] theorem trIv48_bad :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.bad = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.bad := rfl
@[simp] theorem trIv48_zero :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.zero = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.zero := rfl
@[simp] theorem trIv48_one :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.one = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.one := rfl
@[simp] theorem trIv48_pi :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.pi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.pi := rfl
@[simp] theorem trIv48_halfPi :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.halfPi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.halfPi := rfl
@[simp] theorem trIv48_unit01 :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.unit01 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.unit01 := rfl
@[simp] theorem trIv48_isValid (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.isValid a = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid (trIv48 a) := rfl
@[simp] theorem trIv48_mkChecked (lo hi : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked lo hi) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked lo hi := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked
  simp only [apply_ite trIv48]; rfl
@[simp] theorem trIv48_point (r : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.point r) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.point r := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.point DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.point
  simp only [apply_ite trIv48]; rfl
@[simp] theorem trIv48_ofFixedIv (a : NativeKernel.VoronoiK2.FixedIv) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv (trFIv a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv
  simp only [apply_ite trIv48]; rfl
@[simp] theorem trIv48_add (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add (trIv48 a) (trIv48 b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.add DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] theorem trIv48_neg (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.neg (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.neg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.neg
  simp only [apply_ite trIv48]; rfl
@[simp] theorem trIv48_sub (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sub (trIv48 a) (trIv48 b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sub DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sub
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] theorem trIv48_scale2 (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2 (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] theorem trIv48_scaleNeg2 (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleNeg2 a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scaleNeg2 (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleNeg2 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scaleNeg2
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] theorem trIv48_scale4 (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale4 (trIv48 a) := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale4
  simp only [trIv48_scale2]
@[simp] theorem trIv48_divPosU64 (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) (d : UInt64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.divPosU64 a d) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.divPosU64 (trIv48 a) d := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.divPosU64 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.divPosU64
  simp only [apply_ite trIv48]; rfl
@[simp] theorem trIv48_half (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.half a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.half (trIv48 a) := trIv48_divPosU64 a 2
@[simp] theorem trIv48_quarter (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.quarter a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quarter (trIv48 a) := trIv48_divPosU64 a 4
@[simp] theorem trIv48_scaleInt (k : Int64) (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleInt k a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scaleInt k (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  change trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleInt k ⟨alo, ahi⟩) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scaleInt k ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleInt DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scaleInt
  dsimp only
  rw [trIv48_isValid ⟨alo, ahi⟩, nk48_absU64_eq, nk48_mul128U_eq, nk48_LIM48U_eq]
  change trIv48 (if !(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk alo ahi).isValid then _ else _) = _
  by_cases h0 : (!(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk alo ahi).isValid) = true
  · simp only [h0, ↓reduceIte, trIv48_bad]
  · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (k == (0 : Int64)) = true
    · simp only [h1, ↓reduceIte, trIv48_zero]
    · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (k == (1 : Int64)) = true
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (k == (-1 : Int64)) = true
        · simp only [h3, ↓reduceIte, trIv48_neg]; rfl
        · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : (k == (2 : Int64)) = true
          · simp only [h4, ↓reduceIte, trIv48_scale2]; rfl
          · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : (k == (-2 : Int64)) = true
            · simp only [h5, ↓reduceIte, trIv48_scaleNeg2]; rfl
            · simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte]
              by_cases h6 : (k == (4 : Int64)) = true
              · simp only [h6, ↓reduceIte, trIv48_scale4]; rfl
              · simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte]
                by_cases h7 : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 k)
                    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 alo)).1 != (0 : UInt64) ||
                    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 k)
                    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 ahi)).1 != (0 : UInt64) ||
                    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U < (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U
                      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 k) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 alo)).2 ||
                    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U < (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U
                      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 k) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 ahi)).2) = true
                · simp only [h7, ↓reduceIte, trIv48_bad]
                · simp only [Bool.eq_false_iff.mpr h7, Bool.false_eq_true, ↓reduceIte]
                  by_cases h8 : (0 : Int64) ≤ k
                  · simp only [h8, ↓reduceIte, trIv48_mkChecked]
                  · simp only [h8, ↓reduceIte, trIv48_mkChecked]
@[simp] theorem trIv48_mul (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul (trIv48 a) (trIv48 b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  change trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ⟨alo, ahi⟩ ⟨blo, bhi⟩) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul ⟨alo, ahi⟩ ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mul DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul
  dsimp only
  rw [trIv48_isValid ⟨alo, ahi⟩, trIv48_isValid ⟨blo, bhi⟩,
      nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]
  change trIv48 (if !((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk alo ahi).isValid &&
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk blo bhi).isValid) then _ else _) = _
  split_ifs <;> simp only [trIv48_bad, trIv48_mkChecked]
@[simp] theorem trIv48_sq (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  change trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨alo, ahi⟩) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sq DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq
  dsimp only
  rw [trIv48_isValid ⟨alo, ahi⟩, nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]
  change trIv48 (if !(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk alo ahi).isValid then _ else _) = _
  split_ifs <;> simp only [trIv48_bad, trIv48_mkChecked]
@[simp] theorem trIv48_absMaxU (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.absMaxU a =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.absMaxU (trIv48 a) := rfl
@[simp] theorem trIv48_hull (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.hull a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hull (trIv48 a) (trIv48 b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.hull DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hull
  simp only [apply_ite trIv48]; rfl
@[simp] theorem trIv48_inter (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inter (trIv48 a) (trIv48 b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inter DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inter
  simp only [apply_ite trIv48]; rfl
@[simp] theorem trIv48_clamp (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) (lo hi : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp a lo hi) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clamp (trIv48 a) lo hi := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clamp
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] theorem trIv48_clampNonneg (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clampNonneg (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clampNonneg
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] theorem trIv48_clampUnit (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampUnit a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clampUnit (trIv48 a) :=
  trIv48_clamp a (-NativeKernel.VoronoiK2.Iv48Core.S48) NativeKernel.VoronoiK2.Iv48Core.S48
@[simp] theorem trIv48_midpoint (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.midpoint a =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.midpoint (trIv48 a) := rfl
@[simp] theorem trIv48_split (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    let p := NativeKernel.VoronoiK2.Iv48Core.Iv48.split a
    let q := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.split (trIv48 a)
    trIv48 p.1 = q.1 ∧ trIv48 p.2 = q.2 := ⟨rfl, rfl⟩

theorem nk48_isqrt64Loop_eq (n : UInt64) :
    ∀ (k : Nat) (x : UInt64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64Loop n k x =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isqrt64Loop n k x
  | 0, _ => rfl
  | k + 1, x => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64Loop DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isqrt64Loop
    by_cases h0 : (x == (0 : UInt64)) = true
    · simp only [h0, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (x + n / x) >>> (1 : UInt64) ≥ x
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]; exact nk48_isqrt64Loop_eq n k _

theorem nk48_inv48Newton_eq (a s denom : UInt64) :
    ∀ (k : Nat) (q : UInt64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom k q =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv48Newton a s denom k q
  | 0, _ => rfl
  | k + 1, q => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv48Newton
    rw [nk48_mul128U_eq, nk48_lt128U_eq, nk48_sub128U_eq, nk48_shr128ToU64_eq]
    dsimp only
    simp only [nk48_inv48Newton_eq]

theorem nk48_inv48Adjust_eq (a : UInt64) :
    ∀ (k : Nat) (q : UInt64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Adjust a k q =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv48Adjust a k q
  | 0, _ => rfl
  | k + 1, q => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Adjust DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv48Adjust
    rw [nk48_mul128U_eq, nk48_lt128U_eq, nk48_le128U_eq]
    dsimp only
    simp only [nk48_inv48Adjust_eq]

theorem nk48_invPos48_eq (a : UInt64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.invPos48 a = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 a := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.invPos48 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48
  rw [nk48_bitLen64_eq, nk48_mul128U_eq, nk48_le128U_eq, nk48_LIM48U_eq]
  simp only [nk48_inv48Newton_eq, nk48_inv48Adjust_eq]

@[simp] theorem trIv48_inv (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    Option.map trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.inv a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  change Option.map trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.inv ⟨alo, ahi⟩) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv
  rw [trIv48_isValid ⟨alo, ahi⟩, nk48_invPos48_eq, nk48_invPos48_eq, nk48_invPos48_eq, nk48_invPos48_eq]
  dsimp only [trIv48]
  by_cases hv : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk alo ahi).isValid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (0 : Int64) < alo
    · simp only [h1, ↓reduceIte]
      cases DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 ahi.toUInt64 <;>
      cases DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 alo.toUInt64 <;>
      simp [Option.map, trIv48_mkChecked]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ahi < (0 : Int64)
      · simp only [h2, ↓reduceIte]
        cases DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (-ahi).toUInt64 <;>
        cases DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (-alo).toUInt64 <;>
        simp [Option.map, trIv48_mkChecked]
      · simp only [h2, ↓reduceIte]; rfl
  · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte]; rfl

theorem trIv48_div_body {x y : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {x' y' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48} (hx : trIv48 x = x') (hy : trIv48 y = y') :
    Option.map trIv48 (match NativeKernel.VoronoiK2.Iv48Core.Iv48.inv y with
      | some bi => let r := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul x bi; if r.isValid then some r else none
      | none => none) =
    match DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv y' with
      | some bi => let r := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul x' bi; if r.isValid then some r else none
      | none => none := by
  have hinv := trIv48_inv y
  rw [hy] at hinv
  cases hm : NativeKernel.VoronoiK2.Iv48Core.Iv48.inv y with
  | none => rw [hm] at hinv; dsimp only [Option.map] at hinv; rw [← hinv]; rfl
  | some bi =>
    rw [hm] at hinv; dsimp only [Option.map] at hinv; rw [← hinv]
    dsimp only
    rw [trIv48_isValid, trIv48_mul, hx]
    by_cases hrv : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul x' (trIv48 bi)).isValid = true
    · simp only [hrv, ↓reduceIte, Option.map, trIv48_mul, hx]
    · simp only [Bool.eq_false_iff.mpr hrv, Bool.false_eq_true, ↓reduceIte, Option.map]

def nkScaleUp48 (x y : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
  if y.absMaxU < ((1 : UInt64) <<< (37 : UInt64)) && x.absMaxU < ((1 : UInt64) <<< (44 : UInt64)) then
    let c : Int64 := 65536
    (⟨x.lo * c, x.hi * c⟩, ⟨y.lo * c, y.hi * c⟩)
  else (x, y)

def fkScaleUp48 (x y : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 :=
  if y.absMaxU < ((1 : UInt64) <<< (37 : UInt64)) && x.absMaxU < ((1 : UInt64) <<< (44 : UInt64)) then
    let c : Int64 := 65536
    (⟨x.lo * c, x.hi * c⟩, ⟨y.lo * c, y.hi * c⟩)
  else (x, y)

theorem trIv48_scaleUp_pair (x y : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (nkScaleUp48 x y).1 = (fkScaleUp48 (trIv48 x) (trIv48 y)).1 ∧
    trIv48 (nkScaleUp48 x y).2 = (fkScaleUp48 (trIv48 x) (trIv48 y)).2 := by
  unfold nkScaleUp48 fkScaleUp48
  rw [trIv48_absMaxU y, trIv48_absMaxU x]
  cases hc : ((trIv48 y).absMaxU < ((1 : UInt64) <<< (37 : UInt64)) &&
      (trIv48 x).absMaxU < ((1 : UInt64) <<< (44 : UInt64)))
  · rw [ite_bfalse, ite_bfalse]; exact ⟨rfl, rfl⟩
  · rw [ite_btrue, ite_btrue]; exact ⟨rfl, rfl⟩

theorem nkDiv_eq_scaleUp (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.div a b =
      if !(a.isValid && b.isValid) then none
      else if (0 : Int64) < b.lo || b.hi < (0 : Int64) then
        let (a1, b1) := nkScaleUp48 a b
        let (a2, b2) := nkScaleUp48 a1 b1
        match NativeKernel.VoronoiK2.Iv48Core.Iv48.inv b2 with
        | some bi =>
          let r := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a2 bi
          if r.isValid then some r else none
        | none => none
      else none := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.div.eq_def]
  generalize NativeKernel.VoronoiK2.Iv48Core.Iv48.inv = invF
  generalize NativeKernel.VoronoiK2.Iv48Core.Iv48.mul = mulF
  rfl

theorem fkDiv_eq_scaleUp (a b : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.div a b =
      if !(a.isValid && b.isValid) then none
      else if (0 : Int64) < b.lo || b.hi < (0 : Int64) then
        let (a1, b1) := fkScaleUp48 a b
        let (a2, b2) := fkScaleUp48 a1 b1
        match DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv b2 with
        | some bi =>
          let r := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul a2 bi
          if r.isValid then some r else none
        | none => none
      else none := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.div.eq_def]
  generalize DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv = invF
  generalize DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul = mulF
  rfl

@[simp] theorem trIv48_div (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    Option.map trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.div a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.div (trIv48 a) (trIv48 b) := by
  rw [nkDiv_eq_scaleUp, fkDiv_eq_scaleUp, trIv48_isValid a, trIv48_isValid b]
  have hblo : (trIv48 b).lo = b.lo := rfl
  have hbhi : (trIv48 b).hi = b.hi := rfl
  rw [hblo, hbhi]
  cases hv : !((trIv48 a).isValid && (trIv48 b).isValid)
  · rw [ite_bfalse, ite_bfalse]
    cases hnz : ((0 : Int64) < b.lo || b.hi < (0 : Int64))
    · rw [ite_bfalse, ite_bfalse]; rfl
    · rw [ite_btrue, ite_btrue]
      have h1 := trIv48_scaleUp_pair a b
      rcases hp1 : nkScaleUp48 a b with ⟨a1, b1⟩
      rcases hq1 : fkScaleUp48 (trIv48 a) (trIv48 b) with ⟨a1', b1'⟩
      rw [hp1, hq1] at h1; dsimp only at h1 ⊢
      have h2 := trIv48_scaleUp_pair a1 b1
      rw [h1.1, h1.2] at h2
      rcases hp2 : nkScaleUp48 a1 b1 with ⟨a2, b2⟩
      rcases hq2 : fkScaleUp48 a1' b1' with ⟨a2', b2'⟩
      rw [hp2, hq2] at h2; dsimp only at h2 ⊢
      exact trIv48_div_body h2.1 h2.2
  · rw [ite_btrue, ite_btrue]; rfl

theorem nk48_sqrt48Newton_eq (x : UInt64 × UInt64) :
    ∀ (k : Nat) (r : UInt64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x k r =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt48Newton x k r
  | 0, _ => rfl
  | k + 1, r => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt48Newton
    rw [nk48_mul128U_eq, nk48_lt128U_eq, nk48_sub128U_eq, nk48_shr128ToU64_eq, nk48_bitLen64_eq]
    dsimp only
    simp only [nk48_sqrt48Newton_eq]

theorem nk48_sqrt48Adjust_eq (x : UInt64 × UInt64) :
    ∀ (k : Nat) (r : UInt64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Adjust x k r =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt48Adjust x k r
  | 0, _ => rfl
  | k + 1, r => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Adjust DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt48Adjust
    rw [nk48_mul128U_eq, nk48_lt128U_eq, nk48_le128U_eq]
    simp only [nk48_sqrt48Adjust_eq]

theorem nk48_sqrtPos48_eq (a : UInt64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrtPos48 a = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 a := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrtPos48 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48
    NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isqrt64
  rw [nk48_bitLen64_eq, nk48_mul128U_eq, nk48_le128U_eq, nk48_LIM48U_eq, nk48_fdivPos64_eq]
  simp only [nk48_isqrt64Loop_eq, nk48_sqrt48Newton_eq, nk48_sqrt48Adjust_eq]

@[simp] theorem trIv48_sqrt (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    Option.map trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  change Option.map trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt ⟨alo, ahi⟩) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt
  rw [trIv48_isValid ⟨alo, ahi⟩, nk48_sqrtPos48_eq, nk48_sqrtPos48_eq]
  dsimp only [trIv48]
  by_cases hb : (!(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk alo ahi).isValid || alo < (0 : Int64)) = true
  · simp only [hb, ↓reduceIte]; rfl
  · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : (alo == ahi) = true
    · simp only [heq, ↓reduceIte]
      cases DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 alo.toUInt64 <;> simp [Option.map, trIv48_mkChecked]
    · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte]
      cases DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 alo.toUInt64 <;>
      cases DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 ahi.toUInt64 <;>
      simp [Option.map, trIv48_mkChecked]

@[simp] theorem trIv48_quadRange (aIv bIv xIv : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.quadRange aIv bIv xIv) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quadRange (trIv48 aIv) (trIv48 bIv) (trIv48 xIv) := by
  rcases aIv with ⟨alo, ahi⟩; rcases bIv with ⟨blo, bhi⟩; rcases xIv with ⟨xlo, xhi⟩
  change trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.quadRange ⟨alo, ahi⟩ ⟨blo, bhi⟩ ⟨xlo, xhi⟩) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quadRange ⟨alo, ahi⟩ ⟨blo, bhi⟩ ⟨xlo, xhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.quadRange DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quadRange
  have hnaive : trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ⟨alo, ahi⟩ (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨xlo, xhi⟩))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ⟨blo, bhi⟩ ⟨xlo, xhi⟩)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul ⟨alo, ahi⟩ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq ⟨xlo, xhi⟩))
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul ⟨blo, bhi⟩ ⟨xlo, xhi⟩) := by
    simp only [trIv48_add, trIv48_mul, trIv48_sq]; rfl
  dsimp only
  rw [trIv48_isValid, hnaive]
  by_cases hnv : (!(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul ⟨alo, ahi⟩ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq ⟨xlo, xhi⟩))
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul ⟨blo, bhi⟩ ⟨xlo, xhi⟩)).isValid) = true
  · simp only [hnv, ↓reduceIte, trIv48_bad]
  · simp only [Bool.eq_false_iff.mpr hnv, Bool.false_eq_true, ↓reduceIte]
    by_cases hnz : ((0 : Int64) < alo || ahi < (0 : Int64)) = true
    · simp only [hnz, ↓reduceIte]
      have hd1 := trIv48_div ⟨blo, bhi⟩ (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 ⟨alo, ahi⟩)
      have hd2 := trIv48_div (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨blo, bhi⟩)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 ⟨alo, ahi⟩)
      rw [trIv48_scale2] at hd1; rw [trIv48_sq, trIv48_scale4] at hd2
      dsimp only [trIv48] at hd1 hd2
      cases h1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.div ⟨blo, bhi⟩ (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 ⟨alo, ahi⟩) with
      | none =>
        rw [h1] at hd1; dsimp only [Option.map] at hd1; rw [← hd1]; exact hnaive
      | some sh =>
        rw [h1] at hd1; dsimp only [Option.map] at hd1; rw [← hd1]
        cases h2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.div (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨blo, bhi⟩)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 ⟨alo, ahi⟩) with
        | none => rw [h2] at hd2; dsimp only [Option.map] at hd2; rw [← hd2]; exact hnaive
        | some vt =>
          rw [h2] at hd2; dsimp only [Option.map] at hd2; rw [← hd2]
          simp only [trIv48_inter, trIv48_sub, trIv48_mul, trIv48_sq, trIv48_add, hnaive]; rfl
    · simp only [Bool.eq_false_iff.mpr hnz, Bool.false_eq_true, ↓reduceIte]; exact hnaive

theorem trIv48_buildTrigTab48Aux :
    ∀ (rem k : Nat) (acc : Array (NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48)),
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.buildTrigTab48Aux rem k acc).map (fun p => (trIv48 p.1, trIv48 p.2)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.buildTrigTab48Aux rem k (acc.map (fun p => (trIv48 p.1, trIv48 p.2)))
  | 0, _, _ => rfl
  | rem + 1, k, acc => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.buildTrigTab48Aux DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.buildTrigTab48Aux
    rw [trIv48_buildTrigTab48Aux rem (k + 1), Array.map_push]
    congr 1
    by_cases hk0 : (k == 0) = true
    · simp only [hk0, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr hk0, Bool.false_eq_true, ↓reduceIte,
        trIv48_ofFixedIv, trFIv_sinPtRaw, trFIv_cosPtRaw, nk48_trigStep48_eq]

theorem trIv48_buildTrigTab48Aux_empty (n : Nat) :
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.buildTrigTab48Aux n 0 (Array.emptyWithCapacity n)).map
      (fun p => (trIv48 p.1, trIv48 p.2)) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.buildTrigTab48Aux n 0 (Array.emptyWithCapacity n) := by
  rw [trIv48_buildTrigTab48Aux, array_map_emptyWithCapacity]

theorem trIv48_trigTab48 :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48.map (fun p => (trIv48 p.1, trIv48 p.2)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigTab48 := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigTab48.eq_def]
  generalize (514 : Nat) = N
  exact trIv48_buildTrigTab48Aux_empty N

def nkSinCosPtPos48Step (r : Int64) (k : Nat)
    (sk ck : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
  let h := r - Int64.ofInt (Int.ofNat k) * NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48
  if h == (0 : Int64) then (sk, ck)
  else if -NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 ≤ h &&
      h ≤ NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 then
    let h2Lo := NativeKernel.VoronoiK2.Iv48Core.mul48Floor h h
    let h2Hi := NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h h
    let h4Lo := NativeKernel.VoronoiK2.Iv48Core.mul48Floor h2Lo h2Lo
    let h4Hi := NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h2Hi h2Hi
    let chLo := NativeKernel.VoronoiK2.Iv48Core.S48 - NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h2Hi 2 +
      NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h4Lo 24 - (2 : Int64)
    let chHi := min NativeKernel.VoronoiK2.Iv48Core.S48 (NativeKernel.VoronoiK2.Iv48Core.S48 -
      NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h2Lo 2 + NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h4Hi 24 + (1 : Int64))
    let ch : NativeKernel.VoronoiK2.Iv48Core.Iv48 := ⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) chLo, chHi⟩
    let fLo := NativeKernel.VoronoiK2.Iv48Core.S48 - NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h2Hi 6 +
      NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h4Lo 120 - (1 : Int64)
    let fHi := NativeKernel.VoronoiK2.Iv48Core.S48 - NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h2Lo 6 +
      NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h4Hi 120 + (1 : Int64)
    let shLo := if (0 : Int64) ≤ h then NativeKernel.VoronoiK2.Iv48Core.mul48Floor h fLo - (1 : Int64)
      else NativeKernel.VoronoiK2.Iv48Core.mul48Floor h fHi - (1 : Int64)
    let shHi := if (0 : Int64) ≤ h then NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h fHi + (1 : Int64)
      else NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h fLo + (1 : Int64)
    let sh : NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
      ⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) shLo, min NativeKernel.VoronoiK2.Iv48Core.S48 shHi⟩
    let sRes := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sk ch) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ck sh)
    let cRes := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ck ch) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sk sh)
    (⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) sRes.lo, min NativeKernel.VoronoiK2.Iv48Core.S48 sRes.hi⟩,
     ⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) cRes.lo, min NativeKernel.VoronoiK2.Iv48Core.S48 cRes.hi⟩)
  else
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw (r.toInt * 65536)),
     NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw (r.toInt * 65536)))

def nkSinCosPtPos48T
    (t1 : Array (NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48))
    (r : Int64) : NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
  let halfStep := NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 2
  let k := ((r + halfStep).toUInt64 / NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48.toUInt64).toNat
  if hk : k < t1.size then
    let (sk, ck) := t1[k]
    let h := r - Int64.ofInt (Int.ofNat k) * NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48
    if h == (0 : Int64) then (sk, ck)
    else if -NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 ≤ h && h ≤ NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 then
      let h2Lo := NativeKernel.VoronoiK2.Iv48Core.mul48Floor h h
      let h2Hi := NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h h
      let h4Lo := NativeKernel.VoronoiK2.Iv48Core.mul48Floor h2Lo h2Lo
      let h4Hi := NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h2Hi h2Hi
      let chLo := NativeKernel.VoronoiK2.Iv48Core.S48 - NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h2Hi 2 +
        NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h4Lo 24 - (2 : Int64)
      let chHi := min NativeKernel.VoronoiK2.Iv48Core.S48 (NativeKernel.VoronoiK2.Iv48Core.S48 -
        NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h2Lo 2 + NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h4Hi 24 + (1 : Int64))
      let ch : NativeKernel.VoronoiK2.Iv48Core.Iv48 := ⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) chLo, chHi⟩
      let fLo := NativeKernel.VoronoiK2.Iv48Core.S48 - NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h2Hi 6 +
        NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h4Lo 120 - (1 : Int64)
      let fHi := NativeKernel.VoronoiK2.Iv48Core.S48 - NativeKernel.VoronoiK2.Iv48Core.fdivPos64 h2Lo 6 +
        NativeKernel.VoronoiK2.Iv48Core.cdivPos64 h4Hi 120 + (1 : Int64)
      let shLo := if (0 : Int64) ≤ h then NativeKernel.VoronoiK2.Iv48Core.mul48Floor h fLo - (1 : Int64)
        else NativeKernel.VoronoiK2.Iv48Core.mul48Floor h fHi - (1 : Int64)
      let shHi := if (0 : Int64) ≤ h then NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h fHi + (1 : Int64)
        else NativeKernel.VoronoiK2.Iv48Core.mul48Ceil h fLo + (1 : Int64)
      let sh : NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
        ⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) shLo, min NativeKernel.VoronoiK2.Iv48Core.S48 shHi⟩
      let sRes := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sk ch) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ck sh)
      let cRes := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ck ch) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sk sh)
      (⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) sRes.lo, min NativeKernel.VoronoiK2.Iv48Core.S48 sRes.hi⟩,
       ⟨max (-NativeKernel.VoronoiK2.Iv48Core.S48) cRes.lo, min NativeKernel.VoronoiK2.Iv48Core.S48 cRes.hi⟩)
    else
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw (r.toInt * 65536)),
       NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw (r.toInt * 65536)))
  else
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw (r.toInt * 65536)),
     NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw (r.toInt * 65536)))

def fkSinCosPtPos48T
    (t2 : Array (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48))
    (r : Int64) : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 :=
  let halfStep := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48 2
  let k := ((r + halfStep).toUInt64 / DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48.toUInt64).toNat
  if hk : k < t2.size then
    let sc := t2[k]
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPosStep r k sc.1 sc.2
  else
    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv (FixedIv.sinPtRaw (r.toInt * 65536)),
     DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv (FixedIv.cosPtRaw (r.toInt * 65536)))

theorem nkSinCosPtPos48_eq_T (r : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos r =
      nkSinCosPtPos48T NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48 r := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos.eq_def, nkSinCosPtPos48T.eq_def]

theorem fkSinCosPtPos48_eq_T (r : Int64) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPos r =
      fkSinCosPtPos48T DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigTab48 r := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPos.eq_def, fkSinCosPtPos48T.eq_def]

def trIv48Pair (p : NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 :=
  (trIv48 p.1, trIv48 p.2)

theorem trIv48_sinCosPtPos_combine
    (sk1 ck1 : NativeKernel.VoronoiK2.Iv48Core.Iv48)
    (sk2 ck2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48)
    (hsk : trIv48 sk1 = sk2) (hck : trIv48 ck1 = ck2)
    (chLo chHi shLo shHi : Int64) :
    let ch1 : NativeKernel.VoronoiK2.Iv48Core.Iv48 := ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) chLo, chHi⟩
    let sh1 : NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
      ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) shLo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 shHi⟩
    let sRes1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sk1 ch1) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ck1 sh1)
    let cRes1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ck1 ch1) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sk1 sh1)
    let ch2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 := ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) chLo, chHi⟩
    let sh2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 :=
      ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) shLo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 shHi⟩
    let sRes2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul sk2 ch2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul ck2 sh2)
    let cRes2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sub
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul ck2 ch2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul sk2 sh2)
    trIv48Pair
      (⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) sRes1.lo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 sRes1.hi⟩,
       ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) cRes1.lo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 cRes1.hi⟩) =
      (⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) sRes2.lo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 sRes2.hi⟩,
       ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) cRes2.lo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 cRes2.hi⟩) := by
  intro ch1 sh1 sRes1 cRes1 ch2 sh2 sRes2 cRes2
  have hch : trIv48 ch1 = ch2 := rfl
  have hsh : trIv48 sh1 = sh2 := rfl
  have hs : trIv48 sRes1 = sRes2 := by
    dsimp [sRes1, sRes2]; rw [trIv48_add, trIv48_mul, trIv48_mul, hsk, hck, hch, hsh]
  have hc : trIv48 cRes1 = cRes2 := by
    dsimp [cRes1, cRes2]; rw [trIv48_sub, trIv48_mul, trIv48_mul, hsk, hck, hch, hsh]
  dsimp only [trIv48Pair, trIv48]
  rw [trIv48_lo_eq hs, trIv48_hi_eq hs, trIv48_lo_eq hc, trIv48_hi_eq hc]

theorem trIv48_sinCosPtPos_body (r h : Int64)
    (sk1 ck1 : NativeKernel.VoronoiK2.Iv48Core.Iv48)
    (sk2 ck2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48)
    (hsk : trIv48 sk1 = sk2) (hck : trIv48 ck1 = ck2) :
    trIv48Pair
      (if h == (0 : Int64) then (sk1, ck1)
       else if -DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48 ≤ h &&
           h ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48 then
         let h2Lo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor h h
         let h2Hi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil h h
         let h4Lo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor h2Lo h2Lo
         let h4Hi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil h2Hi h2Hi
         let chLo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 - DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 h2Hi 2 +
           DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 h4Lo 24 - (2 : Int64)
         let chHi := min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 -
           DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 h2Lo 2 + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 h4Hi 24 + (1 : Int64))
         let ch : NativeKernel.VoronoiK2.Iv48Core.Iv48 := ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) chLo, chHi⟩
         let fLo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 - DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 h2Hi 6 +
           DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 h4Lo 120 - (1 : Int64)
         let fHi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 - DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 h2Lo 6 +
           DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 h4Hi 120 + (1 : Int64)
         let shLo := if (0 : Int64) ≤ h then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor h fLo - (1 : Int64)
           else DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor h fHi - (1 : Int64)
         let shHi := if (0 : Int64) ≤ h then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil h fHi + (1 : Int64)
           else DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil h fLo + (1 : Int64)
         let sh : NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
           ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) shLo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 shHi⟩
         let sRes := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sk1 ch) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ck1 sh)
         let cRes := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ck1 ch) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sk1 sh)
         (⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) sRes.lo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 sRes.hi⟩,
          ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) cRes.lo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 cRes.hi⟩)
       else
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw (r.toInt * 65536)),
          NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw (r.toInt * 65536)))) =
      (if h == (0 : Int64) then (sk2, ck2)
       else if -DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48 ≤ h &&
           h ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48 then
         let h2Lo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor h h
         let h2Hi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil h h
         let h4Lo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor h2Lo h2Lo
         let h4Hi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil h2Hi h2Hi
         let chLo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 - DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 h2Hi 2 +
           DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 h4Lo 24 - (2 : Int64)
         let chHi := min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 -
           DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 h2Lo 2 + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 h4Hi 24 + (1 : Int64))
         let ch : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 := ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) chLo, chHi⟩
         let fLo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 - DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 h2Hi 6 +
           DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 h4Lo 120 - (1 : Int64)
         let fHi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 - DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 h2Lo 6 +
           DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 h4Hi 120 + (1 : Int64)
         let shLo := if (0 : Int64) ≤ h then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor h fLo - (1 : Int64)
           else DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor h fHi - (1 : Int64)
         let shHi := if (0 : Int64) ≤ h then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil h fHi + (1 : Int64)
           else DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil h fLo + (1 : Int64)
         let sh : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 :=
           ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) shLo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 shHi⟩
         let sRes := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add
           (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul sk2 ch) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul ck2 sh)
         let cRes := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sub
           (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul ck2 ch) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul sk2 sh)
         (⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) sRes.lo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 sRes.hi⟩,
          ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) cRes.lo, min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 cRes.hi⟩)
       else
         (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv (FixedIv.sinPtRaw (r.toInt * 65536)),
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv (FixedIv.cosPtRaw (r.toInt * 65536)))) := by
  cases hh0 : (h == (0 : Int64))
  · rw [ite_bfalse, ite_bfalse]
    cases hhb : (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48 ≤ h &&
        h ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48)
    · rw [ite_bfalse, ite_bfalse]
      dsimp only [trIv48Pair]
      rw [trIv48_ofFixedIv, trIv48_ofFixedIv, trFIv_sinPtRaw, trFIv_cosPtRaw]
    · rw [ite_btrue, ite_btrue]
      exact trIv48_sinCosPtPos_combine sk1 ck1 sk2 ck2 hsk hck _ _ _ _
  · rw [ite_btrue, ite_btrue]; dsimp only [trIv48Pair]; rw [hsk, hck]

theorem trIv48_sinCosPtPosStep (r : Int64) (k : Nat)
    (sk1 ck1 : NativeKernel.VoronoiK2.Iv48Core.Iv48)
    (sk2 ck2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48)
    (hsk : trIv48 sk1 = sk2) (hck : trIv48 ck1 = ck2) :
    (trIv48 (nkSinCosPtPos48Step r k sk1 ck1).1, trIv48 (nkSinCosPtPos48Step r k sk1 ck1).2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPosStep r k sk2 ck2 := by
  change trIv48Pair (nkSinCosPtPos48Step r k sk1 ck1) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPosStep r k sk2 ck2
  rw [nkSinCosPtPos48Step.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPosStep.eq_def,
      nk48_trigStep48_eq, nk48_mul48Floor_eq, nk48_mul48Ceil_eq,
      nk48_cdivPos64_eq, nk48_fdivPos64_eq, nk48_S48_eq]
  exact trIv48_sinCosPtPos_body r (r - Int64.ofInt (Int.ofNat k) * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48)
    sk1 ck1 sk2 ck2 hsk hck

theorem trIv48_sinCosPtPosT_inner (r : Int64) (k : Nat)
    (t1 : Array (NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48))
    (t2 : Array (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48))
    (htab : t1.map (fun p => (trIv48 p.1, trIv48 p.2)) = t2) :
    trIv48Pair (if hk : k < t1.size then
        let (sk, ck) := t1[k]
        nkSinCosPtPos48Step r k sk ck
      else
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw (r.toInt * 65536)),
         NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw (r.toInt * 65536)))) =
      (if hk : k < t2.size then
        let sc := t2[k]
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPosStep r k sc.1 sc.2
      else
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv (FixedIv.sinPtRaw (r.toInt * 65536)),
         DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv (FixedIv.cosPtRaw (r.toInt * 65536)))) := by
  have hsz : t1.size = t2.size := by rw [← htab, Array.size_map]
  by_cases hk : k < t1.size
  · have hk' : k < t2.size := hsz ▸ hk
    simp only [hk, hk', ↓reduceDIte]
    have hent : (trIv48 (t1[k]'hk).1, trIv48 (t1[k]'hk).2) = t2[k]'hk' :=
      array_map_getElem (fun p => (trIv48 p.1, trIv48 p.2)) htab hk hk'
    rcases hp1 : t1[k]'hk with ⟨sk1, ck1⟩
    rcases hp2 : t2[k]'hk' with ⟨sk2, ck2⟩
    rw [hp1, hp2] at hent
    exact trIv48_sinCosPtPosStep r k sk1 ck1 sk2 ck2 (Prod.mk.inj hent).1 (Prod.mk.inj hent).2
  · have hk' : ¬(k < t2.size) := by omega
    simp only [hk, hk', ↓reduceDIte]
    dsimp only [trIv48Pair]
    rw [trIv48_ofFixedIv, trIv48_ofFixedIv, trFIv_sinPtRaw, trFIv_cosPtRaw]

theorem trIv48_sinCosPtPosT (r : Int64)
    (t1 : Array (NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48))
    (t2 : Array (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48))
    (htab : t1.map (fun p => (trIv48 p.1, trIv48 p.2)) = t2) :
    (trIv48 (nkSinCosPtPos48T t1 r).1, trIv48 (nkSinCosPtPos48T t1 r).2) =
      fkSinCosPtPos48T t2 r := by
  change trIv48Pair (nkSinCosPtPos48T t1 r) = fkSinCosPtPos48T t2 r
  rw [nkSinCosPtPos48T.eq_def, fkSinCosPtPos48T.eq_def, nk48_trigStep48_eq, nk48_fdivPos64_eq]
  exact trIv48_sinCosPtPosT_inner r _ t1 t2 htab

theorem trIv48_sinCosPtPos (r : Int64) :
    (trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos r).1,
     trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos r).2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPos r := by
  rw [nkSinCosPtPos48_eq_T, fkSinCosPtPos48_eq_T]
  exact trIv48_sinCosPtPosT r _ _ trIv48_trigTab48

@[simp] theorem trIv48_sinCosPt (r : Int64) :
    (trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).1,
     trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt r := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.negSin48.eq_def,
      nk48_piHi48_eq]
  have hneg := trIv48_sinCosPtPos (-r)
  have hpos := trIv48_sinCosPtPos r
  rcases hpn1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos (-r) with ⟨sn1, cn1⟩
  rcases hpn2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPos (-r) with ⟨sn2, cn2⟩
  rcases hpp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos r with ⟨sp1, cp1⟩
  rcases hpp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPos r with ⟨sp2, cp2⟩
  rw [hpn1, hpn2] at hneg; rw [hpp1, hpp2] at hpos
  dsimp only at hneg hpos ⊢
  cases hc1 : ((0 : Int64) ≤ r && r ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piHi48 + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piHi48)
  · rw [ite_bfalse, ite_bfalse]
    cases hc2 : (-(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piHi48 + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piHi48) ≤ r && r < (0 : Int64))
    · rw [ite_bfalse, ite_bfalse]
      dsimp only; rw [trIv48_ofFixedIv, trIv48_ofFixedIv, trFIv_sinPtRaw, trFIv_cosPtRaw]
    · rw [ite_btrue, ite_btrue]
      dsimp only; rw [trIv48_neg, (Prod.mk.inj hneg).1, (Prod.mk.inj hneg).2]
  · rw [ite_btrue, ite_btrue]; dsimp only; exact hpos

theorem trIv48_sinCosPt_fst (r : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).1 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt r).1 :=
  pair_eq_fst (trIv48_sinCosPt r)

theorem trIv48_sinCosPt_snd (r : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).2 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt r).2 :=
  pair_eq_snd (trIv48_sinCosPt r)

theorem trIv48_lo (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) : (trIv48 a).lo = a.lo := rfl
theorem trIv48_hi (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) : (trIv48 a).hi = a.hi := rfl

theorem trIv48_sinCosIv_tiny (alo ahi m : Int64) :
    trIv48Pair
      (let (sm, cm) := NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt m
       let rad := max (m - alo) (ahi - m)
       (⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) (sm.lo - rad), min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 (sm.hi + rad)⟩,
        ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) (cm.lo - rad), min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 (cm.hi + rad)⟩)) =
      (let (sm, cm) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt m
       let rad := max (m - alo) (ahi - m)
       (⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) (sm.lo - rad), min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 (sm.hi + rad)⟩,
        ⟨max (-DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) (cm.lo - rad), min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 (cm.hi + rad)⟩)) := by
  have hm := trIv48_sinCosPt m
  rcases hpm1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt m with ⟨sm1, cm1⟩
  rcases hpm2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt m with ⟨sm2, cm2⟩
  rw [hpm1, hpm2] at hm
  dsimp only [trIv48Pair, trIv48]
  rw [trIv48_lo_eq (Prod.mk.inj hm).1, trIv48_hi_eq (Prod.mk.inj hm).1,
      trIv48_lo_eq (Prod.mk.inj hm).2, trIv48_hi_eq (Prod.mk.inj hm).2]

@[simp] theorem trIv48_sinCosIv (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    (trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv a).1,
     trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv a).2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosIv (trIv48 a) := by
  change trIv48Pair (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv a) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosIv (trIv48 a)
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosIv.eq_def,
      trIv48_isValid, trIv48_lo, trIv48_hi,
      nk48_piHi48_eq, nk48_piLo48_eq, nk48_halfPiLo48_eq, nk48_halfPiHi48_eq, nk48_S48_eq, nk48_fdivPos64_eq]
  dsimp (config := { iota := false, proj := false }) only
  cases hbad : (!(trIv48 a).isValid ||
      a.lo < -((7 : Int64) * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48) ||
      (7 : Int64) * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 < a.hi)
  · rw [ite_bfalse, ite_bfalse]
    cases heq : (a.lo == a.hi)
    · rw [ite_bfalse, ite_bfalse]
      by_cases htiny : a.hi - a.lo ≤ (1024 : Int64)
      · simp only [htiny, ↓reduceIte]
        exact trIv48_sinCosIv_tiny a.lo a.hi (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 (a.lo + a.hi) 2)
      · simp only [htiny, ↓reduceIte]
        have ha := trIv48_sinCosPt a.lo
        have hb := trIv48_sinCosPt a.hi
        rcases hpa1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt a.lo with ⟨sa1, ca1⟩
        rcases hpa2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt a.lo with ⟨sa2, ca2⟩
        rcases hpb1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt a.hi with ⟨sb1, cb1⟩
        rcases hpb2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt a.hi with ⟨sb2, cb2⟩
        rw [hpa1, hpa2] at ha; rw [hpb1, hpb2] at hb
        dsimp only [trIv48Pair, trIv48]
        rw [trIv48_lo_eq (Prod.mk.inj ha).1, trIv48_hi_eq (Prod.mk.inj ha).1,
            trIv48_lo_eq (Prod.mk.inj ha).2, trIv48_hi_eq (Prod.mk.inj ha).2,
            trIv48_lo_eq (Prod.mk.inj hb).1, trIv48_hi_eq (Prod.mk.inj hb).1,
            trIv48_lo_eq (Prod.mk.inj hb).2, trIv48_hi_eq (Prod.mk.inj hb).2]
    · rw [ite_btrue, ite_btrue]; exact trIv48_sinCosPt a.lo
  · rw [ite_btrue, ite_btrue]; rfl

@[simp] theorem trIv48_sin (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sin a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sin (trIv48 a) := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sin.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sin.eq_def]
  exact pair_eq_fst (trIv48_sinCosIv a)

@[simp] theorem trIv48_cos (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.cos a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.cos (trIv48 a) := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.cos.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.cos.eq_def]
  exact pair_eq_snd (trIv48_sinCosIv a)


theorem nk48_certAtanLo_eq (y lo : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.certAtanLo y lo =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAtanLo y lo := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.certAtanLo.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAtanLo.eq_def]
  have h := trIv48_sinCosPt lo
  rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt lo with ⟨s1, c1⟩
  rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt lo with ⟨s2, c2⟩
  rw [hp1, hp2] at h; dsimp only at h ⊢
  rw [nk48_halfPiHi48_eq, nk48_halfPiLo48_eq, nk48_S48_eq, nk48_leProd128_eq,
      trIv48_hi_eq (Prod.mk.inj h).1, trIv48_lo_eq (Prod.mk.inj h).2,
      trIv48_hi_eq (Prod.mk.inj h).2]

theorem nk48_certAtanHi_eq (y hi : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.certAtanHi y hi =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAtanHi y hi := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.certAtanHi.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAtanHi.eq_def]
  have h := trIv48_sinCosPt hi
  rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt hi with ⟨s1, c1⟩
  rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt hi with ⟨s2, c2⟩
  rw [hp1, hp2] at h; dsimp only at h ⊢
  rw [nk48_halfPiHi48_eq, nk48_halfPiLo48_eq, nk48_S48_eq, nk48_leProd128_eq,
      trIv48_lo_eq (Prod.mk.inj h).1, trIv48_lo_eq (Prod.mk.inj h).2,
      trIv48_hi_eq (Prod.mk.inj h).2]

theorem nk48_certAcosLo_eq (y lo : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.certAcosLo y lo =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo y lo := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.certAcosLo.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo.eq_def]
  have h := trIv48_sinCosPt lo
  rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt lo with ⟨s1, c1⟩
  rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt lo with ⟨s2, c2⟩
  rw [hp1, hp2] at h; dsimp only at h ⊢
  rw [nk48_piLo48_eq, trIv48_lo_eq (Prod.mk.inj h).2]

theorem nk48_certAcosHi_eq (y hi : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.certAcosHi y hi =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi y hi := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.certAcosHi.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi.eq_def]
  have h := trIv48_sinCosPt hi
  rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt hi with ⟨s1, c1⟩
  rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt hi with ⟨s2, c2⟩
  rw [hp1, hp2] at h; dsimp only at h ⊢
  rw [nk48_piHi48_eq, nk48_piLo48_eq, trIv48_hi_eq (Prod.mk.inj h).2]

theorem nk48_bisect48_eq (cL1 cL2 cH1 cH2 : Int64 → Bool)
    (hL : ∀ x, cL1 x = cL2 x) (hH : ∀ x, cH1 x = cH2 x) :
    ∀ (k : Nat) (lo hi : Int64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.bisect48 cL1 cH1 k lo hi =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.bisect48 cL2 cH2 k lo hi
  | 0, _, _ => rfl
  | k + 1, lo, hi => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.bisect48 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.bisect48
    dsimp only
    rw [nk48_fdivPos64_eq, hL, hH]
    simp only [nk48_bisect48_eq cL1 cL2 cH1 cH2 hL hH k]

theorem nk48_tryMargins48_eq (cL1 cL2 cH1 cH2 : Int64 → Bool)
    (hL : ∀ x, cL1 x = cL2 x) (hH : ∀ x, cH1 x = cH2 x)
    (est loDom hiDom : Int64) (ms : List Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.tryMargins48 cL1 cH1 est loDom hiDom ms =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.tryMargins48 cL2 cH2 est loDom hiDom ms := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.tryMargins48 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.tryMargins48
    dsimp only
    rw [hL, hH, ih]

theorem nk48_newtonAtanPos48_eq (u : Int64) :
    ∀ (k : Nat) (t : Int64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.newtonAtanPos48 u k t =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.newtonAtanPos48 u k t
  | 0, _ => rfl
  | k + 1, t => by
    rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.newtonAtanPos48.eq_2,
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.newtonAtanPos48.eq_2]
    rw [nk48_halfPiLo48_eq, nk48_fdivPos64_eq, nk48_mul48Floor_eq]
    dsimp (config := { iota := false, proj := false }) only
    have hsc := trIv48_sinCosPt (max (0 : Int64) (min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiLo48 t))
    rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt
      (max (0 : Int64) (min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiLo48 t)) with ⟨s1, c1⟩
    rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt
      (max (0 : Int64) (min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiLo48 t)) with ⟨s2, c2⟩
    rw [hp1, hp2] at hsc; dsimp only at hsc ⊢
    rw [trIv48_lo_eq (Prod.mk.inj hsc).1, trIv48_hi_eq (Prod.mk.inj hsc).1,
        trIv48_lo_eq (Prod.mk.inj hsc).2, trIv48_hi_eq (Prod.mk.inj hsc).2]
    exact nk48_newtonAtanPos48_eq u k _

theorem nk48_guessAtanNonneg48Raw_eq (y : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.guessAtanNonneg48Raw y =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.guessAtanNonneg48Raw y := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.guessAtanNonneg48Raw.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.guessAtanNonneg48Raw.eq_def]
  rw [nk48_S48_eq, nk48_halfPiLo48_eq, nk48_mul48Floor_eq, nk48_fdivPos64_eq]
  simp only [nk48_invPos48_eq, nk48_newtonAtanPos48_eq]
  split_ifs <;> rfl

theorem nk48_buildAtanTab48Aux_eq :
    ∀ (rem k : Nat) (acc : Array Int64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.buildAtanTab48Aux rem k acc =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.buildAtanTab48Aux rem k acc
  | 0, _, _ => rfl
  | rem + 1, k, acc => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.buildAtanTab48Aux
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.buildAtanTab48Aux
    dsimp only
    rw [nk48_guessAtanNonneg48Raw_eq]
    exact nk48_buildAtanTab48Aux_eq rem (k + 1) _

theorem nk48_buildAtanTab48Aux_empty (n : Nat) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.buildAtanTab48Aux n 0 (Array.emptyWithCapacity n) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.buildAtanTab48Aux n 0 (Array.emptyWithCapacity n) :=
  nk48_buildAtanTab48Aux_eq n 0 (Array.emptyWithCapacity n)

theorem nk48_atanTab48_eq :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.atanTab48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanTab48 := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.atanTab48.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanTab48.eq_def]
  generalize (257 : Nat) = N
  exact nk48_buildAtanTab48Aux_empty N

theorem array_eq_getElem {α : Type*} {a b : Array α} (h : a = b)
    {i : Nat} (hi : i < a.size) (hi' : i < b.size) : a[i]'hi = b[i]'hi' := by
  subst h; rfl

def nkAtanGuessUnit48T (t1 : Array Int64) (u : Int64) : Int64 :=
  let idx := (u.toUInt64 >>> (40 : UInt64)).toNat
  if h1 : idx + 1 < t1.size then
    let a0 := t1[idx]
    let a1 := t1[idx + 1]
    let frac := (u.toUInt64 &&& ((1 : UInt64) <<< (40 : UInt64) - (1 : UInt64))) >>> (20 : UInt64)
    let da := (a1 - a0).toUInt64
    let interp := a0 + ((da * frac) >>> (20 : UInt64)).toInt64
    NativeKernel.VoronoiK2.Iv48Core.Iv48.newtonAtanPos48 u 1 interp
  else if h0 : idx < t1.size then
    NativeKernel.VoronoiK2.Iv48Core.Iv48.newtonAtanPos48 u 1 t1[idx]
  else NativeKernel.VoronoiK2.Iv48Core.halfPiLo48

def fkAtanGuessUnit48T (t2 : Array Int64) (u : Int64) : Int64 :=
  let idx := (u.toUInt64 >>> (40 : UInt64)).toNat
  if h1 : idx + 1 < t2.size then
    let a0 := t2[idx]
    let a1 := t2[idx + 1]
    let frac := (u.toUInt64 &&& ((1 : UInt64) <<< (40 : UInt64) - (1 : UInt64))) >>> (20 : UInt64)
    let da := (a1 - a0).toUInt64
    let interp := a0 + ((da * frac) >>> (20 : UInt64)).toInt64
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.newtonAtanPos48 u 1 interp
  else if h0 : idx < t2.size then
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.newtonAtanPos48 u 1 t2[idx]
  else DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiLo48

theorem nkAtanGuessUnit48_eq_T (u : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.atanGuessUnit48 u =
      nkAtanGuessUnit48T NativeKernel.VoronoiK2.Iv48Core.Iv48.atanTab48 u := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.atanGuessUnit48.eq_def, nkAtanGuessUnit48T.eq_def]

theorem fkAtanGuessUnit48_eq_T (u : Int64) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanGuessUnit48 u =
      fkAtanGuessUnit48T DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanTab48 u := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanGuessUnit48.eq_def, fkAtanGuessUnit48T.eq_def]

theorem nk48_atanGuessUnit48T_eq (u : Int64) (t1 t2 : Array Int64) (htab : t1 = t2) :
    nkAtanGuessUnit48T t1 u = fkAtanGuessUnit48T t2 u := by
  subst htab
  unfold nkAtanGuessUnit48T fkAtanGuessUnit48T
  rw [nk48_halfPiLo48_eq]
  simp only [nk48_newtonAtanPos48_eq]

theorem nk48_atanGuessUnit48_eq (u : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.atanGuessUnit48 u =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanGuessUnit48 u := by
  rw [nkAtanGuessUnit48_eq_T, fkAtanGuessUnit48_eq_T]
  exact nk48_atanGuessUnit48T_eq u _ _ nk48_atanTab48_eq

theorem nk48_guessAtanNonneg48_eq (y : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.guessAtanNonneg48 y =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.guessAtanNonneg48 y := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.guessAtanNonneg48.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.guessAtanNonneg48.eq_def]
  rw [nk48_S48_eq, nk48_halfPiLo48_eq, nk48_invPos48_eq]
  by_cases hy : y ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48
  · simp only [hy, ↓reduceIte, nk48_atanGuessUnit48_eq]
  · simp only [hy, ↓reduceIte]
    cases DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 y.toUInt64 with
    | none => rfl
    | some p => dsimp only; rw [nk48_atanGuessUnit48_eq]

theorem trIv48_cert_pair (cL cH : Int64 → Bool) (loDom hiDom : Int64) (p : Int64 × Int64) :
    trIv48 (let (lo, hi) := p; if cL lo && cH hi then ⟨lo, hi⟩ else ⟨loDom, hiDom⟩) =
      (let (lo, hi) := p; if cL lo && cH hi then ⟨lo, hi⟩ else ⟨loDom, hiDom⟩) := by
  rcases p with ⟨lo, hi⟩; dsimp only; cases (cL lo && cH hi) <;> rfl

@[simp] theorem trIv48_atanPt (y : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.atanPt y) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanPt y := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.atanPt.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanPt.eq_def]
  cases hy0 : (y == (0 : Int64))
  · rw [ite_bfalse, ite_bfalse]
    dsimp (config := { iota := false, proj := false }) only
    have hL : NativeKernel.VoronoiK2.Iv48Core.Iv48.certAtanLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAtanLo y :=
      funext (nk48_certAtanLo_eq y)
    have hH : NativeKernel.VoronoiK2.Iv48Core.Iv48.certAtanHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAtanHi y :=
      funext (nk48_certAtanHi_eq y)
    rw [nk48_halfPiHi48_eq, nk48_guessAtanNonneg48_eq, nk48_guessAtanNonneg48_eq,
        nk48_tryMargins48_eq _ _ _ _ (nk48_certAtanLo_eq y) (nk48_certAtanHi_eq y),
        nk48_bisect48_eq _ _ _ _ (nk48_certAtanLo_eq y) (nk48_certAtanHi_eq y),
        hL, hH]
    exact trIv48_cert_pair _ _ _ _ _
  · rw [ite_btrue, ite_btrue, trIv48_zero]

@[simp] theorem trIv48_atan (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atan (trIv48 a) := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.atan.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atan.eq_def,
      trIv48_isValid, trIv48_lo, trIv48_hi, nk48_halfPiHi48_eq]
  cases hv : !(trIv48 a).isValid
  · rw [ite_bfalse, ite_bfalse]
    cases heq : (a.lo == a.hi)
    · rw [ite_bfalse, ite_bfalse]
      dsimp only [trIv48]
      rw [trIv48_lo_eq (trIv48_atanPt a.lo), trIv48_hi_eq (trIv48_atanPt a.hi)]
    · rw [ite_btrue, ite_btrue]; exact trIv48_atanPt a.lo
  · rw [ite_btrue, ite_btrue]; rfl

theorem nk48_newtonAcos48_eq (y : Int64) :
    ∀ (k : Nat) (t : Int64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.newtonAcos48 y k t =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.newtonAcos48 y k t
  | 0, _ => rfl
  | k + 1, t => by
    rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.newtonAcos48.eq_2,
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.newtonAcos48.eq_2]
    rw [nk48_piLo48_eq, nk48_fdivPos64_eq, nk48_mul48Floor_eq]
    dsimp (config := { iota := false, proj := false }) only
    have hsc := trIv48_sinCosPt (max (0 : Int64) (min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piLo48 t))
    rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt
      (max (0 : Int64) (min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piLo48 t)) with ⟨s1, c1⟩
    rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt
      (max (0 : Int64) (min DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piLo48 t)) with ⟨s2, c2⟩
    rw [hp1, hp2] at hsc; dsimp only at hsc ⊢
    rw [trIv48_lo_eq (Prod.mk.inj hsc).1, trIv48_hi_eq (Prod.mk.inj hsc).1,
        trIv48_lo_eq (Prod.mk.inj hsc).2, trIv48_hi_eq (Prod.mk.inj hsc).2]
    rw [nk48_invPos48_eq]
    by_cases hsm : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 (s2.lo + s2.hi) 2 ≤ (64 : Int64)
    · simp only [hsm, ↓reduceIte]
    · simp only [hsm, ↓reduceIte]
      cases DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 (s2.lo + s2.hi) 2).toUInt64 with
      | none => rfl
      | some p => exact nk48_newtonAcos48_eq y k _

@[simp] theorem trIv48_acosPt (y : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.acosPt y) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.acosPt y := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.acosPt.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.acosPt.eq_def]
  rw [nk48_S48_eq, nk48_piLo48_eq, nk48_piHi48_eq, nk48_halfPiLo48_eq, nk48_fdivPos64_eq]
  by_cases h1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 ≤ y
  · simp only [h1, ↓reduceIte, trIv48_zero]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : y ≤ -DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48
    · simp only [h2, ↓reduceIte, trIv48_pi]
    · simp only [h2, ↓reduceIte]
      cases h3 : (y == (0 : Int64))
      · rw [ite_bfalse, ite_bfalse]
        have hSq : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrtPos48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 :=
          funext nk48_sqrtPos48_eq
        have hNA : NativeKernel.VoronoiK2.Iv48Core.Iv48.newtonAcos48 y 3 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.newtonAcos48 y 3 :=
          funext (nk48_newtonAcos48_eq y 3)
        have hL : NativeKernel.VoronoiK2.Iv48Core.Iv48.certAcosLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo y :=
          funext (nk48_certAcosLo_eq y)
        have hH : NativeKernel.VoronoiK2.Iv48Core.Iv48.certAcosHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi y :=
          funext (nk48_certAcosHi_eq y)
        have hTM : NativeKernel.VoronoiK2.Iv48Core.Iv48.tryMargins48
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi y) =
            DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.tryMargins48
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi y) :=
          funext fun e => funext fun l => funext fun h => funext fun ms =>
            nk48_tryMargins48_eq _ _ _ _ (fun _ => rfl) (fun _ => rfl) e l h ms
        have hBS : NativeKernel.VoronoiK2.Iv48Core.Iv48.bisect48
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi y) =
            DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.bisect48
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi y) :=
          funext fun k => funext fun l => funext fun h =>
            nk48_bisect48_eq _ _ _ _ (fun _ => rfl) (fun _ => rfl) k l h
        rw [hSq, hNA, hL, hH, hTM, hBS]
        generalize DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 = fSq
        generalize DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.newtonAcos48 y 3 = fNA
        generalize DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.tryMargins48
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi y) = fTM
        generalize DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.bisect48
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi y) = fBS
        exact trIv48_cert_pair _ _ _ _ _
      · rw [ite_btrue, ite_btrue, trIv48_halfPi]

@[simp] theorem trIv48_acos (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    Option.map trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.acos a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.acos (trIv48 a) := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.acos.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.acos.eq_def,
      trIv48_isValid, trIv48_lo, trIv48_hi, nk48_S48_eq]
  by_cases hbad : (!(trIv48 a).isValid ||
      a.lo < -DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 || DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 < a.hi) = true
  · simp only [hbad, ↓reduceIte]; rfl
  · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : (a.lo == a.hi) = true
    · simp only [heq, ↓reduceIte, Option.map, trIv48_acosPt]
    · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte, Option.map, trIv48]
      rw [trIv48_lo_eq (trIv48_acosPt a.hi), trIv48_hi_eq (trIv48_acosPt a.lo)]

@[simp] theorem nk48_sincLo_eq (hi : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.sincLo hi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincLo hi := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sincLo.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincLo.eq_def]
  rw [nk48_S48_eq, nk48_piLo48_eq, nk48_mul48Ceil_eq, nk48_cdivPos64_eq]
  by_cases h1 : hi ≤ (0 : Int64)
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : hi ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (4 : Int64))
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : hi ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piLo48
      · simp only [h3, ↓reduceIte]
        have hsc := trIv48_sinCosPt hi
        rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt hi with ⟨s1, c1⟩
        rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt hi with ⟨s2, c2⟩
        rw [hp1, hp2] at hsc; dsimp only at hsc ⊢
        have hd := trIv48_div s1 ⟨hi, hi⟩
        rw [(Prod.mk.inj hsc).1, show trIv48 ⟨hi, hi⟩ = ⟨hi, hi⟩ from rfl] at hd
        cases hm : NativeKernel.VoronoiK2.Iv48Core.Iv48.div s1 ⟨hi, hi⟩ with
        | none => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]
        | some q => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]; rfl
      · simp only [h3, ↓reduceIte]

@[simp] theorem nk48_sincHi_eq (lo : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.sincHi lo = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincHi lo := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sincHi.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincHi.eq_def]
  rw [nk48_S48_eq, nk48_piLo48_eq, nk48_mul48Floor_eq, nk48_mul48Ceil_eq, nk48_fdivPos64_eq, nk48_cdivPos64_eq]
  by_cases h1 : lo ≤ (0 : Int64)
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : lo ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (4 : Int64))
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : lo ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piLo48
      · simp only [h3, ↓reduceIte]
        have hsc := trIv48_sinCosPt lo
        rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt lo with ⟨s1, c1⟩
        rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt lo with ⟨s2, c2⟩
        rw [hp1, hp2] at hsc; dsimp only at hsc ⊢
        have hd := trIv48_div s1 ⟨lo, lo⟩
        rw [(Prod.mk.inj hsc).1, show trIv48 ⟨lo, lo⟩ = ⟨lo, lo⟩ from rfl] at hd
        cases hm : NativeKernel.VoronoiK2.Iv48Core.Iv48.div s1 ⟨lo, lo⟩ with
        | none => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]
        | some q => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]; rfl
      · simp only [h3, ↓reduceIte]

@[simp] theorem trIv48_sincIv (dIv : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sincIv dIv) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincIv (trIv48 dIv) := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sincIv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincIv
  simp [nk48_sincLo_eq, nk48_sincHi_eq, trIv48]


@[simp] theorem nk48_mvtAnchor_eq (iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor iv g =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtAnchor (trIv48 iv) (trIv48 g) := by
  rcases iv with ⟨ilo, ihi⟩; rcases g with ⟨glo, ghi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtAnchor
  rw [nk48_bitLen64_eq]; rfl

@[simp] theorem nk48_mvtRem_eq (iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48) (a : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem (trIv48 iv) (trIv48 g) a := by
  rcases iv with ⟨ilo, ihi⟩; rcases g with ⟨glo, ghi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem
  rw [nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]; rfl

@[simp] theorem trQC48_mkQuadCoeff48 (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trQC48 (NativeKernel.VoronoiK2.Iv48Core.mkQuadCoeff48 a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mkQuadCoeff48 (trIv48 a) (trIv48 b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  change trQC48 (NativeKernel.VoronoiK2.Iv48Core.mkQuadCoeff48 ⟨alo, ahi⟩ ⟨blo, bhi⟩) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mkQuadCoeff48 ⟨alo, ahi⟩ ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.mkQuadCoeff48 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mkQuadCoeff48
  rw [trIv48_isValid ⟨alo, ahi⟩, trIv48_isValid ⟨blo, bhi⟩]
  dsimp only [trIv48]
  by_cases hc : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk alo ahi).isValid &&
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk blo bhi).isValid &&
      ((0 : Int64) < alo || ahi < (0 : Int64))) = true
  · simp only [hc, ↓reduceIte]
    have hd1 := trIv48_div ⟨blo, bhi⟩ (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 ⟨alo, ahi⟩)
    have hd2 := trIv48_div (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨blo, bhi⟩)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 ⟨alo, ahi⟩)
    rw [trIv48_scale2] at hd1; rw [trIv48_sq, trIv48_scale4] at hd2
    dsimp only [trIv48] at hd1 hd2
    cases h1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.div ⟨blo, bhi⟩ (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 ⟨alo, ahi⟩) <;>
    cases h2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.div (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨blo, bhi⟩)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 ⟨alo, ahi⟩)
    all_goals
      rw [h1] at hd1; rw [h2] at hd2
      dsimp only [Option.map] at hd1 hd2
      rw [← hd1, ← hd2]; rfl
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; rfl

@[simp] theorem trIv48_qcEval (q : NativeKernel.VoronoiK2.Iv48Core.QuadCoeff48)
    (x : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (q.eval x) = (trQC48 q).eval (trIv48 x) := by
  rcases q with ⟨qa, qb, hc, qsh, qvt⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.QuadCoeff48.eval DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.QuadCoeff48.eval
  dsimp only [trQC48]
  have hnaive : trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul qa (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq x))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul qb x)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul (trIv48 qa) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq (trIv48 x)))
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul (trIv48 qb) (trIv48 x)) := by simp
  rw [trIv48_isValid, hnaive]
  by_cases hnv : (!(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul (trIv48 qa) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq (trIv48 x)))
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul (trIv48 qb) (trIv48 x))).isValid) = true
  · simp only [hnv, ↓reduceIte]; rfl
  · simp only [Bool.eq_false_iff.mpr hnv, Bool.false_eq_true, ↓reduceIte]
    cases hc
    · exact hnaive
    · simp only [↓reduceIte, trIv48_inter, trIv48_sub, trIv48_mul, trIv48_sq, trIv48_add, hnaive]

@[simp] theorem trIv48_qcEvalPt (q : NativeKernel.VoronoiK2.Iv48Core.QuadCoeff48)
    (x : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (q.evalPt x) = (trQC48 q).evalPt (trIv48 x) := by
  unfold NativeKernel.VoronoiK2.Iv48Core.QuadCoeff48.evalPt DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.QuadCoeff48.evalPt
  simp [trQC48]

/-- Soundness of `sum4Le48`: no `Int64` wraparound and exact real sum bound. -/
theorem sum4Le48_sound {a b c d bound : Int64}
    (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 a b c d bound = true) :
    a.toInt + b.toInt + c.toInt + d.toInt ≤ bound.toInt := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, and_assoc] at h
  obtain ⟨haLo, haHi, hbLo, hbHi, hcLo, hcHi, hdLo, hdHi, h1, h2, h3, h4⟩ := h
  have hLIM : NativeKernel.VoronoiK2.Iv48Core.LIM48.toInt = 2305843009213693952 :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
  have hNLIM : NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48.toInt = -2305843009213693952 :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [hLIM] at haHi hbHi hcHi hdHi
  rw [hNLIM] at haLo
  rw [h0] at hbLo hcLo hdLo
  have hLb : (NativeKernel.VoronoiK2.Iv48Core.LIM48 - b).toInt = 2305843009213693952 - b.toInt := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub, hLIM] <;> linarith
  rw [hLb] at h1
  have hs1 : (a + b).toInt = a.toInt + b.toInt := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add] <;> linarith
  have hLc : (NativeKernel.VoronoiK2.Iv48Core.LIM48 - c).toInt = 2305843009213693952 - c.toInt := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub, hLIM] <;> linarith
  rw [hs1, hLc] at h2
  have hs2 : ((a + b) + c).toInt = a.toInt + b.toInt + c.toInt := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add, hs1] <;> linarith
  have hLd : (NativeKernel.VoronoiK2.Iv48Core.LIM48 - d).toInt = 2305843009213693952 - d.toInt := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub, hLIM] <;> linarith
  rw [hs2, hLd] at h3
  have hs3 : (((a + b) + c) + d).toInt = a.toInt + b.toInt + c.toInt + d.toInt := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add, hs2] <;> linarith
  rw [hs3] at h4
  exact h4

/-- Soundness of `checkedSum4`: exact `Int` sum within `[-LIM48, LIM48]`. -/
theorem checkedSum4_sound {a b c d s : Int64}
    (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.checkedSum4 a b c d = some s) :
    -2305843009213693952 ≤ s.toInt ∧ s.toInt ≤ 2305843009213693952 ∧
    s.toInt = a.toInt + b.toInt + c.toInt + d.toInt := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.checkedSum4 at h
  have hLIM : NativeKernel.VoronoiK2.Iv48Core.LIM48.toInt = 2305843009213693952 :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
  have hNLIM : NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48.toInt = -2305843009213693952 :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
  have h0 : (0 : Int64).toInt = 0 := rfl
  by_cases hcond1 : (NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ a && a ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 &&
      (0 : Int64) ≤ b && b ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 &&
      (0 : Int64) ≤ c && c ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 &&
      (0 : Int64) ≤ d && d ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 &&
      a ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 - b) = true
  · simp only [hcond1, ↓reduceIte] at h
    by_cases hcond2 : a + b ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 - c
    · simp only [hcond2, ↓reduceIte] at h
      by_cases hcond3 : a + b + c ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 - d
      · simp only [hcond3, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, and_assoc] at hcond1
        have h2 := Int64.le_iff_toInt_le.mp hcond2
        have h3 := Int64.le_iff_toInt_le.mp hcond3
        obtain ⟨haLo, haHi, hbLo, hbHi, hcLo, hcHi, hdLo, hdHi, h1⟩ := hcond1
        rw [hLIM] at haHi hbHi hcHi hdHi; rw [hNLIM] at haLo; rw [h0] at hbLo hcLo hdLo
        have hLb : (NativeKernel.VoronoiK2.Iv48Core.LIM48 - b).toInt = 2305843009213693952 - b.toInt := by
          rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub, hLIM] <;> linarith
        rw [hLb] at h1
        have hs1 : (a + b).toInt = a.toInt + b.toInt := by
          rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add] <;> linarith
        have hLc : (NativeKernel.VoronoiK2.Iv48Core.LIM48 - c).toInt = 2305843009213693952 - c.toInt := by
          rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub, hLIM] <;> linarith
        rw [hs1, hLc] at h2
        have hs2 : ((a + b) + c).toInt = a.toInt + b.toInt + c.toInt := by
          rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add, hs1] <;> linarith
        have hLd : (NativeKernel.VoronoiK2.Iv48Core.LIM48 - d).toInt = 2305843009213693952 - d.toInt := by
          rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub, hLIM] <;> linarith
        rw [hs2, hLd] at h3
        have hs3 : (((a + b) + c) + d).toInt = a.toInt + b.toInt + c.toInt + d.toInt := by
          rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add, hs2] <;> linarith
        exact ⟨by linarith, by linarith, hs3⟩
      · simp only [hcond3, ↓reduceIte] at h; cases h
    · simp only [hcond2, ↓reduceIte] at h; cases h
  · simp only [Bool.eq_false_iff.mpr hcond1, Bool.false_eq_true, ↓reduceIte] at h; cases h


theorem nk48_worklist3_48_sound
    {step : NativeKernel.VoronoiK2.Iv48Core.Box3_48 →
      NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box3_48}
    {BoxOk : NativeKernel.VoronoiK2.Iv48Core.Box3_48 → Prop}
    (hok : ∀ b, step b = .ok → BoxOk b)
    (hsplit : ∀ b ax b', step b = .split ax b' → BoxOk b' → BoxOk b)
    (hsplitX : ∀ b, BoxOk ⟨b.x.split.1, b.y, b.z⟩ → BoxOk ⟨b.x.split.2, b.y, b.z⟩ → BoxOk b)
    (hsplitY : ∀ b, BoxOk ⟨b.x, b.y.split.1, b.z⟩ → BoxOk ⟨b.x, b.y.split.2, b.z⟩ → BoxOk b)
    (hsplitZ : ∀ b, BoxOk ⟨b.x, b.y, b.z.split.1⟩ → BoxOk ⟨b.x, b.y, b.z.split.2⟩ → BoxOk b) :
    ∀ (fuel : Nat) (wl : List (Nat × NativeKernel.VoronoiK2.Iv48Core.Box3_48)),
      NativeKernel.VoronoiK2.Iv48Core.worklist3_48 step fuel wl = 0 → ∀ p ∈ wl, BoxOk p.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro wl h p hp
    cases wl with
    | nil => cases hp
    | cons _ _ => simp [NativeKernel.VoronoiK2.Iv48Core.worklist3_48] at h
  | succ fuel ih =>
    intro wl h p hp
    cases wl with
    | nil => cases hp
    | cons hd rest =>
      rcases hd with ⟨d, b⟩
      dsimp only [NativeKernel.VoronoiK2.Iv48Core.worklist3_48] at h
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

/-! ## Section 2: Remaining S64 Primitive Transport & Direct `Iv48` Enclosure API -/


theorem nk_ratLe_eq : NativeKernel.VoronoiK2.ratLe = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratLe := rfl
theorem nk_ratNeg_eq : NativeKernel.VoronoiK2.ratNeg = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratNeg := rfl
theorem nk_ratMin_eq : NativeKernel.VoronoiK2.ratMin = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratMin := rfl
theorem nk_ratAdd_eq : NativeKernel.VoronoiK2.ratAdd = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratAdd := rfl
theorem nk_ratSub_eq : NativeKernel.VoronoiK2.ratSub = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratSub := rfl
theorem nk_ratMul_eq : NativeKernel.VoronoiK2.ratMul = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratMul := rfl
theorem nk_ratDiv_eq : NativeKernel.VoronoiK2.ratDiv = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratDiv := rfl

theorem ratNeg_eq_neg (q : Rat) : NativeKernel.VoronoiK2.ratNeg q = -q := by
  unfold NativeKernel.VoronoiK2.ratNeg
  rw [Rat.mkRat_eq_div, Int.cast_neg, neg_div, Rat.num_div_den]

theorem trFIv_ordered_iff {a : NativeKernel.VoronoiK2.FixedIv} :
    a.lo ≤ a.hi ↔ (trFIv a).lo ≤ (trFIv a).hi := Iff.rfl

theorem nk_ordered_add {a b : NativeKernel.VoronoiK2.FixedIv}
    (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    (NativeKernel.VoronoiK2.FixedIv.add a b).lo ≤ (NativeKernel.VoronoiK2.FixedIv.add a b).hi := by
  dsimp [NativeKernel.VoronoiK2.FixedIv.add]; omega

theorem nk_ordered_neg {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.neg a).lo ≤ (NativeKernel.VoronoiK2.FixedIv.neg a).hi := by
  dsimp [NativeKernel.VoronoiK2.FixedIv.neg]; omega

theorem nk_ordered_sub {a b : NativeKernel.VoronoiK2.FixedIv}
    (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    (NativeKernel.VoronoiK2.FixedIv.sub a b).lo ≤ (NativeKernel.VoronoiK2.FixedIv.sub a b).hi := by
  dsimp [NativeKernel.VoronoiK2.FixedIv.sub]; omega

theorem nk_ordered_scaleInt (k : Int) {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.scaleInt k a).lo ≤ (NativeKernel.VoronoiK2.FixedIv.scaleInt k a).hi := by
  unfold NativeKernel.VoronoiK2.FixedIv.scaleInt
  split_ifs with hk
  · dsimp only; exact mul_le_mul_of_nonneg_left ha hk
  · dsimp only; exact mul_le_mul_of_nonpos_left ha (by omega)

theorem nk_ordered_mul {a b : NativeKernel.VoronoiK2.FixedIv}
    (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    (NativeKernel.VoronoiK2.FixedIv.mul a b).lo ≤ (NativeKernel.VoronoiK2.FixedIv.mul a b).hi := by
  rw [trFIv_ordered_iff, trFIv_mul, mulFast_eq_mul_of_ordered ha hb]
  exact ordered_mul ha hb

theorem nk_ordered_sq {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.sq a).lo ≤ (NativeKernel.VoronoiK2.FixedIv.sq a).hi := by
  rw [trFIv_ordered_iff, trFIv_sq, sqFast_eq_sq_of_ordered ha]
  have haC : (trFIv a).Contains ((a.lo : ℝ) / (S : ℝ)) :=
    ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast ha) FixedIv.S_pos_real.le⟩
  have h := FixedIv.sq_contains haC
  exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h.1.trans h.2)

theorem nk_ordered_ofRat (q : Rat) :
    (NativeKernel.VoronoiK2.FixedIv.ofRat q).lo ≤ (NativeKernel.VoronoiK2.FixedIv.ofRat q).hi := by
  rw [trFIv_ordered_iff, trFIv_ofRat]
  have h := FixedIv.ofRat_contains q
  exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h.1.trans h.2)

theorem nk_ordered_sinCosPtFast (r : Int) :
    (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).1.lo ≤ (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).1.hi ∧
    (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).2.lo ≤ (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).2.hi := by
  have h := trFIv_sinCosPtFast r
  have hc := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast_contains r
  have h1 : (trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).1).Contains (Real.sin ((r : ℝ) / (S : ℝ))) := by
    rw [pair_eq_fst h]; exact hc.1
  have h2 : (trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).2).Contains (Real.cos ((r : ℝ) / (S : ℝ))) := by
    rw [pair_eq_snd h]; exact hc.2
  exact ⟨by exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h1.1.trans h1.2),
         by exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h2.1.trans h2.2)⟩

theorem nk_ordered_sinCosIvFast {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).1.lo ≤ (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).1.hi ∧
    (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).2.lo ≤ (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).2.hi := by
  have h := trFIv_sinCosIvFast a
  have haC : (trFIv a).Contains ((a.lo : ℝ) / (S : ℝ)) :=
    ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast ha) FixedIv.S_pos_real.le⟩
  have hc := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast_contains haC
  have h1 : (trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).1).Contains (Real.sin ((a.lo : ℝ) / (S : ℝ))) := by
    rw [pair_eq_fst h]; exact hc.1
  have h2 : (trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).2).Contains (Real.cos ((a.lo : ℝ) / (S : ℝ))) := by
    rw [pair_eq_snd h]; exact hc.2
  exact ⟨by exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h1.1.trans h1.2),
         by exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h2.1.trans h2.2)⟩

theorem trFIv_quadRange_of_ordered {aIv bIv xIv : NativeKernel.VoronoiK2.FixedIv}
    (hb : bIv.lo ≤ bIv.hi) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.quadRange aIv bIv xIv) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadRangeFast (trFIv aIv) (trFIv bIv) (trFIv xIv) := by
  rw [NativeKernel.VoronoiK2.FixedIv.quadRange.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadRangeFast.eq_def]
  dsimp (config := { iota := false, proj := false }) only
  have hlo : (trFIv aIv).lo = aIv.lo := rfl
  have hhi : (trFIv aIv).hi = aIv.hi := rfl
  rw [hlo, hhi]
  cases hc : (0 < aIv.lo || aIv.hi < 0)
  · rw [ite_bfalse, ite_bfalse]; simp only [trFIv_add, trFIv_mul, trFIv_sq]
  · rw [ite_btrue, ite_btrue]
    have hd1 := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 aIv) hb
    have hd2 := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.scaleInt 4 aIv) (nk_ordered_sq hb)
    rw [trFIv_scaleInt] at hd1
    rw [trFIv_sq, trFIv_scaleInt] at hd2
    cases h1 : NativeKernel.VoronoiK2.FixedIv.div bIv (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 aIv) <;>
    cases h2 : NativeKernel.VoronoiK2.FixedIv.div (NativeKernel.VoronoiK2.FixedIv.sq bIv)
        (NativeKernel.VoronoiK2.FixedIv.scaleInt 4 aIv)
    all_goals
      rw [h1] at hd1; rw [h2] at hd2
      dsimp only [Option.map] at hd1 hd2
      rw [← hd1, ← hd2]
      simp only [trFIv_inter, trFIv_sub, trFIv_add, trFIv_mul, trFIv_sq]

theorem nk_certAsinLo_eq (y lo : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAsinLo y lo = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y lo := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAsinLo.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast.eq_def,
      nk_halfPiLo_eq, nk_halfPiHi_eq, trFIv_hi_eq (pair_eq_fst (trFIv_sinCosPtFast lo))]

theorem nk_certAsinHi_eq (y hi : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAsinHi y hi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y hi := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAsinHi.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast.eq_def,
      nk_halfPiLo_eq, nk_halfPiHi_eq, trFIv_lo_eq (pair_eq_fst (trFIv_sinCosPtFast hi))]

theorem nk_certAcosLo_eq (y lo : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAcosLo y lo = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y lo := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAcosLo.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast.eq_def,
      nk_piLo_eq, trFIv_lo_eq (pair_eq_snd (trFIv_sinCosPtFast lo))]

theorem nk_certAcosHi_eq (y hi : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAcosHi y hi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y hi := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAcosHi.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast.eq_def,
      nk_piLo_eq, nk_piHi_eq, trFIv_hi_eq (pair_eq_snd (trFIv_sinCosPtFast hi))]

theorem nk_certAtanLo_eq (y lo : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAtanLo y lo = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y lo := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAtanLo.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast.eq_def]
  have h := trFIv_sinCosPtFast lo
  rcases hp1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast lo with ⟨s1, c1⟩
  rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast lo with ⟨s2, c2⟩
  rw [hp1, hp2] at h; dsimp only at h ⊢
  rw [nk_halfPiLo_eq, nk_halfPiHi_eq, nk_S_eq,
      trFIv_hi_eq (Prod.mk.inj h).1, trFIv_lo_eq (Prod.mk.inj h).2, trFIv_hi_eq (Prod.mk.inj h).2]

theorem nk_certAtanHi_eq (y hi : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAtanHi y hi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y hi := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAtanHi.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast.eq_def]
  have h := trFIv_sinCosPtFast hi
  rcases hp1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast hi with ⟨s1, c1⟩
  rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast hi with ⟨s2, c2⟩
  rw [hp1, hp2] at h; dsimp only at h ⊢
  rw [nk_halfPiLo_eq, nk_halfPiHi_eq, nk_S_eq,
      trFIv_lo_eq (Prod.mk.inj h).1, trFIv_lo_eq (Prod.mk.inj h).2, trFIv_hi_eq (Prod.mk.inj h).2]

theorem nk_bisectBracket_eq (cL1 cL2 cH1 cH2 : Int → Bool)
    (hL : ∀ x, cL1 x = cL2 x) (hH : ∀ x, cH1 x = cH2 x) :
    ∀ (k : Nat) (lo hi : Int),
      NativeKernel.VoronoiK2.FixedIv.bisectBracket cL1 cH1 k lo hi =
        FixedIv.bisectBracket cL2 cH2 k lo hi
  | 0, _, _ => rfl
  | k + 1, lo, hi => by
    unfold NativeKernel.VoronoiK2.FixedIv.bisectBracket FixedIv.bisectBracket
    dsimp only; rw [nk_fdivPos_eq, hL, hH]
    simp only [nk_bisectBracket_eq cL1 cL2 cH1 cH2 hL hH k]

theorem nk_tryMargins_eq (cL1 cL2 cH1 cH2 : Int → Bool)
    (hL : ∀ x, cL1 x = cL2 x) (hH : ∀ x, cH1 x = cH2 x)
    (est loDom hiDom : Int) (ms : List Int) :
    NativeKernel.VoronoiK2.FixedIv.tryMargins cL1 cH1 est loDom hiDom ms =
      FixedIv.tryMargins cL2 cH2 est loDom hiDom ms := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    unfold NativeKernel.VoronoiK2.FixedIv.tryMargins FixedIv.tryMargins
    dsimp only; rw [hL, hH, ih]

theorem nk_newtonAsin_eq (y : Int) :
    ∀ (k : Nat) (t : Int),
      NativeKernel.VoronoiK2.FixedIv.newtonAsin y k t = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.newtonAsinFast y k t
  | 0, _ => rfl
  | k + 1, t => by
    rw [NativeKernel.VoronoiK2.FixedIv.newtonAsin.eq_2, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.newtonAsinFast.eq_2,
        nk_halfPiLo_eq, nk_fdivPos_eq, nk_S_eq]
    dsimp (config := { iota := false, proj := false }) only
    have hsc := trFIv_sinCosPtFast (max (-halfPiLo) (min halfPiLo t))
    rcases hp1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast (max (-halfPiLo) (min halfPiLo t)) with ⟨s1, c1⟩
    rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast (max (-halfPiLo) (min halfPiLo t)) with ⟨s2, c2⟩
    rw [hp1, hp2] at hsc; dsimp only at hsc ⊢
    rw [trFIv_lo_eq (Prod.mk.inj hsc).1, trFIv_hi_eq (Prod.mk.inj hsc).1,
        trFIv_lo_eq (Prod.mk.inj hsc).2, trFIv_hi_eq (Prod.mk.inj hsc).2]
    split_ifs
    · rfl
    · exact nk_newtonAsin_eq y k _

theorem nk_newtonAcos_eq (y : Int) :
    ∀ (k : Nat) (t : Int),
      NativeKernel.VoronoiK2.FixedIv.newtonAcos y k t = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.newtonAcosFast y k t
  | 0, _ => rfl
  | k + 1, t => by
    rw [NativeKernel.VoronoiK2.FixedIv.newtonAcos.eq_2, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.newtonAcosFast.eq_2,
        nk_piLo_eq, nk_fdivPos_eq, nk_S_eq]
    dsimp (config := { iota := false, proj := false }) only
    have hsc := trFIv_sinCosPtFast (max 0 (min piLo t))
    rcases hp1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast (max 0 (min piLo t)) with ⟨s1, c1⟩
    rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast (max 0 (min piLo t)) with ⟨s2, c2⟩
    rw [hp1, hp2] at hsc; dsimp only at hsc ⊢
    rw [trFIv_lo_eq (Prod.mk.inj hsc).1, trFIv_hi_eq (Prod.mk.inj hsc).1,
        trFIv_lo_eq (Prod.mk.inj hsc).2, trFIv_hi_eq (Prod.mk.inj hsc).2]
    split_ifs
    · rfl
    · exact nk_newtonAcos_eq y k _

theorem nk_newtonAtanPos_eq (u : Int) :
    ∀ (k : Nat) (t : Int),
      NativeKernel.VoronoiK2.FixedIv.newtonAtanPos u k t = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.newtonAtanPosFast u k t
  | 0, _ => rfl
  | k + 1, t => by
    rw [NativeKernel.VoronoiK2.FixedIv.newtonAtanPos.eq_2, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.newtonAtanPosFast.eq_2,
        nk_halfPiLo_eq, nk_fdivPos_eq, nk_fdivS_eq, nk_S_eq]
    dsimp (config := { iota := false, proj := false }) only
    have hsc := trFIv_sinCosPtFast (max 0 (min halfPiLo t))
    rcases hp1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast (max 0 (min halfPiLo t)) with ⟨s1, c1⟩
    rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast (max 0 (min halfPiLo t)) with ⟨s2, c2⟩
    rw [hp1, hp2] at hsc; dsimp only at hsc ⊢
    rw [trFIv_lo_eq (Prod.mk.inj hsc).1, trFIv_hi_eq (Prod.mk.inj hsc).1,
        trFIv_lo_eq (Prod.mk.inj hsc).2, trFIv_hi_eq (Prod.mk.inj hsc).2]
    exact nk_newtonAtanPos_eq u k _

theorem nk_guessAtanNonneg_eq (y : Int) :
    NativeKernel.VoronoiK2.FixedIv.guessAtanNonneg y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.guessAtanNonnegFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.guessAtanNonneg.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.guessAtanNonnegFast.eq_def,
      nk_S_eq, nk_S2_eq, nk_halfPiLo_eq, nk_fdivPos_eq, nk_fdivS_eq]
  by_cases hy : y ≤ S
  · simp only [hy, ↓reduceIte, nk_newtonAtanPos_eq]
  · simp only [hy, ↓reduceIte, nk_newtonAtanPos_eq]

theorem nk_findAsinBracket_eq (y : Int) :
    NativeKernel.VoronoiK2.FixedIv.findAsinBracket y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.findAsinBracketFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.findAsinBracket.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.findAsinBracketFast.eq_def,
      nk_S_eq, nk_halfPiLo_eq, nk_halfPiHi_eq]
  have hN : NativeKernel.VoronoiK2.FixedIv.newtonAsin y 5 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.newtonAsinFast y 5 :=
    funext (nk_newtonAsin_eq y 5)
  have hL : NativeKernel.VoronoiK2.FixedIv.certAsinLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y :=
    funext (nk_certAsinLo_eq y)
  have hH : NativeKernel.VoronoiK2.FixedIv.certAsinHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y :=
    funext (nk_certAsinHi_eq y)
  have hTM : NativeKernel.VoronoiK2.FixedIv.tryMargins (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y)
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y) =
      FixedIv.tryMargins (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y) :=
    funext fun e => funext fun l => funext fun h => funext fun ms =>
      nk_tryMargins_eq _ _ _ _ (fun _ => rfl) (fun _ => rfl) e l h ms
  have hBS : NativeKernel.VoronoiK2.FixedIv.bisectBracket (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y)
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y) =
      FixedIv.bisectBracket (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y) :=
    funext fun k => funext fun l => funext fun h =>
      nk_bisectBracket_eq _ _ _ _ (fun _ => rfl) (fun _ => rfl) k l h
  rw [hN, hL, hH, hTM, hBS]
  generalize DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.newtonAsinFast y 5 = fN
  generalize FixedIv.tryMargins (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y) = fTM
  generalize FixedIv.bisectBracket (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y) = fBS
  rfl

theorem nk_findAcosBracket_eq (y : Int) :
    NativeKernel.VoronoiK2.FixedIv.findAcosBracket y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.findAcosBracketFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.findAcosBracket.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.findAcosBracketFast.eq_def,
      nk_S_eq, nk_piLo_eq, nk_piHi_eq, nk_halfPiLo_eq, nk_halfPiHi_eq]
  have hN : NativeKernel.VoronoiK2.FixedIv.newtonAcos y 5 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.newtonAcosFast y 5 :=
    funext (nk_newtonAcos_eq y 5)
  have hL : NativeKernel.VoronoiK2.FixedIv.certAcosLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y :=
    funext (nk_certAcosLo_eq y)
  have hH : NativeKernel.VoronoiK2.FixedIv.certAcosHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y :=
    funext (nk_certAcosHi_eq y)
  have hTM : NativeKernel.VoronoiK2.FixedIv.tryMargins (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y)
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y) =
      FixedIv.tryMargins (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y) :=
    funext fun e => funext fun l => funext fun h => funext fun ms =>
      nk_tryMargins_eq _ _ _ _ (fun _ => rfl) (fun _ => rfl) e l h ms
  have hBS : NativeKernel.VoronoiK2.FixedIv.bisectBracket (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y)
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y) =
      FixedIv.bisectBracket (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y) :=
    funext fun k => funext fun l => funext fun h =>
      nk_bisectBracket_eq _ _ _ _ (fun _ => rfl) (fun _ => rfl) k l h
  rw [hN, hL, hH, hTM, hBS]
  generalize DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.newtonAcosFast y 5 = fN
  generalize FixedIv.tryMargins (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y) = fTM
  generalize FixedIv.bisectBracket (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y) = fBS
  rfl

theorem nk_findAtanBracket_eq (y : Int) :
    NativeKernel.VoronoiK2.FixedIv.findAtanBracket y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.findAtanBracketFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.findAtanBracket.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.findAtanBracketFast.eq_def,
      nk_halfPiHi_eq]
  have hG : NativeKernel.VoronoiK2.FixedIv.guessAtanNonneg = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.guessAtanNonnegFast :=
    funext nk_guessAtanNonneg_eq
  have hL : NativeKernel.VoronoiK2.FixedIv.certAtanLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y :=
    funext (nk_certAtanLo_eq y)
  have hH : NativeKernel.VoronoiK2.FixedIv.certAtanHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y :=
    funext (nk_certAtanHi_eq y)
  have hTM : NativeKernel.VoronoiK2.FixedIv.tryMargins (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y)
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y) =
      FixedIv.tryMargins (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y) :=
    funext fun e => funext fun l => funext fun h => funext fun ms =>
      nk_tryMargins_eq _ _ _ _ (fun _ => rfl) (fun _ => rfl) e l h ms
  have hBS : NativeKernel.VoronoiK2.FixedIv.bisectBracket (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y)
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y) =
      FixedIv.bisectBracket (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y) :=
    funext fun k => funext fun l => funext fun h =>
      nk_bisectBracket_eq _ _ _ _ (fun _ => rfl) (fun _ => rfl) k l h
  rw [hG, hL, hH, hTM, hBS]
  generalize DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.guessAtanNonnegFast = fG
  generalize FixedIv.tryMargins (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y) = fTM
  generalize FixedIv.bisectBracket (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y) = fBS
  rfl

theorem trFIv_cert_pair (cL cH : Int → Bool) (loDom hiDom : Int) (p : Int × Int) :
    trFIv (let (lo, hi) := p; if cL lo && cH hi then ⟨lo, hi⟩ else ⟨loDom, hiDom⟩) =
      (let (lo, hi) := p; if cL lo && cH hi then ⟨lo, hi⟩ else ⟨loDom, hiDom⟩) := by
  rcases p with ⟨lo, hi⟩; dsimp only; cases (cL lo && cH hi) <;> rfl

@[simp] theorem trFIv_asinPtRaw (y : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.asinPtRaw y) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.asinPtRawFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.asinPtRaw.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.asinPtRawFast.eq_def,
      nk_findAsinBracket_eq, nk_halfPiHi_eq,
      show NativeKernel.VoronoiK2.FixedIv.certAsinLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y from funext (nk_certAsinLo_eq y),
      show NativeKernel.VoronoiK2.FixedIv.certAsinHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y from funext (nk_certAsinHi_eq y)]
  exact trFIv_cert_pair _ _ _ _ _

@[simp] theorem trFIv_acosPtRaw (y : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.acosPtRaw y) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosPtRawFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.acosPtRaw.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosPtRawFast.eq_def,
      nk_findAcosBracket_eq, nk_piHi_eq,
      show NativeKernel.VoronoiK2.FixedIv.certAcosLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y from funext (nk_certAcosLo_eq y),
      show NativeKernel.VoronoiK2.FixedIv.certAcosHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y from funext (nk_certAcosHi_eq y)]
  exact trFIv_cert_pair _ _ _ _ _

@[simp] theorem trFIv_atanPtRaw (y : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.atanPtRaw y) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.atanPtRawFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.atanPtRaw.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.atanPtRawFast.eq_def,
      nk_findAtanBracket_eq, nk_halfPiHi_eq,
      show NativeKernel.VoronoiK2.FixedIv.certAtanLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y from funext (nk_certAtanLo_eq y),
      show NativeKernel.VoronoiK2.FixedIv.certAtanHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y from funext (nk_certAtanHi_eq y)]
  exact trFIv_cert_pair _ _ _ _ _

@[simp] theorem trFIv_asin (a : NativeKernel.VoronoiK2.FixedIv) :
    Option.map trFIv (NativeKernel.VoronoiK2.FixedIv.asin a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.asinFast (trFIv a) := by
  rw [NativeKernel.VoronoiK2.FixedIv.asin.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.asinFast.eq_def,
      trFIv_lo, trFIv_hi, nk_S_eq]
  cases hc1 : (a.lo < -S || S < a.hi || a.hi < a.lo)
  · rw [ite_bfalse, ite_bfalse]
    cases hc2 : (a.lo == a.hi)
    · rw [ite_bfalse, ite_bfalse]; dsimp only [Option.map, trFIv]
      rw [trFIv_lo_eq (trFIv_asinPtRaw a.lo), trFIv_hi_eq (trFIv_asinPtRaw a.hi)]
    · rw [ite_btrue, ite_btrue]; dsimp only [Option.map]; rw [trFIv_asinPtRaw]
  · rw [ite_btrue, ite_btrue]; rfl

@[simp] theorem trFIv_acos (a : NativeKernel.VoronoiK2.FixedIv) :
    Option.map trFIv (NativeKernel.VoronoiK2.FixedIv.acos a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosFast (trFIv a) := by
  rw [NativeKernel.VoronoiK2.FixedIv.acos.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosFast.eq_def,
      trFIv_lo, trFIv_hi, nk_S_eq]
  cases hc1 : (a.lo < -S || S < a.hi || a.hi < a.lo)
  · rw [ite_bfalse, ite_bfalse]
    cases hc2 : (a.lo == a.hi)
    · rw [ite_bfalse, ite_bfalse]; dsimp only [Option.map, trFIv]
      rw [trFIv_lo_eq (trFIv_acosPtRaw a.hi), trFIv_hi_eq (trFIv_acosPtRaw a.lo)]
    · rw [ite_btrue, ite_btrue]; dsimp only [Option.map]; rw [trFIv_acosPtRaw]
  · rw [ite_btrue, ite_btrue]; rfl

@[simp] theorem trFIv_atan (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.atan a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.atanFast (trFIv a) := by
  rw [NativeKernel.VoronoiK2.FixedIv.atan.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.atanFast.eq_def,
      trFIv_lo, trFIv_hi, nk_halfPiHi_eq]
  by_cases hc1 : a.hi < a.lo
  · simp only [hc1, ↓reduceIte]; rfl
  · simp only [hc1, ↓reduceIte]
    cases hc2 : (a.lo == a.hi)
    · rw [ite_bfalse, ite_bfalse]; dsimp only [trFIv]
      rw [trFIv_lo_eq (trFIv_atanPtRaw a.lo), trFIv_hi_eq (trFIv_atanPtRaw a.hi)]
    · rw [ite_btrue, ite_btrue]; exact trFIv_atanPtRaw a.lo

@[simp] theorem nk_sincLo_eq (hi : Int) :
    NativeKernel.VoronoiK2.FixedIv.sincLo hi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincLo hi := by
  rw [NativeKernel.VoronoiK2.FixedIv.sincLo.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincLo.eq_def, nk_S_eq, nk_piLo_eq]
  by_cases h1 : hi ≤ 0
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : hi ≤ piLo
    · simp only [h2, ↓reduceIte]
      have hd := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.point hi) (nk_ordered_sinCosPtFast hi).1
      rw [pair_eq_fst (trFIv_sinCosPtFast hi), trFIv_point] at hd
      cases hm : NativeKernel.VoronoiK2.FixedIv.div (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast hi).1
          (NativeKernel.VoronoiK2.FixedIv.point hi) with
      | none => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]
      | some q => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]; rfl
    · simp only [h2, ↓reduceIte]

@[simp] theorem nk_sincHi_eq (lo : Int) :
    NativeKernel.VoronoiK2.FixedIv.sincHi lo = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincHi lo := by
  rw [NativeKernel.VoronoiK2.FixedIv.sincHi.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincHi.eq_def, nk_S_eq, nk_piLo_eq]
  by_cases h1 : lo ≤ 0
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : lo ≤ piLo
    · simp only [h2, ↓reduceIte]
      have hd := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.point lo) (nk_ordered_sinCosPtFast lo).1
      rw [pair_eq_fst (trFIv_sinCosPtFast lo), trFIv_point] at hd
      cases hm : NativeKernel.VoronoiK2.FixedIv.div (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast lo).1
          (NativeKernel.VoronoiK2.FixedIv.point lo) with
      | none => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]
      | some q => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]; rfl
    · simp only [h2, ↓reduceIte]

@[simp] theorem trFIv_sincIv (dIv : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sincIv dIv) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincIv (trFIv dIv) := by
  unfold NativeKernel.VoronoiK2.FixedIv.sincIv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincIv
  simp only [nk_sincLo_eq, nk_sincHi_eq, trFIv]

@[simp] theorem nk_mvtAnchor_eq (iv g : NativeKernel.VoronoiK2.FixedIv) :
    NativeKernel.VoronoiK2.mvtAnchor iv g = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv iv) (trFIv g) := rfl

@[simp] theorem nk_mvtRem_eq (iv g : NativeKernel.VoronoiK2.FixedIv) (a : Int) :
    NativeKernel.VoronoiK2.mvtRem iv g a = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem (trFIv iv) (trFIv g) a := rfl


def trStepRes {α β : Type} (f : α → β) :
    NativeKernel.VoronoiK2.StepRes α → DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes β
  | .ok => .ok
  | .refute => .refute
  | .split ax b => .split ax (f b)

theorem nk_worklist1Aux_eq
    (s1 : NativeKernel.VoronoiK2.Box1 → NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Box1)
    (s2 : Box1 → DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes Box1)
    (hs : ∀ b, trStepRes trBox1 (s1 b) = s2 (trBox1 b)) :
    ∀ (fuel : Nat) (wl : List (Nat × NativeKernel.VoronoiK2.Box1)),
      NativeKernel.VoronoiK2.worklist1Aux s1 fuel wl =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.worklist1Aux s2 fuel (wl.map fun p => (p.1, trBox1 p.2))
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | fuel + 1, (d, b) :: rest => by
    unfold NativeKernel.VoronoiK2.worklist1Aux DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.worklist1Aux
    dsimp only [List.map]
    have hstep := hs b
    cases hst : s1 b with
    | ok => rw [hst] at hstep; rw [← hstep]; exact nk_worklist1Aux_eq s1 s2 hs fuel rest
    | refute => rw [hst] at hstep; rw [← hstep]; rfl
    | split ax b' =>
      rw [hst] at hstep; rw [← hstep]
      dsimp only [trStepRes, trBox1, trFIv]
      by_cases hstop : (d == 0 || b'.x.hi - b'.x.lo ≤ 1) = true
      · simp only [hstop, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr hstop, Bool.false_eq_true, ↓reduceIte]
        have hih := nk_worklist1Aux_eq s1 s2 hs fuel ((d - 1, b'.split.1) :: (d - 1, b'.split.2) :: rest)
        dsimp only [List.map] at hih
        rw [hih]; congr 1


theorem nk_worklist3Aux_eq
    (s1 : NativeKernel.VoronoiK2.Box3 → NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Box3)
    (s2 : Box3 → DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes Box3)
    (hs : ∀ b, trStepRes trBox3 (s1 b) = s2 (trBox3 b)) :
    ∀ (fuel : Nat) (wl : List (Nat × NativeKernel.VoronoiK2.Box3)),
      NativeKernel.VoronoiK2.worklist3Aux s1 fuel wl =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.worklist3Aux s2 fuel (wl.map fun p => (p.1, trBox3 p.2))
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | fuel + 1, (d, b) :: rest => by
    unfold NativeKernel.VoronoiK2.worklist3Aux DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.worklist3Aux
    dsimp only [List.map]
    have hstep := hs b
    cases hst : s1 b with
    | ok => rw [hst] at hstep; rw [← hstep]; exact nk_worklist3Aux_eq s1 s2 hs fuel rest
    | refute => rw [hst] at hstep; rw [← hstep]; rfl
    | split ax b' =>
      rw [hst] at hstep; rw [← hstep]
      dsimp only [trStepRes, trBox3, trFIv]
      by_cases hd0 : (d == 0) = true
      · simp only [hd0, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr hd0, Bool.false_eq_true, ↓reduceIte]
        by_cases htiny : (b'.x.hi - b'.x.lo ≤ 1 && b'.y.hi - b'.y.lo ≤ 1 && b'.z.hi - b'.z.lo ≤ 1) = true
        · simp only [htiny, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr htiny, Bool.false_eq_true, ↓reduceIte]
          set chosen : Nat :=
            if ax == 0 && b'.x.hi - b'.x.lo > 1 then 0
            else if ax == 1 && b'.y.hi - b'.y.lo > 1 then 1
            else if ax == 2 && b'.z.hi - b'.z.lo > 1 then 2
            else if b'.x.hi - b'.x.lo ≥ b'.y.hi - b'.y.lo && b'.x.hi - b'.x.lo ≥ b'.z.hi - b'.z.lo then 0
            else if b'.y.hi - b'.y.lo ≥ b'.z.hi - b'.z.lo then 1
            else 2
          by_cases hc0 : (chosen == 0) = true
          · simp only [hc0, ↓reduceIte]
            have hih := nk_worklist3Aux_eq s1 s2 hs fuel
              ((d - 1, ⟨b'.x.split.1, b'.y, b'.z⟩) :: (d - 1, ⟨b'.x.split.2, b'.y, b'.z⟩) :: rest)
            dsimp only [List.map] at hih
            rw [hih]; congr 1
          · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte]
            by_cases hc1 : (chosen == 1) = true
            · simp only [hc1, ↓reduceIte]
              have hih := nk_worklist3Aux_eq s1 s2 hs fuel
                ((d - 1, ⟨b'.x, b'.y.split.1, b'.z⟩) :: (d - 1, ⟨b'.x, b'.y.split.2, b'.z⟩) :: rest)
              dsimp only [List.map] at hih
              rw [hih]; congr 1
            · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte]
              have hih := nk_worklist3Aux_eq s1 s2 hs fuel
                ((d - 1, ⟨b'.x, b'.y, b'.z.split.1⟩) :: (d - 1, ⟨b'.x, b'.y, b'.z.split.2⟩) :: rest)
              dsimp only [List.map] at hih
              rw [hih]; congr 1

theorem trFIv_evalEtaBranchFast
    {dxi dxj dyi dyj r2 : NativeKernel.VoronoiK2.FixedIv}
    (hdxi : dxi.lo ≤ dxi.hi) (hdyi : dyi.lo ≤ dyi.hi) (hdyj : dyj.lo ≤ dyj.hi) :
    let p := NativeKernel.VoronoiK2.evalEtaBranchFast dxi dxj dyi dyj r2
    (p.1, trFIv p.2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalEtaBranchFast (trFIv dxi) (trFIv dxj) (trFIv dyi) (trFIv dyj) (trFIv r2) := by
  dsimp only
  rw [NativeKernel.VoronoiK2.evalEtaBranchFast.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalEtaBranchFast.eq_def,
      trFIv_lo, trFIv_lo, trFIv_lo, trFIv_lo, nk_piHi_eq]
  by_cases h1 : (0 < r2.lo && 0 < dxi.lo) = true
  · simp only [h1, ↓reduceIte]
    have hd := trFIv_div_of_ordered (b := dxi) hdyi
    cases hm : NativeKernel.VoronoiK2.FixedIv.div dyi dxi with
    | none => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]; rfl
    | some q =>
      rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]
      simp only [trFIv_clamp, trFIv_atan]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (0 < r2.lo && 0 < dxj.lo) = true
    · simp only [h2, ↓reduceIte]
      have hd := trFIv_div_of_ordered (b := dxj) hdyj
      cases hm : NativeKernel.VoronoiK2.FixedIv.div dyj dxj with
      | none => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]; rfl
      | some q =>
        rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]
        simp only [trFIv_clamp, trFIv_atan]
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (0 < r2.lo && 0 < dyi.lo) = true
      · simp only [h3, ↓reduceIte]
        have hd := trFIv_div_of_ordered (b := dyi) hdxi
        cases hm : NativeKernel.VoronoiK2.FixedIv.div dxi dyi with
        | none => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]; rfl
        | some q =>
          rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]
          simp only [trFIv_clamp, trFIv_sub, trFIv_halfPi, trFIv_atan]
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]; rfl


noncomputable abbrev S48R : ℝ := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R

def nk48Contains (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) (x : ℝ) : Prop :=
  (trIv48 a).Contains x

def nk48Encloses (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) (x : ℝ) : Prop :=
  (trIv48 a).Encloses x

def nk48Mem (x : ℝ) (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) : Prop :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mem x (trIv48 a)

def nk48Box2Contains (b : NativeKernel.VoronoiK2.Iv48Core.Box2_48) (x y : ℝ) : Prop :=
  nk48Contains b.x x ∧ nk48Contains b.y y

def nk48Box3Contains (b : NativeKernel.VoronoiK2.Iv48Core.Box3_48) (x y z : ℝ) : Prop :=
  nk48Contains b.x x ∧ nk48Contains b.y y ∧ nk48Contains b.z z

theorem nk48_encloses_of_contains {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (h : nk48Contains a x) : nk48Encloses a x := fun _ => h

theorem nk48_encloses_of_mem {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (h : nk48Mem x a) : nk48Encloses a x :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.Encloses.of_mem h

theorem nk48_encloses_of_eq {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (h : nk48Encloses a x) (heq : x = y) : nk48Encloses a y := heq ▸ h

theorem nk48_contains_of_valid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (hv : a.isValid = true) :
    nk48Contains a x :=
  hx (by rw [← trIv48_isValid]; exact hv)

theorem nk48_le_of_valid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (hv : a.isValid = true) :
    (a.lo.toInt : ℝ) / S48R ≤ x ∧ x ≤ (a.hi.toInt : ℝ) / S48R :=
  nk48_contains_of_valid hx hv

theorem nk48_zero : nk48Encloses NativeKernel.VoronoiK2.Iv48Core.Iv48.zero 0 :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.zero_encloses

theorem nk48_one : nk48Encloses NativeKernel.VoronoiK2.Iv48Core.Iv48.one 1 :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.one_encloses

theorem nk48_pi : nk48Encloses NativeKernel.VoronoiK2.Iv48Core.Iv48.pi Real.pi :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.pi_encloses

theorem nk48_halfPi : nk48Encloses NativeKernel.VoronoiK2.Iv48Core.Iv48.halfPi (Real.pi / 2) :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.halfPi_encloses

theorem nk48_unit01 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    nk48Encloses NativeKernel.VoronoiK2.Iv48Core.Iv48.unit01 x :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.unit01_encloses h0 h1

theorem nk48_point (r : Int64) : nk48Contains ⟨r, r⟩ ((r.toInt : ℝ) / S48R) :=
  ⟨le_rfl, le_rfl⟩

theorem nk48_ofFixedIv {a : NativeKernel.VoronoiK2.FixedIv} {x : ℝ}
    (hx : (trFIv a).Contains x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv a) x := by
  unfold nk48Encloses; rw [trIv48_ofFixedIv]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv_encloses hx

theorem nk48_add {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (hx : nk48Encloses a x) (hy : nk48Encloses b y) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.add a b) (x + y) := by
  unfold nk48Encloses; rw [trIv48_add]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add_encloses hx hy

theorem nk48_neg {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg a) (-x) := by
  unfold nk48Encloses; rw [trIv48_neg]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.neg_encloses hx

theorem nk48_sub {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (hx : nk48Encloses a x) (hy : nk48Encloses b y) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub a b) (x - y) := by
  unfold nk48Encloses; rw [trIv48_sub]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sub_encloses hx hy

theorem nk48_scale2 {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 a) (2 * x) := by
  unfold nk48Encloses; rw [trIv48_scale2]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2_encloses hx

theorem nk48_scale4 {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 a) (4 * x) := by
  unfold nk48Encloses; rw [trIv48_scale4]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale4_encloses hx

theorem nk48_half {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.half a) (x / 2) := by
  unfold nk48Encloses; rw [trIv48_half]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.half_encloses hx

theorem nk48_quarter {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.quarter a) (x / 4) := by
  unfold nk48Encloses; rw [trIv48_quarter]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quarter_encloses hx

theorem nk48_scaleInt {k : Int64} {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hk : -(2 ^ 63 : Int) < k.toInt) (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleInt k a) ((k.toInt : ℝ) * x) := by
  unfold nk48Encloses; rw [trIv48_scaleInt]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scaleInt_encloses hk hx

theorem nk48_divPosU64 {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {d : UInt64} {x : ℝ}
    (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.divPosU64 a d) (x / (d.toNat : ℝ)) := by
  unfold nk48Encloses; rw [trIv48_divPosU64]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.divPosU64_encloses hx

theorem nk48_mul {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (hx : nk48Encloses a x) (hy : nk48Encloses b y) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a b) (x * y) := by
  unfold nk48Encloses; rw [trIv48_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul_encloses hx hy

theorem nk48_sq {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq a) (x ^ 2) := by
  unfold nk48Encloses; rw [trIv48_sq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq_encloses hx

theorem nk48_hull_left {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.hull a b) x := by
  unfold nk48Encloses; rw [trIv48_hull]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hull_encloses_left hx

theorem nk48_hull_right {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses b x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.hull a b) x := by
  unfold nk48Encloses; rw [trIv48_hull]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hull_encloses_right hx

theorem nk48_inter {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (ha : nk48Encloses a x) (hb : nk48Encloses b x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter a b) x := by
  unfold nk48Encloses; rw [trIv48_inter]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inter_encloses ha hb

theorem nk48_clamp {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {lo hi : Int64} {x : ℝ}
    (ha : nk48Encloses a x)
    (hlo : (lo.toInt : ℝ) / S48R ≤ x) (hhi : x ≤ (hi.toInt : ℝ) / S48R) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp a lo hi) x := by
  unfold nk48Encloses; rw [trIv48_clamp]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clamp_encloses ha hlo hhi

theorem nk48_clampNonneg {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (ha : nk48Encloses a x) (hx0 : 0 ≤ x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg a) x := by
  unfold nk48Encloses; rw [trIv48_clampNonneg]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clampNonneg_encloses ha hx0

theorem nk48_clampUnit {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (ha : nk48Encloses a x) (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampUnit a) x := by
  unfold nk48Encloses; rw [trIv48_clampUnit]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clampUnit_encloses ha hlo hhi

theorem nk48_inv {a r : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.inv a = some r) :
    nk48Encloses r x⁻¹ ∧ x ≠ 0 := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv (trIv48 a) = some (trIv48 r) := by
    rw [← trIv48_inv, h]; rfl
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv_sound hx h'
  exact ⟨hs.2, hs.1⟩

theorem nk48_inv_arg_isValid {a r : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.inv a = some r) : a.isValid = true := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv at h
  cases hv : a.isValid
  · simp only [hv, Bool.not_false, ↓reduceIte] at h; cases h
  · rfl

theorem nk48_bad_isValid : NativeKernel.VoronoiK2.Iv48Core.Iv48.bad.isValid = false := by decide

theorem nk48_add_isValid {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : (NativeKernel.VoronoiK2.Iv48Core.Iv48.add a b).isValid = true) :
    a.isValid = true ∧ b.isValid = true := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.add at h
  cases ha : a.isValid <;> cases hb : b.isValid
  · simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · simp only [ha, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · exact ⟨rfl, rfl⟩

theorem nk48_sub_isValid {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub a b).isValid = true) :
    a.isValid = true ∧ b.isValid = true := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sub at h
  cases ha : a.isValid <;> cases hb : b.isValid
  · simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · simp only [ha, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · exact ⟨rfl, rfl⟩

theorem nk48_mul_isValid {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a b).isValid = true) :
    a.isValid = true ∧ b.isValid = true := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mul at h
  cases ha : a.isValid <;> cases hb : b.isValid
  · simp only [ha, hb, Bool.false_and, Bool.not_false, ↓reduceIte, nk48_bad_isValid, Bool.false_eq_true] at h
  · simp only [ha, hb, Bool.false_and, Bool.not_false, ↓reduceIte, nk48_bad_isValid, Bool.false_eq_true] at h
  · simp only [ha, hb, Bool.and_false, Bool.not_false, ↓reduceIte, nk48_bad_isValid, Bool.false_eq_true] at h
  · exact ⟨rfl, rfl⟩

theorem nk48_sym_box_encloses_valid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {y x : ℝ}
    (ha : nk48Encloses a y) (haV : a.isValid = true) (hlo : -y ≤ x) (hhi : x ≤ y) :
    nk48Encloses ⟨-a.hi, a.hi⟩ x := by
  have haB := nk48_le_of_valid ha haV
  have hb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact haV)
  dsimp only [trIv48] at hb
  have hneg : (-a.hi).toInt = -a.hi.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_neg (by omega)
  exact nk48_encloses_of_contains ⟨by dsimp [trIv48]; rw [hneg, Int.cast_neg, neg_div]; linarith [haB.2],
    by dsimp [trIv48]; exact hhi.trans haB.2⟩

theorem nk48_neg_hi_zero_encloses_valid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {y x : ℝ}
    (ha : nk48Encloses a y) (haV : a.isValid = true) (hlo : -y ≤ x) (hhi : x ≤ 0) :
    nk48Encloses ⟨-a.hi, 0⟩ x := by
  have haB := nk48_le_of_valid ha haV
  have hb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact haV)
  dsimp only [trIv48] at hb
  have hneg : (-a.hi).toInt = -a.hi.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_neg (by omega)
  exact nk48_encloses_of_contains ⟨by dsimp [trIv48]; rw [hneg, Int.cast_neg, neg_div]; linarith [haB.2],
    by dsimp [trIv48]; simpa using hhi⟩

theorem nk48_zero_hi_encloses_valid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {y x : ℝ}
    (ha : nk48Encloses a y) (haV : a.isValid = true) (hlo : 0 ≤ x) (hhi : x ≤ y) :
    nk48Encloses ⟨0, a.hi⟩ x := by
  have haB := nk48_le_of_valid ha haV
  exact nk48_encloses_of_contains ⟨by dsimp [trIv48]; simpa using hlo, by dsimp [trIv48]; exact hhi.trans haB.2⟩

theorem nk48_div {a b r : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (hx : nk48Encloses a x) (hy : nk48Encloses b y)
    (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.div a b = some r) :
    nk48Mem (x / y) r ∧ y ≠ 0 := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.div (trIv48 a) (trIv48 b) = some (trIv48 r) := by
    rw [← trIv48_div, h]; rfl
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.div_sound hx hy h'
  exact ⟨⟨hs.2.1, hs.2.2⟩, hs.1⟩

theorem nk48_sqrt {a r : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt a = some r) :
    nk48Encloses r (Real.sqrt x) ∧ 0 ≤ x := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt (trIv48 a) = some (trIv48 r) := by
    rw [← trIv48_sqrt, h]; rfl
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt_sound hx h'
  exact ⟨hs.2, hs.1⟩

theorem nk48_quadRange {aIv bIv xIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a b x : ℝ}
    (ha : nk48Encloses aIv a) (hb : nk48Encloses bIv b) (hx : nk48Encloses xIv x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.quadRange aIv bIv xIv) (a * x ^ 2 + b * x) := by
  unfold nk48Encloses; rw [trIv48_quadRange]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quadRange_encloses ha hb hx

theorem nk48_qcEval {aIv bIv xIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a b x : ℝ}
    (ha : nk48Encloses aIv a) (hb : nk48Encloses bIv b) (hx : nk48Encloses xIv x) :
    nk48Encloses ((NativeKernel.VoronoiK2.Iv48Core.mkQuadCoeff48 aIv bIv).eval xIv) (a * x ^ 2 + b * x) := by
  unfold nk48Encloses; rw [trIv48_qcEval, trQC48_mkQuadCoeff48]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.QuadCoeff48.eval_encloses
    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mkQuadCoeff48_valid ha hb) hx

theorem nk48_qcEvalPt {aIv bIv xIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a b x : ℝ}
    (ha : nk48Encloses aIv a) (hb : nk48Encloses bIv b) (hx : nk48Encloses xIv x) :
    nk48Encloses ((NativeKernel.VoronoiK2.Iv48Core.mkQuadCoeff48 aIv bIv).evalPt xIv) (a * x ^ 2 + b * x) := by
  unfold nk48Encloses; rw [trIv48_qcEvalPt, trQC48_mkQuadCoeff48]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.QuadCoeff48.evalPt_encloses
    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mkQuadCoeff48_valid ha hb) hx

theorem nk48_sinCosPt (r : Int64) :
    nk48Mem (Real.sin ((r.toInt : ℝ) / S48R)) (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).1 ∧
    nk48Mem (Real.cos ((r.toInt : ℝ) / S48R)) (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).2 := by
  unfold nk48Mem
  rw [trIv48_sinCosPt_fst, trIv48_sinCosPt_snd]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt_mem r

theorem nk48_sinCosIv {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Mem (Real.sin x) (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv a).1 ∧
    nk48Mem (Real.cos x) (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv a).2 := by
  unfold nk48Mem
  rw [pair_eq_fst (trIv48_sinCosIv a), pair_eq_snd (trIv48_sinCosIv a)]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosIv_mem hx

theorem nk48_sin {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.sin a) (Real.sin x) := by
  unfold nk48Encloses; rw [trIv48_sin]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sin_encloses hx

theorem nk48_cos {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.cos a) (Real.cos x) := by
  unfold nk48Encloses; rw [trIv48_cos]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.cos_encloses hx


theorem nk48_atan {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan a) (Real.arctan x) := by
  unfold nk48Encloses; rw [trIv48_atan]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atan_encloses hx

theorem nk48_atanPt {y : Int64} (hy : -(2 ^ 63 : Int) < y.toInt) :
    nk48Mem (Real.arctan ((y.toInt : ℝ) / S48R)) (NativeKernel.VoronoiK2.Iv48Core.Iv48.atanPt y) := by
  unfold nk48Mem; rw [trIv48_atanPt]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanPt_mem hy

theorem nk48_acos {a r : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.acos a = some r) :
    nk48Mem (Real.arccos x) r ∧ -1 ≤ x ∧ x ≤ 1 := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.acos (trIv48 a) = some (trIv48 r) := by
    rw [← trIv48_acos, h]; rfl
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.acos_sound hx h'
  exact ⟨hs.2.2, hs.1, hs.2.1⟩

theorem nk48_sincIv {dIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hd : nk48Contains dIv d) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.sincIv dIv) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d) := by
  unfold nk48Encloses; rw [trIv48_sincIv]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincIv_encloses hd0 hd1 hd

theorem nk48_sincLo {hi : Int64} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hhi : d ≤ (hi.toInt : ℝ) / S48R) :
    ((NativeKernel.VoronoiK2.Iv48Core.Iv48.sincLo hi).toInt : ℝ) / S48R ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d := by
  rw [nk48_sincLo_eq]
  exact (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincLo_sound hd0 hd1 hhi).2.2


theorem nk48_split_cover {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (h : nk48Contains a x) : nk48Contains a.split.1 x ∨ nk48Contains a.split.2 x := by
  have hs := trIv48_split a
  have hc := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.split_cover48 h
  unfold nk48Contains
  rwa [hs.1, hs.2]

theorem nk48_mvtAnchor_mem {iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48} (hord : iv.lo ≤ iv.hi) :
    iv.lo ≤ NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor iv g ∧
    NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor iv g ≤ iv.hi := by
  rw [nk48_mvtAnchor_eq]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtAnchor_mem hord

theorem nk48_mvtRem_bound {iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a : Int64}
    (ha : iv.lo ≤ a ∧ a ≤ iv.hi) (hv : iv.isValid = true) (hg : g.isValid = true)
    (hnof : NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48) :
    max (max 0 ((g.hi.toInt : ℝ) / S48R) * ((iv.hi.toInt : ℝ) / S48R - (a.toInt : ℝ) / S48R))
        (max 0 (-((g.lo.toInt : ℝ) / S48R)) * ((a.toInt : ℝ) / S48R - (iv.lo.toInt : ℝ) / S48R))
      ≤ ((NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a).toInt : ℝ) / S48R := by
  rw [nk48_mvtRem_eq] at hnof ⊢
  rw [nk48_OVERFLOW48_eq] at hnof
  have hv' : (trIv48 iv).isValid = true := by rw [← trIv48_isValid]; exact hv
  have hg' : (trIv48 g).isValid = true := by rw [← trIv48_isValid]; exact hg
  exact (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem_sound hv' hg' ha hnof).2.2

theorem nk48_mvtRem_sound {iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a : Int64}
    (ha : iv.lo ≤ a ∧ a ≤ iv.hi) (hv : iv.isValid = true) (hg : g.isValid = true)
    (hnof : NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48)
    {x y : ℝ} (hx : nk48Contains iv x) (hy : nk48Contains g y) :
    y * (x - (a.toInt : ℝ) / S48R) ≤
      ((NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a).toInt : ℝ) / S48R ∧
    0 ≤ (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a).toInt ∧
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a).toInt ≤ 2305843009213693952 := by
  dsimp only [nk48Contains, trIv48] at hx hy
  rw [nk48_mvtRem_eq] at hnof ⊢
  rw [nk48_OVERFLOW48_eq] at hnof
  have hv' : (trIv48 iv).isValid = true := by rw [← trIv48_isValid]; exact hv
  have hg' : (trIv48 g).isValid = true := by rw [← trIv48_isValid]; exact hg
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem_sound hv' hg' ha hnof
  have h1 : y * (x - (a.toInt : ℝ) / S48R) ≤
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem (trIv48 iv) (trIv48 g) a).toInt : ℝ) / S48R := by
    have hhi := le_trans (le_max_left _ _) hs.2.2
    have hlo := le_trans (le_max_right _ _) hs.2.2
    rcases le_or_gt ((a.toInt : ℝ) / S48R) x with hdx | hdx
    · have hy_le : y ≤ max 0 ((g.hi.toInt : ℝ) / S48R) := hy.2.trans (le_max_right _ _)
      have hdx_le : x - (a.toInt : ℝ) / S48R ≤ (iv.hi.toInt : ℝ) / S48R - (a.toInt : ℝ) / S48R := by linarith [hx.2]
      calc y * (x - (a.toInt : ℝ) / S48R)
          ≤ max 0 ((g.hi.toInt : ℝ) / S48R) * (x - (a.toInt : ℝ) / S48R) :=
            mul_le_mul_of_nonneg_right hy_le (by linarith)
        _ ≤ max 0 ((g.hi.toInt : ℝ) / S48R) * ((iv.hi.toInt : ℝ) / S48R - (a.toInt : ℝ) / S48R) :=
            mul_le_mul_of_nonneg_left hdx_le (le_max_left _ _)
        _ ≤ _ := hhi
    · have hny_le : -y ≤ max 0 (-((g.lo.toInt : ℝ) / S48R)) :=
        (neg_le_neg hy.1).trans (le_max_right _ _)
      have hdx_le : (a.toInt : ℝ) / S48R - x ≤ (a.toInt : ℝ) / S48R - (iv.lo.toInt : ℝ) / S48R := by linarith [hx.1]
      calc y * (x - (a.toInt : ℝ) / S48R)
          = (-y) * ((a.toInt : ℝ) / S48R - x) := by ring
        _ ≤ max 0 (-((g.lo.toInt : ℝ) / S48R)) * ((a.toInt : ℝ) / S48R - x) :=
            mul_le_mul_of_nonneg_right hny_le (by linarith)
        _ ≤ max 0 (-((g.lo.toInt : ℝ) / S48R)) * ((a.toInt : ℝ) / S48R - (iv.lo.toInt : ℝ) / S48R) :=
            mul_le_mul_of_nonneg_left hdx_le (le_max_left _ _)
        _ ≤ _ := hlo
  exact ⟨h1, hs.1, by rw [← DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq]; exact hs.2.1⟩

theorem nk48_mvtRem_zero_hi_le_zero {iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a : Int64}
    (ha : iv.lo ≤ a ∧ a ≤ iv.hi) (hv : iv.isValid = true) (hg : g.isValid = true)
    (hrem : NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a = 0)
    (hlo : a.toInt < iv.hi.toInt) : g.hi.toInt ≤ 0 := by
  rw [nk48_mvtRem_eq] at hrem
  have hv' : (trIv48 iv).isValid = true := by rw [← trIv48_isValid]; exact hv
  have hg' : (trIv48 g).isValid = true := by rw [← trIv48_isValid]; exact hg
  have hlt : (trIv48 iv).lo ≤ a ∧ a < (trIv48 iv).hi := ⟨ha.1, Int64.lt_iff_toInt_lt.mpr hlo⟩
  exact Int64.le_iff_toInt_le.mp (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem_zero_hi_le_zero hv' hg' hlt hrem)

theorem nk48_mvtRem_zero_lo_ge_zero {iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a : Int64}
    (ha : iv.lo ≤ a ∧ a ≤ iv.hi) (hv : iv.isValid = true) (hg : g.isValid = true)
    (hrem : NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a = 0)
    (hlo : iv.lo.toInt < a.toInt) : 0 ≤ g.lo.toInt := by
  rw [nk48_mvtRem_eq] at hrem
  have hv' : (trIv48 iv).isValid = true := by rw [← trIv48_isValid]; exact hv
  have hg' : (trIv48 g).isValid = true := by rw [← trIv48_isValid]; exact hg
  have hlt : (trIv48 iv).lo < a ∧ a ≤ (trIv48 iv).hi := ⟨Int64.lt_iff_toInt_lt.mpr hlo, ha.2⟩
  exact Int64.le_iff_toInt_le.mp (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem_zero_lo_ge_zero hv' hg' hlt hrem)

theorem nk48_contains_of_le {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hlo : (a.lo.toInt : ℝ) / S48R ≤ x) (hhi : x ≤ (a.hi.toInt : ℝ) / S48R) :
    nk48Contains a x := ⟨hlo, hhi⟩

theorem nk48_int64_toReal_le {a b : Int64} (h : a ≤ b) :
    (a.toInt : ℝ) / S48R ≤ (b.toInt : ℝ) / S48R :=
  div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp h)
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le

theorem nk48_bound_le_S {b48I boundRaw : Int}
    (hlo : -2305843009213693952 ≤ b48I) (hhi : b48I ≤ 2305843009213693952)
    (hdiv : b48I = NativeKernel.VoronoiK2.fdivPos boundRaw 65536) :
    ((Int64.ofInt b48I).toInt : ℝ) / S48R ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have htoInt : (Int64.ofInt b48I).toInt = b48I :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by omega) (by omega)
  rw [htoInt, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S_eq_S48R_mul]
  have hmul : b48I * 65536 ≤ boundRaw := by
    rw [hdiv, nk_fdivPos_eq]
    exact Int.ediv_mul_le boundRaw (by norm_num)
  have hmulR : (b48I : ℝ) * 65536 ≤ (boundRaw : ℝ) := by exact_mod_cast hmul
  rw [div_le_div_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos (mul_pos DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos (by norm_num))]
  nlinarith [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos]

theorem nk48_val_eq_mul65536_S (b48 : Int64) :
    (b48.toInt : ℝ) / S48R = ((b48.toInt * 65536 : Int) : ℝ) / (S : ℝ) := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S_eq_S48R_mul, Int.cast_mul, Int.cast_ofNat]
  have hpos := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne'
  field_simp

/-- Direct soundness of `evalEtaBranch48` (shared by `PadIv48` and `BoundaryIv48`). -/

theorem evalEtaBranch48_sound
    {dxi dxj dyi dyj r2 : NativeKernel.VoronoiK2.Iv48Core.Iv48} {si sj d : ℝ}
    (hsi : 0 ≤ si) (hsj : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hdxi : nk48Encloses dxi (dxI si sj d)) (hdxj : nk48Encloses dxj (dxJ si sj d))
    (hdyi : nk48Encloses dyi (dyI sj d)) (hdyj : nk48Encloses dyj (dyJ si d))
    (_hr2 : nk48Encloses r2 (chordSq si sj d)) :
    let res := NativeKernel.VoronoiK2.Iv48Core.evalEtaBranch48 dxi dxj dyi dyj r2
    (res.1 ≠ 0 → 0 < chordSq si sj d ∧ SmoothBranchCond res.1 si sj d) ∧
    (res.1 = 2 → nk48Encloses res.2 (Real.pi - d - geomEtaI si sj d)) ∧
    (res.1 ≠ 2 →
      (0 < chordSq si sj d → nk48Encloses res.2 (geomEtaI si sj d)) ∧
      (∀ η : ℝ, 0 ≤ η → η ≤ Real.pi → res.1 = 0 → nk48Encloses res.2 η)) := by
  have hpi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds
  have hpi2 : Real.pi ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R := hpi.2
  have h0S : ((0 : Int64).toInt : ℝ) / S48R = 0 := by simp
  have hfallback :
      let res : Nat × NativeKernel.VoronoiK2.Iv48Core.Iv48 := (0, ⟨0, NativeKernel.VoronoiK2.Iv48Core.piHi48⟩)
      (res.1 ≠ 0 → 0 < chordSq si sj d ∧ SmoothBranchCond res.1 si sj d) ∧
      (res.1 = 2 → nk48Encloses res.2 (Real.pi - d - geomEtaI si sj d)) ∧
      (res.1 ≠ 2 →
        (0 < chordSq si sj d → nk48Encloses res.2 (geomEtaI si sj d)) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ Real.pi → res.1 = 0 → nk48Encloses res.2 η)) := by
    refine ⟨(fun h => absurd rfl h), (fun h => by cases h), fun _ => ⟨fun _ => ?_, fun η hη0 hη1 _ => ?_⟩⟩
    · exact nk48_encloses_of_contains ⟨by change ((0 : Int64).toInt : ℝ) / S48R ≤ _; rw [h0S]; exact Real.arccos_nonneg _,
        by change _ ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R; exact (Real.arccos_le_pi _).trans hpi2⟩
    · exact nk48_encloses_of_contains ⟨by change ((0 : Int64).toInt : ℝ) / S48R ≤ _; rw [h0S]; exact hη0,
        by change _ ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R; exact hη1.trans hpi2⟩
  have hbr1 : ∀ {q : NativeKernel.VoronoiK2.Iv48Core.Iv48},
      (0 : Int64) < r2.lo → (0 : Int64) < dxi.lo →
      NativeKernel.VoronoiK2.Iv48Core.Iv48.div dyi dxi = some q →
      let res : Nat × NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
        (1, NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan q) 0
          NativeKernel.VoronoiK2.Iv48Core.piHi48)
      (res.1 ≠ 0 → 0 < chordSq si sj d ∧ SmoothBranchCond res.1 si sj d) ∧
      (res.1 = 2 → nk48Encloses res.2 (Real.pi - d - geomEtaI si sj d)) ∧
      (res.1 ≠ 2 →
        (0 < chordSq si sj d → nk48Encloses res.2 (geomEtaI si sj d)) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ Real.pi → res.1 = 0 → nk48Encloses res.2 η)) := by
    intro q _ hdxip hq
    have hdiv := nk48_div hdyi hdxi hq
    have hdx_pos : 0 < dxI si sj d := by
      have hv : dxi.isValid = true := by
        unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.div at hq
        cases hv' : dxi.isValid
        · simp only [hv', Bool.and_false, Bool.not_false, ↓reduceIte] at hq; cases hq
        · rfl
      have hlo := (nk48_le_of_valid hdxi hv).1
      have h0lt : (0 : ℝ) < (dxi.lo.toInt : ℝ) / S48R :=
        div_pos (by exact_mod_cast Int64.lt_iff_toInt_lt.mp hdxip) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
      linarith
    have hr2_pos : 0 < chordSq si sj d := by
      have hsq := dxI_sq_add_dyI_sq si sj d; nlinarith
    have heq := geomEtaI_eq_atan_branch1 hsj hd0 hd1 hdx_pos
    refine ⟨(fun _ => ⟨hr2_pos, Or.inl ⟨rfl, hdx_pos⟩⟩), (fun h => by cases h),
      fun _ => ⟨fun _ => ?_, (fun _ _ _ h => by cases h)⟩⟩
    rw [heq]
    exact nk48_clamp (nk48_atan (nk48_encloses_of_mem hdiv.1))
      (by rw [← heq, h0S]; exact Real.arccos_nonneg _)
      (by rw [← heq]; exact (Real.arccos_le_pi _).trans hpi.2)
  have hbr2 : ∀ {q : NativeKernel.VoronoiK2.Iv48Core.Iv48},
      (0 : Int64) < r2.lo → (0 : Int64) < dxj.lo →
      NativeKernel.VoronoiK2.Iv48Core.Iv48.div dyj dxj = some q →
      let res : Nat × NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
        (2, NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan q) 0
          NativeKernel.VoronoiK2.Iv48Core.piHi48)
      (res.1 ≠ 0 → 0 < chordSq si sj d ∧ SmoothBranchCond res.1 si sj d) ∧
      (res.1 = 2 → nk48Encloses res.2 (Real.pi - d - geomEtaI si sj d)) ∧
      (res.1 ≠ 2 →
        (0 < chordSq si sj d → nk48Encloses res.2 (geomEtaI si sj d)) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ Real.pi → res.1 = 0 → nk48Encloses res.2 η)) := by
    intro q _ hdxjp hq
    have hdiv := nk48_div hdyj hdxj hq
    have hdx_pos : 0 < dxJ si sj d := by
      have hv : dxj.isValid = true := by
        unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.div at hq
        cases hv' : dxj.isValid
        · simp only [hv', Bool.and_false, Bool.not_false, ↓reduceIte] at hq; cases hq
        · rfl
      have hlo := (nk48_le_of_valid hdxj hv).1
      have h0lt : (0 : ℝ) < (dxj.lo.toInt : ℝ) / S48R :=
        div_pos (by exact_mod_cast Int64.lt_iff_toInt_lt.mp hdxjp) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
      linarith
    have hr2_pos : 0 < chordSq si sj d := by
      have hsq := dxJ_sq_add_dyJ_sq si sj d; nlinarith
    have heq := geomEtaI_eq_atan_branch2 hsi hsj hd0 hd1 hdx_pos
    refine ⟨(fun _ => ⟨hr2_pos, Or.inr (Or.inl ⟨rfl, hdx_pos⟩)⟩), (fun _ => ?_), (fun h => absurd rfl h)⟩
    have hsub : Real.pi - d - geomEtaI si sj d = Real.arctan (dyJ si d / dxJ si sj d) := by linarith
    rw [hsub]
    have hnn : 0 ≤ dyJ si d / dxJ si sj d :=
      div_nonneg (mul_nonneg hsi (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)) hdx_pos.le
    exact nk48_clamp (nk48_atan (nk48_encloses_of_mem hdiv.1))
      (by rw [h0S]; simpa [Real.arctan_zero] using Real.arctan_mono hnn)
      ((le_of_lt (Real.arctan_lt_pi_div_two _)).trans (by linarith [Real.pi_pos, hpi2]))
  have hbr3 : ∀ {q : NativeKernel.VoronoiK2.Iv48Core.Iv48},
      (0 : Int64) < r2.lo → (0 : Int64) < dyi.lo →
      NativeKernel.VoronoiK2.Iv48Core.Iv48.div dxi dyi = some q →
      let res : Nat × NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
        (3, NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.halfPi
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan q)) 0 NativeKernel.VoronoiK2.Iv48Core.piHi48)
      (res.1 ≠ 0 → 0 < chordSq si sj d ∧ SmoothBranchCond res.1 si sj d) ∧
      (res.1 = 2 → nk48Encloses res.2 (Real.pi - d - geomEtaI si sj d)) ∧
      (res.1 ≠ 2 →
        (0 < chordSq si sj d → nk48Encloses res.2 (geomEtaI si sj d)) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ Real.pi → res.1 = 0 → nk48Encloses res.2 η)) := by
    intro q _ hdyip hq
    have hdiv := nk48_div hdxi hdyi hq
    have hdy_pos : 0 < dyI sj d := by
      have hv : dyi.isValid = true := by
        unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.div at hq
        cases hv' : dyi.isValid
        · simp only [hv', Bool.and_false, Bool.not_false, ↓reduceIte] at hq; cases hq
        · rfl
      have hlo := (nk48_le_of_valid hdyi hv).1
      have h0lt : (0 : ℝ) < (dyi.lo.toInt : ℝ) / S48R :=
        div_pos (by exact_mod_cast Int64.lt_iff_toInt_lt.mp hdyip) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
      linarith
    have hr2_pos : 0 < chordSq si sj d := by
      have hsq := dxI_sq_add_dyI_sq si sj d; nlinarith
    have heq := geomEtaI_eq_atan_branch3 (si := si) hdy_pos
    refine ⟨(fun _ => ⟨hr2_pos, Or.inr (Or.inr ⟨rfl, hdy_pos⟩)⟩), (fun h => by cases h),
      fun _ => ⟨fun _ => ?_, (fun _ _ _ h => by cases h)⟩⟩
    rw [heq]
    exact nk48_clamp (nk48_sub nk48_halfPi (nk48_atan (nk48_encloses_of_mem hdiv.1)))
      (by rw [← heq, h0S]; exact Real.arccos_nonneg _)
      (by rw [← heq]; exact (Real.arccos_le_pi _).trans hpi.2)
  dsimp only
  unfold NativeKernel.VoronoiK2.Iv48Core.evalEtaBranch48
  by_cases hr : (0 : Int64) < r2.lo
  · simp only [hr, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hA : ((0 : Int64) < dyi.lo && dxi.absMaxU ≤ dyi.lo.toUInt64) = true
    · simp only [hA, ↓reduceIte]
      cases hq : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dxi dyi with
      | some q => exact hbr3 hr (of_decide_eq_true (Bool.and_eq_true_iff.mp hA).1) hq
      | none =>
        dsimp only
        by_cases h1 : (0 : Int64) < dxi.lo
        · simp only [h1, ↓reduceIte]
          cases hq1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dyi dxi with
          | some q => exact hbr1 hr h1 hq1
          | none => exact hfallback
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (0 : Int64) < dxj.lo
          · simp only [h2, ↓reduceIte]
            cases hq2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dyj dxj with
            | some q => exact hbr2 hr h2 hq2
            | none => exact hfallback
          · simp only [h2, ↓reduceIte]; simpa only [eq_self] using hfallback
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte]
      by_cases hB : (0 : Int64) < dxi.lo
      · simp only [hB, ↓reduceIte]
        cases hq : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dyi dxi with
        | some q => exact hbr1 hr hB hq
        | none =>
          dsimp only
          by_cases h3 : (0 : Int64) < dyi.lo
          · simp only [h3, ↓reduceIte]
            cases hq3 : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dxi dyi with
            | some q => exact hbr3 hr h3 hq3
            | none => exact hfallback
          · simp only [h3, ↓reduceIte]
            by_cases h2 : (0 : Int64) < dxj.lo
            · simp only [h2, ↓reduceIte]
              cases hq2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dyj dxj with
              | some q => exact hbr2 hr h2 hq2
              | none => exact hfallback
            · simp only [h2, ↓reduceIte]; simpa only [eq_self] using hfallback
      · simp only [hB, ↓reduceIte]
        by_cases hC : (0 : Int64) < dxj.lo
        · simp only [hC, ↓reduceIte]
          cases hq : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dyj dxj with
          | some q => exact hbr2 hr hC hq
          | none =>
            dsimp only
            by_cases h3 : (0 : Int64) < dyi.lo
            · simp only [h3, ↓reduceIte]
              cases hq3 : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dxi dyi with
              | some q => exact hbr3 hr h3 hq3
              | none => exact hfallback
            · simp only [h3, ↓reduceIte]; simpa only [eq_self] using hfallback
        · simp only [hC, ↓reduceIte]
          by_cases hD : (0 : Int64) < dyi.lo
          · simp only [hD, ↓reduceIte]
            cases hq : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dxi dyi with
            | some q => exact hbr3 hr hD hq
            | none => exact hfallback
          · simp only [hD, ↓reduceIte]; simpa only [eq_self] using hfallback
  · simp only [hr, decide_false, Bool.not_false, ↓reduceIte]; simpa only [eq_self] using hfallback


/-! ## Section 2: Direct `S64` Boundary Transport (`BoundaryIv` ↔ `FastBoundaryIv`) -/

def trSBetaPt (pt : NativeKernel.VoronoiK2.SBetaPt) : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.SBetaPt :=
  ⟨trFIv pt.sx, trFIv pt.cx, trFIv pt.s, trFIv pt.beta⟩

def trSBetaIv (b : NativeKernel.VoronoiK2.SBetaIv) : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.SBetaIvFast :=
  ⟨trFIv b.s, trFIv b.beta, trFIv b.dsdx, trFIv b.dbdx⟩

def trScaleConsts (sc : NativeKernel.VoronoiK2.ScaleConsts) : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ScaleConsts :=
  ⟨trFIv sc.qIv, trFIv sc.q2p1, trFIv sc.twoQ, trFIv sc.alphaIv, trFIv sc.dMaxIv, trFIv sc.sMaxIv, sc.dGrid⟩

def trBoundaryIv (p : NativeKernel.VoronoiK2.BoundaryIv) : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FastBoundaryIv :=
  { Q := trFIv p.Q, Q2p1 := trFIv p.Q2p1, twoQ := trFIv p.twoQ, alpha := trFIv p.alpha
    dMax := trFIv p.dMax, sMax := trFIv p.sMax
    L := trFIv p.L, pi := trFIv p.pi, pj := trFIv p.pj
    lx := trFIv p.lx, le := trFIv p.le
    p1i := trFIv p.p1i, p1j := trFIv p.p1j
    p2i := trFIv p.p2i, p2j := trFIv p.p2j
    wi := trFIv p.wi, wj := trFIv p.wj
    enforceLo := p.enforceLo, cutMult := p.cutMult, lMaxSq := trFIv p.lMaxSq
    negPiPi := trFIv p.negPiPi, negPjPi := trFIv p.negPjPi, negMinPPi := trFIv p.negMinPPi
    pMin := trFIv p.pMin, dpJI := trFIv p.dpJI, dpIJ := trFIv p.dpIJ
    cutTermLo := p.cutTermLo, cutTermHi := p.cutTermHi, dMaxGrid := p.dMaxGrid
    isN30Q := p.isN30Q, symPhi := p.symPhi }

theorem nk_mkScaleConsts_eq (qNum qDen : Int) :
    Option.map trScaleConsts
      (let qIv := NativeKernel.VoronoiK2.FixedIv.ofFrac qNum qDen
       let q2 := NativeKernel.VoronoiK2.FixedIv.sq qIv
       let q2p1 := NativeKernel.VoronoiK2.FixedIv.add q2 NativeKernel.VoronoiK2.FixedIv.one
       let twoQ := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 qIv
       match NativeKernel.VoronoiK2.FixedIv.inv qIv,
             NativeKernel.VoronoiK2.FixedIv.sqrt (NativeKernel.VoronoiK2.FixedIv.sub q2 NativeKernel.VoronoiK2.FixedIv.one) with
       | some invQ, some sMaxIv =>
         match NativeKernel.VoronoiK2.FixedIv.asin invQ, NativeKernel.VoronoiK2.FixedIv.acos invQ with
         | some alphaIv, some dMaxIv =>
           let rem := dMaxIv.hi % 1024
           let dGrid := if rem == 0 then dMaxIv.hi else dMaxIv.hi + (1024 - rem)
           if dGrid ≤ NativeKernel.VoronoiK2.piLo then
             some ⟨qIv, q2p1, twoQ, alphaIv, dMaxIv, sMaxIv, dGrid⟩
           else none
         | _, _ => none
       | _, _ => none) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mkScaleConsts qNum qDen := by
  dsimp only
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mkScaleConsts
  dsimp only
  have hsq : trFIv (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.ofFrac qNum qDen)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.ofFrac qNum qDen) := by
    rw [trFIv_sq, trFIv_ofFrac]
  have hinv := trFIv_inv (NativeKernel.VoronoiK2.FixedIv.ofFrac qNum qDen)
  rw [trFIv_ofFrac] at hinv
  have hsqrt := trFIv_sqrt (NativeKernel.VoronoiK2.FixedIv.sub
    (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.ofFrac qNum qDen))
    NativeKernel.VoronoiK2.FixedIv.one)
  rw [trFIv_sub, hsq, trFIv_one] at hsqrt
  cases hi1 : NativeKernel.VoronoiK2.FixedIv.inv (NativeKernel.VoronoiK2.FixedIv.ofFrac qNum qDen) with
  | none => rw [hi1] at hinv; simp [← hinv]
  | some invQ =>
    rw [hi1] at hinv; dsimp only [Option.map] at hinv; rw [← hinv]
    cases hs1 : NativeKernel.VoronoiK2.FixedIv.sqrt (NativeKernel.VoronoiK2.FixedIv.sub
        (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.ofFrac qNum qDen))
        NativeKernel.VoronoiK2.FixedIv.one) with
    | none => rw [hs1] at hsqrt; simp [← hsqrt]
    | some sMaxIv =>
      rw [hs1] at hsqrt; dsimp only [Option.map] at hsqrt; rw [← hsqrt]; dsimp only
      have ha := trFIv_asin invQ
      have hd := trFIv_acos invQ
      cases ha1 : NativeKernel.VoronoiK2.FixedIv.asin invQ with
      | none => rw [ha1] at ha; dsimp only [Option.map] at ha; rw [← ha]; rfl
      | some alphaIv =>
        rw [ha1] at ha; dsimp only [Option.map] at ha; rw [← ha]
        cases hd1 : NativeKernel.VoronoiK2.FixedIv.acos invQ with
        | none => rw [hd1] at hd; dsimp only [Option.map] at hd; rw [← hd]; rfl
        | some dMaxIv =>
          rw [hd1] at hd; dsimp only [Option.map] at hd; rw [← hd]
          dsimp only; rw [nk_piLo_eq, trFIv_hi]
          by_cases hle : (if dMaxIv.hi % 1024 == 0 then dMaxIv.hi else dMaxIv.hi + (1024 - dMaxIv.hi % 1024)) ≤ piLo
          · simp only [hle, ↓reduceIte, Option.map, trScaleConsts, trFIv_add, hsq, trFIv_one,
              trFIv_scaleInt, trFIv_ofFrac]
          · simp only [hle, ↓reduceIte, Option.map]

theorem nk_n30ScaleConsts_eq :
    Option.map trScaleConsts NativeKernel.VoronoiK2.n30ScaleConsts = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30ScaleConsts := by
  unfold NativeKernel.VoronoiK2.n30ScaleConsts DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30ScaleConsts
  exact nk_mkScaleConsts_eq 1000000000 218039432

theorem nk_boundarySpec_toIv_eq (sp : BoundarySpec) :
    Option.map trBoundaryIv (toNKBoundarySpec sp).toIv = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv sp := by
  unfold NativeKernel.VoronoiK2.BoundarySpec.toIv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv
  dsimp only [toNKBoundarySpec]
  have hsc : Option.map trScaleConsts
      (if (sp.qNum == 1000000000 && sp.qDen == 218039432) = true then NativeKernel.VoronoiK2.n30ScaleConsts
       else
         let qIv := NativeKernel.VoronoiK2.FixedIv.ofFrac sp.qNum sp.qDen
         let q2 := NativeKernel.VoronoiK2.FixedIv.sq qIv
         let q2p1 := NativeKernel.VoronoiK2.FixedIv.add q2 NativeKernel.VoronoiK2.FixedIv.one
         let twoQ := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 qIv
         match NativeKernel.VoronoiK2.FixedIv.inv qIv,
               NativeKernel.VoronoiK2.FixedIv.sqrt (NativeKernel.VoronoiK2.FixedIv.sub q2 NativeKernel.VoronoiK2.FixedIv.one) with
         | some invQ, some sMaxIv =>
           match NativeKernel.VoronoiK2.FixedIv.asin invQ, NativeKernel.VoronoiK2.FixedIv.acos invQ with
           | some alphaIv, some dMaxIv =>
             let rem := dMaxIv.hi % 1024
             let dGrid := if rem == 0 then dMaxIv.hi else dMaxIv.hi + (1024 - rem)
             if dGrid ≤ NativeKernel.VoronoiK2.piLo then
               some ⟨qIv, q2p1, twoQ, alphaIv, dMaxIv, sMaxIv, dGrid⟩
             else none
           | _, _ => none
         | _, _ => none) =
      (if (sp.qNum == 1000000000 && sp.qDen == 218039432) = true then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30ScaleConsts
       else DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mkScaleConsts sp.qNum sp.qDen) := by
    by_cases hn : sp.qNum = 1000000000 ∧ sp.qDen = 218039432
    · simp only [hn.1, hn.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, nk_n30ScaleConsts_eq]
    · have hnb : (sp.qNum == 1000000000 && sp.qDen == 218039432) = false := by
        cases h1 : sp.qNum == 1000000000 <;> cases h2 : sp.qDen == 218039432 <;> simp_all
      simp only [hnb, Bool.false_eq_true, ↓reduceIte]
      exact nk_mkScaleConsts_eq sp.qNum sp.qDen
  by_cases h1 : sp.qDen ≤ 0
  · simp [h1]
  · by_cases h2 : sp.qNum ≤ sp.qDen
    · simp [h1, h2]
    · simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hbind : ∀ (o : Option NativeKernel.VoronoiK2.ScaleConsts)
          (f : NativeKernel.VoronoiK2.ScaleConsts → NativeKernel.VoronoiK2.BoundaryIv)
          (g : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ScaleConsts → DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FastBoundaryIv),
          (∀ sc, trBoundaryIv (f sc) = g (trScaleConsts sc)) →
          Option.map trBoundaryIv (match o with | none => none | some sc => some (f sc)) =
            (match Option.map trScaleConsts o with | none => none | some sc => some (g sc)) := by
        intro o f g hfg; cases o with
        | none => rfl
        | some sc => dsimp only [Option.map]; rw [hfg]
      dsimp only [Option.map]
      have hbind' := hbind
        (if (sp.qNum == 1000000000 && sp.qDen == 218039432) = true then NativeKernel.VoronoiK2.n30ScaleConsts
         else
           let qIv := NativeKernel.VoronoiK2.FixedIv.ofFrac sp.qNum sp.qDen
           let q2 := NativeKernel.VoronoiK2.FixedIv.sq qIv
           let q2p1 := NativeKernel.VoronoiK2.FixedIv.add q2 NativeKernel.VoronoiK2.FixedIv.one
           let twoQ := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 qIv
           match NativeKernel.VoronoiK2.FixedIv.inv qIv,
                 NativeKernel.VoronoiK2.FixedIv.sqrt (NativeKernel.VoronoiK2.FixedIv.sub q2 NativeKernel.VoronoiK2.FixedIv.one) with
           | some invQ, some sMaxIv =>
             match NativeKernel.VoronoiK2.FixedIv.asin invQ, NativeKernel.VoronoiK2.FixedIv.acos invQ with
             | some alphaIv, some dMaxIv =>
               let rem := dMaxIv.hi % 1024
               let dGrid := if rem == 0 then dMaxIv.hi else dMaxIv.hi + (1024 - rem)
               if dGrid ≤ NativeKernel.VoronoiK2.piLo then
                 some ⟨qIv, q2p1, twoQ, alphaIv, dMaxIv, sMaxIv, dGrid⟩
               else none
             | _, _ => none
           | _, _ => none)
        (fun sc => ⟨sc.qIv, sc.q2p1, sc.twoQ, sc.alphaIv, sc.dMaxIv, sc.sMaxIv,
          NativeKernel.VoronoiK2.FixedIv.ofRat sp.L, NativeKernel.VoronoiK2.FixedIv.ofRat sp.pi,
          NativeKernel.VoronoiK2.FixedIv.ofRat sp.pj, NativeKernel.VoronoiK2.FixedIv.ofRat sp.lx,
          NativeKernel.VoronoiK2.FixedIv.ofRat sp.le, NativeKernel.VoronoiK2.FixedIv.ofRat sp.p1i,
          NativeKernel.VoronoiK2.FixedIv.ofRat sp.p1j, NativeKernel.VoronoiK2.FixedIv.ofRat sp.p2i,
          NativeKernel.VoronoiK2.FixedIv.ofRat sp.p2j, NativeKernel.VoronoiK2.FixedIv.ofRat sp.wi,
          NativeKernel.VoronoiK2.FixedIv.ofRat sp.wj, sp.enforceLo, sp.cutMult,
          NativeKernel.VoronoiK2.FixedIv.ofRat sp.lMaxSq,
          NativeKernel.VoronoiK2.FixedIv.mulRatPi (NativeKernel.VoronoiK2.ratNeg sp.pi),
          NativeKernel.VoronoiK2.FixedIv.mulRatPi (NativeKernel.VoronoiK2.ratNeg sp.pj),
          NativeKernel.VoronoiK2.FixedIv.mulRatPi (NativeKernel.VoronoiK2.ratNeg (NativeKernel.VoronoiK2.ratMin sp.pi sp.pj)),
          NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK2.ratMin sp.pi sp.pj),
          NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.ofRat sp.pj) (NativeKernel.VoronoiK2.FixedIv.ofRat sp.pi),
          NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.ofRat sp.pi) (NativeKernel.VoronoiK2.FixedIv.ofRat sp.pj),
          Int.ofNat sp.cutMult * sc.alphaIv.lo, Int.ofNat sp.cutMult * sc.alphaIv.hi, sc.dGrid,
          sp.qNum == 1000000000 && sp.qDen == 218039432, sp.p1i == sp.p1j && sp.p2i == sp.p2j⟩)
        (fun sc => ⟨sc.qIv, sc.q2p1, sc.twoQ, sc.alphaIv, sc.dMaxIv, sc.sMaxIv,
          FixedIv.ofRat sp.L, FixedIv.ofRat sp.pi, FixedIv.ofRat sp.pj, FixedIv.ofRat sp.lx,
          FixedIv.ofRat sp.le, FixedIv.ofRat sp.p1i, FixedIv.ofRat sp.p1j,
          FixedIv.ofRat sp.p2i, FixedIv.ofRat sp.p2j, FixedIv.ofRat sp.wi, FixedIv.ofRat sp.wj,
          sp.enforceLo, sp.cutMult, FixedIv.ofRat sp.lMaxSq,
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratNeg sp.pi),
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratNeg sp.pj),
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratNeg (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratMin sp.pi sp.pj)),
          FixedIv.ofRat (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratMin sp.pi sp.pj),
          FixedIv.sub (FixedIv.ofRat sp.pj) (FixedIv.ofRat sp.pi),
          FixedIv.sub (FixedIv.ofRat sp.pi) (FixedIv.ofRat sp.pj),
          Int.ofNat sp.cutMult * sc.alphaIv.lo, Int.ofNat sp.cutMult * sc.alphaIv.hi, sc.dGrid,
          sp.qNum == 1000000000 && sp.qDen == 218039432, sp.p1i == sp.p1j && sp.p2i == sp.p2j⟩)
        (fun sc => by
          dsimp only [trBoundaryIv, trScaleConsts]
          simp only [trFIv_ofRat, trFIv_mulRatPi, trFIv_sub, trFIv_lo, trFIv_hi, nk_ratNeg_eq, nk_ratMin_eq])
      dsimp only [Option.map] at hbind' hsc
      rw [hsc] at hbind'
      exact hbind'

theorem nk_ordered_clampNonneg {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.clampNonneg a).lo ≤
      (NativeKernel.VoronoiK2.FixedIv.clampNonneg a).hi := by
  unfold NativeKernel.VoronoiK2.FixedIv.clampNonneg; dsimp only; omega

theorem nk_ordered_sqrt {a r : NativeKernel.VoronoiK2.FixedIv}
    (h : NativeKernel.VoronoiK2.FixedIv.sqrt a = some r) : r.lo ≤ r.hi := by
  have hs := trFIv_sqrt a; rw [h] at hs; dsimp only [Option.map] at hs
  unfold FixedIv.sqrt at hs
  by_cases hbad : (decide ((trFIv a).lo < 0) || decide ((trFIv a).hi < (trFIv a).lo)) = true
  · simp [hbad] at hs
  · rw [ite_eq_right hbad] at hs; dsimp only at hs
    split_ifs at hs with hok
    · simp only [Option.some.injEq] at hs
      have hlo : 0 ≤ (trFIv a).lo := by by_contra hc; exact hbad (by simp [lt_of_not_ge hc])
      have hord : (trFIv a).lo ≤ (trFIv a).hi := by by_contra hc; exact hbad (by simp [lt_of_not_ge hc])
      have hlo_le : ((trFIv a).lo.toNat * S.toNat) ≤ ((trFIv a).hi.toNat * S.toNat) :=
        Nat.mul_le_mul_right _ (by omega)
      have hnat_sqrt : Nat.sqrt ((trFIv a).lo.toNat * S.toNat) ≤
          Nat.sqrt ((trFIv a).hi.toNat * S.toNat) := Nat.sqrt_le_sqrt hlo_le
      have hhi_ge : Nat.sqrt ((trFIv a).hi.toNat * S.toNat) ≤
          FixedIv.sqrtHiAux ((trFIv a).hi.toNat * S.toNat) := by
        unfold FixedIv.sqrtHiAux; dsimp only; split_ifs <;> omega
      have hlo_r : r.lo = (trFIv r).lo := rfl
      have hhi_r : r.hi = (trFIv r).hi := rfl
      rw [hlo_r, hhi_r, hs]; dsimp only; omega

theorem nk_ordered_div {a b r : NativeKernel.VoronoiK2.FixedIv}
    (ha : a.lo ≤ a.hi) (h : NativeKernel.VoronoiK2.FixedIv.div a b = some r) : r.lo ≤ r.hi := by
  have hd := trFIv_div_of_ordered (b := b) ha
  rw [h] at hd; dsimp only [Option.map] at hd
  unfold FixedIv.div at hd
  cases hi : FixedIv.inv (trFIv b) with
  | none => simp [hi] at hd
  | some bi =>
    simp only [hi, Option.some.injEq] at hd
    have hord := ordered_mul (a := trFIv a) (by exact ha) (inv_ordered hi)
    rw [← hd] at hord; exact hord

theorem nk_evalSBetaPtRaw_eq (qIv q2p1 twoQ alphaIv : NativeKernel.VoronoiK2.FixedIv) (x : Int) :
    Option.map trSBetaPt (NativeKernel.VoronoiK2.evalSBetaPtRaw qIv q2p1 twoQ alphaIv x) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalSBetaPtRaw (trFIv qIv) (trFIv q2p1) (trFIv twoQ) (trFIv alphaIv) x := by
  unfold NativeKernel.VoronoiK2.evalSBetaPtRaw DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalSBetaPtRaw
  by_cases h0 : (x == 0) = true
  · simp only [h0, ↓reduceIte, Option.map, trSBetaPt, trFIv_zero, trFIv_one, trFIv_sub]
  · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
    have hsc := trFIv_sinCosPtFast x
    rcases hs1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast x with ⟨sx, cx⟩
    rw [hs1] at hsc; dsimp only at hsc
    rw [← hsc]; dsimp only
    have hsx_ord : sx.lo ≤ sx.hi := by
      have := (nk_ordered_sinCosPtFast x).1; rw [hs1] at this; exact this
    set s2 := NativeKernel.VoronoiK2.FixedIv.clampNonneg
      (NativeKernel.VoronoiK2.FixedIv.sub q2p1 (NativeKernel.VoronoiK2.FixedIv.mul twoQ cx))
    have hs2_eq : trFIv s2 = FixedIv.clampNonneg
        (FixedIv.sub (trFIv q2p1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv twoQ) (trFIv cx))) := by
      simp only [s2, trFIv_clampNonneg, trFIv_sub, trFIv_mul]
    have hsq := trFIv_sqrt s2; rw [hs2_eq] at hsq
    cases hsq1 : NativeKernel.VoronoiK2.FixedIv.sqrt s2 with
    | none => rw [hsq1] at hsq; simp [← hsq]
    | some sIv =>
      rw [hsq1] at hsq; dsimp only [Option.map] at hsq; rw [← hsq]
      have hdiv := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.sub qIv cx) hsx_ord
      rw [trFIv_sub] at hdiv
      cases hd1 : NativeKernel.VoronoiK2.FixedIv.div sx (NativeKernel.VoronoiK2.FixedIv.sub qIv cx) with
      | none => rw [hd1] at hdiv; simp [← hdiv]
      | some ratio =>
        rw [hd1] at hdiv; dsimp only [Option.map] at hdiv; rw [← hdiv]
        simp only [Option.map, trSBetaPt, trFIv_clamp, trFIv_atan, trFIv_hi]

theorem nk_buildTrigTabAux_in_unit (rem : Nat) :
    ∀ (k : Nat) (acc : Array (NativeKernel.VoronoiK2.FixedIv × NativeKernel.VoronoiK2.FixedIv)),
      (∀ j (hj : j < acc.size), -S ≤ acc[j].1.lo ∧ acc[j].1.hi ≤ S ∧ -S ≤ acc[j].2.lo ∧ acc[j].2.hi ≤ S) →
      ∀ j (hj : j < (NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux rem k acc).size),
        -S ≤ (NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux rem k acc)[j].1.lo ∧
        (NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux rem k acc)[j].1.hi ≤ S ∧
        -S ≤ (NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux rem k acc)[j].2.lo ∧
        (NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux rem k acc)[j].2.hi ≤ S := by
  have hraw_s : ∀ z : Int,
      -S ≤ (NativeKernel.VoronoiK2.FixedIv.sinPtRaw z).lo ∧
      (NativeKernel.VoronoiK2.FixedIv.sinPtRaw z).hi ≤ S := fun z => by
    unfold NativeKernel.VoronoiK2.FixedIv.sinPtRaw; rw [nk_S_eq]
    split_ifs
    · exact ⟨le_max_left _ _, min_le_left _ _⟩
    · dsimp only; exact ⟨le_rfl, le_rfl⟩
  have hraw_c : ∀ z : Int,
      -S ≤ (NativeKernel.VoronoiK2.FixedIv.cosPtRaw z).lo ∧
      (NativeKernel.VoronoiK2.FixedIv.cosPtRaw z).hi ≤ S := fun z => by
    unfold NativeKernel.VoronoiK2.FixedIv.cosPtRaw; rw [nk_S_eq]
    split_ifs
    · exact ⟨le_max_left _ _, min_le_left _ _⟩
    · dsimp only; exact ⟨le_rfl, le_rfl⟩
  induction rem with
  | zero => intro _ _ h; exact h
  | succ r ih =>
    intro k acc h j hj
    unfold NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux at hj ⊢
    refine ih (k + 1) _ (fun m hm => ?_) j hj
    rw [Array.size_push] at hm
    by_cases hlt : m < acc.size
    · rw [Array.getElem_push_lt hlt]; exact h m hlt
    · have : m = acc.size := by omega
      subst this; rw [Array.getElem_push_eq]
      exact ⟨(hraw_s _).1, (hraw_s _).2, (hraw_c _).1, (hraw_c _).2⟩

theorem nk_trigTab_in_unit :
    ∀ j (hj : j < NativeKernel.VoronoiK2.FixedIv.trigTab.size),
      -S ≤ NativeKernel.VoronoiK2.FixedIv.trigTab[j].1.lo ∧
      NativeKernel.VoronoiK2.FixedIv.trigTab[j].1.hi ≤ S ∧
      -S ≤ NativeKernel.VoronoiK2.FixedIv.trigTab[j].2.lo ∧
      NativeKernel.VoronoiK2.FixedIv.trigTab[j].2.hi ≤ S := by
  -- Use `rw` on `trigTab.eq_def` with `generalize` so kernel never unfolds `514` steps.
  rw [NativeKernel.VoronoiK2.FixedIv.trigTab.eq_def]
  generalize (514 : Nat) = N
  exact nk_buildTrigTabAux_in_unit N 0 _ (fun _ h => by simp at h)

theorem nk_sinPtRaw_in_unit (z : Int) :
    -S ≤ (NativeKernel.VoronoiK2.FixedIv.sinPtRaw z).lo ∧
    (NativeKernel.VoronoiK2.FixedIv.sinPtRaw z).hi ≤ S := by
  have h : -S ≤ (FixedIv.sinPtRaw z).lo ∧ (FixedIv.sinPtRaw z).hi ≤ S := by
    unfold FixedIv.sinPtRaw; split_ifs <;> simp
  rw [← trFIv_sinPtRaw z] at h; exact h

theorem nk_cosPtRaw_in_unit (z : Int) :
    -S ≤ (NativeKernel.VoronoiK2.FixedIv.cosPtRaw z).lo ∧
    (NativeKernel.VoronoiK2.FixedIv.cosPtRaw z).hi ≤ S := by
  have h : -S ≤ (FixedIv.cosPtRaw z).lo ∧ (FixedIv.cosPtRaw z).hi ≤ S := by
    unfold FixedIv.cosPtRaw; split_ifs <;> simp
  rw [← trFIv_cosPtRaw z] at h; exact h

theorem nk_sinCosPtFast_in_unit (r : Int) :
    -S ≤ (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).1.lo ∧
    (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).1.hi ≤ S ∧
    -S ≤ (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).2.lo ∧
    (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).2.hi ≤ S := by
  have hraw : ∀ z : Int,
      -S ≤ (NativeKernel.VoronoiK2.FixedIv.sinPtRaw z).lo ∧
      (NativeKernel.VoronoiK2.FixedIv.sinPtRaw z).hi ≤ S ∧
      -S ≤ (NativeKernel.VoronoiK2.FixedIv.cosPtRaw z).lo ∧
      (NativeKernel.VoronoiK2.FixedIv.cosPtRaw z).hi ≤ S :=
    fun z => ⟨(nk_sinPtRaw_in_unit z).1, (nk_sinPtRaw_in_unit z).2,
              (nk_cosPtRaw_in_unit z).1, (nk_cosPtRaw_in_unit z).2⟩
  have hposT : ∀ (t1 : Array (NativeKernel.VoronoiK2.FixedIv × NativeKernel.VoronoiK2.FixedIv)),
      (∀ j (hj : j < t1.size), -S ≤ t1[j].1.lo ∧ t1[j].1.hi ≤ S ∧ -S ≤ t1[j].2.lo ∧ t1[j].2.hi ≤ S) →
      ∀ z : Int,
        -S ≤ (nkSinCosPtFastPosT t1 z).1.lo ∧ (nkSinCosPtFastPosT t1 z).1.hi ≤ S ∧
        -S ≤ (nkSinCosPtFastPosT t1 z).2.lo ∧ (nkSinCosPtFastPosT t1 z).2.hi ≤ S := by
    intro t1 ht z
    unfold nkSinCosPtFastPosT
    dsimp only []
    split
    · rename_i hk
      cases h0 : (z - Int.ofNat _ * NativeKernel.VoronoiK2.FixedIv.trigStep == 0)
      · rw [ite_bfalse]
        cases hb : (-NativeKernel.VoronoiK2.FixedIv.trigStep ≤ _ && _ ≤ NativeKernel.VoronoiK2.FixedIv.trigStep)
        · rw [ite_bfalse]; exact hraw z
        · rw [ite_btrue]; rw [nk_S_eq]
          exact ⟨le_max_left _ _, min_le_left _ _, le_max_left _ _, min_le_left _ _⟩
      · rw [ite_btrue]; exact ht _ hk
    · exact hraw z
  have hpos : ∀ z : Int,
      -S ≤ (NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos z).1.lo ∧
      (NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos z).1.hi ≤ S ∧
      -S ≤ (NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos z).2.lo ∧
      (NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos z).2.hi ≤ S := fun z => by
    rw [nkSinCosPtFastPos_eq_T]; exact hposT _ nk_trigTab_in_unit z
  rw [NativeKernel.VoronoiK2.FixedIv.sinCosPtFast.eq_def]
  cases hc1 : (0 ≤ r && r ≤ 2 * NativeKernel.VoronoiK2.piHi)
  · rw [ite_bfalse]
    cases hc2 : (-2 * NativeKernel.VoronoiK2.piHi ≤ r && r < 0)
    · rw [ite_bfalse]; exact hraw r
    · rw [ite_btrue]
      have hp := hpos (-r)
      rcases hpr : NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos (-r) with ⟨sp1, cp1⟩
      rw [hpr] at hp; dsimp only at hp ⊢
      exact ⟨by show -S ≤ -sp1.hi; omega, by show -sp1.lo ≤ S; omega, hp.2.2.1, hp.2.2.2⟩
  · rw [ite_btrue]; exact hpos r

theorem nk_ordered_of_contains {a : NativeKernel.VoronoiK2.FixedIv} {x : ℝ}
    (h : (trFIv a).Contains x) : a.lo ≤ a.hi := by
  have := (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h.1.trans h.2)
  exact_mod_cast this

theorem nk_evalSBetaPtRaw_isSome_n30 {qIv q2p1 twoQ alphaIv : NativeKernel.VoronoiK2.FixedIv}
    (hq : qIv.lo ≤ qIv.hi) (hq2 : q2p1.lo ≤ q2p1.hi) (h2q : twoQ.lo ≤ twoQ.hi)
    (hqLo : S < qIv.lo) (x : Int) :
    ∃ pt, NativeKernel.VoronoiK2.evalSBetaPtRaw qIv q2p1 twoQ alphaIv x = some pt := by
  unfold NativeKernel.VoronoiK2.evalSBetaPtRaw
  by_cases h0 : (x == 0) = true
  · rw [ite_eq_left h0]; exact ⟨_, rfl⟩
  · rw [ite_eq_right h0]
    have hscB := nk_sinCosPtFast_in_unit x
    have hscO := nk_ordered_sinCosPtFast x
    rcases hs1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast x with ⟨sx, cx⟩
    rw [hs1] at hscB hscO; dsimp only at hscB hscO ⊢
    set s2 := NativeKernel.VoronoiK2.FixedIv.clampNonneg
      (NativeKernel.VoronoiK2.FixedIv.sub q2p1 (NativeKernel.VoronoiK2.FixedIv.mul twoQ cx))
    have hs2_ord : s2.lo ≤ s2.hi :=
      nk_ordered_clampNonneg (nk_ordered_sub hq2 (nk_ordered_mul h2q hscO.2))
    have hs2_nn : 0 ≤ s2.lo := by unfold s2 NativeKernel.VoronoiK2.FixedIv.clampNonneg; dsimp only; omega
    have hden_pos : 0 < (NativeKernel.VoronoiK2.FixedIv.sub qIv cx).lo := by
      unfold NativeKernel.VoronoiK2.FixedIv.sub; dsimp only; omega
    have hden_ord : (NativeKernel.VoronoiK2.FixedIv.sub qIv cx).lo ≤
        (NativeKernel.VoronoiK2.FixedIv.sub qIv cx).hi := nk_ordered_sub hq hscO.2
    have hsqrt_isSome : ∀ (a : NativeKernel.VoronoiK2.FixedIv), 0 ≤ a.lo → a.lo ≤ a.hi →
        ∃ sIv, NativeKernel.VoronoiK2.FixedIv.sqrt a = some sIv := by
      intro a hnn hord
      unfold NativeKernel.VoronoiK2.FixedIv.sqrt
      have hc : (decide (a.lo < 0) || decide (a.hi < a.lo)) = false := by
        simp only [decide_eq_false (not_lt.mpr hnn), decide_eq_false (not_lt.mpr hord), Bool.or_self]
      rw [hc, ite_bfalse]; dsimp only
      have hl : Nat.sqrt (a.lo.toNat <<< 64) * Nat.sqrt (a.lo.toNat <<< 64) ≤ a.lo.toNat <<< 64 :=
        Nat.sqrt_le _
      have hh : a.hi.toNat <<< 64 ≤
          NativeKernel.VoronoiK2.FixedIv.sqrtHiAux (a.hi.toNat <<< 64) *
          NativeKernel.VoronoiK2.FixedIv.sqrtHiAux (a.hi.toNat <<< 64) := by
        unfold NativeKernel.VoronoiK2.FixedIv.sqrtHiAux; dsimp only
        split_ifs with h
        · exact (Nat.lt_succ_sqrt (a.hi.toNat <<< 64)).le
        · exact Nat.le_of_not_lt h
      have hok : (decide (Nat.sqrt (a.lo.toNat <<< 64) * Nat.sqrt (a.lo.toNat <<< 64) ≤ a.lo.toNat <<< 64) &&
          decide (a.hi.toNat <<< 64 ≤
            NativeKernel.VoronoiK2.FixedIv.sqrtHiAux (a.hi.toNat <<< 64) *
            NativeKernel.VoronoiK2.FixedIv.sqrtHiAux (a.hi.toNat <<< 64))) = true := by
        simp only [decide_eq_true hl, decide_eq_true hh, Bool.and_self]
      rw [hok, ite_btrue]; exact ⟨_, rfl⟩
    obtain ⟨sIv, hsq_eq⟩ := hsqrt_isSome s2 hs2_nn hs2_ord
    have hdiv_isSome : ∀ (a b : NativeKernel.VoronoiK2.FixedIv), 0 < b.lo → b.lo ≤ b.hi →
        ∃ ratio, NativeKernel.VoronoiK2.FixedIv.div a b = some ratio := by
      intro a b hpos hord
      have hinv : ∃ bi, NativeKernel.VoronoiK2.FixedIv.inv b = some bi := by
        unfold NativeKernel.VoronoiK2.FixedIv.inv
        have hc : (decide (0 < b.lo) && decide (b.lo ≤ b.hi)) = true := by
          simp only [decide_eq_true hpos, decide_eq_true hord, Bool.and_self]
        rw [hc, ite_btrue]; exact ⟨_, rfl⟩
      obtain ⟨bi, hbi⟩ := hinv
      unfold NativeKernel.VoronoiK2.FixedIv.div
      rw [hbi]; exact ⟨_, rfl⟩
    obtain ⟨ratio, hdiv⟩ := hdiv_isSome sx (NativeKernel.VoronoiK2.FixedIv.sub qIv cx) hden_pos hden_ord
    rw [hsq_eq]; dsimp only; rw [hdiv]; exact ⟨_, rfl⟩

theorem nk_buildN30SBetaAux_spec (qIv q2p1 twoQ alphaIv : NativeKernel.VoronoiK2.FixedIv) (step : Int) :
    ∀ (rem k : Nat) (acc : Array NativeKernel.VoronoiK2.SBetaPt),
      acc.size = k →
      (∀ j (hj : j < acc.size),
        some acc[j] = NativeKernel.VoronoiK2.evalSBetaPtRaw qIv q2p1 twoQ alphaIv (Int.ofNat j * step) ∨
        NativeKernel.VoronoiK2.evalSBetaPtRaw qIv q2p1 twoQ alphaIv (Int.ofNat j * step) = none) →
      ∀ j (hj : j < (NativeKernel.VoronoiK2.buildN30SBetaAux qIv q2p1 twoQ alphaIv step rem k acc).size),
        some (NativeKernel.VoronoiK2.buildN30SBetaAux qIv q2p1 twoQ alphaIv step rem k acc)[j] =
          NativeKernel.VoronoiK2.evalSBetaPtRaw qIv q2p1 twoQ alphaIv (Int.ofNat j * step) ∨
        NativeKernel.VoronoiK2.evalSBetaPtRaw qIv q2p1 twoQ alphaIv (Int.ofNat j * step) = none
  | 0, _, _, _, hacc, j, hj => hacc j hj
  | rem + 1, k, acc, hsize, hacc, j, hj => by
    unfold NativeKernel.VoronoiK2.buildN30SBetaAux at hj ⊢
    refine nk_buildN30SBetaAux_spec qIv q2p1 twoQ alphaIv step rem (k + 1) _ (by simp [hsize])
      (fun m hm => ?_) j hj
    rw [Array.size_push] at hm
    by_cases hlt : m < acc.size
    · rw [Array.getElem_push_lt hlt]; exact hacc m hlt
    · have hm_eq : m = acc.size := by omega
      subst hm_eq; rw [Array.getElem_push_eq]
      rw [hsize]
      cases hev : NativeKernel.VoronoiK2.evalSBetaPtRaw qIv q2p1 twoQ alphaIv (Int.ofNat k * step) with
      | none => exact Or.inr rfl
      | some v => exact Or.inl rfl

theorem nk_n30ScaleConsts_elim {sc : NativeKernel.VoronoiK2.ScaleConsts}
    (hsc : NativeKernel.VoronoiK2.n30ScaleConsts = some sc) :
    let qIv := NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432
    let q2 := NativeKernel.VoronoiK2.FixedIv.sq qIv
    let q2p1 := NativeKernel.VoronoiK2.FixedIv.add q2 NativeKernel.VoronoiK2.FixedIv.one
    let twoQ := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 qIv
    ∃ invQ alphaIv dMaxIv,
      NativeKernel.VoronoiK2.FixedIv.inv qIv = some invQ ∧
      NativeKernel.VoronoiK2.FixedIv.asin invQ = some alphaIv ∧
      NativeKernel.VoronoiK2.FixedIv.acos invQ = some dMaxIv ∧
      sc.qIv = qIv ∧ sc.q2p1 = q2p1 ∧ sc.twoQ = twoQ ∧
      sc.alphaIv = alphaIv ∧ sc.dMaxIv = dMaxIv := by
  dsimp only
  unfold NativeKernel.VoronoiK2.n30ScaleConsts at hsc
  dsimp only at hsc
  cases hi : NativeKernel.VoronoiK2.FixedIv.inv (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432) with
  | none => rw [hi] at hsc; cases hsc
  | some invQ =>
    rw [hi] at hsc
    cases hs : NativeKernel.VoronoiK2.FixedIv.sqrt
        (NativeKernel.VoronoiK2.FixedIv.sub
          (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432))
          NativeKernel.VoronoiK2.FixedIv.one) with
    | none => rw [hs] at hsc; cases hsc
    | some sMaxIv =>
      rw [hs] at hsc; dsimp only [Option.bind] at hsc
      cases ha : NativeKernel.VoronoiK2.FixedIv.asin invQ with
      | none => rw [ha] at hsc; cases hsc
      | some alphaIv =>
        rw [ha] at hsc
        cases hd : NativeKernel.VoronoiK2.FixedIv.acos invQ with
        | none => rw [hd] at hsc; cases hsc
        | some dMaxIv =>
          rw [hd] at hsc; dsimp only at hsc
          by_cases hle : (if dMaxIv.hi % 1024 == 0 then dMaxIv.hi else dMaxIv.hi + (1024 - dMaxIv.hi % 1024)) ≤ NativeKernel.VoronoiK2.piLo
          · simp only [hle, ↓reduceIte, Option.some.injEq] at hsc
            subst hsc
            exact ⟨invQ, alphaIv, dMaxIv, rfl, ha, hd, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [hle, ↓reduceIte] at hsc; cases hsc

theorem nk_n30SBetaCache_fields {sc : NativeKernel.VoronoiK2.ScaleConsts}
    (hsc : NativeKernel.VoronoiK2.n30ScaleConsts = some sc) :
    let dGrid := let rem := sc.dMaxIv.hi % 256
      if rem == 0 then sc.dMaxIv.hi else sc.dMaxIv.hi + (256 - rem)
    let step := fdivPos dGrid 256
    NativeKernel.VoronoiK2.n30SBetaCache.dGrid = dGrid ∧
    NativeKernel.VoronoiK2.n30SBetaCache.step = step ∧
    NativeKernel.VoronoiK2.n30SBetaCache.pts.size = 257 ∧
    ∀ k (hk : k < NativeKernel.VoronoiK2.n30SBetaCache.pts.size),
      some NativeKernel.VoronoiK2.n30SBetaCache.pts[k] =
        NativeKernel.VoronoiK2.evalSBetaPtRaw sc.qIv sc.q2p1 sc.twoQ sc.alphaIv (Int.ofNat k * step) ∨
      NativeKernel.VoronoiK2.evalSBetaPtRaw sc.qIv sc.q2p1 sc.twoQ sc.alphaIv (Int.ofNat k * step) = none := by
  obtain ⟨invQ, alphaIv, dMaxIv, hi, ha, hd, hq, hq2, h2q, hal, hdm⟩ := nk_n30ScaleConsts_elim hsc
  have hsz : ∀ q1 q2 t1 a1 st rem k (acc : Array NativeKernel.VoronoiK2.SBetaPt),
      (NativeKernel.VoronoiK2.buildN30SBetaAux q1 q2 t1 a1 st rem k acc).size = acc.size + rem := by
    intro q1 q2 t1 a1 st rem; induction rem with
    | zero => intro _ _; simp [NativeKernel.VoronoiK2.buildN30SBetaAux]
    | succ r ih => intro k acc; simp [NativeKernel.VoronoiK2.buildN30SBetaAux, ih]; omega
  rw [NativeKernel.VoronoiK2.n30SBetaCache.eq_def]
  dsimp only
  rw [hi]; dsimp only; rw [ha, hd]; dsimp only
  rw [hq, hq2, h2q, hal, hdm]
  generalize (257 : Nat) = N
  refine ⟨rfl, rfl, by rw [hsz]; simp, ?_⟩
  intro k hk
  exact nk_buildN30SBetaAux_spec _ _ _ _ _ N 0 _ (by simp) (fun _ h => by simp at h) k hk

theorem nk_boundary_sOfX_mono {Q a b : ℝ} (hQ : 1 < Q)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) : sOfX Q a ≤ sOfX Q b := by
  unfold sOfX
  have hcos : Real.cos b ≤ Real.cos a := Real.antitoneOn_cos ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem nk_boundary_sOfX_le_max {Q x : ℝ} (hQ : 1 < Q) (hx0 : 0 ≤ x) (hxdm : x ≤ xMax Q) :
    sOfX Q x ≤ Real.sqrt (Q ^ 2 - 1) := by
  have hQ0 : 0 < Q := by linarith
  have hm := nk_boundary_sOfX_mono hQ hx0 hxdm (Real.arccos_le_pi _)
  have heq : sOfX Q (xMax Q) = Real.sqrt (Q ^ 2 - 1) := by
    unfold sOfX xMax
    rw [Real.cos_arccos (by linarith [div_pos one_pos hQ0]) ((div_le_one hQ0).mpr hQ.le)]
    congr 1; field_simp [hQ0.ne']; ring
  linarith

theorem nk_boundary_betaOfX_mono {Q a b : ℝ} (hQ : 1 < Q)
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
      exact div_nonneg (by linarith [(div_le_iff₀ hQ0).mp hcos_ge]) (sq_nonneg _)
  exact hmono ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

theorem nk_boundary_betaOfX_anti {Q a b : ℝ} (hQ : 1 < Q)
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
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [(le_div_iff₀ hQ0).mp hcos_le]) (sq_nonneg _)
  exact hanti ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

theorem nk_boundary_betaOfX_ge_min {Q a b t : ℝ} (hQ : 1 < Q)
    (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hat : a ≤ t) (htb : t ≤ b) :
    min (betaOfX Q a) (betaOfX Q b) ≤ betaOfX Q t := by
  by_cases ht : t ≤ xMax Q
  · exact le_trans (min_le_left _ _) (nk_boundary_betaOfX_mono hQ ha hat ht)
  · exact le_trans (min_le_right _ _) (nk_boundary_betaOfX_anti hQ (le_of_not_ge ht) htb hb)

theorem min_div_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

theorem max_div_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

theorem bnd_contains_of_eq {iv : FixedIv} {a b : ℝ} (h : iv.Contains a) (hab : a = b) :
    iv.Contains b := hab ▸ h

/-- Direct soundness of `NativeKernel.VoronoiK2.evalSBetaPt` without unfolding
`Oracles.FastSoundness.n30SBetaCache` in `Oracles.FastSoundness`. -/
theorem nk_evalSBetaPt_sound {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {x : Int} {pt : NativeKernel.VoronoiK2.SBetaPt}
    (hx0 : 0 ≤ x) (hx1 : x ≤ piLo) (h : NativeKernel.VoronoiK2.evalSBetaPt p x = some pt) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let t : ℝ := (x : ℝ) / (S : ℝ)
    (trFIv pt.sx).Contains (Real.sin t) ∧ (trFIv pt.cx).Contains (Real.cos t) ∧
    (trFIv pt.s).Contains (sOfX Q t) ∧ (trFIv pt.beta).Contains (betaOfX Q t) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  have hraw_sound : ∀ {pt' : NativeKernel.VoronoiK2.SBetaPt},
      NativeKernel.VoronoiK2.evalSBetaPtRaw p.Q p.Q2p1 p.twoQ p.alpha x = some pt' →
      (trFIv pt'.sx).Contains (Real.sin ((x : ℝ) / (S : ℝ))) ∧
      (trFIv pt'.cx).Contains (Real.cos ((x : ℝ) / (S : ℝ))) ∧
      (trFIv pt'.s).Contains (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((x : ℝ) / (S : ℝ))) ∧
      (trFIv pt'.beta).Contains (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((x : ℝ) / (S : ℝ))) := fun {pt'} hr => by
    have hfk : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalSBetaPtRaw (trFIv p.Q) (trFIv p.Q2p1) (trFIv p.twoQ) (trFIv p.alpha) x =
        some (trSBetaPt pt') := by rw [← nk_evalSBetaPtRaw_eq, hr]; rfl
    exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalSBetaPtRaw_sound hfp.hQ hfp.cQ hfp.cQ2p1 hfp.cTwoQ hfp.cAlpha hx0 hx1 hfk
  unfold NativeKernel.VoronoiK2.evalSBetaPt at h
  by_cases hn30 : p.isN30Q = true
  · have ⟨hqn, hqd⟩ := hfp.n30_eq hn30
    cases hsc : NativeKernel.VoronoiK2.n30ScaleConsts with
    | none =>
      have hsz0 : NativeKernel.VoronoiK2.n30SBetaCache.pts.size = 0 := by
        rw [NativeKernel.VoronoiK2.n30SBetaCache.eq_def]; dsimp only
        generalize hi : NativeKernel.VoronoiK2.FixedIv.inv _ = oi
        cases oi with
        | none => rfl
        | some invQ =>
          dsimp only
          generalize ha : NativeKernel.VoronoiK2.FixedIv.asin invQ = oa
          generalize hd : NativeKernel.VoronoiK2.FixedIv.acos invQ = od
          cases oa with
          | none => rfl
          | some alphaIv =>
            cases od with
            | none => rfl
            | some dMaxIv =>
              exfalso
              unfold NativeKernel.VoronoiK2.n30ScaleConsts at hsc; dsimp only at hsc; rw [hi] at hsc
              cases hs : NativeKernel.VoronoiK2.FixedIv.sqrt
                  (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432))
                    NativeKernel.VoronoiK2.FixedIv.one) with
              | none =>
                have hq_ok : (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432).lo ≤
                    (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432).hi := by
                  rw [← trFIv_lo, ← trFIv_hi, trFIv_ofFrac]; unfold FixedIv.ofFrac
                  rw [ite_eq_left (by norm_num : (0 : Int) < 218039432)]
                  exact Int.le_of_mul_le_mul_right
                    ((FixedIv.fdivPos_mul_le _ 218039432 (by norm_num)).trans (FixedIv.le_cdivPos_mul _ 218039432 (by norm_num)))
                    (by norm_num)
                have hsq2_lo : 1 ≤ (NativeKernel.VoronoiK2.FixedIv.sub
                    (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432))
                    NativeKernel.VoronoiK2.FixedIv.one).lo := by
                  rw [← trFIv_lo, trFIv_sub, trFIv_sq, trFIv_ofFrac, trFIv_one]
                  have hS_pos : 0 < S := FixedIv.S_pos
                  have hqlo : 2 * S ≤ (FixedIv.ofFrac 1000000000 218039432).lo := by
                    unfold FixedIv.ofFrac; rw [ite_eq_left (by norm_num : (0 : Int) < 218039432)]
                    exact (Int.le_ediv_iff_mul_le (by norm_num)).mpr (by linarith)
                  have hsq_ge : 4 * S ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.ofFrac 1000000000 218039432)).lo := by
                    have hlo2 : 4 * S * S ≤ (FixedIv.ofFrac 1000000000 218039432).lo * (FixedIv.ofFrac 1000000000 218039432).lo := by nlinarith
                    have hd := (Int.le_ediv_iff_mul_le hS_pos).mpr hlo2
                    have hnn : 0 ≤ (FixedIv.ofFrac 1000000000 218039432).lo := by linarith
                    have hpos_lo : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.ofFrac 1000000000 218039432)).lo =
                        fdivPos ((FixedIv.ofFrac 1000000000 218039432).lo * (FixedIv.ofFrac 1000000000 218039432).lo) S := by
                      unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast; rw [ite_eq_left hnn]; dsimp only
                      exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fdivS_eq_fdivPos _
                    rw [hpos_lo]; exact hd
                  change 1 ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.ofFrac 1000000000 218039432)).lo - S
                  omega
                have hsq2_ord := nk_ordered_sub (nk_ordered_sq hq_ok) (show NativeKernel.VoronoiK2.FixedIv.one.lo ≤ NativeKernel.VoronoiK2.FixedIv.one.hi from le_rfl)
                set a := NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.ofFrac 1000000000 218039432))
                    NativeKernel.VoronoiK2.FixedIv.one
                unfold NativeKernel.VoronoiK2.FixedIv.sqrt at hs
                have hlo_nn : 0 ≤ a.lo := le_trans (by norm_num) hsq2_lo
                have hc : (decide (a.lo < 0) || decide (a.hi < a.lo)) = false := by
                  rw [decide_eq_false (not_lt.mpr hlo_nn), decide_eq_false (not_lt.mpr hsq2_ord)]; rfl
                rw [hc, ite_bfalse] at hs; dsimp only at hs
                have hl := Nat.sqrt_le (a.lo.toNat <<< 64)
                have hh : a.hi.toNat <<< 64 ≤ NativeKernel.VoronoiK2.FixedIv.sqrtHiAux (a.hi.toNat <<< 64) *
                    NativeKernel.VoronoiK2.FixedIv.sqrtHiAux (a.hi.toNat <<< 64) := by
                  unfold NativeKernel.VoronoiK2.FixedIv.sqrtHiAux; dsimp only
                  split_ifs with hlt <;> [exact (Nat.lt_succ_sqrt _).le; exact Nat.le_of_not_lt hlt]
                have hok : (decide (Nat.sqrt (a.lo.toNat <<< 64) * Nat.sqrt (a.lo.toNat <<< 64) ≤ a.lo.toNat <<< 64) &&
                    decide (a.hi.toNat <<< 64 ≤ NativeKernel.VoronoiK2.FixedIv.sqrtHiAux (a.hi.toNat <<< 64) *
                      NativeKernel.VoronoiK2.FixedIv.sqrtHiAux (a.hi.toNat <<< 64))) = true := by
                  simp only [decide_eq_true hl, decide_eq_true hh, Bool.and_self]
                rw [hok, ite_btrue] at hs; cases hs
              | some sMaxIv =>
                rw [hs] at hsc; dsimp only [Option.bind] at hsc; rw [ha, hd] at hsc; dsimp only at hsc
                unfold NativeKernel.VoronoiK2.BoundarySpec.toIv at hp_src; dsimp only [toNKBoundarySpec] at hp_src
                simp only [hqn, hqd] at hp_src
                rw [show NativeKernel.VoronoiK2.n30ScaleConsts = none from by
                  unfold NativeKernel.VoronoiK2.n30ScaleConsts; dsimp only; rw [hi, hs]; dsimp only; rw [ha, hd]; exact hsc] at hp_src
                cases hp_src
      by_cases hcond : (p.isN30Q && decide (0 ≤ x) && decide (x ≤ NativeKernel.VoronoiK2.n30SBetaCache.dGrid) &&
          (x % NativeKernel.VoronoiK2.n30SBetaCache.step == 0)) = true
      · rw [hcond, ite_btrue] at h
        have hnk : ¬((NativeKernel.VoronoiK2.fdivPos x NativeKernel.VoronoiK2.n30SBetaCache.step).toNat <
            NativeKernel.VoronoiK2.n30SBetaCache.pts.size) := by rw [hsz0]; exact Nat.not_lt_zero _
        simp only [hnk, ↓reduceDIte] at h; exact hraw_sound h
      · rw [Bool.eq_false_iff.mpr hcond, ite_bfalse] at h; exact hraw_sound h
    | some sc =>
      obtain ⟨_, _, _, _, _, _, hq_sc, _, _, _, _⟩ := nk_n30ScaleConsts_elim hsc
      have hsc_fields : p.Q = sc.qIv ∧ p.Q2p1 = sc.q2p1 ∧ p.twoQ = sc.twoQ ∧ p.alpha = sc.alphaIv ∧ p.dMax = sc.dMaxIv := by
        unfold NativeKernel.VoronoiK2.BoundarySpec.toIv at hp_src; dsimp only [toNKBoundarySpec] at hp_src
        simp only [hqn, hqd, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hp_src; rw [hsc] at hp_src
        have hbad : (decide ((218039432 : Int) ≤ 0) || decide ((1000000000 : Int) ≤ 218039432)) = false := by decide
        rw [hbad, ite_bfalse] at hp_src
        dsimp only at hp_src; cases hp_src; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hqLo : S < sc.qIv.lo := by
        rw [hq_sc, ← trFIv_lo, trFIv_ofFrac]; unfold FixedIv.ofFrac
        rw [ite_eq_left (by norm_num : (0 : Int) < 218039432)]
        have hS_pos : 0 < S := FixedIv.S_pos
        have h2 : 2 * S ≤ fdivPos (1000000000 * S) 218039432 := (Int.le_ediv_iff_mul_le (by norm_num)).mpr (by linarith)
        dsimp only; omega
      obtain ⟨_, hst_n, _, hpts_n⟩ := nk_n30SBetaCache_fields hsc
      have hstep_pos : 0 < NativeKernel.VoronoiK2.n30SBetaCache.step := by
        rw [hst_n]
        have hdm_ge : 1 < xMax ((1000000000 : ℝ) / 218039432) := by
          unfold xMax
          have hcos : Real.cos 1 > 1 / ((1000000000 : ℝ) / 218039432) := by
            have := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cos_ge_one_sub_half_sq 1; norm_num at this ⊢; linarith
          have hlt := Real.arccos_lt_arccos (by norm_num) hcos (by linarith [Real.cos_le_one 1])
          rwa [Real.arccos_cos (by norm_num) (by linarith [Real.two_le_pi])] at hlt
        have hcDMax : (trFIv sc.dMaxIv).Contains (xMax ((1000000000 : ℝ) / 218039432)) := by
          have := hfp.cDMax
          have hQeq : ((sp.qNum : ℝ) / (sp.qDen : ℝ)) = (1000000000 : ℝ) / 218039432 := by rw [hqn, hqd]; norm_num
          rw [hQeq] at this; exact (congrArg trFIv hsc_fields.2.2.2.2) ▸ this
        have hdhi_gt : 256 ≤ sc.dMaxIv.hi := by
          have h2 : 1 * (S : ℝ) < (sc.dMaxIv.hi : ℝ) := (lt_div_iff₀ FixedIv.S_pos_real).mp (lt_of_lt_of_le hdm_ge hcDMax.2)
          rw [one_mul] at h2
          have h3 : S < sc.dMaxIv.hi := by exact_mod_cast h2
          have hS : 256 ≤ S := by decide
          omega
        have hmod_nn : 0 ≤ sc.dMaxIv.hi % 256 := Int.emod_nonneg _ (by norm_num)
        have hmod_lt : sc.dMaxIv.hi % 256 < 256 := Int.emod_lt_of_pos _ (by norm_num)
        have hgd_ge : 256 ≤ (let rem := sc.dMaxIv.hi % 256; if rem == 0 then sc.dMaxIv.hi else sc.dMaxIv.hi + (256 - rem)) := by
          dsimp only; split_ifs <;> omega
        exact (Int.le_ediv_iff_mul_le (by norm_num : (0 : Int) < 256)).mpr (by linarith)
      by_cases hcond : (p.isN30Q && decide (0 ≤ x) && decide (x ≤ NativeKernel.VoronoiK2.n30SBetaCache.dGrid) &&
          (x % NativeKernel.VoronoiK2.n30SBetaCache.step == 0)) = true
      · rw [hcond, ite_btrue] at h
        set step := NativeKernel.VoronoiK2.n30SBetaCache.step
        set k := (NativeKernel.VoronoiK2.fdivPos x step).toNat
        by_cases hk : k < NativeKernel.VoronoiK2.n30SBetaCache.pts.size
        · simp only [hk, ↓reduceDIte, Option.some.injEq] at h
          have hmod0 : x % step = 0 := by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.2
          have hq_nn : 0 ≤ NativeKernel.VoronoiK2.fdivPos x step := by rw [nk_fdivPos_eq]; exact Int.ediv_nonneg hx0 hstep_pos.le
          have hkx : Int.ofNat k * step = x := by
            rw [show Int.ofNat k = NativeKernel.VoronoiK2.fdivPos x step from Int.toNat_of_nonneg hq_nn, nk_fdivPos_eq]
            exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod0)
          have hqO_sc : sc.qIv.lo ≤ sc.qIv.hi := hsc_fields.1 ▸ nk_ordered_of_contains hfp.cQ
          have hq2O_sc : sc.q2p1.lo ≤ sc.q2p1.hi := hsc_fields.2.1 ▸ nk_ordered_of_contains hfp.cQ2p1
          have h2qO_sc : sc.twoQ.lo ≤ sc.twoQ.hi := hsc_fields.2.2.1 ▸ nk_ordered_of_contains hfp.cTwoQ
          obtain ⟨_, hpt_ex⟩ := nk_evalSBetaPtRaw_isSome_n30 hqO_sc hq2O_sc h2qO_sc hqLo (alphaIv := sc.alphaIv) x
          have h1 := hpts_n k hk
          rw [show Int.ofNat k * (let rem := sc.dMaxIv.hi % 256; fdivPos (if rem == 0 then sc.dMaxIv.hi else sc.dMaxIv.hi + (256 - rem)) 256) = x from by
            rw [← hst_n]; exact hkx] at h1
          have heq := h1.resolve_right (by rw [hpt_ex]; simp)
          rw [h, ← hsc_fields.1, ← hsc_fields.2.1, ← hsc_fields.2.2.1, ← hsc_fields.2.2.2.1] at heq
          exact hraw_sound heq.symm
        · simp only [hk, ↓reduceDIte] at h; exact hraw_sound h
      · rw [Bool.eq_false_iff.mpr hcond, ite_bfalse] at h; exact hraw_sound h
  · rw [Bool.eq_false_iff.mpr hn30] at h; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    exact hraw_sound h

theorem nk_evalSBetaIv_sound {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p)
    {xIv : NativeKernel.VoronoiK2.FixedIv} {bi : NativeKernel.VoronoiK2.SBetaIv}
    (he : NativeKernel.VoronoiK2.evalSBetaIv p xIv = some bi) {x : ℝ} (hx : (trFIv xIv).Contains x) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    0 ≤ x ∧ x ≤ Real.pi ∧
    (trFIv bi.s).Contains (sOfX Q x) ∧ (trFIv bi.beta).Contains (betaOfX Q x) ∧
    (trFIv bi.dsdx).Contains (Q * Real.sin x / sOfX Q x) ∧
    (trFIv bi.dbdx).Contains ((Q * Real.cos x - 1) / sOfX Q x ^ 2) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  unfold NativeKernel.VoronoiK2.evalSBetaIv at he
  by_cases hbad : (xIv.hi < xIv.lo || xIv.lo < 0 || piLo < xIv.hi) = true
  · rw [show (decide (xIv.hi < xIv.lo) || decide (xIv.lo < 0) || decide (NativeKernel.VoronoiK2.piLo < xIv.hi)) = true from hbad] at he
    simp only [↓reduceIte] at he; cases he
  · rw [show (decide (xIv.hi < xIv.lo) || decide (xIv.lo < 0) || decide (NativeKernel.VoronoiK2.piLo < xIv.hi)) = false from Bool.eq_false_iff.mpr hbad] at he
    simp only [Bool.false_eq_true, ↓reduceIte] at he
    have hord : xIv.lo ≤ xIv.hi := by by_contra h; exact hbad (by simp [lt_of_not_ge h])
    have hlo0 : 0 ≤ xIv.lo := by by_contra h; exact hbad (by simp [lt_of_not_ge h])
    have hhipi : xIv.hi ≤ piLo := by by_contra h; exact hbad (by simp [lt_of_not_ge h])
    have ha0 : 0 ≤ (xIv.lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hlo0) FixedIv.S_pos_real.le
    have hbpi : (xIv.hi : ℝ) / (S : ℝ) ≤ Real.pi :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hhipi) FixedIv.S_pos_real.le).trans FixedIv.pi_contains.1
    have hx0 : 0 ≤ x := ha0.trans hx.1
    have hxpi : x ≤ Real.pi := hx.2.trans hbpi
    have hQ_ord := nk_ordered_of_contains hfp.cQ
    by_cases heq : (xIv.lo == xIv.hi) = true
    · rw [heq] at he; simp only [↓reduceIte] at he
      have hlh : xIv.lo = xIv.hi := beq_iff_eq.mp heq
      have hx_eq : x = (xIv.lo : ℝ) / (S : ℝ) := by dsimp only [trFIv] at hx; rw [← hlh] at hx; linarith [hx.1, hx.2]
      cases hpt : NativeKernel.VoronoiK2.evalSBetaPt p xIv.lo with
      | none => rw [hpt] at he; cases he
      | some pt =>
        rw [hpt] at he; dsimp only at he
        have hc := nk_evalSBetaPt_sound hp_src hlo0 (hord.trans hhipi) hpt
        have hd1 := trFIv_div_of_ordered (b := pt.s) (nk_ordered_mul hQ_ord (nk_ordered_of_contains hc.1))
        have hd2 := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.sq pt.s)
          (nk_ordered_sub (nk_ordered_mul hQ_ord (nk_ordered_of_contains hc.2.1))
            (show NativeKernel.VoronoiK2.FixedIv.one.lo ≤ NativeKernel.VoronoiK2.FixedIv.one.hi from le_rfl))
        rw [trFIv_mul] at hd1; rw [trFIv_sub, trFIv_mul, trFIv_one, trFIv_sq] at hd2
        cases hda : NativeKernel.VoronoiK2.FixedIv.div (NativeKernel.VoronoiK2.FixedIv.mul p.Q pt.sx) pt.s with
        | none => rw [hda] at he; cases he
        | some dsdx =>
          cases hdb : NativeKernel.VoronoiK2.FixedIv.div
              (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.mul p.Q pt.cx) NativeKernel.VoronoiK2.FixedIv.one)
              (NativeKernel.VoronoiK2.FixedIv.sq pt.s) with
          | none => rw [hda, hdb] at he; cases he
          | some dbdx =>
            rw [hda, hdb] at he; simp only [Option.some.injEq] at he; subst he
            rw [hda] at hd1; rw [hdb] at hd2; dsimp only [Option.map] at hd1 hd2
            rw [hx_eq] at hx0 hxpi ⊢
            exact ⟨hx0, hxpi, hc.2.2.1, hc.2.2.2,
              (FixedIv.div_contains hd1.symm (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hfp.cQ hc.1) hc.2.2.1).1,
              (FixedIv.div_contains hd2.symm (FixedIv.sub_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hfp.cQ hc.2.1) FixedIv.one_contains)
                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hc.2.2.1)).1⟩
    · rw [Bool.eq_false_iff.mpr heq] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
      cases hpa : NativeKernel.VoronoiK2.evalSBetaPt p xIv.lo with
      | none => rw [hpa] at he; cases he
      | some pa =>
        cases hpb : NativeKernel.VoronoiK2.evalSBetaPt p xIv.hi with
        | none => rw [hpa, hpb] at he; cases he
        | some pb =>
          rw [hpa, hpb] at he; dsimp only at he
          have hca := nk_evalSBetaPt_sound hp_src hlo0 (hord.trans hhipi) hpa
          have hcb := nk_evalSBetaPt_sound hp_src (hlo0.trans hord) hhipi hpb
          have hsC : (trFIv ⟨pa.s.lo, pb.s.hi⟩).Contains (sOfX Q x) :=
            ⟨hca.2.2.1.1.trans (nk_boundary_sOfX_mono hfp.hQ ha0 hx.1 hxpi),
             (nk_boundary_sOfX_mono hfp.hQ hx0 hx.2 hbpi).trans hcb.2.2.1.2⟩
          have hbetaC : (trFIv ⟨max 0 (min pa.beta.lo pb.beta.lo), min p.alpha.hi (if xIv.hi ≤ p.dMax.lo then pb.beta.hi else p.alpha.hi)⟩).Contains (betaOfX Q x) := by
            constructor
            · dsimp only [trFIv]; rw [Int.cast_max, max_div_of_nonneg FixedIv.S_pos_real.le, Int.cast_zero, zero_div]
              refine max_le (betaOfX_mem_Icc_pi hfp.hQ hx0 hxpi).1 ?_
              rw [Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le]
              exact (min_le_min hca.2.2.2.1 hcb.2.2.2.1).trans (nk_boundary_betaOfX_ge_min hfp.hQ ha0 hbpi hx.1 hx.2)
            · dsimp only [trFIv]; rw [Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le]
              refine le_min ((betaOfX_mem_Icc_pi hfp.hQ hx0 hxpi).2.trans hfp.cAlpha.2) ?_
              split_ifs with hdm
              · have hbdm : (xIv.hi : ℝ) / (S : ℝ) ≤ xMax Q :=
                  (div_le_div_of_nonneg_right (by exact_mod_cast hdm) FixedIv.S_pos_real.le).trans hfp.cDMax.1
                exact (nk_boundary_betaOfX_mono hfp.hQ hx0 hx.2 hbdm).trans hcb.2.2.2.2
              · exact (betaOfX_mem_Icc_pi hfp.hQ hx0 hxpi).2.trans hfp.cAlpha.2
          have hsxC : (trFIv (if xIv.hi ≤ NativeKernel.VoronoiK2.halfPiLo then ⟨pa.sx.lo, pb.sx.hi⟩ else NativeKernel.VoronoiK2.FixedIv.sin xIv)).Contains (Real.sin x) := by
            split_ifs with hhp
            · have hbhp : (xIv.hi : ℝ) / (S : ℝ) ≤ Real.pi / 2 :=
                (div_le_div_of_nonneg_right (by exact_mod_cast (show xIv.hi ≤ FixedIv.halfPi.lo from hhp)) FixedIv.S_pos_real.le).trans FixedIv.halfPi_contains.1
              exact ⟨hca.1.1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (hx.2.trans hbhp) hx.1),
                     (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hbhp hx.2).trans hcb.1.2⟩
            · rw [trFIv_sin]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast_contains hx
          have hcxC : (trFIv ⟨pb.cx.lo, pa.cx.hi⟩).Contains (Real.cos x) :=
            ⟨hcb.2.1.1.trans (Real.antitoneOn_cos ⟨hx0, hxpi⟩ ⟨ha0.trans (hx.1.trans hx.2), hbpi⟩ hx.2),
             (Real.antitoneOn_cos ⟨ha0, hx.1.trans hxpi⟩ ⟨hx0, hxpi⟩ hx.1).trans hca.2.1.2⟩
          have hs2C : (trFIv (NativeKernel.VoronoiK2.FixedIv.clampNonneg (NativeKernel.VoronoiK2.FixedIv.sub p.Q2p1
              (NativeKernel.VoronoiK2.FixedIv.mul p.twoQ ⟨pb.cx.lo, pa.cx.hi⟩)))).Contains (sOfX Q x ^ 2) := by
            rw [trFIv_clampNonneg, trFIv_sub, trFIv_mul, sOfX_sq hfp.hQ]
            exact FixedIv.clampNonneg_contains
              (FixedIv.sub_contains hfp.cQ2p1 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hfp.cTwoQ hcxC)) (sOfX_sq_pos hfp.hQ).le
          have hsr_tr : trFIv (if xIv.hi ≤ NativeKernel.VoronoiK2.halfPiLo then ⟨pa.sx.lo, pb.sx.hi⟩ else NativeKernel.VoronoiK2.FixedIv.sin xIv) =
              (if xIv.hi ≤ NativeKernel.VoronoiK2.halfPiLo then ⟨pa.sx.lo, pb.sx.hi⟩ else DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast (trFIv xIv)) := by
            split_ifs <;> [rfl; exact trFIv_sin xIv]
          have hd1 := trFIv_div_of_ordered (b := ⟨pa.s.lo, pb.s.hi⟩) (nk_ordered_mul hQ_ord (nk_ordered_of_contains hsxC))
          have hd2 := trFIv_div_of_ordered
            (b := NativeKernel.VoronoiK2.FixedIv.clampNonneg (NativeKernel.VoronoiK2.FixedIv.sub p.Q2p1
              (NativeKernel.VoronoiK2.FixedIv.mul p.twoQ ⟨pb.cx.lo, pa.cx.hi⟩)))
            (nk_ordered_sub (nk_ordered_mul hQ_ord (nk_ordered_of_contains hcxC)) (show NativeKernel.VoronoiK2.FixedIv.one.lo ≤ NativeKernel.VoronoiK2.FixedIv.one.hi from le_rfl))
          cases hda : NativeKernel.VoronoiK2.FixedIv.div
              (NativeKernel.VoronoiK2.FixedIv.mul p.Q (if xIv.hi ≤ NativeKernel.VoronoiK2.halfPiLo then ⟨pa.sx.lo, pb.sx.hi⟩ else NativeKernel.VoronoiK2.FixedIv.sin xIv))
              ⟨pa.s.lo, pb.s.hi⟩ with
          | none => rw [hda] at he; cases he
          | some dsdx =>
            cases hdb : NativeKernel.VoronoiK2.FixedIv.div
                (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.mul p.Q ⟨pb.cx.lo, pa.cx.hi⟩) NativeKernel.VoronoiK2.FixedIv.one)
                (NativeKernel.VoronoiK2.FixedIv.clampNonneg (NativeKernel.VoronoiK2.FixedIv.sub p.Q2p1
                  (NativeKernel.VoronoiK2.FixedIv.mul p.twoQ ⟨pb.cx.lo, pa.cx.hi⟩))) with
            | none => rw [hda, hdb] at he; cases he
            | some dbdx =>
              rw [hda, hdb] at he; simp only [Option.some.injEq] at he; subst he
              rw [hda, trFIv_mul] at hd1; rw [hdb, trFIv_sub, trFIv_mul, trFIv_one] at hd2
              dsimp only [Option.map] at hd1 hd2
              exact ⟨hx0, hxpi, hsC, hbetaC,
                (FixedIv.div_contains hd1.symm (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hfp.cQ hsxC) hsC).1,
                (FixedIv.div_contains hd2.symm (FixedIv.sub_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hfp.cQ hcxC) FixedIv.one_contains) hs2C).1⟩

theorem trFIv_evalBoundaryObjFast {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p)
    (si sj bi bj dIv r2cl ell etaIv : NativeKernel.VoronoiK2.FixedIv)
    (branch : Nat) (useLeInD : Bool) :
    trFIv (NativeKernel.VoronoiK2.evalBoundaryObjFast p si sj bi bj dIv r2cl ell branch etaIv useLeInD) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalBoundaryObjFast (trBoundaryIv p) (trFIv si) (trFIv sj)
        (trFIv bi) (trFIv bj) (trFIv dIv) (trFIv r2cl) (trFIv ell) branch (trFIv etaIv) useLeInD := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  have hleO := nk_ordered_of_contains hfp.cle
  have hp1iO := nk_ordered_of_contains hfp.cp1i
  have hp1jO := nk_ordered_of_contains hfp.cp1j
  have hsq_eq : trFIv (match NativeKernel.VoronoiK2.FixedIv.sqrt (NativeKernel.VoronoiK2.FixedIv.mul si sj) with
      | some v => v | none => NativeKernel.VoronoiK2.FixedIv.zero) =
      (match FixedIv.sqrt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv si) (trFIv sj)) with
      | some v => v | none => FixedIv.zero) := by
    have h := trFIv_sqrt (NativeKernel.VoronoiK2.FixedIv.mul si sj); rw [trFIv_mul] at h
    cases hm : NativeKernel.VoronoiK2.FixedIv.sqrt (NativeKernel.VoronoiK2.FixedIv.mul si sj) with
    | none => rw [hm] at h; dsimp only [Option.map] at h; rw [h.symm]; rfl
    | some v => rw [hm] at h; dsimp only [Option.map] at h; rw [h.symm]
  have hsinc_tr : trFIv ⟨NativeKernel.VoronoiK2.FixedIv.sincLo (NativeKernel.VoronoiK2.cdivPos dIv.hi 2), NativeKernel.VoronoiK2.S⟩ =
      ⟨DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincLo (cdivPos (trFIv dIv).hi 2), S⟩ := by
    dsimp only [trFIv]; rw [nk_sincLo_eq, nk_cdivPos_eq, nk_S_eq]
  have hqr_edge := trFIv_quadRange_of_ordered (aIv := NativeKernel.VoronoiK2.FixedIv.neg p.lx) (xIv := ell) (nk_ordered_neg hleO)
  rw [trFIv_neg, trFIv_neg] at hqr_edge
  have hhp : trFIv (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul si sj) (NativeKernel.VoronoiK2.FixedIv.sincIv dIv)) 2) =
      FixedIv.divPosInt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv si) (trFIv sj)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincIv (trFIv dIv))) 2 := by
    simp only [trFIv_divPosInt, trFIv_mul, trFIv_sincIv]
  unfold NativeKernel.VoronoiK2.evalBoundaryObjFast DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalBoundaryObjFast
  have hpair : ∀ (dc ed : NativeKernel.VoronoiK2.FixedIv) (dc2 ed2 : FixedIv),
      trFIv dc = dc2 → trFIv ed = ed2 →
      trFIv (NativeKernel.VoronoiK2.FixedIv.add
        (NativeKernel.VoronoiK2.FixedIv.add
          (NativeKernel.VoronoiK2.FixedIv.add
            (if branch == 2 then
              NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add
                (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.add p.L p.pi) dc) dIv) p.negPiPi)
                (NativeKernel.VoronoiK2.FixedIv.mul p.dpIJ etaIv)
            else
              NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add
                (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.add p.L p.pj) dc) dIv) p.negPjPi)
                (NativeKernel.VoronoiK2.FixedIv.mul p.dpJI etaIv)) ed)
          (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.quadRange p.p2i p.p1i si)
            (NativeKernel.VoronoiK2.FixedIv.quadRange p.p2j p.p1j sj)))
        (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul p.wi (NativeKernel.VoronoiK2.FixedIv.sub bi p.alpha))
          (NativeKernel.VoronoiK2.FixedIv.mul p.wj (NativeKernel.VoronoiK2.FixedIv.sub bj p.alpha)))) =
      FixedIv.add
        (FixedIv.add
          (FixedIv.add
            (if branch == 2 then
              FixedIv.add (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.sub (FixedIv.add (trBoundaryIv p).L (trBoundaryIv p).pi) dc2) (trFIv dIv)) (trBoundaryIv p).negPiPi)
                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trBoundaryIv p).dpIJ (trFIv etaIv))
            else
              FixedIv.add (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.sub (FixedIv.add (trBoundaryIv p).L (trBoundaryIv p).pj) dc2) (trFIv dIv)) (trBoundaryIv p).negPjPi)
                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trBoundaryIv p).dpJI (trFIv etaIv))) ed2)
          (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadRangeFast (trBoundaryIv p).p2i (trBoundaryIv p).p1i (trFIv si))
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadRangeFast (trBoundaryIv p).p2j (trBoundaryIv p).p1j (trFIv sj))))
        (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trBoundaryIv p).wi (FixedIv.sub (trFIv bi) (trBoundaryIv p).alpha))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trBoundaryIv p).wj (FixedIv.sub (trFIv bj) (trBoundaryIv p).alpha))) := by
    intro dc ed dc2 ed2 hdc hed; subst hdc; subst hed
    rw [trFIv_add, trFIv_add, trFIv_add, trFIv_sub, trFIv_add, trFIv_mul, trFIv_mul, trFIv_sub, trFIv_sub,
        trFIv_quadRange_of_ordered hp1iO, trFIv_quadRange_of_ordered hp1jO]
    by_cases hb2 : (branch == 2) = true <;> simp only [hb2, Bool.false_eq_true, ↓reduceIte, trFIv_add, trFIv_mul, trFIv_sub, trBoundaryIv]
  dsimp only
  have hlo_eq : (NativeKernel.VoronoiK2.FixedIv.add p.le (NativeKernel.VoronoiK2.FixedIv.mul ⟨p.lx.lo, p.lx.lo⟩ ⟨ell.hi, ell.hi⟩)).lo =
      (FixedIv.add (trFIv p.le) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast ⟨(trFIv p.lx).lo, (trFIv p.lx).lo⟩ ⟨(trFIv ell).hi, (trFIv ell).hi⟩)).lo := by
    rw [← trFIv_lo, trFIv_add, trFIv_mul]; rfl
  apply hpair
  · cases useLeInD
    · exact hhp
    · have hcond : (true && decide (0 < (trBoundaryIv p).le.lo)) = decide (0 < p.le.lo) := by
        rw [Bool.true_and]; rfl
      by_cases hpos : 0 < p.le.lo
      · rw [show (true && decide (0 < p.le.lo)) = true from by simp [hpos],
            show (true && decide (0 < (trBoundaryIv p).le.lo)) = true from by rw [hcond]; simp [hpos]]
        simp only [↓reduceIte]
        by_cases hlx : 0 ≤ p.lx.lo
        · rw [ite_eq_left hlx, ite_eq_left (show 0 ≤ (trBoundaryIv p).lx.lo from hlx)]
          dsimp only
          rw [ite_eq_left hpos, ite_eq_left (show 0 < (trBoundaryIv p).le.lo from hpos)]
          simp only [trFIv_add, trFIv_divPosInt, trFIv_mul, hhp, hsinc_tr, trBoundaryIv]
          exact congrArg (fun v => (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv si) (trFIv sj))
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincIv (trFIv dIv)) |>.divPosInt 2).add
            ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.le) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast v
              { lo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincLo (cdivPos (trFIv dIv).hi 2), hi := S })).divPosInt 2)) hsq_eq
        · rw [ite_eq_right hlx, ite_eq_right (show ¬(0 ≤ (trBoundaryIv p).lx.lo) from hlx)]
          dsimp only
          by_cases hpe : 0 < (NativeKernel.VoronoiK2.FixedIv.add p.le (NativeKernel.VoronoiK2.FixedIv.mul ⟨p.lx.lo, p.lx.lo⟩ ⟨ell.hi, ell.hi⟩)).lo
          · rw [ite_eq_left hpe, ite_eq_left (show 0 < (FixedIv.add (trBoundaryIv p).le (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast ⟨(trBoundaryIv p).lx.lo, (trBoundaryIv p).lx.lo⟩ ⟨(trFIv ell).hi, (trFIv ell).hi⟩)).lo from hlo_eq ▸ hpe)]
            simp only [trFIv_add, trFIv_divPosInt, trFIv_mul, hhp, hsinc_tr, trBoundaryIv]
            exact congrArg (fun v => (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv si) (trFIv sj))
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincIv (trFIv dIv)) |>.divPosInt 2).add
              ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast ((trFIv p.le).add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast
                { lo := (trFIv p.lx).lo, hi := (trFIv p.lx).lo } { lo := (trFIv ell).hi, hi := (trFIv ell).hi }))
                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast v { lo := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincLo (cdivPos (trFIv dIv).hi 2), hi := S })).divPosInt 2)) hsq_eq
          · rw [ite_eq_right hpe, ite_eq_right (show ¬(0 < (FixedIv.add (trBoundaryIv p).le (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast ⟨(trBoundaryIv p).lx.lo, (trBoundaryIv p).lx.lo⟩ ⟨(trFIv ell).hi, (trFIv ell).hi⟩)).lo) from hlo_eq ▸ hpe)]
            exact hhp
      · rw [show (true && decide (0 < p.le.lo)) = false from by simp [hpos],
            show (true && decide (0 < (trBoundaryIv p).le.lo)) = false from by rw [hcond]; simp [hpos]]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hhp
  · cases useLeInD
    · exact hqr_edge
    · have hcond : (true && decide (0 < (trBoundaryIv p).le.lo)) = decide (0 < p.le.lo) := by
        rw [Bool.true_and]; rfl
      by_cases hpos : 0 < p.le.lo
      · rw [show (true && decide (0 < p.le.lo)) = true from by simp [hpos],
            show (true && decide (0 < (trBoundaryIv p).le.lo)) = true from by rw [hcond]; simp [hpos]]
        simp only [↓reduceIte]
        by_cases hlx : 0 ≤ p.lx.lo
        · rw [ite_eq_left hlx, ite_eq_left (show 0 ≤ (trBoundaryIv p).lx.lo from hlx)]
          dsimp only
          rw [ite_eq_left hpos, ite_eq_left (show 0 < (trBoundaryIv p).le.lo from hpos)]
          simp only [trFIv_mul, trFIv_neg, trFIv_divPosInt, trBoundaryIv]
        · rw [ite_eq_right hlx, ite_eq_right (show ¬(0 ≤ (trBoundaryIv p).lx.lo) from hlx)]
          dsimp only
          by_cases hpe : 0 < (NativeKernel.VoronoiK2.FixedIv.add p.le (NativeKernel.VoronoiK2.FixedIv.mul ⟨p.lx.lo, p.lx.lo⟩ ⟨ell.hi, ell.hi⟩)).lo
          · rw [ite_eq_left hpe, ite_eq_left (show 0 < (FixedIv.add (trBoundaryIv p).le (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast ⟨(trBoundaryIv p).lx.lo, (trBoundaryIv p).lx.lo⟩ ⟨(trFIv ell).hi, (trFIv ell).hi⟩)).lo from hlo_eq ▸ hpe)]
            exact trFIv_zero
          · rw [ite_eq_right hpe, ite_eq_right (show ¬(0 < (FixedIv.add (trBoundaryIv p).le (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast ⟨(trBoundaryIv p).lx.lo, (trBoundaryIv p).lx.lo⟩ ⟨(trFIv ell).hi, (trFIv ell).hi⟩)).lo) from hlo_eq ▸ hpe)]
            exact hqr_edge
      · rw [show (true && decide (0 < p.le.lo)) = false from by simp [hpos],
            show (true && decide (0 < (trBoundaryIv p).le.lo)) = false from by rw [hcond]; simp [hpos]]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hqr_edge

theorem trFIv_evalBoundaryObjPoint {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p)
    {si sj bi bj dIv sd ell etaIv : NativeKernel.VoronoiK2.FixedIv} (branch : Nat) :
    trFIv (NativeKernel.VoronoiK2.evalBoundaryObjPoint p si sj bi bj dIv sd ell branch etaIv) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalBoundaryObjPoint (trBoundaryIv p) (trFIv si) (trFIv sj)
        (trFIv bi) (trFIv bj) (trFIv dIv) (trFIv sd) (trFIv ell) branch (trFIv etaIv) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  unfold NativeKernel.VoronoiK2.evalBoundaryObjPoint DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalBoundaryObjPoint
  dsimp only
  rw [trFIv_add, trFIv_add, trFIv_add, trFIv_sub, trFIv_sub, trFIv_add, trFIv_divPosInt, trFIv_mul, trFIv_mul,
      trFIv_mul, trFIv_mul, trFIv_sub, trFIv_sub,
      trFIv_quadRange_of_ordered (nk_ordered_neg (nk_ordered_of_contains hfp.cle)),
      trFIv_quadRange_of_ordered (nk_ordered_of_contains hfp.cp1i),
      trFIv_quadRange_of_ordered (nk_ordered_of_contains hfp.cp1j),
      trFIv_neg, trFIv_neg]
  by_cases hb2 : (branch == 2) = true <;> simp only [hb2, Bool.false_eq_true, ↓reduceIte, trFIv_add, trFIv_mul, trBoundaryIv]

theorem trFIv_evalGrad3Iv
    (p : NativeKernel.VoronoiK2.BoundaryIv)
    (bi bj : NativeKernel.VoronoiK2.SBetaIv) (sd cd dxi dxj dyi dyj r2 rIv : NativeKernel.VoronoiK2.FixedIv) :
    Option.map (fun t => (trFIv t.1, trFIv t.2.1, trFIv t.2.2))
      (NativeKernel.VoronoiK2.evalGrad3Iv p bi bj sd cd dxi dxj dyi dyj r2 rIv) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalGrad3Fast (trBoundaryIv p) (trSBetaIv bi) (trSBetaIv bj)
      (trFIv sd) (trFIv cd) (trFIv dxi) (trFIv dxj) (trFIv dyi) (trFIv dyj) (trFIv r2) (trFIv rIv) := by
  have h1 := trFIv_inv r2; have h2 := trFIv_inv rIv
  unfold NativeKernel.VoronoiK2.evalGrad3Iv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalGrad3Fast
  cases hi1 : NativeKernel.VoronoiK2.FixedIv.inv r2 with
  | none => rw [hi1] at h1; dsimp only [Option.map] at h1; rw [h1.symm]; rfl
  | some invR2 =>
    rw [hi1] at h1; dsimp only [Option.map] at h1; rw [h1.symm]
    cases hi2 : NativeKernel.VoronoiK2.FixedIv.inv rIv with
    | none => rw [hi2] at h2; dsimp only [Option.map] at h2; rw [h2.symm]; rfl
    | some invR =>
      rw [hi2] at h2; dsimp only [Option.map] at h2; rw [h2.symm]
      dsimp only [Option.map]
      apply congrArg some
      have hd1 : trFIv (NativeKernel.VoronoiK2.FixedIv.inter (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.neg dyi) invR2) ⟨-invR.hi, 0⟩) =
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.neg (trFIv dyi)) (trFIv invR2)) ⟨-(trFIv invR).hi, 0⟩ := by
        rw [trFIv_inter, trFIv_mul, trFIv_neg]; rfl
      have hd2 : trFIv (NativeKernel.VoronoiK2.FixedIv.inter (NativeKernel.VoronoiK2.FixedIv.mul dyj invR2) ⟨0, invR.hi⟩) =
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv dyj) (trFIv invR2)) ⟨0, (trFIv invR).hi⟩ := by
        rw [trFIv_inter, trFIv_mul]; rfl
      have hsjR : trFIv (NativeKernel.VoronoiK2.FixedIv.mul bj.s invR) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv bj.s) (trFIv invR) := trFIv_mul _ _
      have hd3 : trFIv (NativeKernel.VoronoiK2.FixedIv.inter (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.neg (NativeKernel.VoronoiK2.FixedIv.mul bj.s dxj)) invR2)
            ⟨-(NativeKernel.VoronoiK2.FixedIv.mul bj.s invR).hi, (NativeKernel.VoronoiK2.FixedIv.mul bj.s invR).hi⟩) =
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.neg (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv bj.s) (trFIv dxj))) (trFIv invR2))
            ⟨-(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv bj.s) (trFIv invR)).hi, (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv bj.s) (trFIv invR)).hi⟩ := by
        rw [trFIv_inter, trFIv_mul, trFIv_neg, trFIv_mul, ← hsjR]; rfl
      have hcl1 : trFIv (NativeKernel.VoronoiK2.FixedIv.inter dxi ⟨-rIv.hi, rIv.hi⟩) =
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast (trFIv dxi) ⟨-(trFIv rIv).hi, (trFIv rIv).hi⟩ := by rw [trFIv_inter]; rfl
      have hcl2 : trFIv (NativeKernel.VoronoiK2.FixedIv.inter dxj ⟨-rIv.hi, rIv.hi⟩) =
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast (trFIv dxj) ⟨-(trFIv rIv).hi, (trFIv rIv).hi⟩ := by rw [trFIv_inter]; rfl
      have hxr1 : trFIv (NativeKernel.VoronoiK2.FixedIv.inter (NativeKernel.VoronoiK2.FixedIv.mul dxi invR) ⟨-NativeKernel.VoronoiK2.S, NativeKernel.VoronoiK2.S⟩) =
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv dxi) (trFIv invR)) ⟨-S, S⟩ := by rw [trFIv_inter, trFIv_mul, nk_S_eq]; rfl
      have hxr2 : trFIv (NativeKernel.VoronoiK2.FixedIv.inter (NativeKernel.VoronoiK2.FixedIv.mul dxj invR) ⟨-NativeKernel.VoronoiK2.S, NativeKernel.VoronoiK2.S⟩) =
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv dxj) (trFIv invR)) ⟨-S, S⟩ := by rw [trFIv_inter, trFIv_mul, nk_S_eq]; rfl
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only
        rw [trFIv_add, trFIv_mul, trFIv_mul, trFIv_sub, trFIv_add, trFIv_add, trFIv_add, trFIv_neg,
            trFIv_divPosInt, trFIv_mul, trFIv_mul, trFIv_scaleInt, trFIv_mul, hd1, trFIv_divPosInt,
            trFIv_add, trFIv_mul, trFIv_mul, hcl1, hxr1]; rfl
      · dsimp only
        rw [trFIv_add, trFIv_mul, trFIv_mul, trFIv_sub, trFIv_add, trFIv_sub, trFIv_sub, trFIv_neg,
            trFIv_divPosInt, trFIv_mul, trFIv_mul, trFIv_scaleInt, trFIv_mul, hd2, trFIv_divPosInt,
            trFIv_add, trFIv_mul, trFIv_mul, hcl2, hxr2]; rfl
      · dsimp only
        simp only [trFIv_sub, trFIv_add, trFIv_divPosInt, trFIv_mul, hd3, trBoundaryIv, trSBetaIv]

theorem nk_evalBoundaryAnchorIv_sound {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {branch : Nat} {ax ay : Int}
    {dIv va r2a : NativeKernel.VoronoiK2.FixedIv}
    (hax0 : 0 ≤ ax) (hax1 : ax ≤ piLo) (hay0 : 0 ≤ ay) (hay1 : ay ≤ piLo)
    (he : NativeKernel.VoronoiK2.evalBoundaryAnchorIv p branch ax ay dIv = some (va, r2a))
    {d : ℝ} (hd : (trFIv dIv).Contains d) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let x : ℝ := (ax : ℝ) / (S : ℝ)
    let y : ℝ := (ay : ℝ) / (S : ℝ)
    0 < chordSq (sOfX Q x) (sOfX Q y) d ∧
    (trFIv va).Contains (boundaryObj sp (sOfX Q x) (sOfX Q y) (betaOfX Q x) (betaOfX Q y) d
      (geomEtaI (sOfX Q x) (sOfX Q y) d)) ∧
    (trFIv r2a).Contains (chordSq (sOfX Q x) (sOfX Q y) d) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set x : ℝ := (ax : ℝ) / (S : ℝ)
  set y : ℝ := (ay : ℝ) / (S : ℝ)
  set si := sOfX Q x; set sj := sOfX Q y
  have hsi0 : 0 ≤ si := (sOfX_pos hfp.hQ).le
  have hsj0 : 0 ≤ sj := (sOfX_pos hfp.hQ).le
  have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
  unfold NativeKernel.VoronoiK2.evalBoundaryAnchorIv at he
  cases hpi' : NativeKernel.VoronoiK2.evalSBetaPt p ax with
  | none => rw [hpi'] at he; cases he
  | some pti =>
    cases hpj' : NativeKernel.VoronoiK2.evalSBetaPt p ay with
    | none => rw [hpi', hpj'] at he; cases he
    | some ptj =>
      rw [hpi', hpj'] at he; dsimp only at he
      have hci := nk_evalSBetaPt_sound hp_src hax0 hax1 hpi'
      have hcj := nk_evalSBetaPt_sound hp_src hay0 hay1 hpj'
      have hsd : (trFIv (NativeKernel.VoronoiK2.FixedIv.sin dIv)).Contains (Real.sin d) := by
        rw [trFIv_sin]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast_contains hd
      have hsd2 : (trFIv (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt dIv 2))).Contains (Real.sin (d / 2)) := by
        rw [trFIv_sin, trFIv_divPosInt]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast_contains (by simpa using FixedIv.divPosInt_contains (by norm_num : (0 : Int) < 2) hd)
      have hsd2sq : (trFIv (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt dIv 2)))).Contains (Real.sin (d / 2) ^ 2) := by
        rw [trFIv_sq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hsd2
      have hds : (trFIv (NativeKernel.VoronoiK2.FixedIv.sub pti.s ptj.s)).Contains (si - sj) := by
        rw [trFIv_sub]; exact FixedIv.sub_contains hci.2.2.1 hcj.2.2.1
      set sd := NativeKernel.VoronoiK2.FixedIv.sin dIv
      set sd2sq := NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt dIv 2))
      set ds := NativeKernel.VoronoiK2.FixedIv.sub pti.s ptj.s
      set r2 := NativeKernel.VoronoiK2.FixedIv.clampNonneg (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sq ds)
        (NativeKernel.VoronoiK2.FixedIv.scaleInt 4 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul pti.s ptj.s) sd2sq)))
      have hr2C : (trFIv r2).Contains (chordSq si sj d) := by
        simp only [r2, trFIv_clampNonneg, trFIv_add, trFIv_sq, trFIv_scaleInt, trFIv_mul]
        refine FixedIv.clampNonneg_contains ?_ (by unfold chordSq; positivity)
        have h := FixedIv.add_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hds)
          (FixedIv.scaleInt_contains 4 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hci.2.2.1 hcj.2.2.1) hsd2sq))
        unfold chordSq; simpa only [Int.cast_ofNat, mul_assoc] using h
      cases hsq : NativeKernel.VoronoiK2.FixedIv.sqrt (NativeKernel.VoronoiK2.FixedIv.divPosInt r2 4) with
      | none => rw [hsq] at he; cases he
      | some ell =>
        rw [hsq] at he; dsimp only at he
        have hsq' := trFIv_sqrt (NativeKernel.VoronoiK2.FixedIv.divPosInt r2 4)
        rw [hsq, trFIv_divPosInt] at hsq'; dsimp only [Option.map] at hsq'
        have hellC : (trFIv ell).Contains (halfChord si sj d) := by
          unfold halfChord; exact (FixedIv.sqrt_contains hsq'.symm (by simpa using FixedIv.divPosInt_contains (by norm_num : (0 : Int) < 4) hr2C)).1
        set dxi := NativeKernel.VoronoiK2.FixedIv.add ds (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul ptj.s sd2sq))
        set dxj := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.neg ds) (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul pti.s sd2sq))
        set dyi := NativeKernel.VoronoiK2.FixedIv.mul ptj.s sd
        set dyj := NativeKernel.VoronoiK2.FixedIv.mul pti.s sd
        have hdxiC : (trFIv dxi).Contains (dxI si sj d) := by
          simp only [dxi, trFIv_add, trFIv_scaleInt, trFIv_mul]; unfold dxI
          simpa only [Int.cast_ofNat, mul_assoc] using FixedIv.add_contains hds (FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcj.2.2.1 hsd2sq))
        have hdxjC : (trFIv dxj).Contains (dxJ si sj d) := by
          simp only [dxj, trFIv_add, trFIv_neg, trFIv_scaleInt, trFIv_mul]; unfold dxJ
          exact bnd_contains_of_eq (FixedIv.add_contains (FixedIv.neg_contains hds) (FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hci.2.2.1 hsd2sq))) (by ring)
        have hdyiC : (trFIv dyi).Contains (dyI sj d) := by rw [trFIv_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcj.2.2.1 hsd
        have hdyjC : (trFIv dyj).Contains (dyJ si d) := by rw [trFIv_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hci.2.2.1 hsd
        have hsiO := nk_ordered_of_contains hci.2.2.1
        have hsjO := nk_ordered_of_contains hcj.2.2.1
        have hsdO := nk_ordered_of_contains hsd
        have hsd2sqO := nk_ordered_of_contains hsd2sq
        have hdsO := nk_ordered_sub hsiO hsjO
        have hfinish : ∀ {br : Nat} {etaAng : NativeKernel.VoronoiK2.FixedIv},
            0 < chordSq si sj d →
            (if br = 2 then (trFIv etaAng).Contains (Real.pi - d - geomEtaI si sj d) else (trFIv etaAng).Contains (geomEtaI si sj d)) →
            some (NativeKernel.VoronoiK2.evalBoundaryObjPoint p pti.s ptj.s pti.beta ptj.beta dIv sd ell br etaAng, r2) = some (va, r2a) →
            0 < chordSq si sj d ∧
            (trFIv va).Contains (boundaryObj sp si sj (betaOfX Q x) (betaOfX Q y) d (geomEtaI si sj d)) ∧
            (trFIv r2a).Contains (chordSq si sj d) := by
          intro br etaAng hr2p heta heq
          simp only [Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          refine ⟨hr2p, ?_, hr2C⟩
          rw [trFIv_evalBoundaryObjPoint hp_src br]
          exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalBoundaryObjPoint_sound hfp hsi0 hsj0 hci.2.2.1 hcj.2.2.1 hci.2.2.2 hcj.2.2.2 hd hsd hellC heta
        by_cases h1 : (branch == 1 && decide (0 < dxi.lo)) = true
        · simp only [h1, ↓reduceIte] at he
          have hdxp : 0 < dxI si sj d := (div_pos (by exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2) FixedIv.S_pos_real).trans_le hdxiC.1
          have hr2p : 0 < chordSq si sj d := by have := dxI_sq_add_dyI_sq si sj d; nlinarith
          have hd_eq := trFIv_div_of_ordered (b := dxi) (nk_ordered_mul hsjO hsdO)
          cases hdv : NativeKernel.VoronoiK2.FixedIv.div dyi dxi with
          | none => rw [hdv] at he; cases he
          | some q =>
            rw [hdv] at he hd_eq; dsimp only [Option.map] at he hd_eq
            have hqC := (FixedIv.div_contains hd_eq.symm hdyiC hdxiC).1
            have heta_eq := geomEtaI_eq_atan_branch1 hsj0 hd0 hd1 hdxp
            have hetaC : (trFIv (NativeKernel.VoronoiK2.FixedIv.clamp (NativeKernel.VoronoiK2.FixedIv.atan q) 0 NativeKernel.VoronoiK2.piHi)).Contains (geomEtaI si sj d) := by
              simp only [trFIv_clamp, trFIv_atan, nk_piHi_eq]; rw [heta_eq]
              exact FixedIv.clamp_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.atanFast_contains hqC)
                (by
                  rw [Int.cast_zero, zero_div, show dyI sj d = sj * Real.sin d from rfl, ← Real.arctan_zero]
                  exact Real.arctan_mono (div_nonneg (mul_nonneg hsj0 (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)) hdxp.le))
                ((Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos, hpi]))
            exact hfinish hr2p (by simpa using hetaC) he
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at he
          by_cases h2 : (branch == 2 && decide (0 < dxj.lo)) = true
          · simp only [h2, ↓reduceIte] at he
            have hdxp : 0 < dxJ si sj d := (div_pos (by exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2) FixedIv.S_pos_real).trans_le hdxjC.1
            have hr2p : 0 < chordSq si sj d := by have := dxJ_sq_add_dyJ_sq si sj d; nlinarith
            have hd_eq := trFIv_div_of_ordered (b := dxj) (nk_ordered_mul hsiO hsdO)
            cases hdv : NativeKernel.VoronoiK2.FixedIv.div dyj dxj with
            | none => rw [hdv] at he; cases he
            | some q =>
              rw [hdv] at he hd_eq; dsimp only [Option.map] at he hd_eq
              have hqC := (FixedIv.div_contains hd_eq.symm hdyjC hdxjC).1
              have heta_eq := geomEtaI_eq_atan_branch2 hsi0 hsj0 hd0 hd1 hdxp
              have hetaC : (trFIv (NativeKernel.VoronoiK2.FixedIv.clamp (NativeKernel.VoronoiK2.FixedIv.atan q) 0 NativeKernel.VoronoiK2.piHi)).Contains (Real.pi - d - geomEtaI si sj d) := by
                simp only [trFIv_clamp, trFIv_atan, nk_piHi_eq]
                have hsub : Real.pi - d - geomEtaI si sj d = Real.arctan (dyJ si d / dxJ si sj d) := by linarith
                rw [hsub]
                exact FixedIv.clamp_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.atanFast_contains hqC)
                  (by unfold dyJ; simpa [Real.arctan_zero] using Real.arctan_mono (div_nonneg (mul_nonneg hsi0 (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)) hdxp.le))
                  ((Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos, hpi]))
              exact hfinish hr2p (by simpa using hetaC) he
          · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at he
            by_cases h3 : (branch == 3 && decide (0 < dyi.lo)) = true
            · simp only [h3, ↓reduceIte] at he
              have hdyp : 0 < dyI sj d := (div_pos (by exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp h3).2) FixedIv.S_pos_real).trans_le hdyiC.1
              have hr2p : 0 < chordSq si sj d := by have := dxI_sq_add_dyI_sq si sj d; nlinarith
              have hd_eq := trFIv_div_of_ordered (b := dyi) (nk_ordered_add hdsO (nk_ordered_scaleInt 2 (nk_ordered_mul hsjO hsd2sqO)))
              cases hdv : NativeKernel.VoronoiK2.FixedIv.div dxi dyi with
              | none => rw [hdv] at he; cases he
              | some q =>
                rw [hdv] at he hd_eq; dsimp only [Option.map] at he hd_eq
                have hqC := (FixedIv.div_contains hd_eq.symm hdxiC hdyiC).1
                have heta_eq := geomEtaI_eq_atan_branch3 (si := si) hdyp
                have hetaC : (trFIv (NativeKernel.VoronoiK2.FixedIv.clamp
                    (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.halfPi (NativeKernel.VoronoiK2.FixedIv.atan q))
                    0 NativeKernel.VoronoiK2.piHi)).Contains (geomEtaI si sj d) := by
                  simp only [trFIv_clamp, trFIv_sub, trFIv_halfPi, trFIv_atan, nk_piHi_eq]; rw [heta_eq]
                  exact FixedIv.clamp_contains (FixedIv.sub_contains FixedIv.halfPi_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.atanFast_contains hqC))
                    (by rw [← heta_eq, Int.cast_zero, zero_div]; exact Real.arccos_nonneg _)
                    (by rw [← heta_eq]; exact (Real.arccos_le_pi _).trans hpi)
                exact hfinish hr2p (by simpa using hetaC) he
            · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at he; cases he

theorem nk_diagEtaClampIv_sound {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {bx by_ cl : NativeKernel.VoronoiK2.FixedIv} {sLo zHi : Int}
    (hcl : NativeKernel.VoronoiK2.diagEtaClampIv p bx by_ sLo zHi = some cl)
    {xi xj d : ℝ} (hxi : (trFIv bx).Contains xi) (hxj : (trFIv by_).Contains xj)
    (hd0 : 0 ≤ d) (hdHi : d ≤ (zHi : ℝ) / (S : ℝ))
    (hsLo : (sLo : ℝ) / (S : ℝ) ≤ sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj)
    (henf : sp.enforceLo = true → |betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi -
      betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj| ≤ d)
    (hr2 : 0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) :
    (trFIv cl).Contains (geomEtaI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  unfold NativeKernel.VoronoiK2.diagEtaClampIv at hcl
  by_cases hgate : (p.enforceLo && decide (0 < zHi) && decide (zHi < NativeKernel.VoronoiK2.piLo) && decide (0 < sLo)) = true
  · simp only [hgate, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcl
    simp only [Bool.and_eq_true, decide_eq_true_eq, nk_piLo_eq] at hgate
    rcases hgate with ⟨⟨⟨henfP, hzpos⟩, hzpi⟩, hspos⟩
    have hz_lt_pi : (zHi : ℝ) / (S : ℝ) < Real.pi :=
      lt_of_lt_of_le (div_lt_div_of_pos_right (by exact_mod_cast (of_decide_eq_true hzpi : zHi < piLo)) FixedIv.S_pos_real) FixedIv.pi_contains.1
    cases hbh : NativeKernel.VoronoiK2.evalSBetaIv p (NativeKernel.VoronoiK2.FixedIv.hull bx by_) with
    | none => rw [hbh] at hcl; cases hcl
    | some bh =>
      rw [hbh] at hcl; dsimp only at hcl
      by_cases hdb : 0 < bh.dbdx.lo
      · simp only [hdb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcl
        by_cases hsc : NativeKernel.VoronoiK2.FixedIv.sincLo zHi ≤ 0
        · rw [ite_eq_left hsc] at hcl; cases hcl
        · rw [ite_eq_right hsc] at hcl
          have hscPt := trFIv_sinCosPtFast (NativeKernel.VoronoiK2.cdivPos zHi 2)
          have hscC := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast_contains (cdivPos zHi 2)
          rcases hscEq : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast (NativeKernel.VoronoiK2.cdivPos zHi 2) with ⟨sh, ch⟩
          rw [hscEq] at hcl hscPt
          rw [nk_cdivPos_eq] at hscPt
          dsimp only at hcl hscPt; rw [← hscPt] at hscC
          by_cases hch : 0 < ch.lo
          · simp only [hch, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcl
            have hshO : sh.lo ≤ sh.hi := by
              have := (nk_ordered_sinCosPtFast (NativeKernel.VoronoiK2.cdivPos zHi 2)).1; rw [hscEq] at this; exact this
            have hd1 := trFIv_div_of_ordered (a := NativeKernel.VoronoiK2.FixedIv.point bh.dsdx.hi)
              (b := NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul bh.dbdx
                (NativeKernel.VoronoiK2.FixedIv.point sLo)) (NativeKernel.VoronoiK2.FixedIv.point (NativeKernel.VoronoiK2.FixedIv.sincLo zHi))) le_rfl
            have hd2 := trFIv_div_of_ordered (b := ch) hshO
            cases hk1 : NativeKernel.VoronoiK2.FixedIv.div (NativeKernel.VoronoiK2.FixedIv.point bh.dsdx.hi)
                (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul bh.dbdx
                  (NativeKernel.VoronoiK2.FixedIv.point sLo)) (NativeKernel.VoronoiK2.FixedIv.point (NativeKernel.VoronoiK2.FixedIv.sincLo zHi))) with
            | none => rw [hk1] at hcl; cases hcl
            | some k1 =>
              cases hk2 : NativeKernel.VoronoiK2.FixedIv.div sh ch with
              | none => rw [hk1, hk2] at hcl; cases hcl
              | some k2 =>
                rw [hk1, hk2] at hcl; simp only [Option.some.injEq] at hcl; subst hcl
                rw [hk1] at hd1; rw [hk2] at hd2; dsimp only [Option.map] at hd1 hd2
                rw [trFIv_point, trFIv_mul, trFIv_mul, trFIv_point, trFIv_point, nk_sincLo_eq] at hd1
                set hLo : ℝ := ((FixedIv.hull (trFIv bx) (trFIv by_)).lo : ℝ) / (S : ℝ)
                set hHi : ℝ := ((FixedIv.hull (trFIv bx) (trFIv by_)).hi : ℝ) / (S : ℝ)
                have hxi_h : xi ∈ Set.Icc hLo hHi := FixedIv.hull_contains_left hxi
                have hxj_h : xj ∈ Set.Icc hLo hHi := FixedIv.hull_contains_right hxj
                have hbh_all := fun t (ht : t ∈ Set.Icc hLo hHi) => nk_evalSBetaIv_sound hp_src hbh (by rwa [trFIv_hull])
                have hhLo : 0 ≤ hLo := (hbh_all hLo ⟨le_rfl, hxi_h.1.trans hxi_h.2⟩).1
                have hhHi : hHi ≤ Real.pi := (hbh_all hHi ⟨hxi_h.1.trans hxi_h.2, le_rfl⟩).2.1
                have hb'pos : 0 < (bh.dbdx.lo : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hdb) FixedIv.S_pos_real
                have hcl_r := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.diag_eta_clamp_sound hfp.hQ hhLo hhHi hxi_h hxj_h hd0 (hdHi.trans_lt hz_lt_pi)
                  (henf (hfp.enf_eq ▸ henfP)) hr2 hb'pos
                  (fun t ht => (hbh_all t ht).2.2.2.2.1.2) (fun t ht => (hbh_all t ht).2.2.2.2.2.1)
                have hsc_pos : 0 < (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincLo zHi : ℝ) / (S : ℝ) := by
                  rw [← nk_sincLo_eq]; exact div_pos (by exact_mod_cast lt_of_not_ge hsc) FixedIv.S_pos_real
                have hsLo_pos : 0 < (sLo : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hspos) FixedIv.S_pos_real
                have hsc_le : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincLo zHi : ℝ) / (S : ℝ) ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d :=
                  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincLo_sound hd0 (hdHi.trans_lt hz_lt_pi).le hdHi
                have hden_le : (bh.dbdx.lo : ℝ) / (S : ℝ) * ((sLo : ℝ) / (S : ℝ)) * ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincLo zHi : ℝ) / (S : ℝ)) ≤
                    (bh.dbdx.lo : ℝ) / (S : ℝ) * sOfX Q xj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hsLo hb'pos.le) hsc_le hsc_pos.le (mul_nonneg hb'pos.le (sOfX_pos hfp.hQ).le)
                have hs'Hi_nn : 0 ≤ (bh.dsdx.hi : ℝ) / (S : ℝ) :=
                  (div_nonneg (mul_nonneg (by linarith [hfp.hQ]) (Real.sin_nonneg_of_nonneg_of_le_pi (hbh_all xi hxi_h).1 (hbh_all xi hxi_h).2.1))
                    (sOfX_pos hfp.hQ).le).trans (hbh_all xi hxi_h).2.2.2.2.1.2
                have hdb_ord : bh.dbdx.lo ≤ bh.dbdx.hi := nk_ordered_of_contains (hbh_all xi hxi_h).2.2.2.2.2
                have hk1_c := (FixedIv.div_contains hd1.symm (FixedIv.point_contains bh.dsdx.hi)
                  (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains
                    ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast hdb_ord) FixedIv.S_pos_real.le⟩
                    (FixedIv.point_contains sLo)) (FixedIv.point_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincLo zHi)))).1
                have hk1_ge : (bh.dsdx.hi : ℝ) / (S : ℝ) / ((bh.dbdx.lo : ℝ) / (S : ℝ) * sOfX Q xj * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d) ≤
                    (k1.hi : ℝ) / (S : ℝ) :=
                  (div_le_div_of_nonneg_left hs'Hi_nn (by positivity) hden_le).trans hk1_c.2
                have hd2_le : d / 2 ≤ (cdivPos zHi 2 : ℝ) / (S : ℝ) := by
                  have h1 : d / 2 ≤ (zHi : ℝ) / 2 / (S : ℝ) := by linarith [div_le_div_of_nonneg_right hdHi (by norm_num : (0 : ℝ) ≤ 2), show (zHi : ℝ) / (S : ℝ) / 2 = (zHi : ℝ) / 2 / (S : ℝ) by ring]
                  exact h1.trans (div_le_div_of_nonneg_right (by simpa using FixedIv.real_le_cdivPos zHi 2 (by norm_num)) FixedIv.S_pos_real.le)
                have hcz_pos : 0 < Real.cos ((cdivPos zHi 2 : ℝ) / (S : ℝ)) :=
                  lt_of_lt_of_le (div_pos (by exact_mod_cast hch) FixedIv.S_pos_real) hscC.2.1
                have hcz_lt : (cdivPos zHi 2 : ℝ) / (S : ℝ) < Real.pi / 2 := by
                  have hle_pi : (cdivPos zHi 2 : ℝ) / (S : ℝ) ≤ Real.pi := by
                    have hpi_ge : 1 ≤ piLo := by decide
                    have hzlt : zHi < piLo := of_decide_eq_true hzpi
                    have h1 : cdivPos zHi 2 ≤ piLo := by unfold cdivPos; omega
                    exact (div_le_div_of_nonneg_right (by exact_mod_cast h1) FixedIv.S_pos_real.le).trans FixedIv.pi_contains.1
                  by_contra hge
                  linarith [Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hge) (hle_pi.trans (by linarith [Real.pi_pos]))]
                have htan_le : Real.sin (d / 2) / Real.cos (d / 2) ≤
                    Real.sin ((cdivPos zHi 2 : ℝ) / (S : ℝ)) / Real.cos ((cdivPos zHi 2 : ℝ) / (S : ℝ)) := by
                  have hcd_pos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd2_le.trans_lt hcz_lt⟩
                  rw [div_le_div_iff₀ hcd_pos hcz_pos]
                  have hs_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hcz_lt.le hd2_le
                  have hc_le := Real.antitoneOn_cos ⟨by linarith, hd2_le.trans (hcz_lt.le.trans (by linarith [Real.pi_pos]))⟩
                    ⟨by linarith, hcz_lt.le.trans (by linarith [Real.pi_pos])⟩ hd2_le
                  have hsd_nn : 0 ≤ Real.sin (d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
                  nlinarith
                have hk2_c := (FixedIv.div_contains hd2.symm hscC.1 hscC.2).1
                have hsum_le : |dxI (sOfX Q xi) (sOfX Q xj) d / dyI (sOfX Q xj) d| ≤
                    ((NativeKernel.VoronoiK2.FixedIv.add k1 k2).hi : ℝ) / (S : ℝ) := by
                  have hadd : (k1.hi : ℝ) / (S : ℝ) + (k2.hi : ℝ) / (S : ℝ) = ((NativeKernel.VoronoiK2.FixedIv.add k1 k2).hi : ℝ) / (S : ℝ) := by
                    rw [show (NativeKernel.VoronoiK2.FixedIv.add k1 k2).hi = k1.hi + k2.hi from rfl]; push_cast; rw [add_div]
                  have hk2_hi : Real.sin ((cdivPos zHi 2 : ℝ) / (S : ℝ)) / Real.cos ((cdivPos zHi 2 : ℝ) / (S : ℝ)) ≤ (k2.hi : ℝ) / (S : ℝ) := hk2_c.2
                  exact (hcl_r.2.2.trans (add_le_add hk1_ge (htan_le.trans hk2_hi))).trans_eq hadd
                have hatK : (trFIv (NativeKernel.VoronoiK2.FixedIv.atanPtRaw (NativeKernel.VoronoiK2.FixedIv.add k1 k2).hi)).Contains
                    (Real.arctan (((NativeKernel.VoronoiK2.FixedIv.add k1 k2).hi : ℝ) / (S : ℝ))) := by
                  rw [trFIv_atanPtRaw]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.atanPtRawFast_contains _
                have hat_abs : |Real.arctan (dxI (sOfX Q xi) (sOfX Q xj) d / dyI (sOfX Q xj) d)| ≤
                    ((NativeKernel.VoronoiK2.FixedIv.atanPtRaw (NativeKernel.VoronoiK2.FixedIv.add k1 k2).hi).hi : ℝ) / (S : ℝ) := by
                  rw [abs_le]
                  have h1 := Real.arctan_mono (abs_le.mp hsum_le).2
                  have h2 := Real.arctan_mono (abs_le.mp hsum_le).1
                  rw [Real.arctan_neg] at h2
                  have hkh : ((NativeKernel.VoronoiK2.FixedIv.atanPtRaw (NativeKernel.VoronoiK2.FixedIv.add k1 k2).hi).hi : ℝ) / (S : ℝ) =
                      ((trFIv (NativeKernel.VoronoiK2.FixedIv.atanPtRaw (NativeKernel.VoronoiK2.FixedIv.add k1 k2).hi)).hi : ℝ) / (S : ℝ) := rfl
                  rw [hkh]; exact ⟨by linarith [hatK.2], h1.trans hatK.2⟩
                have hhp := FixedIv.halfPi_contains
                have hhp_lo : (halfPiLo : ℝ) / (S : ℝ) ≤ Real.pi / 2 := hhp.1
                have hhp_hi : Real.pi / 2 ≤ (halfPiHi : ℝ) / (S : ℝ) := hhp.2
                have hpi : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
                dsimp only [Q] at hat_abs
                constructor
                · dsimp only [trFIv]; rw [nk_halfPiLo_eq, Int.cast_max, max_div_of_nonneg FixedIv.S_pos_real.le]
                  refine max_le (by rw [Int.cast_zero, zero_div]; unfold geomEtaI; exact Real.arccos_nonneg _) ?_
                  rw [hcl_r.2.1]; push_cast; rw [sub_div]; linarith [hhp_lo, (abs_le.mp hat_abs).2]
                · dsimp only [trFIv]; rw [nk_piHi_eq, nk_halfPiHi_eq, Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le]
                  refine le_min ((Real.arccos_le_pi _).trans hpi) ?_
                  rw [hcl_r.2.1]; push_cast; rw [add_div]; linarith [hhp_hi, (abs_le.mp hat_abs).1]
          · simp [hch] at hcl
      · simp [hdb] at hcl
  · rw [Bool.eq_false_iff.mpr hgate] at hcl; simp at hcl

theorem nk_computeDLenBounds_eq {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p)
    {bi bj : NativeKernel.VoronoiK2.SBetaIv} (hsi : bi.s.lo ≤ bi.s.hi) (hsj : bj.s.lo ≤ bj.s.hi) :
    Option.map (fun t => (t.1, t.2.1, trFIv t.2.2.1, t.2.2.2))
      (NativeKernel.VoronoiK2.computeDLenBounds p bi bj) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.computeDLenBounds (trBoundaryIv p) (trSBetaIv bi) (trSBetaIv bj) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  unfold NativeKernel.VoronoiK2.computeDLenBounds DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.computeDLenBounds
  dsimp only [trBoundaryIv, trSBetaIv]
  rw [trFIv_hi, nk_S_eq, nk_piHi_eq]
  have hsq_pt : ∀ r : Int, trFIv (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.point r) := fun r => by simp [trFIv_sq, trFIv_point]
  rw [← trFIv_lo, hsq_pt]
  dsimp only [trFIv_lo, trFIv_hi]
  by_cases hr : p.lMaxSq.hi - (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.point (max 0 (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi))))).lo < 0
  · simp only [hr, ↓reduceIte, Option.map]
  · simp only [hr, ↓reduceIte]
    have hnumO := nk_ordered_sub (nk_ordered_add (nk_ordered_sq hsi) (nk_ordered_sq hsj)) (nk_ordered_of_contains hfp.cLMaxSq)
    have hd := trFIv_div_of_ordered
      (b := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul bi.s bj.s)) hnumO
    simp only [trFIv_sub, trFIv_add, trFIv_sq, trFIv_scaleInt, trFIv_mul] at hd
    cases h1 : NativeKernel.VoronoiK2.FixedIv.div
        (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.add
          (NativeKernel.VoronoiK2.FixedIv.sq bi.s) (NativeKernel.VoronoiK2.FixedIv.sq bj.s)) p.lMaxSq)
        (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul bi.s bj.s)) with
    | none => rw [h1] at hd; dsimp only [Option.map] at hd; rw [hd.symm]; rfl
    | some cIv =>
      rw [h1] at hd; dsimp only [Option.map] at hd; rw [hd.symm]
      dsimp only [trFIv_lo, trFIv_hi]
      by_cases hc1 : S < cIv.lo
      · simp only [hc1, ↓reduceIte, Option.map]
      · simp only [hc1, ↓reduceIte]
        by_cases hc2 : cIv.hi ≤ -S
        · simp only [hc2, ↓reduceIte, Option.map]
        · simp only [hc2, ↓reduceIte]
          have ha := trFIv_acos (NativeKernel.VoronoiK2.FixedIv.clampUnit cIv)
          rw [trFIv_clampUnit] at ha
          cases ha1 : NativeKernel.VoronoiK2.FixedIv.acos (NativeKernel.VoronoiK2.FixedIv.clampUnit cIv) with
          | none => rw [ha1] at ha; dsimp only [Option.map] at ha; rw [ha.symm]; rfl
          | some dLenIv => rw [ha1] at ha; dsimp only [Option.map] at ha; rw [ha.symm]; rfl

theorem nk_computeDLenBounds_sound {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {bi bj : NativeKernel.VoronoiK2.SBetaIv}
    {si sj d : ℝ} (hsi0 : 0 < si) (hsj0 : 0 < sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hsi : (trFIv bi.s).Contains si) (hsj : (trFIv bj.s).Contains sj)
    (hlmax : chordSq si sj d ≤ (sp.lMaxSq : ℝ)) :
    match NativeKernel.VoronoiK2.computeDLenBounds p bi bj with
    | none => False
    | some (dlLo, dlHi, cIv, smooth) =>
      d ≤ (dlHi : ℝ) / (S : ℝ) ∧
      (smooth = true →
        let c := (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj);
        -1 < c ∧ c < 1 ∧ (trFIv cIv).Contains c ∧
        (FixedIv.mk dlLo dlHi).Contains (Real.arccos c) ∧ d ≤ Real.arccos c) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  have heq := nk_computeDLenBounds_eq hp_src (nk_ordered_of_contains hsi) (nk_ordered_of_contains hsj)
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.computeDLenBounds_sound (bi := trSBetaIv bi) (bj := trSBetaIv bj) hfp hsi0 hsj0 hd0 hd1 hsi hsj hlmax
  rw [← heq] at hs
  cases hcb : NativeKernel.VoronoiK2.computeDLenBounds p bi bj with
  | none => rw [hcb] at hs; exact hs
  | some t => rcases t with ⟨a, b, c, sm⟩; rw [hcb] at hs; exact hs

theorem nk_piLo128_eq : NativeKernel.VoronoiK2.piLo128 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piLo128 := rfl
theorem nk_piHi128_eq : NativeKernel.VoronoiK2.piHi128 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piHi128 := rfl
theorem nk_n30AlphaLo128_eq : NativeKernel.VoronoiK2.n30AlphaLo128 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30AlphaLo128 := rfl
theorem nk_n30AlphaHi128_eq : NativeKernel.VoronoiK2.n30AlphaHi128 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30AlphaHi128 := rfl
theorem nk_n30SMaxLo128_eq : NativeKernel.VoronoiK2.n30SMaxLo128 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30SMaxLo128 := rfl
theorem nk_n30SMaxHi128_eq : NativeKernel.VoronoiK2.n30SMaxHi128 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30SMaxHi128 := rfl
theorem nk_mulRat128_eq : NativeKernel.VoronoiK2.mulRat128 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRat128 := by
  funext q a b
  unfold NativeKernel.VoronoiK2.mulRat128 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRat128
  simp only [nk_fdivPos_eq, nk_cdivPos_eq]

theorem nk_ratAdd_cast : ∀ a b : Rat, ((NativeKernel.VoronoiK2.ratAdd a b : Rat) : ℝ) = (a : ℝ) + (b : ℝ) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratAdd_cast
theorem nk_ratSub_cast : ∀ a b : Rat, ((NativeKernel.VoronoiK2.ratSub a b : Rat) : ℝ) = (a : ℝ) - (b : ℝ) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratSub_cast
theorem nk_ratMul_cast : ∀ a b : Rat, ((NativeKernel.VoronoiK2.ratMul a b : Rat) : ℝ) = (a : ℝ) * (b : ℝ) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratMul_cast
theorem nk_ratNeg_cast : ∀ a : Rat, ((NativeKernel.VoronoiK2.ratNeg a : Rat) : ℝ) = -(a : ℝ) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratNeg_cast
theorem nk_ratDiv_cast : ∀ a b : Rat, b.num ≠ 0 → ((NativeKernel.VoronoiK2.ratDiv a b : Rat) : ℝ) = (a : ℝ) / (b : ℝ) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratDiv_cast

theorem nk_n30Corner2AlphaCalc_sound (cRat cAlpha cPi cSqrt : Rat)
    {Q : ℝ} (hQ_eq : Q = (1000000000 : ℝ) / 218039432) :
    (trFIv ⟨NativeKernel.VoronoiK2.fdivS
        (NativeKernel.VoronoiK2.fdivPos (cRat.num * NativeKernel.VoronoiK2.S2) (Int.ofNat cRat.den) +
          (NativeKernel.VoronoiK2.mulRat128 cAlpha NativeKernel.VoronoiK2.n30AlphaLo128 NativeKernel.VoronoiK2.n30AlphaHi128).1 +
          (NativeKernel.VoronoiK2.mulRat128 cPi NativeKernel.VoronoiK2.piLo128 NativeKernel.VoronoiK2.piHi128).1 +
          (NativeKernel.VoronoiK2.mulRat128 cSqrt NativeKernel.VoronoiK2.n30SMaxLo128 NativeKernel.VoronoiK2.n30SMaxHi128).1),
      NativeKernel.VoronoiK2.cdivS
        (NativeKernel.VoronoiK2.cdivPos (cRat.num * NativeKernel.VoronoiK2.S2) (Int.ofNat cRat.den) +
          (NativeKernel.VoronoiK2.mulRat128 cAlpha NativeKernel.VoronoiK2.n30AlphaLo128 NativeKernel.VoronoiK2.n30AlphaHi128).2 +
          (NativeKernel.VoronoiK2.mulRat128 cPi NativeKernel.VoronoiK2.piLo128 NativeKernel.VoronoiK2.piHi128).2 +
          (NativeKernel.VoronoiK2.mulRat128 cSqrt NativeKernel.VoronoiK2.n30SMaxLo128 NativeKernel.VoronoiK2.n30SMaxHi128).2)⟩).Contains
      ((cRat : ℝ) + (cAlpha : ℝ) * alphaMax Q + (cPi : ℝ) * Real.pi +
        (cSqrt : ℝ) * Real.sqrt (Q ^ 2 - 1)) := by
  have h0 : (fdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) / (S2 : ℝ) ≤ (cRat : ℝ) ∧
      (cRat : ℝ) ≤ (cdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) / (S2 : ℝ) := by
    have hden : (0 : Int) < Int.ofNat cRat.den := by rw [Int.ofNat_eq_natCast]; exact Int.natCast_pos.mpr cRat.den_pos
    have hdenR : (0 : ℝ) < (cRat.den : ℝ) := Nat.cast_pos.mpr cRat.den_pos
    have h1 := FixedIv.fdivPos_le_real (cRat.num * S2) (Int.ofNat cRat.den) hden
    have h2 := FixedIv.real_le_cdivPos (cRat.num * S2) (Int.ofNat cRat.den) hden
    have hcast : ((cRat.num * S2 : Int) : ℝ) / ((Int.ofNat cRat.den : Int) : ℝ) / (S2 : ℝ) = (cRat : ℝ) := by
      rw [Rat.cast_def, Int.ofNat_eq_natCast]; push_cast; field_simp [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real.ne', hdenR.ne']
    exact ⟨(div_le_div_of_nonneg_right h1 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real.le).trans_eq hcast,
      hcast.symm.trans_le (div_le_div_of_nonneg_right h2 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real.le)⟩
  have halB : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30AlphaLo128 : ℝ) ≤ alphaMax Q * (S2 : ℝ) ∧ alphaMax Q * (S2 : ℝ) ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30AlphaHi128 : ℝ) := by
    have h := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30Alpha128_bounds; rw [hQ_eq]
    exact ⟨(div_le_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mp h.1, (le_div_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mp h.2⟩
  have hsmB : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30SMaxLo128 : ℝ) ≤ Real.sqrt (Q ^ 2 - 1) * (S2 : ℝ) ∧
      Real.sqrt (Q ^ 2 - 1) * (S2 : ℝ) ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30SMaxHi128 : ℝ) := by
    have h := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30SMax128_bounds; rw [hQ_eq]
    exact ⟨(div_le_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mp h.1, (le_div_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mp h.2⟩
  have hpiB : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piLo128 : ℝ) ≤ Real.pi * (S2 : ℝ) ∧ Real.pi * (S2 : ℝ) ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piHi128 : ℝ) :=
    ⟨(div_le_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mp DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piLo128_lt_pi.le, (le_div_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mp DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.pi_lt_piHi128.le⟩
  have h1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRat128_sound (q := cAlpha) halB
  have h2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRat128_sound (q := cPi) hpiB
  have h3 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRat128_sound (q := cSqrt) hsmB
  have hS2_eq : (S2 : ℝ) = (S : ℝ) * (S : ℝ) := by norm_num [S, S2]
  simp only [trFIv, nk_fdivS_eq, nk_cdivS_eq, nk_fdivPos_eq, nk_cdivPos_eq, nk_S2_eq,
    nk_mulRat128_eq, nk_n30AlphaLo128_eq, nk_n30AlphaHi128_eq,
    nk_piLo128_eq, nk_piHi128_eq, nk_n30SMaxLo128_eq, nk_n30SMaxHi128_eq]
  set p1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRat128 cAlpha DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30AlphaLo128 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30AlphaHi128
  set p2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRat128 cPi DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piLo128 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piHi128
  set p3 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRat128 cSqrt DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30SMaxLo128 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30SMaxHi128
  set sLo := fdivPos (cRat.num * S2) (Int.ofNat cRat.den) + p1.1 + p2.1 + p3.1
  set sHi := cdivPos (cRat.num * S2) (Int.ofNat cRat.den) + p1.2 + p2.2 + p3.2
  have h1' : (p1.1 : ℝ) / (S2 : ℝ) ≤ (cAlpha : ℝ) * alphaMax Q ∧ (cAlpha : ℝ) * alphaMax Q ≤ (p1.2 : ℝ) / (S2 : ℝ) :=
    ⟨(div_le_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mpr h1.1, (le_div_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mpr h1.2⟩
  have h2' : (p2.1 : ℝ) / (S2 : ℝ) ≤ (cPi : ℝ) * Real.pi ∧ (cPi : ℝ) * Real.pi ≤ (p2.2 : ℝ) / (S2 : ℝ) :=
    ⟨(div_le_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mpr h2.1, (le_div_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mpr h2.2⟩
  have h3' : (p3.1 : ℝ) / (S2 : ℝ) ≤ (cSqrt : ℝ) * Real.sqrt (Q ^ 2 - 1) ∧ (cSqrt : ℝ) * Real.sqrt (Q ^ 2 - 1) ≤ (p3.2 : ℝ) / (S2 : ℝ) :=
    ⟨(div_le_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mpr h3.1, (le_div_iff₀ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.S2_pos_real).mpr h3.2⟩
  constructor
  · have hdiv := div_le_div_of_nonneg_right (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fdivS_le_real sLo) FixedIv.S_pos_real.le
    rw [div_div, ← hS2_eq] at hdiv
    refine hdiv.trans ?_; dsimp only [sLo]; push_cast
    linarith [h0.1, h1'.1, h2'.1, h3'.1,
      add_div (fdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) (p1.1 : ℝ) (S2 : ℝ),
      add_div ((fdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) + (p1.1 : ℝ)) (p2.1 : ℝ) (S2 : ℝ),
      add_div ((fdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) + (p1.1 : ℝ) + (p2.1 : ℝ)) (p3.1 : ℝ) (S2 : ℝ)]
  · have hdiv := div_le_div_of_nonneg_right (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.real_le_cdivS sHi) FixedIv.S_pos_real.le
    rw [div_div, ← hS2_eq] at hdiv
    refine le_trans ?_ hdiv; dsimp only [sHi]; push_cast
    linarith [h0.2, h1'.2, h2'.2, h3'.2,
      add_div (cdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) (p1.2 : ℝ) (S2 : ℝ),
      add_div ((cdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) + (p1.2 : ℝ)) (p2.2 : ℝ) (S2 : ℝ),
      add_div ((cdivPos (cRat.num * S2) (Int.ofNat cRat.den) : ℝ) + (p1.2 : ℝ) + (p2.2 : ℝ)) (p3.2 : ℝ) (S2 : ℝ)]

theorem nk_n30Corner2AlphaIv_elim_helper (cRat cAlpha cPi cSqrt : Rat)
    (civ : NativeKernel.VoronoiK2.FixedIv)
    (h : (match (NativeKernel.VoronoiK2.fdivPos (cRat.num * NativeKernel.VoronoiK2.S2) (Int.ofNat cRat.den),
                 NativeKernel.VoronoiK2.cdivPos (cRat.num * NativeKernel.VoronoiK2.S2) (Int.ofNat cRat.den)) with
      | (lo0, hi0) =>
        match NativeKernel.VoronoiK2.mulRat128 cAlpha NativeKernel.VoronoiK2.n30AlphaLo128 NativeKernel.VoronoiK2.n30AlphaHi128 with
        | (lo1, hi1) =>
          match NativeKernel.VoronoiK2.mulRat128 cPi NativeKernel.VoronoiK2.piLo128 NativeKernel.VoronoiK2.piHi128 with
          | (lo2, hi2) =>
            match NativeKernel.VoronoiK2.mulRat128 cSqrt NativeKernel.VoronoiK2.n30SMaxLo128 NativeKernel.VoronoiK2.n30SMaxHi128 with
            | (lo3, hi3) =>
              some ⟨NativeKernel.VoronoiK2.fdivS (lo0 + lo1 + lo2 + lo3), NativeKernel.VoronoiK2.cdivS (hi0 + hi1 + hi2 + hi3)⟩) = some civ) :
    civ = ⟨NativeKernel.VoronoiK2.fdivS
        (NativeKernel.VoronoiK2.fdivPos (cRat.num * NativeKernel.VoronoiK2.S2) (Int.ofNat cRat.den) +
          (NativeKernel.VoronoiK2.mulRat128 cAlpha NativeKernel.VoronoiK2.n30AlphaLo128 NativeKernel.VoronoiK2.n30AlphaHi128).1 +
          (NativeKernel.VoronoiK2.mulRat128 cPi NativeKernel.VoronoiK2.piLo128 NativeKernel.VoronoiK2.piHi128).1 +
          (NativeKernel.VoronoiK2.mulRat128 cSqrt NativeKernel.VoronoiK2.n30SMaxLo128 NativeKernel.VoronoiK2.n30SMaxHi128).1),
      NativeKernel.VoronoiK2.cdivS
        (NativeKernel.VoronoiK2.cdivPos (cRat.num * NativeKernel.VoronoiK2.S2) (Int.ofNat cRat.den) +
          (NativeKernel.VoronoiK2.mulRat128 cAlpha NativeKernel.VoronoiK2.n30AlphaLo128 NativeKernel.VoronoiK2.n30AlphaHi128).2 +
          (NativeKernel.VoronoiK2.mulRat128 cPi NativeKernel.VoronoiK2.piLo128 NativeKernel.VoronoiK2.piHi128).2 +
          (NativeKernel.VoronoiK2.mulRat128 cSqrt NativeKernel.VoronoiK2.n30SMaxLo128 NativeKernel.VoronoiK2.n30SMaxHi128).2)⟩ := by
  dsimp only at h
  exact (Option.some.inj h).symm

theorem nk_n30Corner2AlphaIv_elim (sp : NativeKernel.VoronoiK2.BoundarySpec) (civ : NativeKernel.VoronoiK2.FixedIv)
    (h : NativeKernel.VoronoiK2.n30Corner2AlphaIv sp = some civ) :
    ∃ (q cRat cAlpha cPi cSqrt : Rat),
      sp.qNum = 1000000000 ∧ sp.qDen = 218039432 ∧ sp.cutMult = 0 ∧
      q = mkRat 125000000 27254929 ∧
      cRat = NativeKernel.VoronoiK2.ratSub
        (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)
          (NativeKernel.VoronoiK2.ratSub (NativeKernel.VoronoiK2.ratMul q q) (mkRat 1 1)))
        (NativeKernel.VoronoiK2.ratMul sp.lx (NativeKernel.VoronoiK2.ratDiv
          (NativeKernel.VoronoiK2.ratSub (NativeKernel.VoronoiK2.ratMul q q) (mkRat 1 1))
          (NativeKernel.VoronoiK2.ratMul q q))) ∧
      cAlpha = NativeKernel.VoronoiK2.ratAdd (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) sp.L)
        (NativeKernel.VoronoiK2.ratAdd sp.pi sp.pj) ∧
      cPi = NativeKernel.VoronoiK2.ratDiv (NativeKernel.VoronoiK2.ratNeg (NativeKernel.VoronoiK2.ratAdd sp.pi sp.pj)) (mkRat 2 1) ∧
      cSqrt = NativeKernel.VoronoiK2.ratSub (NativeKernel.VoronoiK2.ratSub (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)
          (NativeKernel.VoronoiK2.ratDiv sp.le q))
        (NativeKernel.VoronoiK2.ratDiv
          (NativeKernel.VoronoiK2.ratSub (NativeKernel.VoronoiK2.ratMul q q) (mkRat 1 1))
          (NativeKernel.VoronoiK2.ratMul q q)) ∧
      civ = ⟨NativeKernel.VoronoiK2.fdivS
          (NativeKernel.VoronoiK2.fdivPos (cRat.num * NativeKernel.VoronoiK2.S2) (Int.ofNat cRat.den) +
            (NativeKernel.VoronoiK2.mulRat128 cAlpha NativeKernel.VoronoiK2.n30AlphaLo128 NativeKernel.VoronoiK2.n30AlphaHi128).1 +
            (NativeKernel.VoronoiK2.mulRat128 cPi NativeKernel.VoronoiK2.piLo128 NativeKernel.VoronoiK2.piHi128).1 +
            (NativeKernel.VoronoiK2.mulRat128 cSqrt NativeKernel.VoronoiK2.n30SMaxLo128 NativeKernel.VoronoiK2.n30SMaxHi128).1),
        NativeKernel.VoronoiK2.cdivS
          (NativeKernel.VoronoiK2.cdivPos (cRat.num * NativeKernel.VoronoiK2.S2) (Int.ofNat cRat.den) +
            (NativeKernel.VoronoiK2.mulRat128 cAlpha NativeKernel.VoronoiK2.n30AlphaLo128 NativeKernel.VoronoiK2.n30AlphaHi128).2 +
            (NativeKernel.VoronoiK2.mulRat128 cPi NativeKernel.VoronoiK2.piLo128 NativeKernel.VoronoiK2.piHi128).2 +
            (NativeKernel.VoronoiK2.mulRat128 cSqrt NativeKernel.VoronoiK2.n30SMaxLo128 NativeKernel.VoronoiK2.n30SMaxHi128).2)⟩ := by
  unfold NativeKernel.VoronoiK2.n30Corner2AlphaIv at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨_, _, _, _, _, hc.1.1, hc.1.2, hc.2, rfl, rfl, rfl, rfl, rfl,
      nk_n30Corner2AlphaIv_elim_helper _ _ _ _ civ h⟩
  · cases h

theorem nk_n30Corner2AlphaIv_sound {sp : BoundarySpec} {civ : NativeKernel.VoronoiK2.FixedIv}
    (h : NativeKernel.VoronoiK2.n30Corner2AlphaIv (toNKBoundarySpec sp) = some civ) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let s := sOfX Q (xMax Q)
    let α := alphaMax Q
    sp.qNum = 1000000000 ∧ sp.qDen = 218039432 ∧ sp.cutMult = 0 ∧
    (trFIv civ).Contains (boundaryObj sp s s α α (2 * α) (geomEtaI s s (2 * α))) := by
  obtain ⟨q, cRat, cAlpha, cPi, cSqrt, hqn, hqd, hcm, hq_eq, hcRat, hcAl, hcPi, hcSq, hciv⟩ :=
    nk_n30Corner2AlphaIv_elim (toNKBoundarySpec sp) civ h
  dsimp only [toNKBoundarySpec] at hqn hqd hcm hcRat hcAl hcPi hcSq
  refine ⟨hqn, hqd, hcm, ?_⟩
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hQ_eq : Q = (1000000000 : ℝ) / 218039432 := by dsimp only [Q]; rw [hqn, hqd]; norm_num
  have hQ : 1 < Q := by rw [hQ_eq]; norm_num
  rw [(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.n30_corner_2alpha_eq sp hQ).2.2.2, hciv]
  have hqR : (q : ℝ) = Q := by rw [hq_eq, Rat.mkRat_eq_div, hQ_eq]; norm_num
  have h1R : ((mkRat 1 1 : Rat) : ℝ) = 1 := by rw [Rat.mkRat_eq_div]; norm_num
  have h2R : ((mkRat 2 1 : Rat) : ℝ) = 2 := by rw [Rat.mkRat_eq_div]; norm_num
  have hq_ne : q.num ≠ 0 := by
    intro hz; have h0 : (q : ℝ) = 0 := by rw [Rat.cast_def, hz]; simp
    rw [hqR, hQ_eq] at h0; norm_num at h0
  have hq2R : ((NativeKernel.VoronoiK2.ratMul q q : Rat) : ℝ) = Q ^ 2 := by rw [nk_ratMul_cast, hqR]; ring
  have hq2_ne : (NativeKernel.VoronoiK2.ratMul q q).num ≠ 0 := by
    intro hz; have h0 : ((NativeKernel.VoronoiK2.ratMul q q : Rat) : ℝ) = 0 := by rw [Rat.cast_def, hz]; simp
    rw [hq2R, hQ_eq] at h0; norm_num at h0
  have h2_ne : (mkRat 2 1).num ≠ 0 := by
    intro hz; have h0 : ((mkRat 2 1 : Rat) : ℝ) = 0 := by rw [Rat.cast_def, hz]; simp
    linarith
  have hcRatR : (cRat : ℝ) = ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * (Q ^ 2 - 1) - (sp.lx : ℝ) * ((Q ^ 2 - 1) / Q ^ 2) := by
    rw [hcRat, nk_ratSub_cast, nk_ratMul_cast, nk_ratSub_cast, nk_ratSub_cast, hq2R, h1R,
        nk_ratMul_cast, nk_ratDiv_cast _ _ hq2_ne, nk_ratSub_cast, hq2R, h1R]
  have hcAlR : (cAlpha : ℝ) = 2 * (sp.L : ℝ) + ((sp.pi : ℝ) + (sp.pj : ℝ)) := by
    rw [hcAl, nk_ratAdd_cast, nk_ratMul_cast, h2R, nk_ratAdd_cast]
  have hcPiR : (cPi : ℝ) = -((sp.pi : ℝ) + (sp.pj : ℝ)) / 2 := by
    rw [hcPi, nk_ratDiv_cast _ _ h2_ne, nk_ratNeg_cast, nk_ratAdd_cast, h2R]
  have hcSqR : (cSqrt : ℝ) = (sp.p1i : ℝ) - (sp.p1j : ℝ) - (sp.le : ℝ) / Q - (Q ^ 2 - 1) / Q ^ 2 := by
    rw [hcSq, nk_ratSub_cast, nk_ratSub_cast, nk_ratSub_cast, nk_ratDiv_cast _ _ hq_ne, hqR,
        nk_ratDiv_cast _ _ hq2_ne, nk_ratSub_cast, hq2R, h1R]
  have hres := nk_n30Corner2AlphaCalc_sound cRat cAlpha cPi cSqrt hQ_eq
  rw [hcRatR, hcAlR, hcPiR, hcSqR] at hres
  exact hres

theorem nk_boundaryDiagStep_sound {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {boundRaw : Int} {b : NativeKernel.VoronoiK2.Box1} :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let BoxOk (bx : NativeKernel.VoronoiK2.Box1) : Prop :=
      ∀ x : ℝ, 0 ≤ x → x ≤ xMax Q → (trBox1 bx).Contains x →
        -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi +
          ((sp.p1i : ℝ) - (sp.p1j : ℝ)) * sOfX Q x +
          ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q x ^ 2 +
          ((sp.wi : ℝ) + (sp.wj : ℝ)) * (betaOfX Q x - alphaMax Q) ≤ (boundRaw : ℝ) / (S : ℝ)
    (NativeKernel.VoronoiK2.boundaryDiagStep p boundRaw b = .ok → BoxOk b) ∧
    (∀ ax b', NativeKernel.VoronoiK2.boundaryDiagStep p boundRaw b = .split ax b' → BoxOk b' → BoxOk b) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hdp1O := nk_ordered_sub (nk_ordered_of_contains hfp.cp1i) (nk_ordered_of_contains hfp.cp1j)
  have hsplit_eq : ∀ ax b', NativeKernel.VoronoiK2.boundaryDiagStep p boundRaw b = .split ax b' → b' = b := by
    intro ax b' hsp; unfold NativeKernel.VoronoiK2.boundaryDiagStep at hsp; dsimp only at hsp
    split_ifs at hsp
    generalize NativeKernel.VoronoiK2.evalSBetaIv p b.x = o1 at hsp; cases o1 with
    | none => cases hsp
    | some bx =>
      dsimp only at hsp; split_ifs at hsp
      generalize NativeKernel.VoronoiK2.evalSBetaPt p _ = o2 at hsp; cases o2 with
      | none => exact (NativeKernel.VoronoiK2.StepRes.split.inj hsp).2.symm
      | some pt => dsimp only at hsp; split_ifs at hsp; exact (NativeKernel.VoronoiK2.StepRes.split.inj hsp).2.symm
  refine ⟨?_, fun ax b' hsp hok => by rw [← hsplit_eq ax b' hsp]; exact hok⟩
  intro hok x hx0 hxdm hx
  unfold NativeKernel.VoronoiK2.boundaryDiagStep at hok; dsimp only at hok
  have hord : b.x.lo ≤ b.x.hi := by
    have := (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hx.1.trans hx.2); exact_mod_cast this
  simp only [show (b.x.hi < b.x.lo) = false by simp [not_lt.mpr hord], Bool.false_eq_true, ↓reduceIte] at hok
  cases h1 : NativeKernel.VoronoiK2.evalSBetaIv p b.x with
  | none => rw [h1] at hok; cases hok
  | some bx =>
    rw [h1] at hok; dsimp only at hok
    have hbc := nk_evalSBetaIv_sound hp_src h1 hx
    have hs_le_max := nk_boundary_sOfX_le_max hfp.hQ hx0 hxdm
    have hsCl : (⟨bx.s.lo, min bx.s.hi p.sMax.hi⟩ : FixedIv).Contains (sOfX Q x) :=
      ⟨hbc.2.2.1.1, by rw [Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le]; exact le_min hbc.2.2.1.2 (hs_le_max.trans hfp.cSMax.2)⟩
    have hdp1C := FixedIv.sub_contains hfp.cp1i hfp.cp1j
    have hdp2C := FixedIv.sub_contains hfp.cp2i hfp.cp2j
    have hwSumC := FixedIv.add_contains hfp.cwi hfp.cwj
    have hnatC : (trFIv (NativeKernel.VoronoiK2.FixedIv.add
        (NativeKernel.VoronoiK2.FixedIv.add p.negMinPPi
          (NativeKernel.VoronoiK2.FixedIv.quadRange (NativeKernel.VoronoiK2.FixedIv.sub p.p2i p.p2j)
            (NativeKernel.VoronoiK2.FixedIv.sub p.p1i p.p1j) ⟨bx.s.lo, min bx.s.hi p.sMax.hi⟩))
        (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.wi p.wj)
          (NativeKernel.VoronoiK2.FixedIv.sub bx.beta p.alpha)))).Contains
        (-(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi +
          (((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q x ^ 2 + ((sp.p1i : ℝ) - (sp.p1j : ℝ)) * sOfX Q x) +
          ((sp.wi : ℝ) + (sp.wj : ℝ)) * (betaOfX Q x - alphaMax Q)) := by
      rw [trFIv_add, trFIv_add, trFIv_mul, trFIv_sub, trFIv_quadRange_of_ordered hdp1O, trFIv_sub, trFIv_sub, trFIv_add]
      exact FixedIv.add_contains (FixedIv.add_contains hfp.cNegMinPPi (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadRangeFast_contains hdp2C hdp1C hsCl))
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hwSumC (FixedIv.sub_contains hbc.2.2.2.1 hfp.cAlpha))
    by_cases hnat : (NativeKernel.VoronoiK2.FixedIv.add
        (NativeKernel.VoronoiK2.FixedIv.add p.negMinPPi
          (NativeKernel.VoronoiK2.FixedIv.quadRange (NativeKernel.VoronoiK2.FixedIv.sub p.p2i p.p2j)
            (NativeKernel.VoronoiK2.FixedIv.sub p.p1i p.p1j) ⟨bx.s.lo, min bx.s.hi p.sMax.hi⟩))
        (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.wi p.wj)
          (NativeKernel.VoronoiK2.FixedIv.sub bx.beta p.alpha))).hi ≤ boundRaw
    · linarith [hnatC.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hnat) FixedIv.S_pos_real.le)]
    · simp only [hnat, ↓reduceIte] at hok
      set gxN := NativeKernel.VoronoiK2.FixedIv.add
        (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sub p.p1i p.p1j)
          (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.sub p.p2i p.p2j)) bx.s)) bx.dsdx)
        (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.wi p.wj) bx.dbdx)
      set ax := NativeKernel.VoronoiK2.mvtAnchor b.x gxN
      set rx := NativeKernel.VoronoiK2.mvtRem b.x gxN ax
      cases hp1 : NativeKernel.VoronoiK2.evalSBetaPt p ax with
      | none => rw [hp1] at hok; cases hok
      | some pt =>
        rw [hp1] at hok; dsimp only at hok
        have hax_mem : b.x.lo ≤ ax ∧ ax ≤ b.x.hi := by
          rw [show ax = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv b.x) (trFIv gxN) from nk_mvtAnchor_eq _ _]
          exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor_mem hord
        have hlo0 : 0 ≤ b.x.lo := by
          unfold NativeKernel.VoronoiK2.evalSBetaIv at h1
          by_contra hc
          simp [lt_of_not_ge hc] at h1
        have hhipi : b.x.hi ≤ piLo := by
          unfold NativeKernel.VoronoiK2.evalSBetaIv at h1
          by_contra hc
          simp [show NativeKernel.VoronoiK2.piLo < b.x.hi from lt_of_not_ge hc] at h1
        have hpc := nk_evalSBetaPt_sound hp_src (hlo0.trans hax_mem.1) (hax_mem.2.trans hhipi) hp1
        have hvaC : (trFIv (NativeKernel.VoronoiK2.FixedIv.add
            (NativeKernel.VoronoiK2.FixedIv.add p.negMinPPi
              (NativeKernel.VoronoiK2.FixedIv.quadRange (NativeKernel.VoronoiK2.FixedIv.sub p.p2i p.p2j)
                (NativeKernel.VoronoiK2.FixedIv.sub p.p1i p.p1j) pt.s))
            (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.wi p.wj)
              (NativeKernel.VoronoiK2.FixedIv.sub pt.beta p.alpha)))).Contains
            (-(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi +
              (((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q ((ax : ℝ) / (S : ℝ)) ^ 2 +
                ((sp.p1i : ℝ) - (sp.p1j : ℝ)) * sOfX Q ((ax : ℝ) / (S : ℝ))) +
              ((sp.wi : ℝ) + (sp.wj : ℝ)) * (betaOfX Q ((ax : ℝ) / (S : ℝ)) - alphaMax Q)) := by
          rw [trFIv_add, trFIv_add, trFIv_mul, trFIv_sub, trFIv_quadRange_of_ordered hdp1O, trFIv_sub, trFIv_sub, trFIv_add]
          exact FixedIv.add_contains (FixedIv.add_contains hfp.cNegMinPPi (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadRangeFast_contains hdp2C hdp1C hpc.2.2.1))
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hwSumC (FixedIv.sub_contains hpc.2.2.2 hfp.cAlpha))
        by_cases hsum : (NativeKernel.VoronoiK2.FixedIv.add
            (NativeKernel.VoronoiK2.FixedIv.add p.negMinPPi
              (NativeKernel.VoronoiK2.FixedIv.quadRange (NativeKernel.VoronoiK2.FixedIv.sub p.p2i p.p2j)
                (NativeKernel.VoronoiK2.FixedIv.sub p.p1i p.p1j) pt.s))
            (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.wi p.wj)
              (NativeKernel.VoronoiK2.FixedIv.sub pt.beta p.alpha))).hi + rx ≤ boundRaw
        · set gR : ℝ → ℝ := fun t =>
            -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi +
              ((sp.p1i : ℝ) - (sp.p1j : ℝ)) * sOfX Q t +
              ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q t ^ 2 +
              ((sp.wi : ℝ) + (sp.wj : ℝ)) * (betaOfX Q t - alphaMax Q)
          set gR' : ℝ → ℝ := fun t =>
            (((sp.p1i : ℝ) - (sp.p1j : ℝ)) + 2 * ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q t) *
              (Q * Real.sin t / sOfX Q t) +
            ((sp.wi : ℝ) + (sp.wj : ℝ)) * ((Q * Real.cos t - 1) / sOfX Q t ^ 2)
          have hderiv : ∀ t, HasDerivAt gR (gR' t) t := fun t => by
            have hs := hasDerivAt_sOfX (x := t) hfp.hQ
            have hb := hasDerivAt_betaOfX (x := t) hfp.hQ
            convert (((hasDerivAt_const t (-(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi)).add
              (hs.const_mul ((sp.p1i : ℝ) - (sp.p1j : ℝ)))).add
              ((hs.pow 2).const_mul ((sp.p2i : ℝ) - (sp.p2j : ℝ)))).add
              ((hb.sub_const (alphaMax Q)).const_mul ((sp.wi : ℝ) + (sp.wj : ℝ))) using 1
            dsimp only [gR']; ring
          have hgC : ∀ t, (trFIv b.x).Contains t → (trFIv gxN).Contains (gR' t) := fun t ht => by
            have htc := nk_evalSBetaIv_sound hp_src h1 ht
            simp only [gxN, trFIv_add, trFIv_mul, trFIv_sub, trFIv_scaleInt]
            exact FixedIv.add_contains
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (FixedIv.add_contains hdp1C
                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (by
                  have h2 := FixedIv.scaleInt_contains 2 hdp2C
                  dsimp only [trBoundaryIv] at h2
                  simpa only [Int.cast_ofNat] using h2) htc.2.2.1)) htc.2.2.2.2.1)
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hwSumC htc.2.2.2.2.2)
          have hrem : max (max 0 (((trFIv gxN).hi : ℝ) / (S : ℝ)) * (((trFIv b.x).hi : ℝ) / (S : ℝ) - (ax : ℝ) / (S : ℝ)))
              (max 0 (-(((trFIv gxN).lo : ℝ) / (S : ℝ))) * ((ax : ℝ) / (S : ℝ) - ((trFIv b.x).lo : ℝ) / (S : ℝ))) ≤ (rx : ℝ) / (S : ℝ) := by
            rw [show rx = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem (trFIv b.x) (trFIv gxN) ax from nk_mvtRem_eq _ _ _]
            exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem_bounds_mul hax_mem
          have hmvt := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d (f := gR) (f' := gR')
            (a := (ax : ℝ) / (S : ℝ)) (gLo := ((trFIv gxN).lo : ℝ) / (S : ℝ)) (gHi := ((trFIv gxN).hi : ℝ) / (S : ℝ))
            (div_le_div_of_nonneg_right (by exact_mod_cast hax_mem.1) FixedIv.S_pos_real.le)
            (div_le_div_of_nonneg_right (by exact_mod_cast hax_mem.2) FixedIv.S_pos_real.le)
            hx.1 hx.2 (fun t _ => hderiv t) (fun t ht => hgC t ht)
          have hdiff : gR x ≤ gR ((ax : ℝ) / (S : ℝ)) + (rx : ℝ) / (S : ℝ) := by
            have hrem' := hrem
            dsimp only [trFIv] at hrem'
            exact hmvt.trans (by dsimp only [trBox1, trFIv]; linarith only [hrem'])
          have hsumR : ((NativeKernel.VoronoiK2.FixedIv.add
              (NativeKernel.VoronoiK2.FixedIv.add p.negMinPPi
                (NativeKernel.VoronoiK2.FixedIv.quadRange (NativeKernel.VoronoiK2.FixedIv.sub p.p2i p.p2j)
                  (NativeKernel.VoronoiK2.FixedIv.sub p.p1i p.p1j) pt.s))
              (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.wi p.wj)
                (NativeKernel.VoronoiK2.FixedIv.sub pt.beta p.alpha))).hi : ℝ) / (S : ℝ) + (rx : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsum) FixedIv.S_pos_real.le
          have hle := hvaC.2
          rw [trFIv_hi] at hle
          dsimp only [gR] at hdiff; linarith
        · simp only [hsum, ↓reduceIte] at hok; split_ifs at hok

theorem nk_mkRat_one_cast : ((mkRat 1 1 : Rat) : ℝ) = 1 := by
  rw [Rat.mkRat_eq_div]; norm_num
theorem nk_mkRat_two_cast : ((mkRat 2 1 : Rat) : ℝ) = 2 := by
  rw [Rat.mkRat_eq_div]; norm_num
theorem nk_mkRat_four_cast : ((mkRat 4 1 : Rat) : ℝ) = 4 := by
  rw [Rat.mkRat_eq_div]; norm_num

theorem nk_checkBoundaryDiag_w0_hi {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p)
    (hw0 : ((NativeKernel.VoronoiK2.ratAdd sp.wi sp.wj).num == 0) = true) :
    let dp1 := NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j
    let dp2 := NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j
    let q := mkRat sp.qNum sp.qDen.toNat
    let s0 := NativeKernel.VoronoiK2.ratSub q (mkRat 1 1)
    let v0 := NativeKernel.VoronoiK2.FixedIv.add p.negMinPPi
      (NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK2.ratAdd (NativeKernel.VoronoiK2.ratMul dp1 s0)
        (NativeKernel.VoronoiK2.ratMul dp2 (NativeKernel.VoronoiK2.ratMul s0 s0))))
    let v1 := NativeKernel.VoronoiK2.FixedIv.add p.negMinPPi
      (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat dp1) p.sMax)
        (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat dp2) (NativeKernel.VoronoiK2.FixedIv.sq p.sMax)))
    let hi64 : Int :=
      if 0 ≤ dp2.num then max v0.hi v1.hi
      else
        let vStarQ := NativeKernel.VoronoiK2.ratDiv (NativeKernel.VoronoiK2.ratNeg (NativeKernel.VoronoiK2.ratMul dp1 dp1))
          (NativeKernel.VoronoiK2.ratMul (mkRat 4 1) dp2)
        let vStar := NativeKernel.VoronoiK2.FixedIv.add p.negMinPPi (NativeKernel.VoronoiK2.FixedIv.ofRat vStarQ)
        let g0 := NativeKernel.VoronoiK2.ratAdd dp1 (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) (NativeKernel.VoronoiK2.ratMul dp2 s0))
        if g0.num ≤ 0 then v0.hi
        else
          let g1 := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.ofRat dp1)
            (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) dp2)) p.sMax)
          if 0 ≤ g1.lo then v1.hi else vStar.hi
    ∀ {s etaI : ℝ},
      (sp.qNum : ℝ) / (sp.qDen : ℝ) - 1 ≤ s →
      s ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1) →
      0 ≤ etaI → etaI ≤ Real.pi →
      boundaryObj sp s s (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s)
        (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) 0 etaI ≤ (hi64 : ℝ) / (S : ℝ) := by
  intro dp1 dp2 q s0 v0 v1 hi64 s etaI hs0 hs1 he0 he1
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set s0R : ℝ := Q - 1; set s1R : ℝ := Real.sqrt (Q ^ 2 - 1)
  set dp1R : ℝ := (sp.p1i : ℝ) - (sp.p1j : ℝ); set dp2R : ℝ := (sp.p2i : ℝ) - (sp.p2j : ℝ)
  have hdiag := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.boundary_diag_upper sp (s := s) (b := betaOfS Q s) he0 he1
  dsimp only at hdiag
  have hrat_add : ∀ a b : Rat, ((NativeKernel.VoronoiK2.ratAdd a b : Rat) : ℝ) = (a : ℝ) + (b : ℝ) := fun a b => by rw [nk_ratAdd_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratAdd_cast a b
  have hrat_sub : ∀ a b : Rat, ((NativeKernel.VoronoiK2.ratSub a b : Rat) : ℝ) = (a : ℝ) - (b : ℝ) := fun a b => by rw [nk_ratSub_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratSub_cast a b
  have hrat_mul : ∀ a b : Rat, ((NativeKernel.VoronoiK2.ratMul a b : Rat) : ℝ) = (a : ℝ) * (b : ℝ) := fun a b => by rw [nk_ratMul_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratMul_cast a b
  have hrat_div : ∀ a b : Rat, b.num ≠ 0 → ((NativeKernel.VoronoiK2.ratDiv a b : Rat) : ℝ) = (a : ℝ) / (b : ℝ) := fun a b hb => by rw [nk_ratDiv_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratDiv_cast a b hb
  have hrat_neg : ∀ a : Rat, ((NativeKernel.VoronoiK2.ratNeg a : Rat) : ℝ) = -(a : ℝ) := fun a => by rw [nk_ratNeg_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratNeg_cast a
  have hnum_nn : ∀ r : Rat, 0 ≤ r.num ↔ 0 ≤ (r : ℝ) := fun r => by
    rw [Rat.cast_def]; exact ⟨fun h => div_nonneg (by exact_mod_cast h) (Nat.cast_nonneg _),
      fun h => by exact_mod_cast ((mul_nonneg h (Nat.cast_nonneg r.den)).trans_eq (div_mul_cancel₀ _ (by exact_mod_cast r.den_nz)))⟩
  have hw_zero : (sp.wi : ℝ) + (sp.wj : ℝ) = 0 := by
    have hnum : (NativeKernel.VoronoiK2.ratAdd sp.wi sp.wj).num = 0 := beq_iff_eq.mp hw0
    have h0 : ((NativeKernel.VoronoiK2.ratAdd sp.wi sp.wj : Rat) : ℝ) = 0 := by rw [Rat.cast_def, hnum]; simp
    linarith only [h0, hrat_add sp.wi sp.wj]
  have hqR : ((q : Rat) : ℝ) = Q := by
    have hpos : (0 : Int) < sp.qDen := by
      unfold NativeKernel.VoronoiK2.BoundarySpec.toIv at hp_src; dsimp only [toNKBoundarySpec] at hp_src
      by_contra hc; simp [not_lt.mp hc] at hp_src
    dsimp only [q]; rw [Rat.mkRat_eq_div]; push_cast
    rw [show (sp.qDen.toNat : ℝ) = (sp.qDen : ℝ) by exact_mod_cast Int.toNat_of_nonneg hpos.le]
  have hs0R : ((s0 : Rat) : ℝ) = s0R := by dsimp only [s0]; rw [hrat_sub, hqR, nk_mkRat_one_cast]
  have hdp1R : ((dp1 : Rat) : ℝ) = dp1R := by dsimp only [dp1]; exact hrat_sub _ _
  have hdp2R : ((dp2 : Rat) : ℝ) = dp2R := by dsimp only [dp2]; exact hrat_sub _ _
  have hof_c : ∀ r : Rat, (trFIv (NativeKernel.VoronoiK2.FixedIv.ofRat r)).Contains (r : ℝ) := fun r => by rw [trFIv_ofRat]; exact FixedIv.ofRat_contains r
  have hv0_hi : -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi + dp1R * s0R + dp2R * s0R ^ 2 ≤ (v0.hi : ℝ) / (S : ℝ) := by
    have hc := FixedIv.add_contains hfp.cNegMinPPi (hof_c (NativeKernel.VoronoiK2.ratAdd (NativeKernel.VoronoiK2.ratMul dp1 s0)
      (NativeKernel.VoronoiK2.ratMul dp2 (NativeKernel.VoronoiK2.ratMul s0 s0))))
    have hval : ((NativeKernel.VoronoiK2.ratAdd (NativeKernel.VoronoiK2.ratMul dp1 s0)
        (NativeKernel.VoronoiK2.ratMul dp2 (NativeKernel.VoronoiK2.ratMul s0 s0)) : Rat) : ℝ) = dp1R * s0R + dp2R * s0R ^ 2 := by
      simp only [hrat_add, hrat_mul, hdp1R, hdp2R, hs0R]; ring
    rw [hval] at hc; have ht := hc.2; dsimp only [trBoundaryIv] at ht; rw [← trFIv_add] at ht; dsimp only [trFIv] at ht; linarith only [ht]
  have hv1_hi : -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi + dp1R * s1R + dp2R * s1R ^ 2 ≤ (v1.hi : ℝ) / (S : ℝ) := by
    have hm1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (hof_c dp1) hfp.cSMax
    have hsq := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hfp.cSMax
    have hm2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (hof_c dp2) hsq
    have hc := FixedIv.add_contains hfp.cNegMinPPi (FixedIv.add_contains hm1 hm2)
    rw [hdp1R, hdp2R] at hc; have ht := hc.2; dsimp only [trBoundaryIv] at ht
    rw [← trFIv_sq, ← trFIv_mul, ← trFIv_mul, ← trFIv_add, ← trFIv_add] at ht; dsimp only [trFIv] at ht
    linarith only [ht]
  have hquad : -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi + dp1R * s + dp2R * s ^ 2 ≤ (hi64 : ℝ) / (S : ℝ) := by
    dsimp only [hi64]
    by_cases hdp2 : 0 ≤ dp2.num
    · rw [ite_eq_left hdp2]
      have hdp2_nn : 0 ≤ dp2R := by rw [← hdp2R]; exact (hnum_nn _).mp hdp2
      have hconv : dp1R * s + dp2R * s ^ 2 ≤ max (dp1R * s0R + dp2R * s0R ^ 2) (dp1R * s1R + dp2R * s1R ^ 2) := by
        by_cases hc : 0 ≤ dp1R + dp2R * (s + s1R)
        · exact le_max_of_le_right (by
            have hid : dp1R * s1R + dp2R * s1R ^ 2 - (dp1R * s + dp2R * s ^ 2) = (s1R - s) * (dp1R + dp2R * (s + s1R)) := by ring
            have hmul : 0 ≤ (s1R - s) * (dp1R + dp2R * (s + s1R)) := mul_nonneg (sub_nonneg.mpr hs1) hc
            linarith only [hid, hmul])
        · have hc' : dp1R + dp2R * (s + s0R) ≤ 0 := by
            have hmul : dp2R * (s + s0R) ≤ dp2R * (s + s1R) := mul_le_mul_of_nonneg_left (by linarith only [hs0, hs1]) hdp2_nn
            linarith only [hc, hmul]
          exact le_max_of_le_left (by
            have hid : dp1R * s0R + dp2R * s0R ^ 2 - (dp1R * s + dp2R * s ^ 2) = (s - s0R) * -(dp1R + dp2R * (s + s0R)) := by ring
            have hmul : 0 ≤ (s - s0R) * -(dp1R + dp2R * (s + s0R)) := mul_nonneg (sub_nonneg.mpr hs0) (neg_nonneg.mpr hc')
            linarith only [hid, hmul])
      rw [Int.cast_max, max_div_of_nonneg FixedIv.S_pos_real.le]
      rcases max_choice (dp1R * s0R + dp2R * s0R ^ 2) (dp1R * s1R + dp2R * s1R ^ 2) with hm | hm
      · exact le_max_of_le_left (by linarith only [hconv, hm, hv0_hi])
      · exact le_max_of_le_right (by linarith only [hconv, hm, hv1_hi])
    · rw [ite_eq_right hdp2]
      have hdp2_neg : dp2R < 0 := by
        have : (dp2 : ℝ) < 0 := by
          rw [Rat.cast_def]; exact div_neg_of_neg_of_pos (by exact_mod_cast lt_of_not_ge hdp2) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Rat.den_nz _)))
        rwa [hdp2R] at this
      have hg0_eq : ((NativeKernel.VoronoiK2.ratAdd dp1 (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) (NativeKernel.VoronoiK2.ratMul dp2 s0)) : Rat) : ℝ) = dp1R + 2 * dp2R * s0R := by
        simp only [hrat_add, hrat_mul, hdp1R, hdp2R, hs0R, nk_mkRat_two_cast]; ring
      by_cases hg0 : (NativeKernel.VoronoiK2.ratAdd dp1 (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) (NativeKernel.VoronoiK2.ratMul dp2 s0))).num ≤ 0
      · rw [ite_eq_left hg0]
        have hg0R : dp1R + 2 * dp2R * s0R ≤ 0 := by
          have h0 : ((NativeKernel.VoronoiK2.ratAdd dp1 (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) (NativeKernel.VoronoiK2.ratMul dp2 s0)) : Rat) : ℝ) ≤ 0 := by
            rw [Rat.cast_def]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hg0) (Nat.cast_nonneg _)
          rwa [hg0_eq] at h0
        have hid : dp1R * s0R + dp2R * s0R ^ 2 - (dp1R * s + dp2R * s ^ 2) =
            (s - s0R) * (-(dp1R + 2 * dp2R * s0R) + (-dp2R) * (s - s0R)) := by ring
        have hnn : 0 ≤ (s - s0R) * (-(dp1R + 2 * dp2R * s0R) + (-dp2R) * (s - s0R)) :=
          mul_nonneg (sub_nonneg.mpr hs0) (add_nonneg (neg_nonneg.mpr hg0R) (mul_nonneg (neg_nonneg.mpr hdp2_neg.le) (sub_nonneg.mpr hs0)))
        linarith only [hv0_hi, hid, hnn]
      · rw [ite_eq_right hg0]
        by_cases hg1 : 0 ≤ (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.ofRat dp1)
            (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) dp2)) p.sMax)).lo
        · rw [ite_eq_left hg1]
          have hg1C := FixedIv.add_contains (hof_c dp1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (hof_c (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) dp2)) hfp.cSMax)
          have hg1R : 0 ≤ dp1R + 2 * dp2R * s1R := by
            have hlo : 0 ≤ ((NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.ofRat dp1)
                (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) dp2)) p.sMax)).lo : ℝ) / (S : ℝ) :=
              div_nonneg (by exact_mod_cast hg1) FixedIv.S_pos_real.le
            have ht := hg1C.1; dsimp only [trBoundaryIv] at ht; rw [← trFIv_mul, ← trFIv_add] at ht; dsimp only [trFIv] at ht
            rw [hdp1R, hrat_mul, nk_mkRat_two_cast, hdp2R] at ht
            linarith only [hlo, ht]
          have hid : dp1R * s1R + dp2R * s1R ^ 2 - (dp1R * s + dp2R * s ^ 2) =
              (s1R - s) * ((dp1R + 2 * dp2R * s1R) + (-dp2R) * (s1R - s)) := by ring
          have hnn : 0 ≤ (s1R - s) * ((dp1R + 2 * dp2R * s1R) + (-dp2R) * (s1R - s)) :=
            mul_nonneg (sub_nonneg.mpr hs1) (add_nonneg hg1R (mul_nonneg (neg_nonneg.mpr hdp2_neg.le) (sub_nonneg.mpr hs1)))
          linarith only [hv1_hi, hid, hnn]
        · rw [ite_eq_right hg1]
          have hstarC := FixedIv.add_contains hfp.cNegMinPPi (hof_c (NativeKernel.VoronoiK2.ratDiv
            (NativeKernel.VoronoiK2.ratNeg (NativeKernel.VoronoiK2.ratMul dp1 dp1)) (NativeKernel.VoronoiK2.ratMul (mkRat 4 1) dp2)))
          have hden_nz : (NativeKernel.VoronoiK2.ratMul (mkRat 4 1) dp2).num ≠ 0 := by
            intro hz
            have h0 : ((NativeKernel.VoronoiK2.ratMul (mkRat 4 1) dp2 : Rat) : ℝ) = 0 := by rw [Rat.cast_def, hz]; simp
            rw [hrat_mul, nk_mkRat_four_cast, hdp2R] at h0; linarith only [h0, hdp2_neg]
          have hval : ((NativeKernel.VoronoiK2.ratDiv (NativeKernel.VoronoiK2.ratNeg (NativeKernel.VoronoiK2.ratMul dp1 dp1))
              (NativeKernel.VoronoiK2.ratMul (mkRat 4 1) dp2) : Rat) : ℝ) = -(dp1R ^ 2) / (4 * dp2R) := by
            rw [hrat_div _ _ hden_nz, hrat_neg, hrat_mul, hrat_mul, hdp1R, hdp2R, nk_mkRat_four_cast]; ring
          rw [hval] at hstarC
          have hcomp : dp1R * s + dp2R * s ^ 2 ≤ -(dp1R ^ 2) / (4 * dp2R) := by
            have hne : dp2R ≠ 0 := hdp2_neg.ne
            have hid : -(dp1R ^ 2) / (4 * dp2R) - (dp1R * s + dp2R * s ^ 2) = -dp2R * (s + dp1R / (2 * dp2R)) ^ 2 := by field_simp [hne]; ring
            have hnn : 0 ≤ -dp2R * (s + dp1R / (2 * dp2R)) ^ 2 := mul_nonneg (neg_nonneg.mpr hdp2_neg.le) (sq_nonneg _)
            linarith only [hid, hnn]
          have ht := hstarC.2; dsimp only [trBoundaryIv] at ht; rw [← trFIv_add] at ht; dsimp only [trFIv] at ht
          linarith only [ht, hcomp]
  rw [show ((sp.wi : ℝ) + (sp.wj : ℝ)) * (betaOfS Q s - alphaMax Q) = 0 by rw [hw_zero, zero_mul]] at hdiag
  linarith only [hdiag, hquad]

theorem nk_checkBoundaryDiag_w0_sound {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {boundRaw : Int}
    (hw0 : ((NativeKernel.VoronoiK2.ratAdd sp.wi sp.wj).num == 0) = true)
    (h : NativeKernel.VoronoiK2.checkBoundaryDiag (toNKBoundarySpec sp) p boundRaw = true)
    {s etaI : ℝ}
    (hs0 : (sp.qNum : ℝ) / (sp.qDen : ℝ) - 1 ≤ s)
    (hs1 : s ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
    (he0 : 0 ≤ etaI) (he1 : etaI ≤ Real.pi) :
    boundaryObj sp s s (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s)
      (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) 0 etaI ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hdiag := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.boundary_diag_upper sp (s := s) (b := betaOfS Q s) he0 he1
  dsimp only at hdiag
  unfold NativeKernel.VoronoiK2.checkBoundaryDiag at h
  dsimp only [toNKBoundarySpec] at h
  simp only [hw0, ↓reduceIte] at h
  · set s0R : ℝ := Q - 1; set s1R : ℝ := Real.sqrt (Q ^ 2 - 1)
    set dp1R : ℝ := (sp.p1i : ℝ) - (sp.p1j : ℝ); set dp2R : ℝ := (sp.p2i : ℝ) - (sp.p2j : ℝ)
    have hqR : ((mkRat sp.qNum sp.qDen.toNat : Rat) : ℝ) = Q := by
      have hpos : (0 : Int) < sp.qDen := by
        unfold NativeKernel.VoronoiK2.BoundarySpec.toIv at hp_src; dsimp only [toNKBoundarySpec] at hp_src
        by_contra hc; simp [not_lt.mp hc] at hp_src
      rw [Rat.mkRat_eq_div]; push_cast
      rw [show (sp.qDen.toNat : ℝ) = (sp.qDen : ℝ) by exact_mod_cast Int.toNat_of_nonneg hpos.le]
    have hrat_add : ∀ a b : Rat, ((NativeKernel.VoronoiK2.ratAdd a b : Rat) : ℝ) = (a : ℝ) + (b : ℝ) := fun a b => by rw [nk_ratAdd_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratAdd_cast a b
    have hrat_sub : ∀ a b : Rat, ((NativeKernel.VoronoiK2.ratSub a b : Rat) : ℝ) = (a : ℝ) - (b : ℝ) := fun a b => by rw [nk_ratSub_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratSub_cast a b
    have hrat_mul : ∀ a b : Rat, ((NativeKernel.VoronoiK2.ratMul a b : Rat) : ℝ) = (a : ℝ) * (b : ℝ) := fun a b => by rw [nk_ratMul_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratMul_cast a b
    have hrat_div : ∀ a b : Rat, b.num ≠ 0 → ((NativeKernel.VoronoiK2.ratDiv a b : Rat) : ℝ) = (a : ℝ) / (b : ℝ) := fun a b hb => by rw [nk_ratDiv_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratDiv_cast a b hb
    have hrat_neg : ∀ a : Rat, ((NativeKernel.VoronoiK2.ratNeg a : Rat) : ℝ) = -(a : ℝ) := fun a => by rw [nk_ratNeg_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratNeg_cast a
    have hrat_le : ∀ a b : Rat, NativeKernel.VoronoiK2.ratLe a b = true ↔ (a : ℝ) ≤ (b : ℝ) := fun a b => by rw [nk_ratLe_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratLe_iff a b
    have hw_zero : (sp.wi : ℝ) + (sp.wj : ℝ) = 0 := by
      have hnum : (NativeKernel.VoronoiK2.ratAdd sp.wi sp.wj).num = 0 := beq_iff_eq.mp hw0
      have h0 : ((NativeKernel.VoronoiK2.ratAdd sp.wi sp.wj : Rat) : ℝ) = 0 := by rw [Rat.cast_def, hnum]; simp
      linarith only [h0, hrat_add sp.wi sp.wj]
    have hof_c : ∀ q : Rat, (trFIv (NativeKernel.VoronoiK2.FixedIv.ofRat q)).Contains (q : ℝ) := fun q => by rw [trFIv_ofRat]; exact FixedIv.ofRat_contains q
    have hmul_c : ∀ q : Rat, (trFIv (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat q) p.sMax)).Contains ((q : ℝ) * s1R) := fun q => by
      rw [trFIv_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (hof_c q) hfp.cSMax
    have hnum_nn : ∀ q : Rat, 0 ≤ q.num ↔ 0 ≤ (q : ℝ) := fun q => by
      rw [Rat.cast_def]; exact ⟨fun h => div_nonneg (by exact_mod_cast h) (Nat.cast_nonneg _),
        fun h => by exact_mod_cast ((mul_nonneg h (Nat.cast_nonneg q.den)).trans_eq (div_mul_cancel₀ _ (by exact_mod_cast q.den_nz)))⟩
    have hv0_hi : -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi + dp1R * s0R + dp2R * s0R ^ 2 ≤
        ((NativeKernel.VoronoiK2.FixedIv.add p.negMinPPi (NativeKernel.VoronoiK2.FixedIv.ofRat
          (NativeKernel.VoronoiK2.ratAdd (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)
            (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1)))
          (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)
            (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1))
              (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1))))))).hi : ℝ) / (S : ℝ) := by
      have hc := FixedIv.add_contains hfp.cNegMinPPi (hof_c (NativeKernel.VoronoiK2.ratAdd (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)
            (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1)))
          (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)
            (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1))
              (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1))))))
      have hval : ((NativeKernel.VoronoiK2.ratAdd (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)
            (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1)))
          (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)
            (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1))
              (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1)))) : Rat) : ℝ) = dp1R * s0R + dp2R * s0R ^ 2 := by
        simp only [hrat_add, hrat_mul, hrat_sub, hqR, nk_mkRat_one_cast]; dsimp only [dp1R, dp2R, s0R]; ring
      rw [hval] at hc; have hthis := hc.2; dsimp only [trBoundaryIv] at hthis; rw [← trFIv_add] at hthis; dsimp only [trFIv] at hthis; linarith only [hthis]
    have hv1_ok : (let dp1 := NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j
        let dp2 := NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j
        let bRem : Rat := mkRat (boundRaw - p.negMinPPi.hi) S.toNat
        let sMaxSq := NativeKernel.VoronoiK2.ratSub (NativeKernel.VoronoiK2.ratMul (mkRat sp.qNum sp.qDen.toNat) (mkRat sp.qNum sp.qDen.toNat)) (mkRat 1 1)
        let rem := NativeKernel.VoronoiK2.ratSub bRem (NativeKernel.VoronoiK2.ratMul dp2 sMaxSq)
        let lhs := NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratMul dp1 dp1) sMaxSq
        let rhs := NativeKernel.VoronoiK2.ratMul rem rem
        if 0 ≤ dp1.num then decide (0 ≤ rem.num) && NativeKernel.VoronoiK2.ratLe lhs rhs
        else decide (0 ≤ rem.num) || NativeKernel.VoronoiK2.ratLe rhs lhs) = true →
        -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi + dp1R * s1R + dp2R * s1R ^ 2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
      intro hv1
      have hs1_sq : s1R ^ 2 = Q ^ 2 - 1 := Real.sq_sqrt (by nlinarith [hfp.hQ])
      have hs1_nn : 0 ≤ s1R := Real.sqrt_nonneg _
      have hbRemR : ((mkRat (boundRaw - p.negMinPPi.hi) S.toNat : Rat) : ℝ) = ((boundRaw : ℝ) - (p.negMinPPi.hi : ℝ)) / (S : ℝ) := by
        rw [Rat.mkRat_eq_div]; push_cast
        rw [show (S.toNat : ℝ) = (S : ℝ) by exact_mod_cast Int.toNat_of_nonneg FixedIv.S_pos.le]
      have hrem_eq : ((NativeKernel.VoronoiK2.ratSub (mkRat (boundRaw - p.negMinPPi.hi) S.toNat)
          (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)
            (NativeKernel.VoronoiK2.ratSub (NativeKernel.VoronoiK2.ratMul (mkRat sp.qNum sp.qDen.toNat) (mkRat sp.qNum sp.qDen.toNat)) (mkRat 1 1))) : Rat) : ℝ) =
          ((boundRaw : ℝ) - (p.negMinPPi.hi : ℝ)) / (S : ℝ) - dp2R * s1R ^ 2 := by
        simp only [hrat_sub, hrat_mul, hbRemR, hqR, hs1_sq, nk_mkRat_one_cast]; dsimp only [dp2R]; ring
      have hlhs_eq : ((NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)
            (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j))
          (NativeKernel.VoronoiK2.ratSub (NativeKernel.VoronoiK2.ratMul (mkRat sp.qNum sp.qDen.toNat) (mkRat sp.qNum sp.qDen.toNat)) (mkRat 1 1)) : Rat) : ℝ) = (dp1R * s1R) ^ 2 := by
        simp only [hrat_mul, hrat_sub, hqR, nk_mkRat_one_cast]; dsimp only [dp1R]; rw [mul_pow, hs1_sq]; ring
      have hdp1_le : dp1R * s1R ≤ ((boundRaw : ℝ) - (p.negMinPPi.hi : ℝ)) / (S : ℝ) - dp2R * s1R ^ 2 := by
        set remR : ℝ := ((boundRaw : ℝ) - (p.negMinPPi.hi : ℝ)) / (S : ℝ) - dp2R * s1R ^ 2
        dsimp only at hv1
        by_cases hdp : 0 ≤ (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j).num
        · simp only [hdp, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv1
          have hrem_nn : 0 ≤ remR := by
            have h1 := (hnum_nn _).mp hv1.1; rwa [hrem_eq] at h1
          have hsq_le : (dp1R * s1R) ^ 2 ≤ remR ^ 2 := by
            have := (hrat_le _ _).mp hv1.2; rw [hlhs_eq, hrat_mul, hrem_eq] at this; linarith only [this]
          have hdp1_nn : 0 ≤ dp1R := by
            have h1 := (hnum_nn _).mp hdp; rwa [hrat_sub] at h1
          nlinarith [mul_nonneg hdp1_nn hs1_nn]
        · simp only [hdp, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hv1
          have hdp1_neg : dp1R * s1R ≤ 0 := by
            have hlt : (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j : ℝ) ≤ 0 := by
              rw [Rat.cast_def]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (lt_of_not_ge hdp).le) (Nat.cast_nonneg _)
            rw [hrat_sub] at hlt; exact mul_nonpos_of_nonpos_of_nonneg hlt hs1_nn
          rcases hv1 with hrn | hle
          · have hrem_nn : 0 ≤ remR := by
              have h1 := (hnum_nn _).mp hrn; rwa [hrem_eq] at h1
            linarith only [hdp1_neg, hrem_nn]
          · have hsq_le : remR ^ 2 ≤ (dp1R * s1R) ^ 2 := by
              have := (hrat_le _ _).mp hle; rw [hlhs_eq, hrat_mul, hrem_eq] at this; linarith only [this]
            by_cases hr : 0 ≤ remR
            · linarith only [hdp1_neg, hr]
            · nlinarith [mul_nonneg (show 0 ≤ -remR by linarith only [hr]) (show 0 ≤ -(dp1R * s1R) by linarith only [hdp1_neg])]
      rw [sub_div] at hdp1_le
      have hcnp := hfp.cNegMinPPi.2; dsimp only [trBoundaryIv, trFIv] at hcnp
      linarith only [hdp1_le, hcnp]
    have hquad_ok : -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi + dp1R * s + dp2R * s ^ 2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
      have hconv_pos : 0 ≤ dp2R → dp1R * s + dp2R * s ^ 2 ≤ max (dp1R * s0R + dp2R * s0R ^ 2) (dp1R * s1R + dp2R * s1R ^ 2) := fun hdp2_nn => by
        by_cases hc : dp1R + dp2R * (s + s1R) ≥ 0
        · exact le_max_of_le_right (by
            have hid : dp1R * s1R + dp2R * s1R ^ 2 - (dp1R * s + dp2R * s ^ 2) = (s1R - s) * (dp1R + dp2R * (s + s1R)) := by ring
            have hmul : 0 ≤ (s1R - s) * (dp1R + dp2R * (s + s1R)) := mul_nonneg (sub_nonneg.mpr hs1) hc
            linarith only [hid, hmul])
        · have hc' : dp1R + dp2R * (s + s0R) ≤ 0 := by
            have hle : s0R ≤ s1R := hs0.trans hs1
            have hmul : dp2R * (s + s0R) ≤ dp2R * (s + s1R) := mul_le_mul_of_nonneg_left (by linarith only [hle]) hdp2_nn
            linarith only [hc, hmul]
          exact le_max_of_le_left (by
            have hid : dp1R * s0R + dp2R * s0R ^ 2 - (dp1R * s + dp2R * s ^ 2) = (s - s0R) * -(dp1R + dp2R * (s + s0R)) := by ring
            have hmul : 0 ≤ (s - s0R) * -(dp1R + dp2R * (s + s0R)) := mul_nonneg (sub_nonneg.mpr hs0) (neg_nonneg.mpr hc')
            linarith only [hid, hmul])
      by_cases hdp2 : 0 ≤ (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j).num
      · simp only [hdp2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        have hdp2_nn : 0 ≤ dp2R := by rw [show dp2R = (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j : ℝ) from (hrat_sub _ _).symm]; exact (hnum_nn _).mp hdp2
        have h0_le : -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi + dp1R * s0R + dp2R * s0R ^ 2 ≤ (boundRaw : ℝ) / (S : ℝ) :=
          hv0_hi.trans (div_le_div_of_nonneg_right (by exact_mod_cast h.1) FixedIv.S_pos_real.le)
        have h1_le := hv1_ok h.2
        rcases max_choice (dp1R * s0R + dp2R * s0R ^ 2) (dp1R * s1R + dp2R * s1R ^ 2) with hm | hm <;>
          linarith only [hconv_pos hdp2_nn, hm, h0_le, h1_le]
      · simp only [hdp2, ↓reduceIte] at h
        have hdp2_neg : dp2R < 0 := by
          have : (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j : ℝ) < 0 := by
            rw [Rat.cast_def]; exact div_neg_of_neg_of_pos (by exact_mod_cast lt_of_not_ge hdp2) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Rat.den_nz _)))
          rwa [hrat_sub] at this
        have hg0_eq : ((NativeKernel.VoronoiK2.ratAdd (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)
            (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)
              (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1)))) : Rat) : ℝ) = dp1R + 2 * dp2R * s0R := by
          simp only [hrat_add, hrat_sub, hrat_mul, hqR, nk_mkRat_one_cast, nk_mkRat_two_cast]; dsimp only [dp1R, dp2R, s0R]; ring
        by_cases hvs : (NativeKernel.VoronoiK2.FixedIv.add p.negMinPPi (NativeKernel.VoronoiK2.FixedIv.ofRat
            (NativeKernel.VoronoiK2.ratDiv
              (NativeKernel.VoronoiK2.ratNeg (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j) (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)))
              (NativeKernel.VoronoiK2.ratMul (mkRat 4 1) (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j))))).hi ≤ boundRaw
        · have hstarC := FixedIv.add_contains hfp.cNegMinPPi (hof_c (NativeKernel.VoronoiK2.ratDiv
            (NativeKernel.VoronoiK2.ratNeg (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j) (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)))
            (NativeKernel.VoronoiK2.ratMul (mkRat 4 1) (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j))))
          have hval : ((NativeKernel.VoronoiK2.ratDiv
              (NativeKernel.VoronoiK2.ratNeg (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j) (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)))
              (NativeKernel.VoronoiK2.ratMul (mkRat 4 1) (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)) : Rat) : ℝ) = -(dp1R ^ 2) / (4 * dp2R) := by
            have hden_nz : (NativeKernel.VoronoiK2.ratMul (mkRat 4 1) (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)).num ≠ 0 := by
              intro hz
              have h0 : ((NativeKernel.VoronoiK2.ratMul (mkRat 4 1) (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j) : Rat) : ℝ) = 0 := by
                rw [Rat.cast_def, hz]; simp
              rw [hrat_mul, hrat_sub, nk_mkRat_four_cast] at h0
              dsimp only [dp2R] at hdp2_neg; linarith only [h0, hdp2_neg]
            simp only [hrat_div _ _ hden_nz, hrat_neg, hrat_mul, hrat_sub, nk_mkRat_four_cast]; dsimp only [dp1R, dp2R]; ring
          rw [hval] at hstarC
          have hcomp : dp1R * s + dp2R * s ^ 2 ≤ -(dp1R ^ 2) / (4 * dp2R) := by
            have hne : dp2R ≠ 0 := hdp2_neg.ne
            have hid : -(dp1R ^ 2) / (4 * dp2R) - (dp1R * s + dp2R * s ^ 2) = -dp2R * (s + dp1R / (2 * dp2R)) ^ 2 := by field_simp [hne]; ring
            have hnn : 0 ≤ -dp2R * (s + dp1R / (2 * dp2R)) ^ 2 := mul_nonneg (neg_nonneg.mpr hdp2_neg.le) (sq_nonneg _)
            linarith only [hid, hnn]
          have hst := hstarC.2; dsimp only [trBoundaryIv] at hst; rw [← trFIv_add] at hst; dsimp only [trFIv] at hst
          have hbr := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hvs) FixedIv.S_pos_real.le
          linarith only [hst, hbr, hcomp]
        · simp only [hvs, ↓reduceIte] at h
          by_cases hg0 : (NativeKernel.VoronoiK2.ratAdd (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)
              (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)
                (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1))))).num ≤ 0
          · simp only [hg0, ↓reduceIte, decide_eq_true_eq] at h
            have hg0R : dp1R + 2 * dp2R * s0R ≤ 0 := by
              have h0 : ((NativeKernel.VoronoiK2.ratAdd (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j)
                  (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) (NativeKernel.VoronoiK2.ratMul (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)
                    (NativeKernel.VoronoiK2.ratSub (mkRat sp.qNum sp.qDen.toNat) (mkRat 1 1)))) : Rat) : ℝ) ≤ 0 := by
                rw [Rat.cast_def]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hg0) (Nat.cast_nonneg _)
              rwa [hg0_eq] at h0
            have h0_le : -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi + dp1R * s0R + dp2R * s0R ^ 2 ≤ (boundRaw : ℝ) / (S : ℝ) :=
              hv0_hi.trans (div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr h) FixedIv.S_pos_real.le)
            have hid : dp1R * s0R + dp2R * s0R ^ 2 - (dp1R * s + dp2R * s ^ 2) =
                (s - s0R) * (-(dp1R + 2 * dp2R * s0R) + (-dp2R) * (s - s0R)) := by ring
            have hnn : 0 ≤ (s - s0R) * (-(dp1R + 2 * dp2R * s0R) + (-dp2R) * (s - s0R)) :=
              mul_nonneg (sub_nonneg.mpr hs0) (add_nonneg (neg_nonneg.mpr hg0R) (mul_nonneg (neg_nonneg.mpr hdp2_neg.le) (sub_nonneg.mpr hs0)))
            linarith only [h0_le, hid, hnn]
          · simp only [hg0, ↓reduceIte] at h
            by_cases hg1 : 0 ≤ (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j))
                (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j))) p.sMax)).lo
            · simp only [hg1, ↓reduceIte] at h
              have hg1C := FixedIv.add_contains (hof_c (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j))
                (hmul_c (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j)))
              have hg1R : 0 ≤ dp1R + 2 * dp2R * s1R := by
                have hlo : 0 ≤ ((NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK2.ratSub sp.p1i sp.p1j))
                    (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK2.ratMul (mkRat 2 1) (NativeKernel.VoronoiK2.ratSub sp.p2i sp.p2j))) p.sMax)).lo : ℝ) / (S : ℝ) :=
                  div_nonneg (by exact_mod_cast hg1) FixedIv.S_pos_real.le
                have hval := hg1C.1; rw [← trFIv_add] at hval; dsimp only [trFIv] at hval
                simp only [hrat_sub, hrat_mul, nk_mkRat_two_cast] at hval
                dsimp only [dp1R, dp2R] at hval ⊢; linarith only [hlo, hval]
              have h1_le := hv1_ok h
              have hid : dp1R * s1R + dp2R * s1R ^ 2 - (dp1R * s + dp2R * s ^ 2) =
                  (s1R - s) * ((dp1R + 2 * dp2R * s1R) + (-dp2R) * (s1R - s)) := by ring
              have hnn : 0 ≤ (s1R - s) * ((dp1R + 2 * dp2R * s1R) + (-dp2R) * (s1R - s)) :=
                mul_nonneg (sub_nonneg.mpr hs1) (add_nonneg hg1R (mul_nonneg (neg_nonneg.mpr hdp2_neg.le) (sub_nonneg.mpr hs1)))
              linarith only [h1_le, hid, hnn]
            · simp only [hg1, ↓reduceIte] at h; cases h
    rw [show ((sp.wi : ℝ) + (sp.wj : ℝ)) * (betaOfS Q s - alphaMax Q) = 0 by rw [hw_zero, zero_mul]] at hdiag
    linarith only [hdiag, hquad_ok]

theorem nk_checkBoundaryDiag_sound {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {boundRaw : Int}
    (h : NativeKernel.VoronoiK2.checkBoundaryDiag (toNKBoundarySpec sp) p boundRaw = true)
    {s etaI : ℝ}
    (hs0 : (sp.qNum : ℝ) / (sp.qDen : ℝ) - 1 ≤ s)
    (hs1 : s ≤ Real.sqrt (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 - 1))
    (he0 : 0 ≤ etaI) (he1 : etaI ≤ Real.pi) :
    boundaryObj sp s s (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s)
      (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) s) 0 etaI ≤ (boundRaw : ℝ) / (S : ℝ) := by
  by_cases hw0 : ((NativeKernel.VoronoiK2.ratAdd sp.wi sp.wj).num == 0) = true
  · exact nk_checkBoundaryDiag_w0_sound hp_src hw0 h hs0 hs1 he0 he1
  · have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
    set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    have hdiag := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.boundary_diag_upper sp (s := s) (b := betaOfS Q s) he0 he1
    dsimp only at hdiag
    unfold NativeKernel.VoronoiK2.checkBoundaryDiag at h
    dsimp only [toNKBoundarySpec] at h
    simp only [Bool.eq_false_iff.mpr hw0, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨x, hxI, hs_eq, hb_eq⟩ := exists_x_of_s hfp.hQ hs0 hs1
    have hwl := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.worklist1Aux_sound
      (step := fun b => trStepRes trBox1 (NativeKernel.VoronoiK2.boundaryDiagStep p boundRaw ⟨⟨b.x.lo, b.x.hi⟩⟩))
      (BoxOk := fun bx => ∀ t, 0 ≤ t → t ≤ xMax Q → bx.Contains t →
        -(min (sp.pi : ℝ) (sp.pj : ℝ)) * Real.pi +
          ((sp.p1i : ℝ) - (sp.p1j : ℝ)) * sOfX Q t +
          ((sp.p2i : ℝ) - (sp.p2j : ℝ)) * sOfX Q t ^ 2 +
          ((sp.wi : ℝ) + (sp.wj : ℝ)) * (betaOfX Q t - alphaMax Q) ≤ (boundRaw : ℝ) / (S : ℝ))
      (fun bx hok => by
        cases hs : NativeKernel.VoronoiK2.boundaryDiagStep p boundRaw ⟨⟨bx.x.lo, bx.x.hi⟩⟩ with
        | ok => exact (nk_boundaryDiagStep_sound hp_src).1 hs
        | refute => rw [hs] at hok; cases hok
        | split _ _ => rw [hs] at hok; cases hok)
      (fun bx ax b' hsp hok => by
        cases hs : NativeKernel.VoronoiK2.boundaryDiagStep p boundRaw ⟨⟨bx.x.lo, bx.x.hi⟩⟩ with
        | ok => rw [hs] at hsp; cases hsp
        | refute => rw [hs] at hsp; cases hsp
        | split ax' b0 =>
          rw [hs] at hsp; dsimp only [trStepRes] at hsp; cases hsp
          exact (nk_boundaryDiagStep_sound hp_src).2 _ _ hs hok)
      (fun bx h1 h2 t ht0 htdm hbx =>
        (le_total t ((bx.x.midpoint : ℝ) / (S : ℝ))).elim (fun hle => h1 t ht0 htdm ⟨hbx.1, hle⟩) (fun hge => h2 t ht0 htdm ⟨hge, hbx.2⟩))
      512 [(32, trBox1 ⟨⟨0, p.dMax.hi⟩⟩)]
      (by
        have heq_wl := nk_worklist1Aux_eq (NativeKernel.VoronoiK2.boundaryDiagStep p boundRaw)
          (fun b => trStepRes trBox1 (NativeKernel.VoronoiK2.boundaryDiagStep p boundRaw ⟨⟨b.x.lo, b.x.hi⟩⟩))
          (fun _ => rfl) 512 [(32, ⟨⟨0, p.dMax.hi⟩⟩)]
        simpa [List.map] using heq_wl.symm.trans h)
      (32, trBox1 ⟨⟨0, p.dMax.hi⟩⟩) (by simp)
    have hval := hwl x hxI.1 hxI.2 ⟨by change ((0 : Int) : ℝ) / (S : ℝ) ≤ x; rw [Int.cast_zero, zero_div]; exact hxI.1, hxI.2.trans hfp.cDMax.2⟩
    have hbe : betaOfX Q x = betaOfS Q (sOfX Q x) := betaOfX_eq_betaOfS hfp.hQ hxI.1 hxI.2
    rw [hbe] at hval
    have hse : sOfX Q x = s := hs_eq
    rw [hse] at hval
    exact hdiag.trans hval

theorem bnd_split_cover {iv : FixedIv} {x : ℝ} (hx : iv.Contains x) :
    iv.split.1.Contains x ∨ iv.split.2.Contains x :=
  (le_total x ((iv.midpoint : ℝ) / (S : ℝ))).elim (fun h => Or.inl ⟨hx.1, h⟩) (fun h => Or.inr ⟨h, hx.2⟩)

theorem bnd_cont_sOfX {Q : ℝ} : Continuous (sOfX Q) := by
  unfold sOfX; exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul Real.continuous_cos))

theorem bnd_cont_betaOfX {Q : ℝ} (hQ : 1 < Q) : Continuous (betaOfX Q) := by
  unfold betaOfX
  exact Real.continuous_arctan.comp (Real.continuous_sin.div (continuous_const.sub Real.continuous_cos)
    (fun _ => (Q_sub_cos_pos hQ).ne'))

theorem bnd_contAt_geom (sp : BoundarySpec) (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ))
    {uF vF dF : ℝ → ℝ} {t0 : ℝ}
    (huC : ContinuousAt uF t0) (hvC : ContinuousAt vF t0) (hdC : ContinuousAt dF t0)
    (hr2p : 0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) (uF t0))
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) (vF t0)) (dF t0)) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    ContinuousAt (fun t =>
      boundaryObj sp (sOfX Q (uF t)) (sOfX Q (vF t)) (betaOfX Q (uF t)) (betaOfX Q (vF t)) (dF t)
        (geomEtaI (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t))) t0 := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hsu := (bnd_cont_sOfX (Q := Q)).continuousAt.comp huC
  have hsv := (bnd_cont_sOfX (Q := Q)).continuousAt.comp hvC
  have hbu := (bnd_cont_betaOfX hQ).continuousAt.comp huC
  have hbv := (bnd_cont_betaOfX hQ).continuousAt.comp hvC
  have hr2C : ContinuousAt (fun t => chordSq (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t)) t0 := by
    unfold chordSq
    exact ((hsu.sub hsv).pow 2).add (((continuousAt_const.mul hsu).mul hsv).mul
      ((Real.continuous_sin.continuousAt.comp (hdC.div_const 2)).pow 2))
  have hdxC : ContinuousAt (fun t => dxI (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t)) t0 := by
    unfold dxI
    exact (hsu.sub hsv).add ((continuousAt_const.mul hsv).mul
      ((Real.continuous_sin.continuousAt.comp (hdC.div_const 2)).pow 2))
  have hetaC : ContinuousAt (fun t => geomEtaI (sOfX Q (uF t)) (sOfX Q (vF t)) (dF t)) t0 := by
    unfold geomEtaI
    exact Real.continuous_arccos.continuousAt.comp
      (hdxC.div (Real.continuous_sqrt.continuousAt.comp hr2C) (Real.sqrt_pos.mpr hr2p).ne')
  unfold boundaryObj halfChord
  exact ((((((continuousAt_const.mul hdC).sub (continuousAt_const.mul hetaC)).sub
      (continuousAt_const.mul ((continuousAt_const.sub hdC).sub hetaC))).sub
      (((hsu.mul hsv).mul (Real.continuous_sin.continuousAt.comp hdC)).div_const 2)).sub
      ((continuousAt_const.mul (hr2C.div_const 4)).add
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (hr2C.div_const 4))))).add
      (((continuousAt_const.mul hsu).add (continuousAt_const.mul (hsu.pow 2))).sub
        ((continuousAt_const.mul hsv).add (continuousAt_const.mul (hsv.pow 2))))).add
      ((continuousAt_const.mul (hbu.sub continuousAt_const)).add
        (continuousAt_const.mul (hbv.sub continuousAt_const)))

theorem bnd_piLo_lt_pi : (piLo : ℝ) / (S : ℝ) < Real.pi := by
  have hnum : (piLo : ℝ) / (S : ℝ) < (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piLo128 : ℝ) / (S2 : ℝ) := by
    norm_num [piLo, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piLo128, S, S2]
  exact hnum.trans DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piLo128_lt_pi

theorem bnd_piLo48_lt_pi : (NativeKernel.VoronoiK2.Iv48Core.piLo48.toInt : ℝ) / S48R < Real.pi := by
  have hnum : (NativeKernel.VoronoiK2.Iv48Core.piLo48.toInt : ℝ) / S48R < (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piLo128 : ℝ) / (S2 : ℝ) := by
    have hpi : NativeKernel.VoronoiK2.Iv48Core.piLo48.toInt = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piLo48.toInt := rfl
    rw [hpi, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piLo48_toInt_eq]
    unfold S48R; norm_num [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piLo128, S, S2]
  exact hnum.trans DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piLo128_lt_pi

theorem bnd_mono_up_d {sp : BoundarySpec} {xi xj zLo zHi uLo uHi d dTop : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) (hov : uLo ≤ zHi)
    (hd : d ∈ Set.Icc zLo zHi) (htop : dTop ∈ Set.Icc uLo uHi) (hle : d ≤ dTop)
    (hz0 : 0 ≤ zLo) (hz1 : zHi ≤ Real.pi) (hu0 : 0 ≤ uLo) (hu1 : uHi ≤ Real.pi)
    (hr2_1 : ∀ t ∈ Set.Icc zLo zHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t)
    (hr2_2 : ∀ t ∈ Set.Icc uLo uHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t)
    (hpos1 : ∀ t ∈ Set.Icc zLo zHi,
      0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t)
    (hpos2 : ∀ t ∈ Set.Icc uLo uHi,
      0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤
      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) dTop (geomEtaI (sOfX Q xi) (sOfX Q xj) dTop) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set f : ℝ → ℝ := fun t => boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) t
    (geomEtaI (sOfX Q xi) (sOfX Q xj) t)
  set f' : ℝ → ℝ := fun t => dBoundaryDd sp (sOfX Q xi) (sOfX Q xj) t
  have hmem : ∀ t ∈ Set.Icc d dTop, t ∈ Set.Icc zLo zHi ∨ t ∈ Set.Icc uLo uHi := fun t ht => by
    by_cases h : t ≤ zHi
    · exact Or.inl ⟨hd.1.trans ht.1, h⟩
    · exact Or.inr ⟨by linarith, ht.2.trans htop.2⟩
  have hmono : MonotoneOn f (Set.Icc d dTop) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc d dTop)
    · intro t ht
      have hsub : Set.Icc d dTop ⊆ Set.Icc 0 Real.pi := fun s hs =>
        (hmem s hs).elim (fun h1 => ⟨hz0.trans h1.1, h1.2.trans hz1⟩) (fun h2 => ⟨hu0.trans h2.1, h2.2.trans hu1⟩)
      have hr2p := (hmem t ht).elim (hr2_1 t) (hr2_2 t)
      exact (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivWithinAt_geomBoundaryObj_d sp hQ (hsub ht).1 (hsub ht).2 hr2p).mono hsub |>.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hI : t ∈ Set.Icc d dTop := ⟨ht.1.le, ht.2.le⟩
      have hsub : Set.Icc d dTop ⊆ Set.Icc 0 Real.pi := fun s hs =>
        (hmem s hs).elim (fun h1 => ⟨hz0.trans h1.1, h1.2.trans hz1⟩) (fun h2 => ⟨hu0.trans h2.1, h2.2.trans hu1⟩)
      have hr2p := (hmem t hI).elim (hr2_1 t) (hr2_2 t)
      exact ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivWithinAt_geomBoundaryObj_d sp hQ (hsub hI).1 (hsub hI).2 hr2p).hasDerivAt
        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hI : t ∈ Set.Icc d dTop := ⟨ht.1.le, ht.2.le⟩
      have hsub : Set.Icc d dTop ⊆ Set.Icc 0 Real.pi := fun s hs =>
        (hmem s hs).elim (fun h1 => ⟨hz0.trans h1.1, h1.2.trans hz1⟩) (fun h2 => ⟨hu0.trans h2.1, h2.2.trans hu1⟩)
      have hr2p := (hmem t hI).elim (hr2_1 t) (hr2_2 t)
      have hdw := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivWithinAt_geomBoundaryObj_d sp hQ (hsub hI).1 (hsub hI).2 hr2p).hasDerivAt
        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
      rw [hdw.deriv]
      exact (hmem t hI).elim (hpos1 t) (hpos2 t)
  exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

theorem bnd_mono_down_d {sp : BoundarySpec} {xi xj zLo zHi uLo uHi dBot d : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) (hov : zLo ≤ uHi)
    (hbot : dBot ∈ Set.Icc uLo uHi) (hd : d ∈ Set.Icc zLo zHi) (hle : dBot ≤ d)
    (hz0 : 0 ≤ zLo) (hz1 : zHi ≤ Real.pi) (hu0 : 0 ≤ uLo) (hu1 : uHi ≤ Real.pi)
    (hr2_1 : ∀ t ∈ Set.Icc zLo zHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t)
    (hr2_2 : ∀ t ∈ Set.Icc uLo uHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t)
    (hneg1 : ∀ t ∈ Set.Icc zLo zHi,
      dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t ≤ 0)
    (hneg2 : ∀ t ∈ Set.Icc uLo uHi,
      dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) t ≤ 0) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤
      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) dBot (geomEtaI (sOfX Q xi) (sOfX Q xj) dBot) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set f : ℝ → ℝ := fun t => boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) t
    (geomEtaI (sOfX Q xi) (sOfX Q xj) t)
  have hmem : ∀ t ∈ Set.Icc dBot d, t ∈ Set.Icc zLo zHi ∨ t ∈ Set.Icc uLo uHi := fun t ht => by
    by_cases h : zLo ≤ t
    · exact Or.inl ⟨h, ht.2.trans hd.2⟩
    · exact Or.inr ⟨hbot.1.trans ht.1, by linarith⟩
  have hanti : AntitoneOn f (Set.Icc dBot d) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc dBot d)
    · intro t ht
      have hsub : Set.Icc dBot d ⊆ Set.Icc 0 Real.pi := fun s hs =>
        (hmem s hs).elim (fun h1 => ⟨hz0.trans h1.1, h1.2.trans hz1⟩) (fun h2 => ⟨hu0.trans h2.1, h2.2.trans hu1⟩)
      have hr2p := (hmem t ht).elim (hr2_1 t) (hr2_2 t)
      exact (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivWithinAt_geomBoundaryObj_d sp hQ (hsub ht).1 (hsub ht).2 hr2p).mono hsub |>.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hI : t ∈ Set.Icc dBot d := ⟨ht.1.le, ht.2.le⟩
      have hsub : Set.Icc dBot d ⊆ Set.Icc 0 Real.pi := fun s hs =>
        (hmem s hs).elim (fun h1 => ⟨hz0.trans h1.1, h1.2.trans hz1⟩) (fun h2 => ⟨hu0.trans h2.1, h2.2.trans hu1⟩)
      have hr2p := (hmem t hI).elim (hr2_1 t) (hr2_2 t)
      exact ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivWithinAt_geomBoundaryObj_d sp hQ (hsub hI).1 (hsub hI).2 hr2p).hasDerivAt
        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hI : t ∈ Set.Icc dBot d := ⟨ht.1.le, ht.2.le⟩
      have hsub : Set.Icc dBot d ⊆ Set.Icc 0 Real.pi := fun s hs =>
        (hmem s hs).elim (fun h1 => ⟨hz0.trans h1.1, h1.2.trans hz1⟩) (fun h2 => ⟨hu0.trans h2.1, h2.2.trans hu1⟩)
      have hr2p := (hmem t hI).elim (hr2_1 t) (hr2_2 t)
      have hdw := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivWithinAt_geomBoundaryObj_d sp hQ (hsub hI).1 (hsub hI).2 hr2p).hasDerivAt
        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
      rw [hdw.deriv]
      exact (hmem t hI).elim (hneg1 t) (hneg2 t)
  exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

theorem bnd_flat_2d_upper {sp : BoundarySpec} {xLo xHi yLo yHi d0 ax ay gxLo gxHi gyLo gyHi : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) (hd0 : 0 ≤ d0) (hd1 : d0 < Real.pi)
    (hax : ax ∈ Set.Icc xLo xHi) (hay : ay ∈ Set.Icc yLo yHi)
    (hr2 : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) d0)
    (hgx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      gxLo ≤ dSmoothBoundaryDxi sp u v d0 ∧ dSmoothBoundaryDxi sp u v d0 ≤ gxHi)
    (hgy : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      gyLo ≤ dSmoothBoundaryDxj sp u v d0 ∧ dSmoothBoundaryDxj sp u v d0 ≤ gyHi)
    {xi xj : ℝ} (hxi : xi ∈ Set.Icc xLo xHi) (hxj : xj ∈ Set.Icc yLo yHi) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d0 (geomEtaI (sOfX Q xi) (sOfX Q xj) d0) ≤
      boundaryObj sp (sOfX Q ax) (sOfX Q ay) (betaOfX Q ax) (betaOfX Q ay) d0 (geomEtaI (sOfX Q ax) (sOfX Q ay) d0) +
      max (max 0 gxHi * (xHi - ax)) (max 0 (-gxLo) * (ax - xLo)) +
      max (max 0 gyHi * (yHi - ay)) (max 0 (-gyLo) * (ay - yLo)) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have h1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d_Ioo
    (f := fun u => boundaryObj sp (sOfX Q u) (sOfX Q xj) (betaOfX Q u) (betaOfX Q xj) d0 (geomEtaI (sOfX Q u) (sOfX Q xj) d0))
    (f' := fun u => dSmoothBoundaryDxi sp u xj d0)
    hax.1 hax.2 hxi.1 hxi.2
    (fun u hu => (bnd_contAt_geom sp hQ continuousAt_id continuousAt_const continuousAt_const (hr2 u hu xj hxj)).continuousWithinAt)
    (fun u hu => by
      have huI : u ∈ Set.Icc xLo xHi := ⟨hu.1.le, hu.2.le⟩
      have hd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_surface_xi sp (δ := fun _ => d0) (δ' := 0) hQ (hr2 u huI xj hxj)
        (hasDerivAt_const u d0) (Filter.Eventually.of_forall fun _ => ⟨hd0, hd1.le⟩)
      simpa only [mul_zero, add_zero] using hd)
    (fun u hu => hgx u ⟨hu.1.le, hu.2.le⟩ xj hxj)
  have h2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d_Ioo
    (f := fun v => boundaryObj sp (sOfX Q ax) (sOfX Q v) (betaOfX Q ax) (betaOfX Q v) d0 (geomEtaI (sOfX Q ax) (sOfX Q v) d0))
    (f' := fun v => dSmoothBoundaryDxj sp ax v d0)
    hay.1 hay.2 hxj.1 hxj.2
    (fun v hv => (bnd_contAt_geom sp hQ continuousAt_const continuousAt_id continuousAt_const (hr2 ax hax v hv)).continuousWithinAt)
    (fun v hv => by
      have hvI : v ∈ Set.Icc yLo yHi := ⟨hv.1.le, hv.2.le⟩
      have hd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_surface_xj sp (δ := fun _ => d0) (δ' := 0) hQ (hr2 ax hax v hvI)
        (hasDerivAt_const v d0) (Filter.Eventually.of_forall fun _ => ⟨hd0, hd1.le⟩)
      simpa only [mul_zero, add_zero] using hd)
    (fun v hv => hgy ax hax v ⟨hv.1.le, hv.2.le⟩)
  linarith

theorem bnd_ang_2d_upper {sp : BoundarySpec} {xLo xHi yLo yHi zLo zHi uLo uHi ax ay tgxLo tgxHi tgyLo tgyHi : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) (hov : uLo ≤ zHi)
    (hz0 : 0 ≤ zLo) (hz1 : zHi ≤ Real.pi) (hu0 : 0 ≤ uLo) (hu1 : uHi < Real.pi)
    (hδ_in : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u + (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) +
        betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v ∈ Set.Icc uLo uHi)
    (hax : ax ∈ Set.Icc xLo xHi) (hay : ay ∈ Set.Icc yLo yHi)
    (hr2_z : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc zLo zHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hr2_u : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc uLo uHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_z : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc zLo zHi,
      0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_u : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc uLo uHi,
      0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (htgx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      let δ := betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v
      tgxLo ≤ dSmoothBoundaryDxi sp u v δ + dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos u - 1) / sOfX Q u ^ 2) ∧
      dSmoothBoundaryDxi sp u v δ + dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos u - 1) / sOfX Q u ^ 2) ≤ tgxHi)
    (htgy : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      let δ := betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v
      tgyLo ≤ dSmoothBoundaryDxj sp u v δ + dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos v - 1) / sOfX Q v ^ 2) ∧
      dSmoothBoundaryDxj sp u v δ + dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos v - 1) / sOfX Q v ^ 2) ≤ tgyHi)
    {xi xj d : ℝ} (hxi : xi ∈ Set.Icc xLo xHi) (hxj : xj ∈ Set.Icc yLo yHi) (hd : d ∈ Set.Icc zLo zHi)
    (hdAng : d ≤ betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi + (sp.cutMult : ℝ) * alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) +
      betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let δA := betaOfX Q ax + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q ay
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤
      boundaryObj sp (sOfX Q ax) (sOfX Q ay) (betaOfX Q ax) (betaOfX Q ay) δA (geomEtaI (sOfX Q ax) (sOfX Q ay) δA) +
      max (max 0 tgxHi * (xHi - ax)) (max 0 (-tgxLo) * (ax - xLo)) +
      max (max 0 tgyHi * (yHi - ay)) (max 0 (-tgyLo) * (ay - yLo)) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set δ : ℝ → ℝ → ℝ := fun u v => betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v
  have hup := bnd_mono_up_d hQ hov hd (hδ_in xi hxi xj hxj) hdAng hz0 hz1 hu0 hu1.le
    (hr2_z xi hxi xj hxj) (hr2_u xi hxi xj hxj) (hgd_z xi hxi xj hxj) (hgd_u xi hxi xj hxj)
  have hcb := bnd_cont_betaOfX hQ
  have hstepX := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d_Ioo
    (f := fun u => boundaryObj sp (sOfX Q u) (sOfX Q xj) (betaOfX Q u) (betaOfX Q xj) (δ u xj) (geomEtaI (sOfX Q u) (sOfX Q xj) (δ u xj)))
    (f' := fun u => dSmoothBoundaryDxi sp u xj (δ u xj) + dBoundaryDd sp (sOfX Q u) (sOfX Q xj) (δ u xj) * ((Q * Real.cos u - 1) / sOfX Q u ^ 2))
    hax.1 hax.2 hxi.1 hxi.2
    (fun u hu => (bnd_contAt_geom sp hQ continuousAt_id continuousAt_const
      ((hcb.continuousAt.add continuousAt_const).add continuousAt_const) (hr2_u u hu xj hxj (δ u xj) (hδ_in u hu xj hxj))).continuousWithinAt)
    (fun u hu => by
      have huI : u ∈ Set.Icc xLo xHi := ⟨hu.1.le, hu.2.le⟩
      have hδd : HasDerivAt (fun t => δ t xj) ((Q * Real.cos u - 1) / sOfX Q u ^ 2) u := by
        dsimp only [δ]; exact ((hasDerivAt_betaOfX (x := u) hQ).add_const ((sp.cutMult : ℝ) * alphaMax Q)).add_const (betaOfX Q xj)
      have hev : ∀ᶠ t in nhds u, 0 ≤ δ t xj ∧ δ t xj ≤ Real.pi :=
        Filter.mem_of_superset (Icc_mem_nhds hu.1 hu.2) fun t ht =>
          ⟨hu0.trans (hδ_in t ht xj hxj).1, (hδ_in t ht xj hxj).2.trans hu1.le⟩
      exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_surface_xi sp hQ (hr2_u u huI xj hxj (δ u xj) (hδ_in u huI xj hxj)) hδd hev)
    (fun u hu => htgx u ⟨hu.1.le, hu.2.le⟩ xj hxj)
  have hstepY := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d_Ioo
    (f := fun v => boundaryObj sp (sOfX Q ax) (sOfX Q v) (betaOfX Q ax) (betaOfX Q v) (δ ax v) (geomEtaI (sOfX Q ax) (sOfX Q v) (δ ax v)))
    (f' := fun v => dSmoothBoundaryDxj sp ax v (δ ax v) + dBoundaryDd sp (sOfX Q ax) (sOfX Q v) (δ ax v) * ((Q * Real.cos v - 1) / sOfX Q v ^ 2))
    hay.1 hay.2 hxj.1 hxj.2
    (fun v hv => (bnd_contAt_geom sp hQ continuousAt_const continuousAt_id
      (continuousAt_const.add hcb.continuousAt) (hr2_u ax hax v hv (δ ax v) (hδ_in ax hax v hv))).continuousWithinAt)
    (fun v hv => by
      have hvI : v ∈ Set.Icc yLo yHi := ⟨hv.1.le, hv.2.le⟩
      have hδd : HasDerivAt (fun t => δ ax t) ((Q * Real.cos v - 1) / sOfX Q v ^ 2) v := by
        dsimp only [δ]; exact (hasDerivAt_betaOfX (x := v) hQ).const_add (betaOfX Q ax + (sp.cutMult : ℝ) * alphaMax Q)
      have hev : ∀ᶠ t in nhds v, 0 ≤ δ ax t ∧ δ ax t ≤ Real.pi :=
        Filter.mem_of_superset (Icc_mem_nhds hv.1 hv.2) fun t ht =>
          ⟨hu0.trans (hδ_in ax hax t ht).1, (hδ_in ax hax t ht).2.trans hu1.le⟩
      exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_surface_xj sp hQ (hr2_u ax hax v hvI (δ ax v) (hδ_in ax hax v hvI)) hδd hev)
    (fun v hv => htgy ax hax v ⟨hv.1.le, hv.2.le⟩)
  linarith

theorem bnd_len_2d_upper {sp : BoundarySpec} {xLo xHi yLo yHi zLo zHi uLo uHi ax ay tgxLo tgxHi tgyLo tgyHi : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) (hov : uLo ≤ zHi)
    (hz0 : 0 ≤ zLo) (hz1 : zHi ≤ Real.pi) (hu0 : 0 ≤ uLo) (hu1 : uHi ≤ Real.pi)
    (hc_bd : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      let c := (sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v);
      -1 < c ∧ c < 1 ∧ Real.arccos c ∈ Set.Icc uLo uHi)
    (hax : ax ∈ Set.Icc xLo xHi) (hay : ay ∈ Set.Icc yLo yHi)
    (hr2_z : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc zLo zHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hr2_u : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc uLo uHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_z : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc zLo zHi,
      0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_u : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc uLo uHi,
      0 ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (htgx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      let si := sOfX Q u
      let sj := sOfX Q v
      let δ := Real.arccos ((si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj))
      let ddi := -(si ^ 2 - sj ^ 2 + (sp.lMaxSq : ℝ)) / (2 * si ^ 2 * sj * Real.sin δ)
      tgxLo ≤ dSmoothBoundaryDxi sp u v δ + dBoundaryDd sp si sj δ * ddi * (Q * Real.sin u / si) ∧
      dSmoothBoundaryDxi sp u v δ + dBoundaryDd sp si sj δ * ddi * (Q * Real.sin u / si) ≤ tgxHi)
    (htgy : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      let si := sOfX Q u
      let sj := sOfX Q v
      let δ := Real.arccos ((si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * si * sj))
      let ddj := -(sj ^ 2 - si ^ 2 + (sp.lMaxSq : ℝ)) / (2 * sj ^ 2 * si * Real.sin δ)
      tgyLo ≤ dSmoothBoundaryDxj sp u v δ + dBoundaryDd sp si sj δ * ddj * (Q * Real.sin v / sj) ∧
      dSmoothBoundaryDxj sp u v δ + dBoundaryDd sp si sj δ * ddj * (Q * Real.sin v / sj) ≤ tgyHi)
    {xi xj d : ℝ} (hxi : xi ∈ Set.Icc xLo xHi) (hxj : xj ∈ Set.Icc yLo yHi) (hd : d ∈ Set.Icc zLo zHi)
    (hdLen : d ≤ Real.arccos ((sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi ^ 2 +
      sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj ^ 2 - (sp.lMaxSq : ℝ)) /
      (2 * sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi * sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj))) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let δA := Real.arccos ((sOfX Q ax ^ 2 + sOfX Q ay ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q ax * sOfX Q ay))
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤
      boundaryObj sp (sOfX Q ax) (sOfX Q ay) (betaOfX Q ax) (betaOfX Q ay) δA (geomEtaI (sOfX Q ax) (sOfX Q ay) δA) +
      max (max 0 tgxHi * (xHi - ax)) (max 0 (-tgxLo) * (ax - xLo)) +
      max (max 0 tgyHi * (yHi - ay)) (max 0 (-tgyLo) * (ay - yLo)) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set δ : ℝ → ℝ → ℝ := fun u v =>
    Real.arccos ((sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v))
  have hup := bnd_mono_up_d hQ hov hd (hc_bd xi hxi xj hxj).2.2 hdLen hz0 hz1 hu0 hu1
    (hr2_z xi hxi xj hxj) (hr2_u xi hxi xj hxj) (hgd_z xi hxi xj hxj) (hgd_u xi hxi xj hxj)
  have hstepX := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d_Ioo
    (f := fun u => boundaryObj sp (sOfX Q u) (sOfX Q xj) (betaOfX Q u) (betaOfX Q xj) (δ u xj) (geomEtaI (sOfX Q u) (sOfX Q xj) (δ u xj)))
    (f' := fun u =>
      let si := sOfX Q u; let sj := sOfX Q xj
      dSmoothBoundaryDxi sp u xj (δ u xj) + dBoundaryDd sp si sj (δ u xj) *
        (-(si ^ 2 - sj ^ 2 + (sp.lMaxSq : ℝ)) / (2 * si ^ 2 * sj * Real.sin (δ u xj))) * (Q * Real.sin u / si))
    hax.1 hax.2 hxi.1 hxi.2
    (fun u hu => by
      have hcb := hc_bd u hu xj hxj
      have hcs := (bnd_cont_sOfX (Q := Q)).continuousAt (x := u)
      have hden_ne : 2 * sOfX Q u * sOfX Q xj ≠ 0 := by have := sOfX_pos (x := u) hQ; have := sOfX_pos (x := xj) hQ; positivity
      have hδC : ContinuousAt (fun t => δ t xj) u :=
        Real.continuous_arccos.continuousAt.comp
          ((((hcs.pow 2).add continuousAt_const).sub continuousAt_const).div ((continuousAt_const.mul hcs).mul continuousAt_const) hden_ne)
      exact (bnd_contAt_geom sp hQ continuousAt_id continuousAt_const hδC (hr2_u u hu xj hxj _ hcb.2.2)).continuousWithinAt)
    (fun u hu => by
      have huI : u ∈ Set.Icc xLo xHi := ⟨hu.1.le, hu.2.le⟩
      have hcb := hc_bd u huI xj hxj
      have hδd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_dLen_xi (lMaxSq := (sp.lMaxSq : ℝ)) hQ hcb.1 hcb.2.1
      have hev : ∀ᶠ t in nhds u, 0 ≤ δ t xj ∧ δ t xj ≤ Real.pi :=
        Filter.Eventually.of_forall fun _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hres := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_surface_xi sp hQ (hr2_u u huI xj hxj _ hcb.2.2) hδd hev
      convert hres using 1; ring)
    (fun u hu => htgx u ⟨hu.1.le, hu.2.le⟩ xj hxj)
  have hstepY := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d_Ioo
    (f := fun v => boundaryObj sp (sOfX Q ax) (sOfX Q v) (betaOfX Q ax) (betaOfX Q v) (δ ax v) (geomEtaI (sOfX Q ax) (sOfX Q v) (δ ax v)))
    (f' := fun v =>
      let si := sOfX Q ax; let sj := sOfX Q v
      dSmoothBoundaryDxj sp ax v (δ ax v) + dBoundaryDd sp si sj (δ ax v) *
        (-(sj ^ 2 - si ^ 2 + (sp.lMaxSq : ℝ)) / (2 * sj ^ 2 * si * Real.sin (δ ax v))) * (Q * Real.sin v / sj))
    hay.1 hay.2 hxj.1 hxj.2
    (fun v hv => by
      have hcb := hc_bd ax hax v hv
      have hcs := (bnd_cont_sOfX (Q := Q)).continuousAt (x := v)
      have hden_ne : 2 * sOfX Q ax * sOfX Q v ≠ 0 := by have := sOfX_pos (x := ax) hQ; have := sOfX_pos (x := v) hQ; positivity
      have hδC : ContinuousAt (fun t => δ ax t) v :=
        Real.continuous_arccos.continuousAt.comp
          (((continuousAt_const.add (hcs.pow 2)).sub continuousAt_const).div (continuousAt_const.mul hcs) hden_ne)
      exact (bnd_contAt_geom sp hQ continuousAt_const continuousAt_id hδC (hr2_u ax hax v hv _ hcb.2.2)).continuousWithinAt)
    (fun v hv => by
      have hvI : v ∈ Set.Icc yLo yHi := ⟨hv.1.le, hv.2.le⟩
      have hcb := hc_bd ax hax v hvI
      have hδd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_dLen_xj (lMaxSq := (sp.lMaxSq : ℝ)) hQ hcb.1 hcb.2.1
      have hev : ∀ᶠ t in nhds v, 0 ≤ δ ax t ∧ δ ax t ≤ Real.pi :=
        Filter.Eventually.of_forall fun _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hres := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_surface_xj sp hQ (hr2_u ax hax v hvI _ hcb.2.2) hδd hev
      convert hres using 1; ring)
    (fun v hv => htgy ax hax v ⟨hv.1.le, hv.2.le⟩)
  linarith

theorem bnd_lo_2d_upper {sp : BoundarySpec} {sgn : Int} {xLo xHi yLo yHi zLo zHi uLo uHi ax ay tgxLo tgxHi tgyLo tgyHi : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) (hov : zLo ≤ uHi)
    (hz0 : 0 ≤ zLo) (hz1 : zHi ≤ Real.pi) (hu0 : 0 ≤ uLo) (hu1 : uHi < Real.pi)
    (hδ_in : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      (sgn : ℝ) * (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u - betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) ∈ Set.Icc uLo uHi)
    (hax : ax ∈ Set.Icc xLo xHi) (hay : ay ∈ Set.Icc yLo yHi)
    (hr2_z : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc zLo zHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hr2_u : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc uLo uHi,
      0 < chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t)
    (hgd_z : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc zLo zHi,
      dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t ≤ 0)
    (hgd_u : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ t ∈ Set.Icc uLo uHi,
      dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) t ≤ 0)
    (htgx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      let δ := (sgn : ℝ) * (betaOfX Q u - betaOfX Q v)
      tgxLo ≤ dSmoothBoundaryDxi sp u v δ + (sgn : ℝ) * (dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)) ∧
      dSmoothBoundaryDxi sp u v δ + (sgn : ℝ) * (dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)) ≤ tgxHi)
    (htgy : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi,
      let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
      let δ := (sgn : ℝ) * (betaOfX Q u - betaOfX Q v)
      tgyLo ≤ dSmoothBoundaryDxj sp u v δ + (-(sgn : ℝ)) * (dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos v - 1) / sOfX Q v ^ 2)) ∧
      dSmoothBoundaryDxj sp u v δ + (-(sgn : ℝ)) * (dBoundaryDd sp (sOfX Q u) (sOfX Q v) δ * ((Q * Real.cos v - 1) / sOfX Q v ^ 2)) ≤ tgyHi)
    {xi xj d : ℝ} (hxi : xi ∈ Set.Icc xLo xHi) (hxj : xj ∈ Set.Icc yLo yHi) (hd : d ∈ Set.Icc zLo zHi)
    (hdLo : (sgn : ℝ) * (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi - betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) ≤ d) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let δA := (sgn : ℝ) * (betaOfX Q ax - betaOfX Q ay)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤
      boundaryObj sp (sOfX Q ax) (sOfX Q ay) (betaOfX Q ax) (betaOfX Q ay) δA (geomEtaI (sOfX Q ax) (sOfX Q ay) δA) +
      max (max 0 tgxHi * (xHi - ax)) (max 0 (-tgxLo) * (ax - xLo)) +
      max (max 0 tgyHi * (yHi - ay)) (max 0 (-tgyLo) * (ay - yLo)) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set δ : ℝ → ℝ → ℝ := fun u v => (sgn : ℝ) * (betaOfX Q u - betaOfX Q v)
  have hdn := bnd_mono_down_d hQ hov (hδ_in xi hxi xj hxj) hd hdLo hz0 hz1 hu0 hu1.le
    (hr2_z xi hxi xj hxj) (hr2_u xi hxi xj hxj) (hgd_z xi hxi xj hxj) (hgd_u xi hxi xj hxj)
  have hcb := bnd_cont_betaOfX hQ
  have hstepX := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d_Ioo
    (f := fun u => boundaryObj sp (sOfX Q u) (sOfX Q xj) (betaOfX Q u) (betaOfX Q xj) (δ u xj) (geomEtaI (sOfX Q u) (sOfX Q xj) (δ u xj)))
    (f' := fun u => dSmoothBoundaryDxi sp u xj (δ u xj) + (sgn : ℝ) * (dBoundaryDd sp (sOfX Q u) (sOfX Q xj) (δ u xj) * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)))
    hax.1 hax.2 hxi.1 hxi.2
    (fun u hu => (bnd_contAt_geom sp hQ continuousAt_id continuousAt_const
      (continuousAt_const.mul (hcb.continuousAt.sub continuousAt_const)) (hr2_u u hu xj hxj _ (hδ_in u hu xj hxj))).continuousWithinAt)
    (fun u hu => by
      have huI : u ∈ Set.Icc xLo xHi := ⟨hu.1.le, hu.2.le⟩
      have hδd : HasDerivAt (fun t => δ t xj) ((sgn : ℝ) * ((Q * Real.cos u - 1) / sOfX Q u ^ 2)) u := by
        simpa using ((hasDerivAt_betaOfX (x := u) hQ).sub_const (betaOfX Q xj)).const_mul (sgn : ℝ)
      have hev : ∀ᶠ t in nhds u, 0 ≤ δ t xj ∧ δ t xj ≤ Real.pi :=
        Filter.mem_of_superset (Icc_mem_nhds hu.1 hu.2) fun t ht =>
          ⟨hu0.trans (hδ_in t ht xj hxj).1, (hδ_in t ht xj hxj).2.trans hu1.le⟩
      have hres := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_surface_xi sp hQ (hr2_u u huI xj hxj _ (hδ_in u huI xj hxj)) hδd hev
      convert hres using 1; ring)
    (fun u hu => htgx u ⟨hu.1.le, hu.2.le⟩ xj hxj)
  have hstepY := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d_Ioo
    (f := fun v => boundaryObj sp (sOfX Q ax) (sOfX Q v) (betaOfX Q ax) (betaOfX Q v) (δ ax v) (geomEtaI (sOfX Q ax) (sOfX Q v) (δ ax v)))
    (f' := fun v => dSmoothBoundaryDxj sp ax v (δ ax v) + (-(sgn : ℝ)) * (dBoundaryDd sp (sOfX Q ax) (sOfX Q v) (δ ax v) * ((Q * Real.cos v - 1) / sOfX Q v ^ 2)))
    hay.1 hay.2 hxj.1 hxj.2
    (fun v hv => (bnd_contAt_geom sp hQ continuousAt_const continuousAt_id
      (continuousAt_const.mul (continuousAt_const.sub hcb.continuousAt)) (hr2_u ax hax v hv _ (hδ_in ax hax v hv))).continuousWithinAt)
    (fun v hv => by
      have hvI : v ∈ Set.Icc yLo yHi := ⟨hv.1.le, hv.2.le⟩
      have hδd : HasDerivAt (fun t => δ ax t) ((-(sgn : ℝ)) * ((Q * Real.cos v - 1) / sOfX Q v ^ 2)) v := by
        simpa using ((hasDerivAt_const v (betaOfX Q ax)).sub (hasDerivAt_betaOfX (x := v) hQ)).const_mul (sgn : ℝ)
      have hev : ∀ᶠ t in nhds v, 0 ≤ δ ax t ∧ δ ax t ≤ Real.pi :=
        Filter.mem_of_superset (Icc_mem_nhds hv.1 hv.2) fun t ht =>
          ⟨hu0.trans (hδ_in ax hax t ht).1, (hδ_in ax hax t ht).2.trans hu1.le⟩
      have hres := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_surface_xj sp hQ (hr2_u ax hax v hvI _ (hδ_in ax hax v hvI)) hδd hev
      convert hres using 1; ring)
    (fun v hv => htgy ax hax v ⟨hv.1.le, hv.2.le⟩)
  linarith

theorem bnd_3d_upper {sp : BoundarySpec} {branch : Nat}
    {xLo xHi yLo yHi zLo zHi ax ay az gxLo gxHi gyLo gyHi gzLo gzHi : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)) (hz0 : 0 ≤ zLo) (hz1 : zHi ≤ Real.pi)
    (hax : ax ∈ Set.Icc xLo xHi) (hay : ay ∈ Set.Icc yLo yHi) (haz : az ∈ Set.Icc zLo zHi)
    (hcond : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ w ∈ Set.Icc zLo zHi,
      SmoothBranchCond branch (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w)
    (hgx : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ w ∈ Set.Icc zLo zHi,
      gxLo ≤ dSmoothBoundaryDxi sp u v w ∧ dSmoothBoundaryDxi sp u v w ≤ gxHi)
    (hgy : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ w ∈ Set.Icc zLo zHi,
      gyLo ≤ dSmoothBoundaryDxj sp u v w ∧ dSmoothBoundaryDxj sp u v w ≤ gyHi)
    (hgz : ∀ u ∈ Set.Icc xLo xHi, ∀ v ∈ Set.Icc yLo yHi, ∀ w ∈ Set.Icc zLo zHi,
      gzLo ≤ dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w ∧
      dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u) (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w ≤ gzHi)
    {xi xj d : ℝ} (hxi : xi ∈ Set.Icc xLo xHi) (hxj : xj ∈ Set.Icc yLo yHi) (hd : d ∈ Set.Icc zLo zHi) :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤
      boundaryObj sp (sOfX Q ax) (sOfX Q ay) (betaOfX Q ax) (betaOfX Q ay) az (geomEtaI (sOfX Q ax) (sOfX Q ay) az) +
      max (max 0 gxHi * (xHi - ax)) (max 0 (-gxLo) * (ax - xLo)) +
      max (max 0 gyHi * (yHi - ay)) (max 0 (-gyLo) * (ay - yLo)) +
      max (max 0 gzHi * (zHi - az)) (max 0 (-gzLo) * (az - zLo)) := by
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hmvt := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_3d
    (f := smoothBoundaryObj sp branch)
    (fx := dSmoothBoundaryDxi sp) (fy := dSmoothBoundaryDxj sp)
    (fz := fun u v w => dBoundaryDd sp (sOfX Q u) (sOfX Q v) w)
    hax.1 hax.2 hay.1 hay.2 haz.1 haz.2 hxi.1 hxi.2 hxj.1 hxj.2 hd.1 hd.2
    (fun u hu v hv w hw => hasDerivAt_smoothBoundaryObj_xi hQ (hcond u hu v hv w hw))
    (fun u hu v hv w hw => hasDerivAt_smoothBoundaryObj_xj hQ (hcond u hu v hv w hw))
    (fun u hu v hv w hw => hasDerivAt_smoothBoundaryObj_d (hcond u hu v hv w hw))
    hgx hgy hgz
  have heq1 : smoothBoundaryObj sp branch xi xj d =
      boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) := by
    unfold smoothBoundaryObj; dsimp only
    rw [smoothEtaI_eq_geom (sOfX_pos hQ).le (sOfX_pos hQ).le (hz0.trans hd.1) (hd.2.trans hz1) (hcond xi hxi xj hxj d hd)]
  have heq2 : smoothBoundaryObj sp branch ax ay az =
      boundaryObj sp (sOfX Q ax) (sOfX Q ay) (betaOfX Q ax) (betaOfX Q ay) az (geomEtaI (sOfX Q ax) (sOfX Q ay) az) := by
    unfold smoothBoundaryObj; dsimp only
    rw [smoothEtaI_eq_geom (sOfX_pos hQ).le (sOfX_pos hQ).le (hz0.trans haz.1) (haz.2.trans hz1) (hcond ax hax ay hay az haz)]
  rw [heq1, heq2] at hmvt; exact hmvt

theorem bnd_nat_dom_eval {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {b : NativeKernel.VoronoiK2.Box3}
    {xi xj d : ℝ} (hdom : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d) (hb : (trBox3 b).Contains xi xj d) :
    let bx : NativeKernel.VoronoiK2.FixedIv := ⟨b.x.lo, min b.x.hi p.dMax.hi⟩
    let by_ : NativeKernel.VoronoiK2.FixedIv := ⟨b.y.lo, min b.y.hi p.dMax.hi⟩
    (b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo) = false ∧
    (b.z.hi < 0 || p.dMax.hi < b.x.lo || p.dMax.hi < b.y.lo) = false ∧
    (trFIv bx).Contains xi ∧ (trFIv by_).Contains xj := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  rcases hdom with ⟨hxi0, hxi1, hxj0, hxj1, hd0, _, _, _, _, _⟩
  have hox : b.x.lo ≤ b.x.hi := by
    have := (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hb.1.1.trans hb.1.2); exact_mod_cast this
  have hoy : b.y.lo ≤ b.y.hi := by
    have := (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hb.2.1.1.trans hb.2.1.2); exact_mod_cast this
  have hoz : b.z.lo ≤ b.z.hi := by
    have := (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hb.2.2.1.trans hb.2.2.2); exact_mod_cast this
  have hzh : 0 ≤ b.z.hi := by
    have : (0 : ℝ) ≤ (b.z.hi : ℝ) / (S : ℝ) := hd0.trans hb.2.2.2
    exact_mod_cast (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr FixedIv.S_pos_real))
  have hxl : b.x.lo ≤ p.dMax.hi := by
    exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hb.1.1.trans (hxi1.trans hfp.cDMax.2))
  have hyl : b.y.lo ≤ p.dMax.hi := by
    exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hb.2.1.1.trans (hxj1.trans hfp.cDMax.2))
  refine ⟨by simp [not_lt.mpr hox, not_lt.mpr hoy, not_lt.mpr hoz],
          by simp [not_lt.mpr hzh, not_lt.mpr hxl, not_lt.mpr hyl],
          ⟨hb.1.1, by dsimp only [trFIv]; rw [Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le]; exact le_min hb.1.2 (hxi1.trans hfp.cDMax.2)⟩,
          ⟨hb.2.1.1, by dsimp only [trFIv]; rw [Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le]; exact le_min hb.2.1.2 (hxj1.trans hfp.cDMax.2)⟩⟩

theorem nk_boundaryStepBox64_sound {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {boundRaw : Int} {b : NativeKernel.VoronoiK2.Box3} :
    let Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    let BoxOk (bx : NativeKernel.VoronoiK2.Box3) : Prop :=
      ∀ xi xj d, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d → (trBox3 bx).Contains xi xj d →
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d
          (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (boundRaw : ℝ) / (S : ℝ)
    (NativeKernel.VoronoiK2.boundaryStepBox p boundRaw b = .ok → BoxOk b) ∧
    (∀ ax bOut, NativeKernel.VoronoiK2.boundaryStepBox p boundRaw b = .split ax bOut → BoxOk bOut → BoxOk b) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  set Q := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hboth : ∀ {xi xj d}, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d → (trBox3 b).Contains xi xj d →
      (NativeKernel.VoronoiK2.boundaryStepBox p boundRaw b = .ok →
        boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (boundRaw : ℝ) / (S : ℝ)) ∧
      (∀ ax bOut, NativeKernel.VoronoiK2.boundaryStepBox p boundRaw b = .split ax bOut → (trBox3 bOut).Contains xi xj d) := by
    intro xi xj d hdom hb
    obtain ⟨h1f, h2f, hxi, hxj⟩ := bnd_nat_dom_eval hp_src hdom hb
    rcases hdom with ⟨hxi0, hxi1, hxj0, hxj1, hd0, hd1, henf, hdAng, hlmax, hr2_pos⟩
    have hsi_pos : 0 < sOfX Q xi := sOfX_pos hfp.hQ
    have hsj_pos : 0 < sOfX Q xj := sOfX_pos hfp.hQ
    set bx : NativeKernel.VoronoiK2.FixedIv := ⟨b.x.lo, min b.x.hi p.dMax.hi⟩
    set by_ : NativeKernel.VoronoiK2.FixedIv := ⟨b.y.lo, min b.y.hi p.dMax.hi⟩
    unfold NativeKernel.VoronoiK2.boundaryStepBox
    simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]
    cases hbi : NativeKernel.VoronoiK2.evalSBetaIv p bx with
    | none => exact ⟨(fun h => by cases h), (fun _ _ h => by cases h)⟩
    | some bi =>
      cases hbj : NativeKernel.VoronoiK2.evalSBetaIv p by_ with
      | none => exact ⟨(fun h => by cases h), (fun _ _ h => by cases h)⟩
      | some bj =>
        dsimp only
        have hci := nk_evalSBetaIv_sound hp_src hbi hxi
        have hcj := nk_evalSBetaIv_sound hp_src hbj hxj
        set dAngLo := bi.beta.lo + p.cutTermLo + bj.beta.lo
        set dAngHi := min NativeKernel.VoronoiK2.piHi (bi.beta.hi + p.cutTermHi + bj.beta.hi)
        set dLoAng := if p.enforceLo then max 0 (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi)) else 0
        set zLo0 := max b.z.lo dLoAng
        set zHi0 := min b.z.hi dAngHi
        have hcutLo : (p.cutTermLo : ℝ) / (S : ℝ) ≤ (sp.cutMult : ℝ) * alphaMax Q := by
          have hcl := hfp.cutLo_eq; dsimp only [trBoundaryIv] at hcl
          rw [hcl]; push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfp.cAlpha.1 (Nat.cast_nonneg _)
        have hcutHi : (sp.cutMult : ℝ) * alphaMax Q ≤ (p.cutTermHi : ℝ) / (S : ℝ) := by
          have hch := hfp.cutHi_eq; dsimp only [trBoundaryIv] at hch
          rw [hch]; push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfp.cAlpha.2 (Nat.cast_nonneg _)
        have hd_ge_lo0 : (zLo0 : ℝ) / (S : ℝ) ≤ d := by
          dsimp only [zLo0]; rw [Int.cast_max, max_div_of_nonneg FixedIv.S_pos_real.le]
          refine max_le hb.2.2.1 ?_
          have hbiB : (bi.beta.lo : ℝ) / (S : ℝ) ≤ betaOfX Q xi ∧ betaOfX Q xi ≤ (bi.beta.hi : ℝ) / (S : ℝ) := hci.2.2.2.1
          have hbjB : (bj.beta.lo : ℝ) / (S : ℝ) ≤ betaOfX Q xj ∧ betaOfX Q xj ≤ (bj.beta.hi : ℝ) / (S : ℝ) := hcj.2.2.2.1
          dsimp only [dLoAng]; split_ifs with hp_enf
          · have hdif := abs_le.mp (henf (hfp.enf_eq ▸ hp_enf))
            rw [Int.cast_max, max_div_of_nonneg FixedIv.S_pos_real.le, Int.cast_zero, zero_div]
            refine max_le hd0 ?_
            rw [Int.cast_max, max_div_of_nonneg FixedIv.S_pos_real.le]
            exact max_le (by push_cast; rw [sub_div]; linarith only [hbiB.1, hbjB.2, hdif.2])
              (by push_cast; rw [sub_div]; linarith only [hbjB.1, hbiB.2, hdif.1])
          · rw [Int.cast_zero, zero_div]; exact hd0
        have hd_le_hi0 : d ≤ (zHi0 : ℝ) / (S : ℝ) := by
          have hbiB : (bi.beta.lo : ℝ) / (S : ℝ) ≤ betaOfX Q xi ∧ betaOfX Q xi ≤ (bi.beta.hi : ℝ) / (S : ℝ) := hci.2.2.2.1
          have hbjB : (bj.beta.lo : ℝ) / (S : ℝ) ≤ betaOfX Q xj ∧ betaOfX Q xj ≤ (bj.beta.hi : ℝ) / (S : ℝ) := hcj.2.2.2.1
          dsimp only [zHi0]; rw [Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le]
          refine le_min hb.2.2.2 ?_
          dsimp only [dAngHi]; rw [Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le, nk_piHi_eq]
          exact le_min (hd1.trans FixedIv.pi_contains.2) (by
            push_cast
            have hdA : d ≤ betaOfX Q xi + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q xj := hdAng
            linarith only [hbiB.2, hbjB.2, hcutHi, hdA, add_div (bi.beta.hi : ℝ) (p.cutTermHi : ℝ) (S : ℝ), add_div ((bi.beta.hi : ℝ) + (p.cutTermHi : ℝ)) (bj.beta.hi : ℝ) (S : ℝ)])
        have hz0_ord : zLo0 ≤ zHi0 := by
          exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hd_ge_lo0.trans hd_le_hi0)
        simp only [not_lt.mpr hz0_ord, ↓reduceIte]
        have hdl := nk_computeDLenBounds_sound hp_src hsi_pos hsj_pos hd0 hd1 hci.2.2.1 hcj.2.2.1 hlmax
        split
        · exfalso
          rename_i hnone
          split_ifs at hnone
          cases hcb : NativeKernel.VoronoiK2.computeDLenBounds p bi bj with
          | none => rw [hcb] at hdl; exact hdl
          | some t => rcases t with ⟨_, _, _, _⟩; rw [hcb] at hnone; cases hnone
        · rename_i dLenLo dLenHi dLenSmooth hsome
          have hdlen_s :
              d ≤ (dLenHi : ℝ) / (S : ℝ) ∧
              (dLenSmooth = true →
                let c := (sOfX Q xi ^ 2 + sOfX Q xj ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q xi * sOfX Q xj);
                -1 < c ∧ c < 1 ∧ (FixedIv.mk dLenLo dLenHi).Contains (Real.arccos c) ∧ d ≤ Real.arccos c) := by
            split_ifs at hsome with hest
            · simp only [Option.some.injEq, Prod.mk.injEq] at hsome; rcases hsome with ⟨rfl, rfl, rfl⟩
              exact ⟨by rw [nk_piHi_eq]; exact hd1.trans FixedIv.pi_contains.2, fun h => by cases h⟩
            · cases hcb : NativeKernel.VoronoiK2.computeDLenBounds p bi bj with
              | none => rw [hcb] at hsome; cases hsome
              | some t =>
                rcases t with ⟨a, b, c, sm⟩; rw [hcb] at hsome hdl
                simp only [Option.some.injEq, Prod.mk.injEq] at hsome; rcases hsome with ⟨rfl, rfl, rfl⟩
                exact ⟨hdl.1, fun hsm => ⟨(hdl.2 hsm).1, (hdl.2 hsm).2.1, (hdl.2 hsm).2.2.2.1, (hdl.2 hsm).2.2.2.2⟩⟩
          set zHi := min zHi0 dLenHi
          have hd_le_zHi : d ≤ (zHi : ℝ) / (S : ℝ) := by
            dsimp only [zHi]; rw [Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le]; exact le_min hd_le_hi0 hdlen_s.1
          have hz1_ord : zLo0 ≤ zHi := by
            exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hd_ge_lo0.trans hd_le_zHi)
          rw [ite_eq_right (not_lt.mpr hz1_ord)]
          set zIv : NativeKernel.VoronoiK2.FixedIv := ⟨zLo0, zHi⟩
          have hzC : (trFIv zIv).Contains d := ⟨hd_ge_lo0, hd_le_zHi⟩
          set sd := (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast zIv).1
          set cd := (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast zIv).2
          set sd2 := NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt zIv 2)
          set sd2sq := NativeKernel.VoronoiK2.FixedIv.sq sd2
          set ds := NativeKernel.VoronoiK2.FixedIv.sub bi.s bj.s
          set r2 := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sq ds)
            (NativeKernel.VoronoiK2.FixedIv.scaleInt 4 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul bi.s bj.s) sd2sq))
          have hscC : (trFIv sd).Contains (Real.sin d) ∧ (trFIv cd).Contains (Real.cos d) := by
            have := trFIv_sinCosIvFast zIv
            rcases hsc1 : NativeKernel.VoronoiK2.FixedIv.sinCosIvFast zIv with ⟨sd', cd'⟩
            rw [hsc1] at this; dsimp only at this
            have hc := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast_contains hzC
            rw [← this] at hc; dsimp only [sd, cd]; rw [hsc1]; exact hc
          have hsd2C : (trFIv sd2).Contains (Real.sin (d / 2)) := by
            simp only [sd2, trFIv_sin, trFIv_divPosInt]
            exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast_contains (by simpa using FixedIv.divPosInt_contains (by norm_num : (0 : Int) < 2) hzC)
          have hsd2sqC : (trFIv sd2sq).Contains (Real.sin (d / 2) ^ 2) := by
            rw [trFIv_sq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hsd2C
          have hdsC : (trFIv ds).Contains (sOfX Q xi - sOfX Q xj) := by
            rw [trFIv_sub]; exact FixedIv.sub_contains hci.2.2.1 hcj.2.2.1
          have hr2C : (trFIv r2).Contains (chordSq (sOfX Q xi) (sOfX Q xj) d) := by
            simp only [r2, trFIv_add, trFIv_sq, trFIv_scaleInt, trFIv_mul]
            unfold chordSq
            have := FixedIv.add_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hdsC)
              (FixedIv.scaleInt_contains 4 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hci.2.2.1 hcj.2.2.1) hsd2sqC))
            simpa only [Int.cast_ofNat, mul_assoc] using this
          have hr2_not_hi : ¬(p.lMaxSq.hi < r2.lo) := fun hgt => by
            have := (div_lt_div_of_pos_right (by exact_mod_cast hgt : (p.lMaxSq.hi : ℝ) < (r2.lo : ℝ)) FixedIv.S_pos_real)
            have hlms := hfp.cLMaxSq.2; dsimp only [trBoundaryIv, trFIv] at hlms
            have hrlo := hr2C.1; dsimp only [trFIv] at hrlo
            linarith only [this, hrlo, hlmax, hlms]
          simp only [hr2_not_hi, ↓reduceIte]
          set r2cl := NativeKernel.VoronoiK2.FixedIv.clamp r2 0 p.lMaxSq.hi
          have hr2clC : (trFIv r2cl).Contains (chordSq (sOfX Q xi) (sOfX Q xj) d) := by
            rw [trFIv_clamp]
            exact FixedIv.clamp_contains hr2C (by rw [Int.cast_zero, zero_div]; exact hr2_pos.le) (hlmax.trans hfp.cLMaxSq.2)
          have hsplit_ok : ∀ (ax : Nat) (bOut : NativeKernel.VoronoiK2.Box3), bOut = ⟨b.x, b.y, zIv⟩ → (trBox3 bOut).Contains xi xj d :=
            fun _ _ heq => heq ▸ ⟨hb.1, hb.2.1, hzC⟩
          cases hsq_ell : NativeKernel.VoronoiK2.FixedIv.sqrt (NativeKernel.VoronoiK2.FixedIv.divPosInt r2cl 4) with
          | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
          | some ell =>
            dsimp only
            have hsq_ell' := trFIv_sqrt (NativeKernel.VoronoiK2.FixedIv.divPosInt r2cl 4)
            rw [hsq_ell, trFIv_divPosInt] at hsq_ell'; dsimp only [Option.map] at hsq_ell'
            have hellC : (trFIv ell).Contains (halfChord (sOfX Q xi) (sOfX Q xj) d) := by
              unfold halfChord; exact (FixedIv.sqrt_contains hsq_ell'.symm (by simpa using FixedIv.divPosInt_contains (by norm_num : (0 : Int) < 4) hr2clC)).1
            set dxi := NativeKernel.VoronoiK2.FixedIv.add ds (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul bj.s sd2sq))
            set dxj := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.neg ds) (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul bi.s sd2sq))
            set dyi := NativeKernel.VoronoiK2.FixedIv.mul bj.s sd
            set dyj := NativeKernel.VoronoiK2.FixedIv.mul bi.s sd
            have hdxiC : (trFIv dxi).Contains (dxI (sOfX Q xi) (sOfX Q xj) d) := by
              simp only [dxi, trFIv_add, trFIv_scaleInt, trFIv_mul]; unfold dxI
              simpa only [Int.cast_ofNat, mul_assoc] using FixedIv.add_contains hdsC (FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcj.2.2.1 hsd2sqC))
            have hdxjC : (trFIv dxj).Contains (dxJ (sOfX Q xi) (sOfX Q xj) d) := by
              simp only [dxj, trFIv_add, trFIv_neg, trFIv_scaleInt, trFIv_mul]; unfold dxJ
              exact bnd_contains_of_eq (FixedIv.add_contains (FixedIv.neg_contains hdsC) (FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hci.2.2.1 hsd2sqC))) (by ring)
            have hdyiC : (trFIv dyi).Contains (dyI (sOfX Q xj) d) := by rw [trFIv_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcj.2.2.1 hscC.1
            have hdyjC : (trFIv dyj).Contains (dyJ (sOfX Q xi) d) := by rw [trFIv_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hci.2.2.1 hscC.1
            have hsdO := nk_ordered_of_contains hscC.1
            have hsd2sqO := nk_ordered_of_contains hsd2sqC
            have hdsO := nk_ordered_of_contains hdsC
            have hsiO := nk_ordered_of_contains hci.2.2.1
            have hsjO := nk_ordered_of_contains hcj.2.2.1
            have heta_eq := trFIv_evalEtaBranchFast (dxj := dxj) (r2 := r2)
              (nk_ordered_add hdsO (nk_ordered_scaleInt 2 (nk_ordered_mul hsjO hsd2sqO)))
              (nk_ordered_mul hsjO hsdO) (nk_ordered_mul hsiO hsdO)
            rcases heta1 : NativeKernel.VoronoiK2.evalEtaBranchFast dxi dxj dyi dyj r2 with ⟨branch, etaAng0⟩
            rw [heta1] at heta_eq; dsimp only at heta_eq
            have heta_s := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalEtaBranchFast_sound hsi_pos.le hsj_pos.le hd0 hd1 hdxiC hdxjC hdyiC hdyjC hr2C
            rw [← heta_eq] at heta_s; dsimp only at heta_s
            set etaAng := if branch == 0 then
                match NativeKernel.VoronoiK2.diagEtaClampIv p bx by_ (min bi.s.lo bj.s.lo) zIv.hi with
                | some cl => cl | none => etaAng0
              else etaAng0
            have hetaC : if branch = 2 then (trFIv etaAng).Contains (Real.pi - d - geomEtaI (sOfX Q xi) (sOfX Q xj) d)
                else (trFIv etaAng).Contains (geomEtaI (sOfX Q xi) (sOfX Q xj) d) := by
              by_cases hb2 : branch = 2
              · simp only [hb2, ↓reduceIte, etaAng, show ((2 : Nat) == 0) = false by decide, Bool.false_eq_true]
                exact heta_s.2.1 hb2
              · simp only [hb2, ↓reduceIte, etaAng]
                by_cases hb0 : (branch == 0) = true
                · simp only [hb0, ↓reduceIte]
                  cases hcl : NativeKernel.VoronoiK2.diagEtaClampIv p bx by_ (min bi.s.lo bj.s.lo) zIv.hi with
                  | none => exact (heta_s.2.2 hb2).1 hr2_pos
                  | some cl =>
                    have hsLo : ((min bi.s.lo bj.s.lo : Int) : ℝ) / (S : ℝ) ≤ sOfX Q xj := by
                      rw [Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le]; exact (min_le_right _ _).trans hcj.2.2.1.1
                    exact nk_diagEtaClampIv_sound hp_src hcl hxi hxj hd0 hd_le_zHi hsLo henf hr2_pos
                · simp only [Bool.eq_false_iff.mpr hb0, Bool.false_eq_true, ↓reduceIte]; exact (heta_s.2.2 hb2).1 hr2_pos
            have hnat1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalBoundaryObjFast_upper hfp (useLeInD := false) hsi_pos.le hsj_pos.le hd0 hd1
              hci.2.2.1 hcj.2.2.1 hci.2.2.2.1 hcj.2.2.2.1 hzC hr2clC hellC hetaC
            rw [← trFIv_evalBoundaryObjFast hp_src bi.s bj.s bi.beta bj.beta zIv r2cl ell etaAng branch false] at hnat1
            have h_ite_step : ∀ {c : Prop} [Decidable c]
                {a b : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Box3},
                (c → (a = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (boundRaw : ℝ) / (S : ℝ)) ∧
                     (∀ ax bOut, a = .split ax bOut → (trBox3 bOut).Contains xi xj d)) →
                (¬c → (b = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (boundRaw : ℝ) / (S : ℝ)) ∧
                      (∀ ax bOut, b = .split ax bOut → (trBox3 bOut).Contains xi xj d)) →
                ((if c then a else b) = .ok → boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d (geomEtaI (sOfX Q xi) (sOfX Q xj) d) ≤ (boundRaw : ℝ) / (S : ℝ)) ∧
                (∀ ax bOut, (if c then a else b) = .split ax bOut → (trBox3 bOut).Contains xi xj d) := by
              intro c _ a b h1 h2
              by_cases hc : c
              · rw [ite_eq_left hc]; exact h1 hc
              · rw [ite_eq_right hc]; exact h2 hc
            apply h_ite_step
            · intro hn1
              exact ⟨fun _ => hnat1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hn1) FixedIv.S_pos_real.le),
                     fun _ _ h => by cases h⟩
            · intro _
              have hnat2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalBoundaryObjFast_upper hfp (useLeInD := true) hsi_pos.le hsj_pos.le hd0 hd1
                hci.2.2.1 hcj.2.2.1 hci.2.2.2.1 hcj.2.2.2.1 hzC hr2clC hellC hetaC
              rw [← trFIv_evalBoundaryObjFast hp_src bi.s bj.s bi.beta bj.beta zIv r2cl ell etaAng branch true] at hnat2
              apply h_ite_step
              · intro hn2
                have hle2 : (NativeKernel.VoronoiK2.evalBoundaryObjFast p bi.s bj.s bi.beta bj.beta zIv r2cl ell branch etaAng true).hi ≤ boundRaw := by
                  by_cases hpos : 0 < p.le.lo
                  · rw [ite_eq_left hpos] at hn2; exact hn2
                  · rw [ite_eq_right hpos] at hn2; cases hn2
                exact ⟨fun _ => hnat2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle2) FixedIv.S_pos_real.le),
                       fun _ _ h => by cases h⟩
              · intro _
                apply h_ite_step
                · intro hmv
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, nk_piLo_eq] at hmv
                  rcases hmv with ⟨⟨hbr_ne, hzlo0⟩, hzhipi⟩
                  have hbx_bnd : 0 ≤ bx.lo ∧ bx.hi ≤ piLo := by
                    unfold NativeKernel.VoronoiK2.evalSBetaIv at hbi
                    split at hbi
                    · cases hbi
                    · rename_i h; simp only [Bool.or_eq_true, not_or] at h
                      exact ⟨le_of_not_gt fun hc => h.1.2 (decide_eq_true hc), le_of_not_gt fun hc => h.2 (decide_eq_true hc)⟩
                  have hby_bnd : 0 ≤ by_.lo ∧ by_.hi ≤ piLo := by
                    unfold NativeKernel.VoronoiK2.evalSBetaIv at hbj
                    split at hbj
                    · cases hbj
                    · rename_i h; simp only [Bool.or_eq_true, not_or] at h
                      exact ⟨le_of_not_gt fun hc => h.1.2 (decide_eq_true hc), le_of_not_gt fun hc => h.2 (decide_eq_true hc)⟩
                  have hbxO : bx.lo ≤ bx.hi := nk_ordered_of_contains hxi
                  have hbyO : by_.lo ≤ by_.hi := nk_ordered_of_contains hxj
                  have hzhipiI : zIv.hi ≤ piLo := by
                    have h := decide_eq_true_eq.mp hzhipi
                    dsimp only [zIv, zHi]; rw [← nk_piLo_eq]; exact h
                  have hzlo0I : 0 ≤ zIv.lo := by dsimp only [zIv]; exact hzlo0
                  have hz_dom : ∀ t, (trFIv zIv).Contains t → 0 ≤ t ∧ t ≤ Real.pi := fun t ht =>
                    ⟨(div_nonneg (by exact_mod_cast hzlo0I) FixedIv.S_pos_real.le).trans ht.1,
                     ht.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hzhipiI) FixedIv.S_pos_real.le).trans FixedIv.pi_contains.1)⟩
                  have hz_lt_pi : (zIv.hi : ℝ) / (S : ℝ) < Real.pi :=
                    (div_le_div_of_nonneg_right (by exact_mod_cast hzhipiI) FixedIv.S_pos_real.le).trans_lt bnd_piLo_lt_pi
                  have hcond_all : ∀ u v t, (trFIv bx).Contains u → (trFIv by_).Contains v → (trFIv zIv).Contains t →
                      0 < chordSq (sOfX Q u) (sOfX Q v) t ∧ SmoothBranchCond branch (sOfX Q u) (sOfX Q v) t := by
                    intro u v t hu hv ht
                    have hcu := nk_evalSBetaIv_sound hp_src hbi hu
                    have hcv := nk_evalSBetaIv_sound hp_src hbj hv
                    have htd := hz_dom t ht
                    have hsc_t := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast_contains ht
                    have hsd_t : (trFIv sd).Contains (Real.sin t) := by
                      have h := trFIv_sinCosIvFast zIv; rcases h1 : NativeKernel.VoronoiK2.FixedIv.sinCosIvFast zIv with ⟨a, c⟩
                      rw [h1] at h; dsimp only at h; rw [← h] at hsc_t; dsimp only [sd]; rw [h1]; exact hsc_t.1
                    have hsd2_t : (trFIv sd2sq).Contains (Real.sin (t / 2) ^ 2) := by
                      simp only [sd2sq, sd2, trFIv_sq, trFIv_sin, trFIv_divPosInt]
                      exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast_contains (by simpa using FixedIv.divPosInt_contains (by norm_num : (0 : Int) < 2) ht))
                    have hds_t : (trFIv ds).Contains (sOfX Q u - sOfX Q v) := by rw [trFIv_sub]; exact FixedIv.sub_contains hcu.2.2.1 hcv.2.2.1
                    have hdxi_t : (trFIv dxi).Contains (dxI (sOfX Q u) (sOfX Q v) t) := by
                      simp only [dxi, trFIv_add, trFIv_scaleInt, trFIv_mul]; unfold dxI
                      simpa only [Int.cast_ofNat, mul_assoc] using FixedIv.add_contains hds_t (FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcv.2.2.1 hsd2_t))
                    have hdxj_t : (trFIv dxj).Contains (dxJ (sOfX Q u) (sOfX Q v) t) := by
                      simp only [dxj, trFIv_add, trFIv_neg, trFIv_scaleInt, trFIv_mul]; unfold dxJ
                      exact bnd_contains_of_eq (FixedIv.add_contains (FixedIv.neg_contains hds_t) (FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcu.2.2.1 hsd2_t))) (by ring)
                    have hdyi_t : (trFIv dyi).Contains (dyI (sOfX Q v) t) := by rw [trFIv_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcv.2.2.1 hsd_t
                    have hdyj_t : (trFIv dyj).Contains (dyJ (sOfX Q u) t) := by rw [trFIv_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcu.2.2.1 hsd_t
                    have hr2_t : (trFIv r2).Contains (chordSq (sOfX Q u) (sOfX Q v) t) := by
                      simp only [r2, trFIv_add, trFIv_sq, trFIv_scaleInt, trFIv_mul]; unfold chordSq
                      simpa only [Int.cast_ofNat, mul_assoc] using FixedIv.add_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hds_t)
                        (FixedIv.scaleInt_contains 4 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcu.2.2.1 hcv.2.2.1) hsd2_t))
                    have heta_t := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalEtaBranchFast_sound (sOfX_pos hfp.hQ).le (sOfX_pos hfp.hQ).le htd.1 htd.2 hdxi_t hdxj_t hdyi_t hdyj_t hr2_t
                    rw [← heta_eq] at heta_t; exact heta_t.1 hbr_ne
                  cases hsq_r : NativeKernel.VoronoiK2.FixedIv.sqrt r2 with
                  | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                  | some rIv =>
                    dsimp only
                    cases hgr : NativeKernel.VoronoiK2.evalGrad3Iv p bi bj sd cd dxi dxj dyi dyj r2 rIv with
                    | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                    | some g =>
                      rcases g with ⟨gxi, gxj, gd⟩; dsimp only
                      have hgrad_all : ∀ u v t, (trFIv bx).Contains u → (trFIv by_).Contains v → (trFIv zIv).Contains t →
                          (trFIv gxi).Contains (dSmoothBoundaryDxi sp u v t) ∧
                          (trFIv gxj).Contains (dSmoothBoundaryDxj sp u v t) ∧
                          (trFIv gd).Contains (dBoundaryDd sp (sOfX Q u) (sOfX Q v) t) := by
                        intro u v t hu hv ht
                        have hcu := nk_evalSBetaIv_sound hp_src hbi hu
                        have hcv := nk_evalSBetaIv_sound hp_src hbj hv
                        have htd := hz_dom t ht
                        have hsc_t := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast_contains ht
                        have hscd_t : (trFIv sd).Contains (Real.sin t) ∧ (trFIv cd).Contains (Real.cos t) := by
                          have h := trFIv_sinCosIvFast zIv; rcases h1 : NativeKernel.VoronoiK2.FixedIv.sinCosIvFast zIv with ⟨a, c⟩
                          rw [h1] at h; dsimp only at h; rw [← h] at hsc_t; dsimp only [sd, cd]; rw [h1]; exact hsc_t
                        have hsd2_t : (trFIv sd2sq).Contains (Real.sin (t / 2) ^ 2) := by
                          simp only [sd2sq, sd2, trFIv_sq, trFIv_sin, trFIv_divPosInt]
                          exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast_contains (by simpa using FixedIv.divPosInt_contains (by norm_num : (0 : Int) < 2) ht))
                        have hds_t : (trFIv ds).Contains (sOfX Q u - sOfX Q v) := by rw [trFIv_sub]; exact FixedIv.sub_contains hcu.2.2.1 hcv.2.2.1
                        have hdxi_t : (trFIv dxi).Contains (dxI (sOfX Q u) (sOfX Q v) t) := by
                          simp only [dxi, trFIv_add, trFIv_scaleInt, trFIv_mul]; unfold dxI
                          simpa only [Int.cast_ofNat, mul_assoc] using FixedIv.add_contains hds_t (FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcv.2.2.1 hsd2_t))
                        have hdxj_t : (trFIv dxj).Contains (dxJ (sOfX Q u) (sOfX Q v) t) := by
                          simp only [dxj, trFIv_add, trFIv_neg, trFIv_scaleInt, trFIv_mul]; unfold dxJ
                          exact bnd_contains_of_eq (FixedIv.add_contains (FixedIv.neg_contains hds_t) (FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcu.2.2.1 hsd2_t))) (by ring)
                        have hdyi_t : (trFIv dyi).Contains (dyI (sOfX Q v) t) := by rw [trFIv_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcv.2.2.1 hscd_t.1
                        have hdyj_t : (trFIv dyj).Contains (dyJ (sOfX Q u) t) := by rw [trFIv_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcu.2.2.1 hscd_t.1
                        have hr2_t : (trFIv r2).Contains (chordSq (sOfX Q u) (sOfX Q v) t) := by
                          simp only [r2, trFIv_add, trFIv_sq, trFIv_scaleInt, trFIv_mul]; unfold chordSq
                          simpa only [Int.cast_ofNat, mul_assoc] using FixedIv.add_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hds_t)
                            (FixedIv.scaleInt_contains 4 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcu.2.2.1 hcv.2.2.1) hsd2_t))
                        have hsqr' := trFIv_sqrt r2; rw [hsq_r] at hsqr'; dsimp only [Option.map] at hsqr'
                        have hr_t := (FixedIv.sqrt_contains hsqr'.symm hr2_t).1
                        have hgr_eq := trFIv_evalGrad3Iv p bi bj sd cd dxi dxj dyi dyj r2 rIv
                        rw [hgr] at hgr_eq; dsimp only [Option.map] at hgr_eq
                        exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalGrad3Fast_sound hfp hgr_eq.symm htd.1 htd.2
                          hcu.2.2.1 hcv.2.2.1 hcu.2.2.2.2.1 hcv.2.2.2.2.1 hcu.2.2.2.2.2 hcv.2.2.2.2.2
                          hscd_t.1 hscd_t.2 hdxi_t hdxj_t hdyi_t hdyj_t hr2_t hr_t
                      -- Helper to close all `split` branches trivially since `bOut = b'`.
                      have hrem_mul : ∀ (iv g : NativeKernel.VoronoiK2.FixedIv) (a : Int), iv.lo ≤ a ∧ a ≤ iv.hi →
                          max (max 0 ((g.hi : ℝ) / (S : ℝ)) * ((iv.hi : ℝ) / (S : ℝ) - (a : ℝ) / (S : ℝ)))
                              (max 0 (-((g.lo : ℝ) / (S : ℝ))) * ((a : ℝ) / (S : ℝ) - (iv.lo : ℝ) / (S : ℝ))) ≤
                            (NativeKernel.VoronoiK2.mvtRem iv g a : ℝ) / (S : ℝ) := fun iv g a ha => by
                        rw [nk_mvtRem_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem_bounds_mul (iv := trFIv iv) (g := trFIv g) ha
                      -- Case 1
                      apply h_ite_step
                      · intro hc1
                        simp only [Bool.and_eq_true, decide_eq_true_eq, nk_piLo_eq] at hc1
                        rcases hc1 with ⟨⟨⟨hgd0, hloA⟩, hhiA⟩, hpiA⟩
                        set tgx := NativeKernel.VoronoiK2.FixedIv.add gxi (NativeKernel.VoronoiK2.FixedIv.mul gd bi.dbdx)
                        set tgy := NativeKernel.VoronoiK2.FixedIv.add gxj (NativeKernel.VoronoiK2.FixedIv.mul gd bj.dbdx)
                        set ax := NativeKernel.VoronoiK2.mvtAnchor bx tgx
                        set ay := NativeKernel.VoronoiK2.mvtAnchor by_ tgy
                        set rx := NativeKernel.VoronoiK2.mvtRem bx tgx ax
                        set ry := NativeKernel.VoronoiK2.mvtRem by_ tgy ay
                        cases hpa : NativeKernel.VoronoiK2.evalSBetaPt p ax with
                        | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                        | some pti =>
                          cases hpb : NativeKernel.VoronoiK2.evalSBetaPt p ay with
                          | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                          | some ptj =>
                            dsimp only
                            set dzA : NativeKernel.VoronoiK2.FixedIv := ⟨pti.beta.lo + p.cutTermLo + ptj.beta.lo, min NativeKernel.VoronoiK2.piLo (pti.beta.hi + p.cutTermHi + ptj.beta.hi)⟩
                            cases hanc : NativeKernel.VoronoiK2.evalBoundaryAnchorIv p branch ax ay dzA with
                            | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                            | some vr =>
                              rcases vr with ⟨va, r2a⟩; dsimp only
                              by_cases hsum : va.hi + rx + ry ≤ boundRaw
                              · simp only [hsum, ↓reduceIte]
                                refine ⟨fun _ => ?_, fun _ _ h => by cases h⟩
                                have hδ_in : ∀ u ∈ Set.Icc ((bx.lo : ℝ) / (S : ℝ)) ((bx.hi : ℝ) / (S : ℝ)),
                                    ∀ v ∈ Set.Icc ((by_.lo : ℝ) / (S : ℝ)) ((by_.hi : ℝ) / (S : ℝ)),
                                    betaOfX Q u + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q v ∈ Set.Icc ((zIv.lo : ℝ) / (S : ℝ)) ((zIv.hi : ℝ) / (S : ℝ)) := by
                                  intro u hu v hv
                                  have hcu := nk_evalSBetaIv_sound hp_src hbi hu
                                  have hcv := nk_evalSBetaIv_sound hp_src hbj hv
                                  dsimp only [trFIv] at hcu hcv
                                  refine ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hloA : (zIv.lo : ℝ) ≤ (dAngLo : ℝ)) FixedIv.S_pos_real.le).trans ?_, ?_⟩
                                  · dsimp only [dAngLo]; rw [Int.cast_add, Int.cast_add, add_div, add_div]
                                    linarith only [hcu.2.2.2.1.1, hcv.2.2.2.1.1, hcutLo]
                                  · have h1 := div_le_div_of_nonneg_right (by exact_mod_cast hhiA : (dAngHi : ℝ) ≤ zIv.hi) FixedIv.S_pos_real.le
                                    have hnot_pi : ¬(NativeKernel.VoronoiK2.piHi < bi.beta.hi + p.cutTermHi + bj.beta.hi) := fun hgt => by
                                      have hlt : piLo < NativeKernel.VoronoiK2.piHi := by rw [nk_piHi_eq]; decide
                                      have hpiA' : dAngHi ≤ piLo := by rw [← nk_piLo_eq]; exact decide_eq_true_eq.mp hpiA
                                      dsimp only [dAngHi] at hpiA'; rw [min_eq_left hgt.le] at hpiA'; omega
                                    dsimp only [dAngHi] at h1; rw [min_eq_right (le_of_not_gt hnot_pi), Int.cast_add, Int.cast_add, add_div, add_div] at h1
                                    linarith only [hcu.2.2.2.1.2, hcv.2.2.2.1.2, hcutHi, h1]
                                have haxM : bx.lo ≤ ax ∧ ax ≤ bx.hi := by rw [show ax = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv bx) (trFIv tgx) from nk_mvtAnchor_eq _ _]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor_mem hbxO
                                have hayM : by_.lo ≤ ay ∧ ay ≤ by_.hi := by rw [show ay = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv by_) (trFIv tgy) from nk_mvtAnchor_eq _ _]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor_mem hbyO
                                have haxI : (trFIv bx).Contains ((ax : ℝ) / (S : ℝ)) := ⟨div_le_div_of_nonneg_right (by exact_mod_cast haxM.1) FixedIv.S_pos_real.le, div_le_div_of_nonneg_right (by exact_mod_cast haxM.2) FixedIv.S_pos_real.le⟩
                                have hayI : (trFIv by_).Contains ((ay : ℝ) / (S : ℝ)) := ⟨div_le_div_of_nonneg_right (by exact_mod_cast hayM.1) FixedIv.S_pos_real.le, div_le_div_of_nonneg_right (by exact_mod_cast hayM.2) FixedIv.S_pos_real.le⟩
                                have hciA := nk_evalSBetaPt_sound hp_src (hbx_bnd.1.trans haxM.1) (haxM.2.trans hbx_bnd.2) hpa
                                have hcjA := nk_evalSBetaPt_sound hp_src (hby_bnd.1.trans hayM.1) (hayM.2.trans hby_bnd.2) hpb
                                dsimp only [trFIv] at hciA hcjA
                                have hδA_in : (trFIv dzA).Contains (betaOfX Q ((ax : ℝ) / (S : ℝ)) + (sp.cutMult : ℝ) * alphaMax Q + betaOfX Q ((ay : ℝ) / (S : ℝ))) := by
                                  refine ⟨?_, ?_⟩
                                  · dsimp only [dzA, trFIv]; rw [Int.cast_add, Int.cast_add, add_div, add_div]
                                    linarith only [hciA.2.2.2.1, hcjA.2.2.2.1, hcutLo]
                                  · dsimp only [dzA, trFIv]; rw [nk_piLo_eq, Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le]
                                    refine le_min ((hδ_in _ haxI _ hayI).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hzhipiI) FixedIv.S_pos_real.le)) ?_
                                    rw [Int.cast_add, Int.cast_add, add_div, add_div]
                                    linarith only [hciA.2.2.2.2, hcjA.2.2.2.2, hcutHi]
                                have hδA_dom := hz_dom _ (hδ_in _ haxI _ hayI)
                                have hva := (nk_evalBoundaryAnchorIv_sound hp_src (hbx_bnd.1.trans haxM.1) (haxM.2.trans hbx_bnd.2) (hby_bnd.1.trans hayM.1) (hayM.2.trans hby_bnd.2) hanc hδA_in hδA_dom.1 hδA_dom.2).2.1
                                have hmvt := bnd_ang_2d_upper hfp.hQ
                                  (zLo := (zIv.lo : ℝ) / (S : ℝ)) (zHi := (zIv.hi : ℝ) / (S : ℝ))
                                  (uLo := (zIv.lo : ℝ) / (S : ℝ)) (uHi := (zIv.hi : ℝ) / (S : ℝ))
                                  (tgxLo := (tgx.lo : ℝ) / (S : ℝ)) (tgxHi := (tgx.hi : ℝ) / (S : ℝ))
                                  (tgyLo := (tgy.lo : ℝ) / (S : ℝ)) (tgyHi := (tgy.hi : ℝ) / (S : ℝ))
                                  (div_le_div_of_nonneg_right (by exact_mod_cast hz1_ord) FixedIv.S_pos_real.le)
                                  (div_nonneg (by exact_mod_cast hzlo0I) FixedIv.S_pos_real.le) hz_lt_pi.le
                                  (div_nonneg (by exact_mod_cast hzlo0I) FixedIv.S_pos_real.le) hz_lt_pi hδ_in haxI hayI
                                  (fun u hu v hv t ht => (hcond_all u v t hu hv ht).1)
                                  (fun u hu v hv t ht => (hcond_all u v t hu hv ht).1)
                                  (fun u hu v hv t ht => (div_nonneg (by exact_mod_cast hgd0) FixedIv.S_pos_real.le).trans (hgrad_all u v t hu hv ht).2.2.1)
                                  (fun u hu v hv t ht => (div_nonneg (by exact_mod_cast hgd0) FixedIv.S_pos_real.le).trans (hgrad_all u v t hu hv ht).2.2.1)
                                  (fun u hu v hv => by
                                    have h1 := FixedIv.add_contains (hgrad_all u v _ hu hv (hδ_in u hu v hv)).1
                                      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (hgrad_all u v _ hu hv (hδ_in u hu v hv)).2.2 (nk_evalSBetaIv_sound hp_src hbi hu).2.2.2.2.2)
                                    rw [← trFIv_mul, ← trFIv_add] at h1; exact ⟨h1.1, h1.2⟩)
                                  (fun u hu v hv => by
                                    have h1 := FixedIv.add_contains (hgrad_all u v _ hu hv (hδ_in u hu v hv)).2.1
                                      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (hgrad_all u v _ hu hv (hδ_in u hu v hv)).2.2 (nk_evalSBetaIv_sound hp_src hbj hv).2.2.2.2.2)
                                    rw [← trFIv_mul, ← trFIv_add] at h1; exact ⟨h1.1, h1.2⟩)
                                  hxi hxj hzC hdAng
                                have hsumR : (va.hi : ℝ) / (S : ℝ) + (rx : ℝ) / (S : ℝ) + (ry : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
                                  have h1 : ((va.hi + rx + ry : Int) : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) :=
                                    div_le_div_of_nonneg_right (by exact_mod_cast hsum) FixedIv.S_pos_real.le
                                  push_cast at h1; linarith [add_div (va.hi : ℝ) (rx : ℝ) (S : ℝ), add_div ((va.hi : ℝ) + (rx : ℝ)) (ry : ℝ) (S : ℝ)]
                                have hrxR := hrem_mul bx tgx ax haxM
                                have hryR := hrem_mul by_ tgy ay hayM
                                dsimp only [trFIv] at hmvt hva
                                exact hmvt.trans (by linarith only [hva.2, hrxR, hryR, hsumR])
                              · simp only [hsum, ↓reduceIte]
                                apply h_ite_step
                                · intro _; exact ⟨(fun h => by cases h), fun _ _ h => by cases h⟩
                                · intro _; exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact ⟨hb.1, hb.2.1, hzC⟩⟩
                      · intro _
                        -- Case 2
                        apply h_ite_step
                        · intro hc2
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                          rcases hc2 with ⟨⟨⟨⟨hgd0, hsm⟩, hsdPos⟩, hloL⟩, hhiL⟩
                          have hdenI_p : 0 < 2 * sOfX Q xi ^ 2 * sOfX Q xj * Real.sin d := by
                            have := (div_pos (by exact_mod_cast hsdPos : (0 : ℝ) < (sd.lo : ℝ)) FixedIv.S_pos_real).trans_le hscC.1.1; positivity
                          cases hddi : NativeKernel.VoronoiK2.FixedIv.div
                              (NativeKernel.VoronoiK2.FixedIv.neg (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.sq bi.s) (NativeKernel.VoronoiK2.FixedIv.sq bj.s)) p.lMaxSq))
                              (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.sq bi.s) bj.s) sd)) with
                          | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                          | some ddi =>
                            cases hddj : NativeKernel.VoronoiK2.FixedIv.div
                                (NativeKernel.VoronoiK2.FixedIv.neg (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.sq bj.s) (NativeKernel.VoronoiK2.FixedIv.sq bi.s)) p.lMaxSq))
                                (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.sq bj.s) bi.s) sd)) with
                            | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                            | some ddj =>
                              dsimp only
                              set tgx := NativeKernel.VoronoiK2.FixedIv.add gxi (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul gd ddi) bi.dsdx)
                              set tgy := NativeKernel.VoronoiK2.FixedIv.add gxj (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul gd ddj) bj.dsdx)
                              set ax := NativeKernel.VoronoiK2.mvtAnchor bx tgx
                              set ay := NativeKernel.VoronoiK2.mvtAnchor by_ tgy
                              set rx := NativeKernel.VoronoiK2.mvtRem bx tgx ax
                              set ry := NativeKernel.VoronoiK2.mvtRem by_ tgy ay
                              cases hpa : NativeKernel.VoronoiK2.evalSBetaPt p ax with
                              | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                              | some pti =>
                                cases hpb : NativeKernel.VoronoiK2.evalSBetaPt p ay with
                                | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                                | some ptj =>
                                  dsimp only
                                  cases hcA : NativeKernel.VoronoiK2.FixedIv.div
                                      (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sq pti.s) (NativeKernel.VoronoiK2.FixedIv.sq ptj.s)) p.lMaxSq)
                                      (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul pti.s ptj.s)) with
                                  | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                                  | some cA =>
                                    dsimp only
                                    cases hdzA : NativeKernel.VoronoiK2.FixedIv.acos (NativeKernel.VoronoiK2.FixedIv.clampUnit cA) with
                                    | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                                    | some dzA =>
                                      dsimp only
                                      cases hanc : NativeKernel.VoronoiK2.evalBoundaryAnchorIv p branch ax ay dzA with
                                      | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                                      | some vr =>
                                        rcases vr with ⟨va, _⟩; dsimp only
                                        by_cases hsum : va.hi + rx + ry ≤ boundRaw
                                        · simp only [hsum, ↓reduceIte]
                                          refine ⟨fun _ => ?_, fun _ _ h => by cases h⟩
                                          have hc_all : ∀ u ∈ Set.Icc ((bx.lo : ℝ) / (S : ℝ)) ((bx.hi : ℝ) / (S : ℝ)),
                                              ∀ v ∈ Set.Icc ((by_.lo : ℝ) / (S : ℝ)) ((by_.hi : ℝ) / (S : ℝ)),
                                              let c := (sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v);
                                              -1 < c ∧ c < 1 ∧ Real.arccos c ∈ Set.Icc ((zIv.lo : ℝ) / (S : ℝ)) ((zIv.hi : ℝ) / (S : ℝ)) := by
                                            intro u hu v hv
                                            have hcu := nk_evalSBetaIv_sound hp_src hbi hu
                                            have hcv := nk_evalSBetaIv_sound hp_src hbj hv
                                            have hc_eq := nk_computeDLenBounds_eq hp_src hsiO hsjO
                                            -- Use `cIv` from `computeDLenBounds` which strictly lies in `(-1, 1)`.
                                            split_ifs at hsome with hest
                                            · simp only [Option.some.injEq, Prod.mk.injEq] at hsome; exact absurd hsm (by rw [← hsome.2.2]; decide)
                                            · cases hcb : NativeKernel.VoronoiK2.computeDLenBounds p bi bj with
                                              | none => rw [hcb] at hsome; cases hsome
                                              | some t =>
                                                rcases t with ⟨a, b', cIv, sm'⟩; rw [hcb] at hsome hc_eq
                                                simp only [Option.some.injEq, Prod.mk.injEq] at hsome; rcases hsome with ⟨rfl, rfl, rfl⟩
                                                unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.computeDLenBounds at hc_eq; dsimp only at hc_eq
                                                split_ifs at hc_eq with hr'
                                                · cases hc_eq
                                                · cases hd_c : FixedIv.div _ _ with
                                                  | none =>
                                                    rw [hd_c] at hc_eq; dsimp only at hc_eq
                                                    have hsmF : sm' = false := by
                                                      have := congrArg (Option.map (fun x => x.2.2.2)) hc_eq
                                                      simpa using this
                                                    exact absurd hsm (by rw [hsmF]; decide)
                                                  | some cIv' =>
                                                    rw [hd_c] at hc_eq; dsimp only at hc_eq
                                                    split_ifs at hc_eq with hgt hle'
                                                    · cases hc_eq
                                                    · have hsmF : sm' = false := by
                                                        have := congrArg (Option.map (fun x => x.2.2.2)) hc_eq
                                                        simpa using this
                                                      exact absurd hsm (by rw [hsmF]; decide)
                                                    · cases hac : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.clampUnitFast cIv') with
                                                      | none =>
                                                        rw [hac] at hc_eq; dsimp only at hc_eq
                                                        have hsmF : sm' = false := by
                                                          have := congrArg (Option.map (fun x => x.2.2.2)) hc_eq
                                                          simpa using this
                                                        exact absurd hsm (by rw [hsmF]; decide)
                                                      | some dlIv =>
                                                        rw [hac] at hc_eq
                                                        dsimp only [Option.map] at hc_eq
                                                        simp only [Option.some.injEq, Prod.mk.injEq] at hc_eq
                                                        have hsmB : (-S < cIv'.lo && cIv'.hi < S) = true := by
                                                          rw [← hc_eq.2.2.2]; exact hsm
                                                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsmB
                                                        have hcC' := (FixedIv.div_contains hd_c
                                                          (FixedIv.sub_contains (FixedIv.add_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hcu.2.2.1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hcv.2.2.1)) hfp.cLMaxSq)
                                                          (by change (FixedIv.scaleInt 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv bi.s) (trFIv bj.s))).Contains _; simpa only [Int.cast_ofNat, mul_assoc] using FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hcu.2.2.1 hcv.2.2.1))).1
                                                        have h1 : (-1 : ℝ) < (sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v) := by
                                                          rw [mul_assoc]
                                                          exact lt_of_lt_of_le (show (-1 : ℝ) < (cIv'.lo : ℝ) / (S : ℝ) by rw [show (-1 : ℝ) = (-S : ℝ) / (S : ℝ) by field_simp [FixedIv.S_pos_real.ne']]; exact div_lt_div_of_pos_right (by exact_mod_cast hsmB.1) FixedIv.S_pos_real) hcC'.1
                                                        have h2 : (sOfX Q u ^ 2 + sOfX Q v ^ 2 - (sp.lMaxSq : ℝ)) / (2 * sOfX Q u * sOfX Q v) < 1 := by
                                                          rw [mul_assoc]
                                                          exact lt_of_le_of_lt hcC'.2 (show (cIv'.hi : ℝ) / (S : ℝ) < 1 by rw [show (1 : ℝ) = (S : ℝ) / (S : ℝ) by field_simp [FixedIv.S_pos_real.ne']]; exact div_lt_div_of_pos_right (by exact_mod_cast hsmB.2) FixedIv.S_pos_real)
                                                        have hacC := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.clampUnitFast_contains hcC' (by rw [← mul_assoc]; exact h1.le) (by rw [← mul_assoc]; exact h2.le)) hac
                                                        rw [← mul_assoc] at hacC
                                                        have hloL' : (zIv.lo : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by dsimp only [zIv]; exact hloL : zIv.lo ≤ a)
                                                        have hhiL' : (b' : ℝ) ≤ (zIv.hi : ℝ) := by exact_mod_cast (by dsimp only [zIv]; exact hhiL : b' ≤ zIv.hi)
                                                        exact ⟨h1, h2,
                                                          (div_le_div_of_nonneg_right hloL' FixedIv.S_pos_real.le).trans (hc_eq.1 ▸ hacC.1),
                                                          (hc_eq.2.1 ▸ hacC.2).trans (div_le_div_of_nonneg_right hhiL' FixedIv.S_pos_real.le)⟩
                                          have haxM : bx.lo ≤ ax ∧ ax ≤ bx.hi := by rw [show ax = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv bx) (trFIv tgx) from nk_mvtAnchor_eq _ _]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor_mem hbxO
                                          have hayM : by_.lo ≤ ay ∧ ay ≤ by_.hi := by rw [show ay = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv by_) (trFIv tgy) from nk_mvtAnchor_eq _ _]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor_mem hbyO
                                          have haxI : (trFIv bx).Contains ((ax : ℝ) / (S : ℝ)) := ⟨div_le_div_of_nonneg_right (by exact_mod_cast haxM.1) FixedIv.S_pos_real.le, div_le_div_of_nonneg_right (by exact_mod_cast haxM.2) FixedIv.S_pos_real.le⟩
                                          have hayI : (trFIv by_).Contains ((ay : ℝ) / (S : ℝ)) := ⟨div_le_div_of_nonneg_right (by exact_mod_cast hayM.1) FixedIv.S_pos_real.le, div_le_div_of_nonneg_right (by exact_mod_cast hayM.2) FixedIv.S_pos_real.le⟩
                                          have hciA := nk_evalSBetaPt_sound hp_src (hbx_bnd.1.trans haxM.1) (haxM.2.trans hbx_bnd.2) hpa
                                          have hcjA := nk_evalSBetaPt_sound hp_src (hby_bnd.1.trans hayM.1) (hayM.2.trans hby_bnd.2) hpb
                                          have hcA_eq := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul pti.s ptj.s))
                                            (nk_ordered_sub (nk_ordered_add (nk_ordered_sq (nk_ordered_of_contains hciA.2.2.1)) (nk_ordered_sq (nk_ordered_of_contains hcjA.2.2.1))) (nk_ordered_of_contains hfp.cLMaxSq))
                                          rw [hcA] at hcA_eq; dsimp only [Option.map, trFIv_sub, trFIv_add, trFIv_sq, trFIv_scaleInt, trFIv_mul] at hcA_eq
                                          have hcAC := (FixedIv.div_contains hcA_eq.symm
                                            (by rw [trFIv_sq, trFIv_sq]; exact FixedIv.sub_contains (FixedIv.add_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hciA.2.2.1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hcjA.2.2.1)) hfp.cLMaxSq)
                                            (by rw [trFIv_scaleInt, trFIv_mul]; exact bnd_contains_of_eq (FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains hciA.2.2.1 hcjA.2.2.1)) (by push_cast; ring : ((2 : Int) : ℝ) * (sOfX Q ((ax : ℝ) / (S : ℝ)) * sOfX Q ((ay : ℝ) / (S : ℝ))) = 2 * sOfX Q ((ax : ℝ) / (S : ℝ)) * sOfX Q ((ay : ℝ) / (S : ℝ))))).1
                                          have hdzA_eq := trFIv_acos (NativeKernel.VoronoiK2.FixedIv.clampUnit cA)
                                          rw [hdzA, trFIv_clampUnit] at hdzA_eq; dsimp only [Option.map] at hdzA_eq
                                          have hdzAC := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.clampUnitFast_contains hcAC (hc_all _ haxI _ hayI).1.le (hc_all _ haxI _ hayI).2.1.le) hdzA_eq.symm
                                          have hva := (nk_evalBoundaryAnchorIv_sound hp_src (hbx_bnd.1.trans haxM.1) (haxM.2.trans hbx_bnd.2) (hby_bnd.1.trans hayM.1) (hayM.2.trans hby_bnd.2) hanc hdzAC (Real.arccos_nonneg _) (Real.arccos_le_pi _)).2.1
                                          have hddi_eq := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.sq bi.s) bj.s) sd))
                                            (nk_ordered_neg (nk_ordered_add (nk_ordered_sub (nk_ordered_sq hsiO) (nk_ordered_sq hsjO)) (nk_ordered_of_contains hfp.cLMaxSq)))
                                          rw [hddi] at hddi_eq; simp only [Option.map, trFIv_neg, trFIv_add, trFIv_sub, trFIv_sq, trFIv_scaleInt, trFIv_mul] at hddi_eq
                                          have hddj_eq := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.sq bj.s) bi.s) sd))
                                            (nk_ordered_neg (nk_ordered_add (nk_ordered_sub (nk_ordered_sq hsjO) (nk_ordered_sq hsiO)) (nk_ordered_of_contains hfp.cLMaxSq)))
                                          rw [hddj] at hddj_eq; simp only [Option.map, trFIv_neg, trFIv_add, trFIv_sub, trFIv_sq, trFIv_scaleInt, trFIv_mul] at hddj_eq
                                          have hsd_of_z : ∀ t, (trFIv zIv).Contains t → (trFIv sd).Contains (Real.sin t) := fun t ht => by
                                            have hsc_t := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast_contains ht
                                            have h := trFIv_sinCosIvFast zIv; rcases h1 : NativeKernel.VoronoiK2.FixedIv.sinCosIvFast zIv with ⟨a, c⟩
                                            rw [h1] at h; dsimp only at h; rw [← h] at hsc_t; dsimp only [sd]; rw [h1]; exact hsc_t.1
                                          have hmvt := bnd_len_2d_upper hfp.hQ
                                            (zLo := (zIv.lo : ℝ) / (S : ℝ)) (zHi := (zIv.hi : ℝ) / (S : ℝ))
                                            (uLo := (zIv.lo : ℝ) / (S : ℝ)) (uHi := (zIv.hi : ℝ) / (S : ℝ))
                                            (tgxLo := (tgx.lo : ℝ) / (S : ℝ)) (tgxHi := (tgx.hi : ℝ) / (S : ℝ))
                                            (tgyLo := (tgy.lo : ℝ) / (S : ℝ)) (tgyHi := (tgy.hi : ℝ) / (S : ℝ))
                                            (div_le_div_of_nonneg_right (by exact_mod_cast hz1_ord) FixedIv.S_pos_real.le)
                                            (div_nonneg (by exact_mod_cast hzlo0I) FixedIv.S_pos_real.le) hz_lt_pi.le
                                            (div_nonneg (by exact_mod_cast hzlo0I) FixedIv.S_pos_real.le) hz_lt_pi.le hc_all haxI hayI
                                            (fun u hu v hv t ht => (hcond_all u v t hu hv ht).1)
                                            (fun u hu v hv t ht => (hcond_all u v t hu hv ht).1)
                                            (fun u hu v hv t ht => (div_nonneg (by exact_mod_cast hgd0) FixedIv.S_pos_real.le).trans (hgrad_all u v t hu hv ht).2.2.1)
                                            (fun u hu v hv t ht => (div_nonneg (by exact_mod_cast hgd0) FixedIv.S_pos_real.le).trans (hgrad_all u v t hu hv ht).2.2.1)
                                            (fun u hu v hv => by
                                              have hcu := nk_evalSBetaIv_sound hp_src hbi hu
                                              have hcv := nk_evalSBetaIv_sound hp_src hbj hv
                                              have hddiC := (FixedIv.div_contains hddi_eq.symm
                                                (FixedIv.neg_contains (FixedIv.add_contains (FixedIv.sub_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hcu.2.2.1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hcv.2.2.1)) hfp.cLMaxSq))
                                                (by simpa only [Int.cast_ofNat, mul_assoc] using FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hcu.2.2.1) hcv.2.2.1) (hsd_of_z _ (hc_all u hu v hv).2.2)))).1
                                              have h1 := FixedIv.add_contains (hgrad_all u v _ hu hv (hc_all u hu v hv).2.2).1
                                                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (hgrad_all u v _ hu hv (hc_all u hu v hv).2.2).2.2 hddiC) hcu.2.2.2.2.1)
                                              rw [← trFIv_mul, ← trFIv_mul, ← trFIv_add] at h1
                                              dsimp only; simp only [Q, mul_assoc] at h1 ⊢; exact h1)
                                            (fun u hu v hv => by
                                              have hcu := nk_evalSBetaIv_sound hp_src hbi hu
                                              have hcv := nk_evalSBetaIv_sound hp_src hbj hv
                                              have hddjC := (FixedIv.div_contains hddj_eq.symm
                                                (FixedIv.neg_contains (FixedIv.add_contains (FixedIv.sub_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hcv.2.2.1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hcu.2.2.1)) hfp.cLMaxSq))
                                                (by simpa only [Int.cast_ofNat, mul_assoc] using FixedIv.scaleInt_contains 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast_contains hcv.2.2.1) hcu.2.2.1) (hsd_of_z _ (hc_all u hu v hv).2.2)))).1
                                              have h1 := FixedIv.add_contains (hgrad_all u v _ hu hv (hc_all u hu v hv).2.2).2.1
                                                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (hgrad_all u v _ hu hv (hc_all u hu v hv).2.2).2.2 hddjC) hcv.2.2.2.2.1)
                                              rw [← trFIv_mul, ← trFIv_mul, ← trFIv_add] at h1
                                              dsimp only; simp only [Q, mul_assoc] at h1 ⊢; exact h1)
                                            hxi hxj hzC (hdlen_s.2 hsm).2.2.2
                                          have hsumR : (va.hi : ℝ) / (S : ℝ) + (rx : ℝ) / (S : ℝ) + (ry : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
                                            have h1 : ((va.hi + rx + ry : Int) : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) :=
                                              div_le_div_of_nonneg_right (by exact_mod_cast hsum) FixedIv.S_pos_real.le
                                            push_cast at h1; linarith [add_div (va.hi : ℝ) (rx : ℝ) (S : ℝ), add_div ((va.hi : ℝ) + (rx : ℝ)) (ry : ℝ) (S : ℝ)]
                                          have hrxR := hrem_mul bx tgx ax haxM
                                          have hryR := hrem_mul by_ tgy ay hayM
                                          dsimp only [trFIv] at hmvt hva
                                          exact hmvt.trans (by linarith only [hva.2, hrxR, hryR, hsumR])
                                        · simp only [hsum, ↓reduceIte]
                                          apply h_ite_step
                                          · intro _; exact ⟨(fun h => by cases h), fun _ _ h => by cases h⟩
                                          · intro _; exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact ⟨hb.1, hb.2.1, hzC⟩⟩
                        · intro _
                          -- Case 3
                          apply h_ite_step
                          · intro hc3
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
                            rcases hc3 with ⟨⟨⟨⟨henfP, hgdN⟩, hordB⟩, hloL⟩, hhiL⟩
                            set sgn : Int := if by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo) then 1 else -1
                            set tgx := NativeKernel.VoronoiK2.FixedIv.add gxi (NativeKernel.VoronoiK2.FixedIv.scaleInt sgn (NativeKernel.VoronoiK2.FixedIv.mul gd bi.dbdx))
                            set tgy := NativeKernel.VoronoiK2.FixedIv.add gxj (NativeKernel.VoronoiK2.FixedIv.scaleInt (-sgn) (NativeKernel.VoronoiK2.FixedIv.mul gd bj.dbdx))
                            set ax := NativeKernel.VoronoiK2.mvtAnchor bx tgx
                            set ay := NativeKernel.VoronoiK2.mvtAnchor by_ tgy
                            set rx := NativeKernel.VoronoiK2.mvtRem bx tgx ax
                            set ry := NativeKernel.VoronoiK2.mvtRem by_ tgy ay
                            cases hpa : NativeKernel.VoronoiK2.evalSBetaPt p ax with
                            | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                            | some pti =>
                              cases hpb : NativeKernel.VoronoiK2.evalSBetaPt p ay with
                              | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                              | some ptj =>
                                dsimp only
                                set dzA := NativeKernel.VoronoiK2.FixedIv.clampNonneg
                                  (if sgn > 0 then NativeKernel.VoronoiK2.FixedIv.sub pti.beta ptj.beta
                                   else NativeKernel.VoronoiK2.FixedIv.sub ptj.beta pti.beta)
                                cases hanc : NativeKernel.VoronoiK2.evalBoundaryAnchorIv p branch ax ay dzA with
                                | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                                | some vr =>
                                  rcases vr with ⟨va, r2a⟩; dsimp only
                                  by_cases hsum : va.hi + rx + ry ≤ boundRaw
                                  · simp only [hsum, ↓reduceIte]
                                    refine ⟨fun _ => ?_, fun _ _ h => by cases h⟩
                                    have hδ_nn : ∀ u ∈ Set.Icc ((bx.lo : ℝ) / (S : ℝ)) ((bx.hi : ℝ) / (S : ℝ)),
                                        ∀ v ∈ Set.Icc ((by_.lo : ℝ) / (S : ℝ)) ((by_.hi : ℝ) / (S : ℝ)),
                                        0 ≤ (sgn : ℝ) * (betaOfX Q u - betaOfX Q v) := by
                                      intro u hu v hv
                                      have hcu := nk_evalSBetaIv_sound hp_src hbi hu
                                      have hcv := nk_evalSBetaIv_sound hp_src hbj hv
                                      by_cases h1 : (decide (by_.hi ≤ bx.lo) && (decide (bx.hi ≤ p.dMax.lo) || decide (bj.beta.hi ≤ bi.beta.lo))) = true
                                      · have hsg : sgn = 1 := by simp only [sgn, h1, ↓reduceIte]
                                        rw [hsg]; push_cast; simp only [one_mul, sub_nonneg]
                                        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
                                        rcases h1.2 with hdm | hbl
                                        · have hvu : v ≤ u := hv.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast h1.1) FixedIv.S_pos_real.le).trans hu.1)
                                          exact nk_boundary_betaOfX_mono hfp.hQ hcv.1 hvu (hu.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hdm) FixedIv.S_pos_real.le).trans hfp.cDMax.1))
                                        · exact hcv.2.2.2.1.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hbl) FixedIv.S_pos_real.le).trans hcu.2.2.2.1.1)
                                      · have hsg : sgn = -1 := by simp only [sgn, Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
                                        have h2 := (Bool.or_eq_true _ _).mp hordB |>.resolve_left h1
                                        rw [hsg]; push_cast; simp only [neg_one_mul, neg_sub, sub_nonneg]
                                        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
                                        rcases h2.2 with hdm | hbl
                                        · have huv : u ≤ v := hu.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast h2.1) FixedIv.S_pos_real.le).trans hv.1)
                                          exact nk_boundary_betaOfX_mono hfp.hQ hcu.1 huv (hv.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hdm) FixedIv.S_pos_real.le).trans hfp.cDMax.1))
                                        · exact hcu.2.2.2.1.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hbl) FixedIv.S_pos_real.le).trans hcv.2.2.2.1.1)
                                    have hδ_in : ∀ u ∈ Set.Icc ((bx.lo : ℝ) / (S : ℝ)) ((bx.hi : ℝ) / (S : ℝ)),
                                        ∀ v ∈ Set.Icc ((by_.lo : ℝ) / (S : ℝ)) ((by_.hi : ℝ) / (S : ℝ)),
                                        (sgn : ℝ) * (betaOfX Q u - betaOfX Q v) ∈ Set.Icc ((zIv.lo : ℝ) / (S : ℝ)) ((zIv.hi : ℝ) / (S : ℝ)) := by
                                      intro u hu v hv
                                      have hcu := nk_evalSBetaIv_sound hp_src hbi hu
                                      have hcv := nk_evalSBetaIv_sound hp_src hbj hv
                                      dsimp only [trFIv] at hcu hcv
                                      have hnn := hδ_nn u hu v hv
                                      constructor
                                      · have hloL' : (zIv.lo : ℝ) ≤ (dLoAng : ℝ) := by exact_mod_cast (by dsimp only [zIv]; exact hloL : zIv.lo ≤ dLoAng)
                                        refine (div_le_div_of_nonneg_right hloL' FixedIv.S_pos_real.le).trans ?_
                                        dsimp only [dLoAng]; simp only [henfP, ↓reduceIte]
                                        rw [Int.cast_max, max_div_of_nonneg FixedIv.S_pos_real.le, Int.cast_zero, zero_div]
                                        refine max_le hnn ?_
                                        rw [Int.cast_max, max_div_of_nonneg FixedIv.S_pos_real.le]
                                        by_cases h1 : (decide (by_.hi ≤ bx.lo) && (decide (bx.hi ≤ p.dMax.lo) || decide (bj.beta.hi ≤ bi.beta.lo))) = true
                                        · have hsg : sgn = 1 := by simp only [sgn, h1, ↓reduceIte]
                                          have h2 : sgn > 0 := by omega
                                          rw [hsg]; push_cast; simp only [one_mul]
                                          exact max_le (by rw [sub_div]; linarith only [hcu.2.2.2.1.1, hcv.2.2.2.1.2])
                                            (by
                                              have hle_b : 0 ≤ betaOfX Q u - betaOfX Q v := by simpa [hsg] using hnn
                                              have h3 : ((bj.beta.lo - bi.beta.hi : Int) : ℝ) / (S : ℝ) ≤ betaOfX Q v - betaOfX Q u := by rw [Int.cast_sub, sub_div]; linarith only [hcv.2.2.2.1.1, hcu.2.2.2.1.2]
                                              have h4 : (bj.beta.lo : ℝ) / (S : ℝ) - (bi.beta.hi : ℝ) / (S : ℝ) ≤ 0 := by
                                                have := hcv.2.2.2.1.1; have := hcu.2.2.2.1.2
                                                linarith only [hcv.2.2.2.1.1, hcu.2.2.2.1.2, hle_b]
                                              rw [sub_div]; rw [Int.cast_sub, sub_div] at h3; linarith only [h4, hle_b])
                                        · have hsg : sgn = -1 := by simp only [sgn, Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
                                          rw [hsg]; push_cast; simp only [neg_one_mul, neg_sub]
                                          exact max_le (by
                                              have hle_b : 0 ≤ betaOfX Q v - betaOfX Q u := by linarith only [show 0 ≤ -(betaOfX Q u - betaOfX Q v) by simpa [hsg] using hnn]
                                              have h4 : (bi.beta.lo : ℝ) / (S : ℝ) - (bj.beta.hi : ℝ) / (S : ℝ) ≤ 0 := by
                                                linarith only [hcu.2.2.2.1.1, hcv.2.2.2.1.2, hle_b]
                                              rw [sub_div]; linarith only [h4, hle_b])
                                            (by rw [sub_div]; linarith only [hcv.2.2.2.1.1, hcu.2.2.2.1.2])
                                      · have hhiL' : (max (bi.beta.hi - bj.beta.lo) (bj.beta.hi - bi.beta.lo) : ℝ) ≤ (zIv.hi : ℝ) := by exact_mod_cast (by dsimp only [zIv]; exact hhiL : max (bi.beta.hi - bj.beta.lo) (bj.beta.hi - bi.beta.lo) ≤ zIv.hi)
                                        refine le_trans ?_ (div_le_div_of_nonneg_right hhiL' FixedIv.S_pos_real.le)
                                        rw [max_div_of_nonneg FixedIv.S_pos_real.le]
                                        by_cases hsg : sgn = 1
                                        · rw [hsg]; push_cast; simp only [one_mul]; exact le_max_of_le_left (by rw [sub_div]; linarith only [hcu.2.2.2.1.2, hcv.2.2.2.1.1])
                                        · have hsg' : sgn = -1 := by dsimp only [sgn] at hsg ⊢; split_ifs at hsg ⊢ <;> omega
                                          rw [hsg']; push_cast; simp only [neg_one_mul, neg_sub]; exact le_max_of_le_right (by rw [sub_div]; linarith only [hcv.2.2.2.1.2, hcu.2.2.2.1.1])
                                    have haxM : bx.lo ≤ ax ∧ ax ≤ bx.hi := by rw [show ax = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv bx) (trFIv tgx) from nk_mvtAnchor_eq _ _]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor_mem hbxO
                                    have hayM : by_.lo ≤ ay ∧ ay ≤ by_.hi := by rw [show ay = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv by_) (trFIv tgy) from nk_mvtAnchor_eq _ _]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor_mem hbyO
                                    have haxI : (trFIv bx).Contains ((ax : ℝ) / (S : ℝ)) := ⟨div_le_div_of_nonneg_right (by exact_mod_cast haxM.1) FixedIv.S_pos_real.le, div_le_div_of_nonneg_right (by exact_mod_cast haxM.2) FixedIv.S_pos_real.le⟩
                                    have hayI : (trFIv by_).Contains ((ay : ℝ) / (S : ℝ)) := ⟨div_le_div_of_nonneg_right (by exact_mod_cast hayM.1) FixedIv.S_pos_real.le, div_le_div_of_nonneg_right (by exact_mod_cast hayM.2) FixedIv.S_pos_real.le⟩
                                    have hciA := nk_evalSBetaPt_sound hp_src (hbx_bnd.1.trans haxM.1) (haxM.2.trans hbx_bnd.2) hpa
                                    have hcjA := nk_evalSBetaPt_sound hp_src (hby_bnd.1.trans hayM.1) (hayM.2.trans hby_bnd.2) hpb
                                    have hdzAC : (trFIv dzA).Contains ((sgn : ℝ) * (betaOfX Q ((ax : ℝ) / (S : ℝ)) - betaOfX Q ((ay : ℝ) / (S : ℝ)))) := by
                                      simp only [dzA, trFIv_clampNonneg]
                                      refine FixedIv.clampNonneg_contains ?_ (hδ_nn _ haxI _ hayI)
                                      by_cases hs1 : sgn > 0
                                      · have hsg : sgn = 1 := by dsimp only [sgn] at hs1 ⊢; split_ifs at hs1 ⊢ <;> omega
                                        rw [ite_eq_left hs1, trFIv_sub, hsg]; push_cast; simp only [one_mul]; exact FixedIv.sub_contains hciA.2.2.2 hcjA.2.2.2
                                      · have hsg : sgn = -1 := by dsimp only [sgn] at hs1 ⊢; split_ifs at hs1 ⊢ <;> omega
                                        rw [ite_eq_right hs1, trFIv_sub, hsg]; push_cast; simp only [neg_one_mul, neg_sub]; exact FixedIv.sub_contains hcjA.2.2.2 hciA.2.2.2
                                    have hδA_dom := hz_dom _ (hδ_in _ haxI _ hayI)
                                    have hva := (nk_evalBoundaryAnchorIv_sound hp_src (hbx_bnd.1.trans haxM.1) (haxM.2.trans hbx_bnd.2) (hby_bnd.1.trans hayM.1) (hayM.2.trans hby_bnd.2) hanc hdzAC hδA_dom.1 hδA_dom.2).2.1
                                    have hdLo_le : (sgn : ℝ) * (betaOfX Q xi - betaOfX Q xj) ≤ d := by
                                      have habs := henf (hfp.enf_eq ▸ henfP)
                                      by_cases hsg : sgn = 1
                                      · rw [hsg]; push_cast; linarith [(abs_le.mp habs).2]
                                      · have hsg' : sgn = -1 := by dsimp only [sgn] at hsg ⊢; split_ifs at hsg ⊢ <;> omega
                                        rw [hsg']; push_cast; linarith [(abs_le.mp habs).1]
                                    have hmvt := bnd_lo_2d_upper hfp.hQ
                                      (zLo := (zIv.lo : ℝ) / (S : ℝ)) (zHi := (zIv.hi : ℝ) / (S : ℝ))
                                      (uLo := (zIv.lo : ℝ) / (S : ℝ)) (uHi := (zIv.hi : ℝ) / (S : ℝ))
                                      (tgxLo := (tgx.lo : ℝ) / (S : ℝ)) (tgxHi := (tgx.hi : ℝ) / (S : ℝ))
                                      (tgyLo := (tgy.lo : ℝ) / (S : ℝ)) (tgyHi := (tgy.hi : ℝ) / (S : ℝ))
                                      (div_le_div_of_nonneg_right (by exact_mod_cast hz1_ord) FixedIv.S_pos_real.le)
                                      (div_nonneg (by exact_mod_cast hzlo0I) FixedIv.S_pos_real.le) hz_lt_pi.le
                                      (div_nonneg (by exact_mod_cast hzlo0I) FixedIv.S_pos_real.le) hz_lt_pi hδ_in haxI hayI
                                      (fun u hu v hv t ht => (hcond_all u v t hu hv ht).1)
                                      (fun u hu v hv t ht => (hcond_all u v t hu hv ht).1)
                                      (fun u hu v hv t ht => (hgrad_all u v t hu hv ht).2.2.2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hgdN) FixedIv.S_pos_real.le))
                                      (fun u hu v hv t ht => (hgrad_all u v t hu hv ht).2.2.2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hgdN) FixedIv.S_pos_real.le))
                                      (fun u hu v hv => by
                                        have h1 := FixedIv.add_contains (hgrad_all u v _ hu hv (hδ_in u hu v hv)).1
                                          (FixedIv.scaleInt_contains sgn (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (hgrad_all u v _ hu hv (hδ_in u hu v hv)).2.2 (nk_evalSBetaIv_sound hp_src hbi hu).2.2.2.2.2))
                                        rw [← trFIv_mul, ← trFIv_scaleInt, ← trFIv_add] at h1; exact ⟨h1.1, h1.2⟩)
                                      (fun u hu v hv => by
                                        have h1 := FixedIv.add_contains (hgrad_all u v _ hu hv (hδ_in u hu v hv)).2.1
                                          (bnd_contains_of_eq
                                            (FixedIv.scaleInt_contains (-sgn) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast_contains (hgrad_all u v _ hu hv (hδ_in u hu v hv)).2.2 (nk_evalSBetaIv_sound hp_src hbj hv).2.2.2.2.2))
                                            (by rw [Int.cast_neg] : ((-sgn : Int) : ℝ) * (dBoundaryDd sp (sOfX Q u) (sOfX Q v) ((sgn : ℝ) * (betaOfX Q u - betaOfX Q v)) * ((Q * Real.cos v - 1) / sOfX Q v ^ 2)) = (-(sgn : ℝ)) * (dBoundaryDd sp (sOfX Q u) (sOfX Q v) ((sgn : ℝ) * (betaOfX Q u - betaOfX Q v)) * ((Q * Real.cos v - 1) / sOfX Q v ^ 2))))
                                        rw [← trFIv_mul, ← trFIv_scaleInt, ← trFIv_add] at h1; exact ⟨h1.1, h1.2⟩)
                                      hxi hxj hzC hdLo_le
                                    have hsumR : (va.hi : ℝ) / (S : ℝ) + (rx : ℝ) / (S : ℝ) + (ry : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
                                      have h1 : ((va.hi + rx + ry : Int) : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) :=
                                        div_le_div_of_nonneg_right (by exact_mod_cast hsum) FixedIv.S_pos_real.le
                                      push_cast at h1; linarith [add_div (va.hi : ℝ) (rx : ℝ) (S : ℝ), add_div ((va.hi : ℝ) + (rx : ℝ)) (ry : ℝ) (S : ℝ)]
                                    have hrxR := hrem_mul bx tgx ax haxM
                                    have hryR := hrem_mul by_ tgy ay hayM
                                    dsimp only [trFIv] at hmvt hva
                                    exact hmvt.trans (by linarith only [hva.2, hrxR, hryR, hsumR])
                                  · simp only [hsum, ↓reduceIte]
                                    apply h_ite_step
                                    · intro _; exact ⟨(fun h => by cases h), fun _ _ h => by cases h⟩
                                    · intro _; exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact ⟨hb.1, hb.2.1, hzC⟩⟩
                          · intro _
                            -- Case 4: General 3D Signed-MVT
                            set ax := NativeKernel.VoronoiK2.mvtAnchor bx gxi
                            set ay := NativeKernel.VoronoiK2.mvtAnchor by_ gxj
                            set az := NativeKernel.VoronoiK2.mvtAnchor zIv gd
                            set rx := NativeKernel.VoronoiK2.mvtRem bx gxi ax
                            set ry := NativeKernel.VoronoiK2.mvtRem by_ gxj ay
                            set rz := NativeKernel.VoronoiK2.mvtRem zIv gd az
                            cases hanc : NativeKernel.VoronoiK2.evalBoundaryAnchorIv p branch ax ay (NativeKernel.VoronoiK2.FixedIv.point az) with
                            | none => exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact hsplit_ok 2 _ rfl⟩
                            | some vr =>
                              rcases vr with ⟨va, _⟩; dsimp only
                              by_cases hsum : va.hi + rx + ry + rz ≤ boundRaw
                              · simp only [hsum, ↓reduceIte]
                                refine ⟨fun _ => ?_, fun _ _ h => by cases h⟩
                                have haxM : bx.lo ≤ ax ∧ ax ≤ bx.hi := by rw [show ax = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv bx) (trFIv gxi) from nk_mvtAnchor_eq _ _]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor_mem hbxO
                                have hayM : by_.lo ≤ ay ∧ ay ≤ by_.hi := by rw [show ay = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv by_) (trFIv gxj) from nk_mvtAnchor_eq _ _]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor_mem hbyO
                                have hazM : zIv.lo ≤ az ∧ az ≤ zIv.hi := by rw [show az = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv zIv) (trFIv gd) from nk_mvtAnchor_eq _ _]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor_mem hz1_ord
                                have haxI : (trFIv bx).Contains ((ax : ℝ) / (S : ℝ)) := ⟨div_le_div_of_nonneg_right (by exact_mod_cast haxM.1) FixedIv.S_pos_real.le, div_le_div_of_nonneg_right (by exact_mod_cast haxM.2) FixedIv.S_pos_real.le⟩
                                have hayI : (trFIv by_).Contains ((ay : ℝ) / (S : ℝ)) := ⟨div_le_div_of_nonneg_right (by exact_mod_cast hayM.1) FixedIv.S_pos_real.le, div_le_div_of_nonneg_right (by exact_mod_cast hayM.2) FixedIv.S_pos_real.le⟩
                                have hazI : (trFIv zIv).Contains ((az : ℝ) / (S : ℝ)) := ⟨div_le_div_of_nonneg_right (by exact_mod_cast hazM.1) FixedIv.S_pos_real.le, div_le_div_of_nonneg_right (by exact_mod_cast hazM.2) FixedIv.S_pos_real.le⟩
                                have hazD := hz_dom _ hazI
                                have hva := (nk_evalBoundaryAnchorIv_sound hp_src (hbx_bnd.1.trans haxM.1) (haxM.2.trans hbx_bnd.2) (hby_bnd.1.trans hayM.1) (hayM.2.trans hby_bnd.2) hanc
                                  (by rw [trFIv_point]; exact FixedIv.point_contains az) hazD.1 hazD.2).2.1
                                have hmvt := bnd_3d_upper hfp.hQ
                                  (gxLo := (gxi.lo : ℝ) / (S : ℝ)) (gxHi := (gxi.hi : ℝ) / (S : ℝ))
                                  (gyLo := (gxj.lo : ℝ) / (S : ℝ)) (gyHi := (gxj.hi : ℝ) / (S : ℝ))
                                  (gzLo := (gd.lo : ℝ) / (S : ℝ)) (gzHi := (gd.hi : ℝ) / (S : ℝ))
                                  (div_nonneg (by exact_mod_cast hzlo0I) FixedIv.S_pos_real.le) hz_lt_pi.le
                                  haxI hayI hazI (fun u hu v hv w hw => (hcond_all u v w hu hv hw).2)
                                  (fun u hu v hv w hw => (hgrad_all u v w hu hv hw).1)
                                  (fun u hu v hv w hw => (hgrad_all u v w hu hv hw).2.1)
                                  (fun u hu v hv w hw => (hgrad_all u v w hu hv hw).2.2) hxi hxj hzC
                                have hsumR : (va.hi : ℝ) / (S : ℝ) + (rx : ℝ) / (S : ℝ) + (ry : ℝ) / (S : ℝ) + (rz : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
                                  have h1 : ((va.hi + rx + ry + rz : Int) : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) :=
                                    div_le_div_of_nonneg_right (by exact_mod_cast hsum) FixedIv.S_pos_real.le
                                  push_cast at h1; linarith [add_div (va.hi : ℝ) (rx : ℝ) (S : ℝ), add_div ((va.hi : ℝ) + (rx : ℝ)) (ry : ℝ) (S : ℝ), add_div ((va.hi : ℝ) + (rx : ℝ) + (ry : ℝ)) (rz : ℝ) (S : ℝ)]
                                have hrxR := hrem_mul bx gxi ax haxM
                                have hryR := hrem_mul by_ gxj ay hayM
                                have hrzR := hrem_mul zIv gd az hazM
                                dsimp only [trFIv] at hmvt hva
                                exact hmvt.trans (by linarith only [hva.2, hrxR, hryR, hrzR, hsumR])
                              · simp only [hsum, ↓reduceIte]
                                apply h_ite_step
                                · intro _; exact ⟨(fun h => by cases h), fun _ _ h => by cases h⟩
                                · intro _; exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact ⟨hb.1, hb.2.1, hzC⟩⟩
                · intro _
                  exact ⟨(fun h => by cases h), fun _ _ h => by cases h; exact ⟨hb.1, hb.2.1, hzC⟩⟩
  exact ⟨fun hok xi xj d hdom hb => (hboth hdom hb).1 hok,
         fun ax bOut hsp hok xi xj d hdom hb => hok xi xj d hdom ((hboth hdom hb).2 ax bOut hsp)⟩

theorem nk_autoCheckBoundaryBudget64_sound {sp : BoundarySpec} {p : NativeKernel.VoronoiK2.BoundaryIv}
    (hp_src : (toNKBoundarySpec sp).toIv = some p) {boundRaw : Int} {maxDepth maxBoxes : Nat}
    (hdiag : NativeKernel.VoronoiK2.checkBoundaryDiag (toNKBoundarySpec sp) p boundRaw = true)
    (h3d : NativeKernel.VoronoiK2.autoCheckBoundaryBudget64 p boundRaw maxDepth maxBoxes = true)
    {si sj d etaI : ℝ} (hdom : BoundaryDomain sp si sj d etaI) :
    boundaryObj sp si sj (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) si)
      (betaOfS ((sp.qNum : ℝ) / (sp.qDen : ℝ)) sj) d etaI ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hfp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastBoundaryIv_valid (by rw [← nk_boundarySpec_toIv_eq, hp_src]; rfl)
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  rcases hdom with ⟨hsi0, hsi1, hsj0, hsj1, hd0, hd1, henf, hdAng, hlmax, he0, he1, heEq⟩
  have hsi_pos : 0 < si := by linarith [hfp.hQ]
  have hsj_pos : 0 < sj := by linarith [hfp.hQ]
  by_cases hr2_0 : chordSq si sj d = 0
  · obtain ⟨rfl, rfl⟩ := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.boundary_diag_r2_zero_iff hsi_pos hsj_pos hd0 hd1).mp hr2_0
    exact nk_checkBoundaryDiag_sound hp_src hdiag hsi0 hsi1 he0 he1
  · have hr2_pos : 0 < chordSq si sj d := lt_of_le_of_ne (by unfold chordSq; positivity) (Ne.symm hr2_0)
    obtain ⟨xi, hxiI, hsi_eq, hbi_eq⟩ := exists_x_of_s hfp.hQ hsi0 hsi1
    obtain ⟨xj, hxjI, hsj_eq, hbj_eq⟩ := exists_x_of_s hfp.hQ hsj0 hsj1
    have hxdom : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi xj d := by
      refine ⟨hxiI.1, hxiI.2, hxjI.1, hxjI.2, hd0, hd1, ?_, ?_, ?_, ?_⟩
      · intro h; rw [hbi_eq, hbj_eq]; exact henf h
      · rw [hbi_eq, hbj_eq]; exact hdAng
      · rw [hsi_eq, hsj_eq]; exact hlmax
      · rw [hsi_eq, hsj_eq]; exact hr2_pos
    have hwl := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.worklist3Aux_sound
      (step := fun b => trStepRes trBox3 (NativeKernel.VoronoiK2.boundaryStepBox p boundRaw ⟨⟨b.x.lo, b.x.hi⟩, ⟨b.y.lo, b.y.hi⟩, ⟨b.z.lo, b.z.hi⟩⟩))
      (BoxOk := fun bx => ∀ xi' xj' d', DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.BoundaryXDom sp xi' xj' d' → bx.Contains xi' xj' d' →
        boundaryObj sp (sOfX Q xi') (sOfX Q xj') (betaOfX Q xi') (betaOfX Q xj') d'
          (geomEtaI (sOfX Q xi') (sOfX Q xj') d') ≤ (boundRaw : ℝ) / (S : ℝ))
      (fun bx hok => by
        cases hs : NativeKernel.VoronoiK2.boundaryStepBox p boundRaw ⟨⟨bx.x.lo, bx.x.hi⟩, ⟨bx.y.lo, bx.y.hi⟩, ⟨bx.z.lo, bx.z.hi⟩⟩ with
        | ok => exact (nk_boundaryStepBox64_sound hp_src).1 hs
        | refute => rw [hs] at hok; cases hok
        | split _ _ => rw [hs] at hok; cases hok)
      (fun bx ax bx' hsp hok' => by
        cases hs : NativeKernel.VoronoiK2.boundaryStepBox p boundRaw ⟨⟨bx.x.lo, bx.x.hi⟩, ⟨bx.y.lo, bx.y.hi⟩, ⟨bx.z.lo, bx.z.hi⟩⟩ with
        | ok => rw [hs] at hsp; cases hsp
        | refute => rw [hs] at hsp; cases hsp
        | split ax' b0 =>
          rw [hs] at hsp; dsimp only [trStepRes] at hsp; cases hsp
          exact (nk_boundaryStepBox64_sound hp_src).2 _ _ hs hok')
      (fun bx h1 h2 xi' xj' d' hd hbx =>
        (bnd_split_cover hbx.1).elim (fun hl => h1 xi' xj' d' hd ⟨hl, hbx.2.1, hbx.2.2⟩)
          (fun hr => h2 xi' xj' d' hd ⟨hr, hbx.2.1, hbx.2.2⟩))
      (fun bx h1 h2 xi' xj' d' hd hbx =>
        (bnd_split_cover hbx.2.1).elim (fun hl => h1 xi' xj' d' hd ⟨hbx.1, hl, hbx.2.2⟩)
          (fun hr => h2 xi' xj' d' hd ⟨hbx.1, hr, hbx.2.2⟩))
      (fun bx h1 h2 xi' xj' d' hd hbx =>
        (bnd_split_cover hbx.2.2).elim (fun hl => h1 xi' xj' d' hd ⟨hbx.1, hbx.2.1, hl⟩)
          (fun hr => h2 xi' xj' d' hd ⟨hbx.1, hbx.2.1, hr⟩))
      maxBoxes [(maxDepth, trBox3 (NativeKernel.VoronoiK2.boundaryRootBox p))]
      (by
        unfold NativeKernel.VoronoiK2.autoCheckBoundaryBudget64 at h3d
        have heq_wl := nk_worklist3Aux_eq (NativeKernel.VoronoiK2.boundaryStepBox p boundRaw)
          (fun b => trStepRes trBox3 (NativeKernel.VoronoiK2.boundaryStepBox p boundRaw ⟨⟨b.x.lo, b.x.hi⟩, ⟨b.y.lo, b.y.hi⟩, ⟨b.z.lo, b.z.hi⟩⟩))
          (fun _ => rfl) maxBoxes [(maxDepth, NativeKernel.VoronoiK2.boundaryRootBox p)]
        simpa [List.map] using heq_wl.symm.trans h3d)
      (maxDepth, trBox3 (NativeKernel.VoronoiK2.boundaryRootBox p)) (by simp)
    have hroot : (trBox3 (NativeKernel.VoronoiK2.boundaryRootBox p)).Contains xi xj d := by
      have hdm_hi : xMax Q ≤ (p.dMaxGrid : ℝ) / (S : ℝ) :=
        hfp.cDMax.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hfp.dMax_le_grid) FixedIv.S_pos_real.le)
      have hbi := betaOfX_mem hfp.hQ hxiI.1 hxiI.2
      have hbj := betaOfX_mem hfp.hQ hxjI.1 hxjI.2
      have hmul : (2 + (sp.cutMult : ℝ)) * alphaMax Q ≤ ((2 + Int.ofNat p.cutMult) * p.alpha.hi : ℝ) / (S : ℝ) := by
        have hcut : p.cutMult = sp.cutMult := hfp.cut_eq
        rw [hcut, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfp.cAlpha.2 (by positivity)
      exact ⟨⟨by simp [NativeKernel.VoronoiK2.boundaryRootBox, trBox3, trFIv]; exact hxiI.1, hxiI.2.trans hdm_hi⟩,
             ⟨by simp [NativeKernel.VoronoiK2.boundaryRootBox, trBox3, trFIv]; exact hxjI.1, hxjI.2.trans hdm_hi⟩,
             ⟨by simp [NativeKernel.VoronoiK2.boundaryRootBox, trBox3, trFIv]; exact hd0, by
               dsimp only [NativeKernel.VoronoiK2.boundaryRootBox, trBox3, trFIv]
               rw [Int.cast_min, min_div_of_nonneg FixedIv.S_pos_real.le, nk_piHi_eq]
               exact le_min (hd1.trans FixedIv.pi_contains.2) ((by linarith [hbi.2, hbj.2] : d ≤ (2 + (sp.cutMult : ℝ)) * alphaMax Q).trans (by simpa [Int.cast_mul, Int.cast_add] using hmul))⟩⟩
    have hres := hwl xi xj d hxdom hroot
    rw [heEq hr2_pos, ← hbi_eq, ← hbj_eq, ← hsi_eq, ← hsj_eq]; exact hres


end DiskCovering.N30.Lower.Residual.Oracles.FastBoundary64
