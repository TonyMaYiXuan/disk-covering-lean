module

public import DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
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
Direct kernel-checked soundness of the Face half of `NativeKernel.VoronoiK2`
(`autoCheckFaceBudget64`, `autoCheckFaceBudget`, `autoCheckFace`, and
`evalFaceUpperOnline`), built directly on top of `Oracles.FastOnlineSoundness`,
`Oracles.FastSoundness`, `FaceAndRadialOracle`, and `Oracles.OracleAdapter` with zero
mirrored kernel code and zero concrete unfolding of precomputed lookup tables
(`trigTab`, `trigTab48`, `faceCoarseGrid`, `faceCoarseGrid48`).

All arithmetic is exact (`Nat`, `Int`, `Int64`, `UInt64`, `ℚ`, `Bool`) with zero
floating-point values, unproven placeholders, custom axioms, unsafe code, or native-decision axioms.
-/

namespace DiskCovering.N30.Lower.Residual.Oracles.FastFaceCore


open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.CoordinateMVT (Box2)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec faceLinC faceQuadA faceQuadB faceObj FaceDomain
   two_mul_sin_prod_eq_half_sin_two_sum)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (IsSymmetricFaceSpec)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (K2FaceCert)
open DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
  (trFIv ofFIv trBox2 toNKFaceSpec ofNKFaceSpec trIv48 ofIv48 trBox2_48)

/-! ## Section 1: Minimal `S64` & `Iv48` Transport Helpers (Face Subset) -/


theorem array_map_emptyWithCapacity {α β : Type} (f : α → β) (n : Nat) :
    (Array.emptyWithCapacity n).map f = Array.emptyWithCapacity n := by
  simp [Array.emptyWithCapacity]

/-! ### 1.2 Exact `S64` Primitive Equivalence Lemmas -/

theorem nk_S_eq : NativeKernel.VoronoiK2.S = S := rfl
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

def trIv48Quad
    (p : NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 ×
         NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 ×
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 :=
  (trIv48 p.1, trIv48 p.2.1, trIv48 p.2.2.1, trIv48 p.2.2.2)

theorem trIv48_sinCosWithDoubleIv_of_bound (a : NativeKernel.VoronoiK2.Iv48Core.Iv48)
    (hlo : -((7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64))) ≤ a.lo)
    (hhi : a.hi ≤ (7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64))) :
    let p := NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv a
    (trIv48 p.1, trIv48 p.2.1, trIv48 p.2.2.1, trIv48 p.2.2.2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosWithDoubleIv (trIv48 a) := by
  change trIv48Quad (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv a) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosWithDoubleIv (trIv48 a)
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosWithDoubleIv.eq_def,
      trIv48_isValid, trIv48_lo, trIv48_hi]
  rw [nk48_S48_eq, nk48_halfPiLo48_eq, nk48_halfPiHi48_eq, nk48_piLo48_eq, nk48_piHi48_eq]
  have h1 := trIv48_sinCosIv a
  have h2 := trIv48_sinCosIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 a)
  rw [trIv48_scale2] at h2
  have ha := trIv48_sinCosPt a.lo
  have hb := trIv48_sinCosPt a.hi
  rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv a with ⟨s1, c1⟩
  rcases hp2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 a) with ⟨s2, c2⟩
  rcases hq1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosIv (trIv48 a) with ⟨s1', c1'⟩
  rcases hq2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosIv (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2 (trIv48 a)) with ⟨s2', c2'⟩
  rcases hpa1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt a.lo with ⟨sa1, ca1⟩
  rcases hpa2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt a.lo with ⟨sa2, ca2⟩
  rcases hpb1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt a.hi with ⟨sb1, cb1⟩
  rcases hpb2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt a.hi with ⟨sb2, cb2⟩
  rw [hp1, hq1] at h1; rw [hp2, hq2] at h2; rw [hpa1, hpa2] at ha; rw [hpb1, hpb2] at hb
  dsimp (config := { iota := false, proj := false }) only
  have hle_pos : ((7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64))).toInt ≤
      ((3 : Int64) * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiHi48).toInt := by decide
  have hle_neg : (-((3 : Int64) * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiHi48)).toInt ≤
      (-((7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64)))).toInt := by decide
  have hloI := Int64.le_iff_toInt_le.mp hlo
  have hhiI := Int64.le_iff_toInt_le.mp hhi
  have hlo1 : ¬(a.lo < -((3 : Int64) * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiHi48)) := by
    rw [Int64.lt_iff_toInt_lt]; omega
  have hhi1 : ¬((3 : Int64) * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiHi48 < a.hi) := by
    rw [Int64.lt_iff_toInt_lt]; omega
  have hlo2 : ¬(a.lo < -((7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64)))) := by
    rw [Int64.lt_iff_toInt_lt]; omega
  have hhi2 : ¬((7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64)) < a.hi) := by
    rw [Int64.lt_iff_toInt_lt]; omega
  simp only [hlo1, hhi1, hlo2, hhi2, decide_false, Bool.or_false]
  cases hv : (trIv48 a).isValid
  · simp only [Bool.not_false, ↓reduceIte]
    dsimp only [trIv48Quad]
    rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, (Prod.mk.inj h2).1, (Prod.mk.inj h2).2]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ha1 : trIv48 sa1 = sa2 := (Prod.mk.inj ha).1
    have ha2 : trIv48 ca1 = ca2 := (Prod.mk.inj ha).2
    have hb1 : trIv48 sb1 = sb2 := (Prod.mk.inj hb).1
    have hb2 : trIv48 cb1 = cb2 := (Prod.mk.inj hb).2
    have hs2a : trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sa1 ca1)) =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul sa2 ca2) := by
      simp only [trIv48_scale2, trIv48_mul, ha1, ha2]
    have hc2a : trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ca1))
        NativeKernel.VoronoiK2.Iv48Core.Iv48.one) =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sub
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq ca2))
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.one := by
      simp only [trIv48_sub, trIv48_scale2, trIv48_sq, trIv48_one, ha2]
    have hs2b : trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul sb1 cb1)) =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul sb2 cb2) := by
      simp only [trIv48_scale2, trIv48_mul, hb1, hb2]
    have hc2b : trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq cb1))
        NativeKernel.VoronoiK2.Iv48Core.Iv48.one) =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sub
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq cb2))
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.one := by
      simp only [trIv48_sub, trIv48_scale2, trIv48_sq, trIv48_one, hb2]
    cases heq : (a.lo == a.hi)
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [trIv48Quad, trIv48]
      rw [trIv48_lo_eq ha1, trIv48_hi_eq ha1, trIv48_lo_eq ha2, trIv48_hi_eq ha2,
          trIv48_lo_eq hb1, trIv48_hi_eq hb1, trIv48_lo_eq hb2, trIv48_hi_eq hb2,
          trIv48_lo_eq hs2a, trIv48_hi_eq hs2a, trIv48_lo_eq hc2a, trIv48_hi_eq hc2a,
          trIv48_lo_eq hs2b, trIv48_hi_eq hs2b, trIv48_lo_eq hc2b, trIv48_hi_eq hc2b]
    · simp only [↓reduceIte]; dsimp only [trIv48Quad]
      rw [ha1, ha2]; dsimp only [trIv48]
      rw [trIv48_lo_eq hs2a, trIv48_hi_eq hs2a, trIv48_lo_eq hc2a, trIv48_hi_eq hc2a]


@[simp] theorem nk48_quadMax01Upper_eq (aIv bIv : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quadMax01Upper (trIv48 aIv) (trIv48 bIv) := by
  rcases aIv with ⟨alo, ahi⟩; rcases bIv with ⟨blo, bhi⟩
  change NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper ⟨alo, ahi⟩ ⟨blo, bhi⟩ =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quadMax01Upper ⟨alo, ahi⟩ ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quadMax01Upper
  dsimp only
  have hsum : trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add ⟨alo, ahi⟩ ⟨blo, bhi⟩) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add ⟨alo, ahi⟩ ⟨blo, bhi⟩ := trIv48_add ⟨alo, ahi⟩ ⟨blo, bhi⟩
  have hb2a : trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add ⟨blo, bhi⟩
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 ⟨alo, ahi⟩)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add ⟨blo, bhi⟩ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2 ⟨alo, ahi⟩) := by
    simp only [trIv48_add, trIv48_scale2]; rfl
  rw [trIv48_isValid ⟨alo, ahi⟩, trIv48_isValid ⟨blo, bhi⟩,
      trIv48_isValid (NativeKernel.VoronoiK2.Iv48Core.Iv48.add ⟨alo, ahi⟩ ⟨blo, bhi⟩),
      trIv48_isValid (NativeKernel.VoronoiK2.Iv48Core.Iv48.add ⟨blo, bhi⟩ (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 ⟨alo, ahi⟩)),
      hsum, hb2a, nk48_cdivPos64_eq, trIv48_hi_eq hsum, trIv48_lo_eq hb2a]
  dsimp only [trIv48]
  by_cases hv : (!((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk alo ahi).isValid &&
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mk blo bhi).isValid &&
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add ⟨alo, ahi⟩ ⟨blo, bhi⟩).isValid &&
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add ⟨blo, bhi⟩
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2 ⟨alo, ahi⟩)).isValid)) = true
  · simp only [hv, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr hv, Bool.false_eq_true, ↓reduceIte]
    by_cases hni : (!(alo < (0 : Int64) && (0 : Int64) < bhi &&
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add ⟨blo, bhi⟩
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2 ⟨alo, ahi⟩)).lo < (0 : Int64))) = true
    · simp only [hni, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hni, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : ahi < (0 : Int64)
      · simp only [ha, ↓reduceIte]
        have hd := trIv48_div (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨blo, bhi⟩)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleInt (-4) ⟨alo, ahi⟩)
        simp only [trIv48_sq, trIv48_scaleInt] at hd
        dsimp only [trIv48] at hd
        cases hm : NativeKernel.VoronoiK2.Iv48Core.Iv48.div
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨blo, bhi⟩)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleInt (-4) ⟨alo, ahi⟩) with
        | none => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]
        | some q => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]; rfl
      · simp only [ha, ↓reduceIte]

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

theorem nk48_worklist2_48_sound
    {step : NativeKernel.VoronoiK2.Iv48Core.Box2_48 →
      NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {BoxOk : NativeKernel.VoronoiK2.Iv48Core.Box2_48 → Prop}
    (hok : ∀ b, step b = .ok → BoxOk b)
    (hsplit : ∀ b ax b', step b = .split ax b' → BoxOk b' → BoxOk b)
    (hsplitX : ∀ b, BoxOk ⟨b.x.split.1, b.y⟩ → BoxOk ⟨b.x.split.2, b.y⟩ → BoxOk b)
    (hsplitY : ∀ b, BoxOk ⟨b.x, b.y.split.1⟩ → BoxOk ⟨b.x, b.y.split.2⟩ → BoxOk b) :
    ∀ (fuel : Nat) (wl : List (Nat × NativeKernel.VoronoiK2.Iv48Core.Box2_48)),
      NativeKernel.VoronoiK2.Iv48Core.worklist2_48 step fuel wl = 0 → ∀ p ∈ wl, BoxOk p.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro wl h p hp
    cases wl with
    | nil => cases hp
    | cons _ _ => simp [NativeKernel.VoronoiK2.Iv48Core.worklist2_48] at h
  | succ fuel ih =>
    intro wl h p hp
    cases wl with
    | nil => cases hp
    | cons hd rest =>
      rcases hd with ⟨d, b⟩
      dsimp only [NativeKernel.VoronoiK2.Iv48Core.worklist2_48] at h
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


@[simp] theorem nk_mvtAnchor_eq (iv g : NativeKernel.VoronoiK2.FixedIv) :
    NativeKernel.VoronoiK2.mvtAnchor iv g = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv iv) (trFIv g) := rfl

@[simp] theorem nk_mvtRem_eq (iv g : NativeKernel.VoronoiK2.FixedIv) (a : Int) :
    NativeKernel.VoronoiK2.mvtRem iv g a = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem (trFIv iv) (trFIv g) a := rfl

theorem nk_quadMax01UpperIv_eq {aIv bIv : NativeKernel.VoronoiK2.FixedIv} (hb : bIv.lo ≤ bIv.hi) :
    NativeKernel.VoronoiK2.quadMax01UpperIv aIv bIv =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadMax01UpperIvFast (trFIv aIv) (trFIv bIv) := by
  rw [NativeKernel.VoronoiK2.quadMax01UpperIv.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadMax01UpperIvFast.eq_def]
  dsimp (config := { iota := false, proj := false }) only
  rw [nk_cdivPos_eq, trFIv_lo, trFIv_hi, ← trFIv_scaleInt 2 aIv, ← trFIv_add bIv,
      ← trFIv_add aIv bIv, trFIv_lo, trFIv_hi]
  cases hni : !(aIv.lo < 0 && 0 < bIv.hi &&
      (NativeKernel.VoronoiK2.FixedIv.add bIv (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 aIv)).lo < 0)
  · rw [ite_bfalse, ite_bfalse, trFIv_hi]
    by_cases ha : aIv.hi < 0
    · simp only [ha, ↓reduceIte]
      have hd := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.scaleInt (-4) aIv) (nk_ordered_sq hb)
      rw [trFIv_sq, trFIv_scaleInt] at hd
      cases hm : NativeKernel.VoronoiK2.FixedIv.div (NativeKernel.VoronoiK2.FixedIv.sq bIv)
          (NativeKernel.VoronoiK2.FixedIv.scaleInt (-4) aIv) with
      | none => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]
      | some q => rw [hm] at hd; dsimp only [Option.map] at hd; rw [← hd]; rfl
    · simp only [ha, ↓reduceIte]
  · rw [ite_btrue, ite_btrue]

def trStepRes {α β : Type} (f : α → β) :
    NativeKernel.VoronoiK2.StepRes α → DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes β
  | .ok => .ok
  | .refute => .refute
  | .split ax b => .split ax (f b)


theorem nk_worklist2Aux_eq
    (s1 : NativeKernel.VoronoiK2.Box2 → NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Box2)
    (s2 : Box2 → DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes Box2)
    (hs : ∀ b, trStepRes trBox2 (s1 b) = s2 (trBox2 b)) :
    ∀ (fuel : Nat) (wl : List (Nat × NativeKernel.VoronoiK2.Box2)),
      NativeKernel.VoronoiK2.worklist2Aux s1 fuel wl =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.worklist2Aux s2 fuel (wl.map fun p => (p.1, trBox2 p.2))
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | fuel + 1, (d, b) :: rest => by
    unfold NativeKernel.VoronoiK2.worklist2Aux DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.worklist2Aux
    dsimp only [List.map]
    have hstep := hs b
    cases hst : s1 b with
    | ok => rw [hst] at hstep; rw [← hstep]; exact nk_worklist2Aux_eq s1 s2 hs fuel rest
    | refute => rw [hst] at hstep; rw [← hstep]; rfl
    | split ax b' =>
      rw [hst] at hstep; rw [← hstep]
      dsimp only [trStepRes, trBox2, trFIv]
      by_cases hd0 : (d == 0) = true
      · simp only [hd0, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr hd0, Bool.false_eq_true, ↓reduceIte]
        by_cases htiny : (b'.x.hi - b'.x.lo ≤ 1 && b'.y.hi - b'.y.lo ≤ 1) = true
        · simp only [htiny, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr htiny, Bool.false_eq_true, ↓reduceIte]
          by_cases huseX : (if ax == 0 then b'.x.hi - b'.x.lo > 1 else b'.y.hi - b'.y.lo ≤ 1)
          · simp only [huseX, ↓reduceIte]
            have hih := nk_worklist2Aux_eq s1 s2 hs fuel
              ((d - 1, ⟨b'.x.split.1, b'.y⟩) :: (d - 1, ⟨b'.x.split.2, b'.y⟩) :: rest)
            dsimp only [List.map] at hih
            rw [hih]; congr 1
          · simp only [huseX, ↓reduceIte]
            have hih := nk_worklist2Aux_eq s1 s2 hs fuel
              ((d - 1, ⟨b'.x, b'.y.split.1⟩) :: (d - 1, ⟨b'.x, b'.y.split.2⟩) :: rest)
            dsimp only [List.map] at hih
            rw [hih]; congr 1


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


theorem nk48_div {a b r : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (hx : nk48Encloses a x) (hy : nk48Encloses b y)
    (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.div a b = some r) :
    nk48Mem (x / y) r ∧ y ≠ 0 := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.div (trIv48 a) (trIv48 b) = some (trIv48 r) := by
    rw [← trIv48_div, h]; rfl
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.div_sound hx hy h'
  exact ⟨⟨hs.2.1, hs.2.2⟩, hs.1⟩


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

theorem nk48_sinCosWithDouble {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hlo : -((7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64))) ≤ a.lo)
    (hhi : a.hi ≤ (7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64)))
    (hx : nk48Encloses a x) :
    let p := NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv a
    nk48Mem (Real.sin x) p.1 ∧ nk48Mem (Real.cos x) p.2.1 ∧
    nk48Mem (Real.sin (2 * x)) p.2.2.1 ∧ nk48Mem (Real.cos (2 * x)) p.2.2.2 := by
  have heq := trIv48_sinCosWithDoubleIv_of_bound a hlo hhi
  have hm := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosWithDoubleIv_mem hx
  dsimp only [nk48Mem] at heq ⊢
  rw [← heq] at hm
  exact hm


theorem nk48_quadMax01Upper {aIv bIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {qMax : Int64}
    {a b ρ : ℝ}
    (ha : nk48Encloses aIv a) (hb : nk48Encloses bIv b)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv = some qMax) :
    a * ρ ^ 2 + b * ρ ≤ (qMax.toInt : ℝ) / S48R ∧ qMax.toInt ≤ 2305843009213693952 := by
  rw [nk48_quadMax01Upper_eq] at hq
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quadMax01Upper_sound ha hb hρ0 hρ1 hq
  exact ⟨hs.2.2, by rw [← DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq]; exact hs.2.1⟩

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


theorem nk48_split_isValid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hv : a.isValid = true) : a.split.1.isValid = true ∧ a.split.2.isValid = true := by
  have hb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hv)
  dsimp only [trIv48] at hb
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.split NativeKernel.VoronoiK2.Iv48Core.Iv48.midpoint
  rw [trIv48_isValid, trIv48_isValid,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff]
  dsimp only [trIv48]
  have hlim := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
  have hnlim := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
  have hadd : (a.lo + a.hi).toInt = a.lo.toInt + a.hi.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)
  have hmid := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64_spec (a := a.lo + a.hi) (d := (2 : UInt64))
    (by omega) (by decide)
  have h2 : ((2 : UInt64).toNat : Int) = 2 := rfl
  rw [nk48_fdivPos64_eq]
  have hm_lo : a.lo.toInt ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 (a.lo + a.hi) 2).toInt := by
    rw [hadd, h2] at hmid; omega
  have hm_hi : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 (a.lo + a.hi) 2).toInt ≤ a.hi.toInt := by
    rw [hadd, h2] at hmid; omega
  exact ⟨⟨by omega, hm_lo, by omega⟩, ⟨by omega, hm_hi, by omega⟩⟩


/-! ## Section 2: Direct Soundness of `NativeKernel.VoronoiK2.autoCheckFaceBudget64` -/

def trFFI (p : NativeKernel.VoronoiK2.FaceIv) : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FastFaceIv :=
  { p0 := trFIv p.p0, p1 := trFIv p.p1, p2 := trFIv p.p2
    dp0 := trFIv p.dp0, dp1 := trFIv p.dp1, p2Pi := trFIv p.p2Pi
    l0 := trFIv p.l0, l1 := trFIv p.l1, l2 := trFIv p.l2
    m0 := trFIv p.m0, m1 := trFIv p.m1, m2 := trFIv p.m2
    ordered := p.ordered, noInt := p.noInt, cMaxHi := p.cMaxHi }

def trFaceCell (c : NativeKernel.VoronoiK2.FaceCell) : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FaceCell :=
  { box := trBox2 c.box
    s0 := trFIv c.s0, s1 := trFIv c.s1, s2 := trFIv c.s2
    s0sq := trFIv c.s0sq, s1sq := trFIv c.s1sq, s2sq := trFIv c.s2sq
    area2 := trFIv c.area2
    s2f := trFIv c.s2f, s2fsq := trFIv c.s2fsq, area2f := trFIv c.area2f
    c2_0 := trFIv c.c2_0, s2_0 := trFIv c.s2_0, c1_0 := trFIv c.c1_0
    c2_1 := trFIv c.c2_1, s2_1 := trFIv c.s2_1, c1_1 := trFIv c.c1_1
    c2_2 := trFIv c.c2_2, s2_2 := trFIv c.s2_2, c1_2 := trFIv c.c1_2 }

theorem nk_canonicalizeFaceSpec_eq (sp : FaceSpec) :
    NativeKernel.VoronoiK2.canonicalizeFaceSpec (toNKFaceSpec sp) =
      toNKFaceSpec (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp) := by
  unfold NativeKernel.VoronoiK2.canonicalizeFaceSpec DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec
  simp only [nk_ratLe_eq, toNKFaceSpec]
  by_cases h1 : sp.ordered = true
  · simp [h1]
  · by_cases h2 : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratLe sp.p0 sp.p2 && DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratLe sp.p1 sp.p2) = true
    · simp [h1, h2]
    · by_cases h3 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratLe sp.p1 sp.p0 = true <;> simp [h1, h2, h3]

theorem trFFI_toIv (sp : FaceSpec) :
    trFFI (toNKFaceSpec sp).toIv = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp := by
  unfold NativeKernel.VoronoiK2.FaceSpec.toIv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv
  rw [nk_canonicalizeFaceSpec_eq]
  have hsub : ∀ a b : Rat, Rat.sub a b = a - b := fun _ _ => rfl
  have hmrp_hi : ∀ q : Rat,
      (NativeKernel.VoronoiK2.FixedIv.mulRatPi q).hi = (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi q).hi :=
    fun q => congrArg FixedIv.hi (trFIv_mulRatPi q)
  simp only [trFFI, trFIv_ofRat, trFIv_mulRatPi, hmrp_hi, hsub, toNKFaceSpec]
  split_ifs <;> rfl

theorem nk_ordered_inter {a b : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.inter a b).lo ≤
      (NativeKernel.VoronoiK2.FixedIv.inter a b).hi := by
  unfold NativeKernel.VoronoiK2.FixedIv.inter
  dsimp only
  split_ifs with h
  · exact h
  · exact ha

theorem nk_ordered_clamp {a : NativeKernel.VoronoiK2.FixedIv} {lo hi : Int}
    (ha : a.lo ≤ a.hi) (h1 : lo ≤ a.hi) (h2 : a.lo ≤ hi) (hlo : lo ≤ hi) :
    (NativeKernel.VoronoiK2.FixedIv.clamp a lo hi).lo ≤
      (NativeKernel.VoronoiK2.FixedIv.clamp a lo hi).hi := by
  unfold NativeKernel.VoronoiK2.FixedIv.clamp
  dsimp only; omega

theorem nk_ordered_clampNonneg {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.clampNonneg a).lo ≤
      (NativeKernel.VoronoiK2.FixedIv.clampNonneg a).hi := by
  unfold NativeKernel.VoronoiK2.FixedIv.clampNonneg
  dsimp only; omega

theorem nk_ordered_sin {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.sin a).lo ≤ (NativeKernel.VoronoiK2.FixedIv.sin a).hi :=
  (nk_ordered_sinCosIvFast ha).1

theorem nk_ordered_mulRatPi (q : Rat) :
    (NativeKernel.VoronoiK2.FixedIv.mulRatPi q).lo ≤
      (NativeKernel.VoronoiK2.FixedIv.mulRatPi q).hi := by
  rw [trFIv_ordered_iff, trFIv_mulRatPi]
  have hc := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi_contains q
  exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (hc.1.trans hc.2)

structure FaceIvOrd (p : NativeKernel.VoronoiK2.FaceIv) : Prop where
  p0 : p.p0.lo ≤ p.p0.hi
  p1 : p.p1.lo ≤ p.p1.hi
  p2 : p.p2.lo ≤ p.p2.hi
  dp0 : p.dp0.lo ≤ p.dp0.hi
  dp1 : p.dp1.lo ≤ p.dp1.hi
  p2Pi : p.p2Pi.lo ≤ p.p2Pi.hi
  l0 : p.l0.lo ≤ p.l0.hi
  l1 : p.l1.lo ≤ p.l1.hi
  l2 : p.l2.lo ≤ p.l2.hi
  m0 : p.m0.lo ≤ p.m0.hi
  m1 : p.m1.lo ≤ p.m1.hi
  m2 : p.m2.lo ≤ p.m2.hi

theorem faceIvOrd_toIv (sp : FaceSpec) : FaceIvOrd (toNKFaceSpec sp).toIv := by
  unfold NativeKernel.VoronoiK2.FaceSpec.toIv
  exact ⟨nk_ordered_ofRat _, nk_ordered_ofRat _, nk_ordered_ofRat _,
    nk_ordered_ofRat _, nk_ordered_ofRat _, nk_ordered_mulRatPi _,
    nk_ordered_ofRat _, nk_ordered_ofRat _, nk_ordered_ofRat _,
    nk_ordered_ofRat _, nk_ordered_ofRat _, nk_ordered_ofRat _⟩

theorem trFIv_sinCosIvFast_fst (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).1 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (trFIv a)).1 :=
  pair_eq_fst (trFIv_sinCosIvFast a)

theorem trFIv_sinCosIvFast_snd (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).2 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (trFIv a)).2 :=
  pair_eq_snd (trFIv_sinCosIvFast a)

theorem trFIv_sinCosPtFast_fst (x : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast x).1 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast x).1 :=
  pair_eq_fst (trFIv_sinCosPtFast x)

theorem trFaceCell_ext {a b : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FaceCell}
    (h0 : a.box = b.box) (h1 : a.s0 = b.s0) (h2 : a.s1 = b.s1) (h3 : a.s2 = b.s2)
    (h4 : a.s0sq = b.s0sq) (h5 : a.s1sq = b.s1sq) (h6 : a.s2sq = b.s2sq)
    (h7 : a.area2 = b.area2) (h8 : a.s2f = b.s2f) (h9 : a.s2fsq = b.s2fsq)
    (h10 : a.area2f = b.area2f) (h11 : a.c2_0 = b.c2_0) (h12 : a.s2_0 = b.s2_0)
    (h13 : a.c1_0 = b.c1_0) (h14 : a.c2_1 = b.c2_1) (h15 : a.s2_1 = b.s2_1)
    (h16 : a.c1_1 = b.c1_1) (h17 : a.c2_2 = b.c2_2) (h18 : a.s2_2 = b.s2_2)
    (h19 : a.c1_2 = b.c1_2) : a = b := by
  cases a; cases b; congr

theorem nk_mkFaceCell_fields (b : NativeKernel.VoronoiK2.Box2) :
    let c := NativeKernel.VoronoiK2.mkFaceCell b
    let t2 := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.pi (NativeKernel.VoronoiK2.FixedIv.add b.x b.y)
    let sc0 := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast b.x
    let sc1 := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast b.y
    let sc2 := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast t2
    let sc20 := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b.x)
    let sc21 := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b.y)
    let sc22 := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 t2)
    c.box = b ∧
    c.s0 = NativeKernel.VoronoiK2.FixedIv.clampNonneg sc0.1 ∧
    c.s1 = NativeKernel.VoronoiK2.FixedIv.clampNonneg sc1.1 ∧
    c.s2 = NativeKernel.VoronoiK2.FixedIv.clampNonneg (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.clamp t2 0 NativeKernel.VoronoiK2.piHi)) ∧
    c.s0sq = NativeKernel.VoronoiK2.FixedIv.sq c.s0 ∧
    c.s1sq = NativeKernel.VoronoiK2.FixedIv.sq c.s1 ∧
    c.s2sq = NativeKernel.VoronoiK2.FixedIv.sq c.s2 ∧
    c.area2 = NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul c.s0 c.s1) c.s2) ∧
    c.s2f = sc2.1 ∧ c.s2fsq = NativeKernel.VoronoiK2.FixedIv.sq c.s2f ∧
    c.area2f = NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul c.s0 c.s1) c.s2f) ∧
    c.c2_0 = sc20.2 ∧ c.s2_0 = sc20.1 ∧ c.c1_0 = sc0.2 ∧
    c.c2_1 = sc21.2 ∧ c.s2_1 = sc21.1 ∧ c.c1_1 = sc1.2 ∧
    c.c2_2 = sc22.2 ∧ c.s2_2 = sc22.1 ∧ c.c1_2 = sc2.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fk_mkFaceCell_fields (b : Box2) :
    let c := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mkFaceCell b
    let t2 := FixedIv.sub FixedIv.pi (FixedIv.add b.x b.y)
    let sc0 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast b.x
    let sc1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast b.y
    let sc2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast t2
    let sc20 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 b.x)
    let sc21 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 b.y)
    let sc22 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 t2)
    c.box = b ∧
    c.s0 = FixedIv.clampNonneg sc0.1 ∧
    c.s1 = FixedIv.clampNonneg sc1.1 ∧
    c.s2 = FixedIv.clampNonneg (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast (FixedIv.clamp t2 0 piHi)) ∧
    c.s0sq = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast c.s0 ∧
    c.s1sq = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast c.s1 ∧
    c.s2sq = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast c.s2 ∧
    c.area2 = FixedIv.scaleInt 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast c.s0 c.s1) c.s2) ∧
    c.s2f = sc2.1 ∧ c.s2fsq = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast c.s2f ∧
    c.area2f = FixedIv.scaleInt 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast c.s0 c.s1) c.s2f) ∧
    c.c2_0 = sc20.2 ∧ c.s2_0 = sc20.1 ∧ c.c1_0 = sc0.2 ∧
    c.c2_1 = sc21.2 ∧ c.s2_1 = sc21.1 ∧ c.c1_1 = sc1.2 ∧
    c.c2_2 = sc22.2 ∧ c.s2_2 = sc22.1 ∧ c.c1_2 = sc2.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem trFaceCell_mkFaceCell (b : NativeKernel.VoronoiK2.Box2) :
    trFaceCell (NativeKernel.VoronoiK2.mkFaceCell b) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mkFaceCell (trBox2 b) := by
  have hn := nk_mkFaceCell_fields b
  have hf := fk_mkFaceCell_fields (trBox2 b)
  have ht2f : trFIv (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.pi
      (NativeKernel.VoronoiK2.FixedIv.add b.x b.y)) =
      FixedIv.sub FixedIv.pi (FixedIv.add (trBox2 b).x (trBox2 b).y) := by
    simp only [trBox2, trFIv_sub, trFIv_add, trFIv_pi]
  rcases hn with ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16, hn17, hn18, hn19⟩
  rcases hf with ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hf18, hf19⟩
  have hs0 : trFIv (NativeKernel.VoronoiK2.mkFaceCell b).s0 = (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mkFaceCell (trBox2 b)).s0 := by
    rw [hn1, hf1, trFIv_clampNonneg, trFIv_sinCosIvFast_fst]; dsimp only [trBox2]
  have hs1 : trFIv (NativeKernel.VoronoiK2.mkFaceCell b).s1 = (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mkFaceCell (trBox2 b)).s1 := by
    rw [hn2, hf2, trFIv_clampNonneg, trFIv_sinCosIvFast_fst]; dsimp only [trBox2]
  have hs2 : trFIv (NativeKernel.VoronoiK2.mkFaceCell b).s2 = (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mkFaceCell (trBox2 b)).s2 := by
    rw [hn3, hf3, trFIv_clampNonneg, trFIv_sin, trFIv_clamp, ht2f, nk_piHi_eq]
  have hs2f : trFIv (NativeKernel.VoronoiK2.mkFaceCell b).s2f = (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mkFaceCell (trBox2 b)).s2f := by
    rw [hn8, hf8, trFIv_sinCosIvFast_fst, ht2f]
  refine trFaceCell_ext
    (by dsimp only [trFaceCell]; rw [hn0, hf0]) hs0 hs1 hs2
    (by dsimp only [trFaceCell]; rw [hn4, hf4, trFIv_sq, hs0])
    (by dsimp only [trFaceCell]; rw [hn5, hf5, trFIv_sq, hs1])
    (by dsimp only [trFaceCell]; rw [hn6, hf6, trFIv_sq, hs2])
    (by dsimp only [trFaceCell]; rw [hn7, hf7, trFIv_scaleInt, trFIv_mul, trFIv_mul, hs0, hs1, hs2])
    hs2f
    (by dsimp only [trFaceCell]; rw [hn9, hf9, trFIv_sq, hs2f])
    (by dsimp only [trFaceCell]; rw [hn10, hf10, trFIv_scaleInt, trFIv_mul, trFIv_mul, hs0, hs1, hs2f])
    (by dsimp only [trFaceCell]; rw [hn11, hf11, trFIv_sinCosIvFast_snd, trFIv_scaleInt]; dsimp only [trBox2])
    (by dsimp only [trFaceCell]; rw [hn12, hf12, trFIv_sinCosIvFast_fst, trFIv_scaleInt]; dsimp only [trBox2])
    (by dsimp only [trFaceCell]; rw [hn13, hf13, trFIv_sinCosIvFast_snd]; dsimp only [trBox2])
    (by dsimp only [trFaceCell]; rw [hn14, hf14, trFIv_sinCosIvFast_snd, trFIv_scaleInt]; dsimp only [trBox2])
    (by dsimp only [trFaceCell]; rw [hn15, hf15, trFIv_sinCosIvFast_fst, trFIv_scaleInt]; dsimp only [trBox2])
    (by dsimp only [trFaceCell]; rw [hn16, hf16, trFIv_sinCosIvFast_snd]; dsimp only [trBox2])
    (by dsimp only [trFaceCell]; rw [hn17, hf17, trFIv_sinCosIvFast_snd, trFIv_scaleInt, ht2f])
    (by dsimp only [trFaceCell]; rw [hn18, hf18, trFIv_sinCosIvFast_fst, trFIv_scaleInt, ht2f])
    (by dsimp only [trFaceCell]; rw [hn19, hf19, trFIv_sinCosIvFast_snd, ht2f])

theorem trFIv_buildFaceGridRow (n i : Nat) :
    ∀ (rem : Nat) (acc : Array NativeKernel.VoronoiK2.FaceCell),
      (NativeKernel.VoronoiK2.buildFaceGridRow n i rem acc).map trFaceCell =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.buildFaceGridRow n i rem (acc.map trFaceCell)
  | 0, _ => rfl
  | rem + 1, acc => by
    unfold NativeKernel.VoronoiK2.buildFaceGridRow DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.buildFaceGridRow
    have hpiG : NativeKernel.VoronoiK2.piGrid8 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.piGrid8 := rfl
    dsimp only
    rw [nk_fdivPos_eq, nk_piHi_eq, hpiG]
    split_ifs
    · rw [trFIv_buildFaceGridRow n i rem, Array.map_push, trFaceCell_mkFaceCell]; rfl
    · exact trFIv_buildFaceGridRow n i rem acc
    · exact trFIv_buildFaceGridRow n i rem acc

theorem trFIv_buildFaceGridCols (n : Nat) :
    ∀ (rem : Nat) (acc : Array NativeKernel.VoronoiK2.FaceCell),
      (NativeKernel.VoronoiK2.buildFaceGridCols n rem acc).map trFaceCell =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.buildFaceGridCols n rem (acc.map trFaceCell)
  | 0, _ => rfl
  | rem + 1, acc => by
    unfold NativeKernel.VoronoiK2.buildFaceGridCols DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.buildFaceGridCols
    rw [trFIv_buildFaceGridCols n rem, trFIv_buildFaceGridRow]

theorem trFIv_faceCoarseGrid :
    NativeKernel.VoronoiK2.faceCoarseGrid.map trFaceCell = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceCoarseGrid := by
  rw [NativeKernel.VoronoiK2.faceCoarseGrid.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceCoarseGrid.eq_def]
  generalize (8 : Nat) = N
  generalize (36 : Nat) = C
  rw [trFIv_buildFaceGridCols, array_map_emptyWithCapacity]

abbrev FaceCellOrd (c : NativeKernel.VoronoiK2.FaceCell) : Prop :=
  c.box.x.lo ≤ c.box.x.hi ∧ c.box.y.lo ≤ c.box.y.hi ∧
  c.s0.lo ≤ c.s0.hi ∧ c.s1.lo ≤ c.s1.hi ∧ c.s2.lo ≤ c.s2.hi ∧
  c.s0sq.lo ≤ c.s0sq.hi ∧ c.s1sq.lo ≤ c.s1sq.hi ∧ c.s2sq.lo ≤ c.s2sq.hi ∧
  c.area2.lo ≤ c.area2.hi ∧ c.s2f.lo ≤ c.s2f.hi ∧ c.s2fsq.lo ≤ c.s2fsq.hi ∧
  c.area2f.lo ≤ c.area2f.hi ∧
  c.c2_0.lo ≤ c.c2_0.hi ∧ c.s2_0.lo ≤ c.s2_0.hi ∧ c.c1_0.lo ≤ c.c1_0.hi ∧
  c.c2_1.lo ≤ c.c2_1.hi ∧ c.s2_1.lo ≤ c.s2_1.hi ∧ c.c1_1.lo ≤ c.c1_1.hi ∧
  c.c2_2.lo ≤ c.c2_2.hi ∧ c.s2_2.lo ≤ c.s2_2.hi ∧ c.c1_2.lo ≤ c.c1_2.hi

theorem nk_mkFaceCell_ord {b : NativeKernel.VoronoiK2.Box2}
    (hx0 : 0 ≤ b.x.lo) (hx : b.x.lo ≤ b.x.hi)
    (hy0 : 0 ≤ b.y.lo) (hy : b.y.lo ≤ b.y.hi)
    (hxy : b.x.lo + b.y.lo ≤ NativeKernel.VoronoiK2.piHi) :
    FaceCellOrd (NativeKernel.VoronoiK2.mkFaceCell b) := by
  dsimp only [FaceCellOrd, NativeKernel.VoronoiK2.mkFaceCell]
  have hpi : NativeKernel.VoronoiK2.FixedIv.pi.lo ≤ NativeKernel.VoronoiK2.FixedIv.pi.hi := by decide
  have hpi_eq : NativeKernel.VoronoiK2.FixedIv.pi.hi = NativeKernel.VoronoiK2.piHi := by decide
  have hpi_lo : NativeKernel.VoronoiK2.FixedIv.pi.lo ≤ NativeKernel.VoronoiK2.piHi := by decide
  have ht2f := nk_ordered_sub hpi (nk_ordered_add hx hy)
  have ht2c := nk_ordered_clamp ht2f
    (by change 0 ≤ NativeKernel.VoronoiK2.FixedIv.pi.hi - (b.x.lo + b.y.lo); omega)
    (by change NativeKernel.VoronoiK2.FixedIv.pi.lo - (b.x.hi + b.y.hi) ≤ NativeKernel.VoronoiK2.piHi; omega)
    (by decide : (0 : Int) ≤ NativeKernel.VoronoiK2.piHi)
  have h0 := nk_ordered_sinCosIvFast hx
  have h1 := nk_ordered_sinCosIvFast hy
  have h2 := nk_ordered_sinCosIvFast ht2f
  have h20 := nk_ordered_sinCosIvFast (nk_ordered_scaleInt 2 hx)
  have h21 := nk_ordered_sinCosIvFast (nk_ordered_scaleInt 2 hy)
  have h22 := nk_ordered_sinCosIvFast (nk_ordered_scaleInt 2 ht2f)
  have hs0 := nk_ordered_clampNonneg h0.1
  have hs1 := nk_ordered_clampNonneg h1.1
  have hs2 := nk_ordered_clampNonneg (nk_ordered_sin ht2c)
  exact ⟨hx, hy, hs0, hs1, hs2, nk_ordered_sq hs0, nk_ordered_sq hs1, nk_ordered_sq hs2,
    nk_ordered_scaleInt 2 (nk_ordered_mul (nk_ordered_mul hs0 hs1) hs2),
    h2.1, nk_ordered_sq h2.1,
    nk_ordered_scaleInt 2 (nk_ordered_mul (nk_ordered_mul hs0 hs1) h2.1),
    h20.2, h20.1, h0.2, h21.2, h21.1, h1.2, h22.2, h22.1, h2.2⟩

theorem nk_faceCoarseGrid_ord (i : Nat) (hi : i < NativeKernel.VoronoiK2.faceCoarseGrid.size) :
    FaceCellOrd (NativeKernel.VoronoiK2.faceCoarseGrid[i]) := by
  have hrow : ∀ (n k rem : Nat) (acc : Array NativeKernel.VoronoiK2.FaceCell),
      (∀ c ∈ acc.toList, FaceCellOrd c) →
      ∀ c ∈ (NativeKernel.VoronoiK2.buildFaceGridRow n k rem acc).toList, FaceCellOrd c := by
    intro n k rem
    induction rem with
    | zero => exact fun _ h => h
    | succ rem ih =>
      intro acc hacc
      unfold NativeKernel.VoronoiK2.buildFaceGridRow
      dsimp only
      split_ifs with hlt hok
      · apply ih
        intro c hc
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hacc c hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hstep0 : 0 ≤ NativeKernel.VoronoiK2.fdivPos NativeKernel.VoronoiK2.piGrid8 (Int.ofNat n) :=
            Int.ediv_nonneg (by decide) (Int.natCast_nonneg n)
          have hx0 : 0 ≤ Int.ofNat k * NativeKernel.VoronoiK2.fdivPos NativeKernel.VoronoiK2.piGrid8 (Int.ofNat n) :=
            Int.mul_nonneg (Int.natCast_nonneg k) hstep0
          have hy0 : 0 ≤ Int.ofNat (n - rem - 1) * NativeKernel.VoronoiK2.fdivPos NativeKernel.VoronoiK2.piGrid8 (Int.ofNat n) :=
            Int.mul_nonneg (Int.natCast_nonneg _) hstep0
          have hxy : Int.ofNat k * NativeKernel.VoronoiK2.fdivPos NativeKernel.VoronoiK2.piGrid8 (Int.ofNat n) +
              Int.ofNat (n - rem - 1) * NativeKernel.VoronoiK2.fdivPos NativeKernel.VoronoiK2.piGrid8 (Int.ofNat n) ≤
              NativeKernel.VoronoiK2.piHi := by
            have h1 := le_trans hok.1 (min_le_right _ _)
            omega
          exact nk_mkFaceCell_ord hx0 hok.1 hy0 hok.2 hxy
      · exact ih acc hacc
      · exact ih acc hacc
  have hcols : ∀ (n rem : Nat) (acc : Array NativeKernel.VoronoiK2.FaceCell),
      (∀ c ∈ acc.toList, FaceCellOrd c) →
      ∀ c ∈ (NativeKernel.VoronoiK2.buildFaceGridCols n rem acc).toList, FaceCellOrd c := by
    intro n rem
    induction rem with
    | zero => exact fun _ h => h
    | succ rem ih =>
      intro acc hacc
      unfold NativeKernel.VoronoiK2.buildFaceGridCols
      exact ih _ (hrow n _ n acc hacc)
  exact hcols 8 8 (Array.emptyWithCapacity 36) (by simp) _ (Array.getElem_mem_toList hi)

theorem trFIv_evalFacePtCAB (p : NativeKernel.VoronoiK2.FaceIv) (ax ay : Int) :
    let r1 := NativeKernel.VoronoiK2.evalFacePtCAB p ax ay
    let r2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) ax ay
    trFIv r1.1 = r2.1 ∧ trFIv r1.2.1 = r2.2.1 ∧ trFIv r1.2.2 = r2.2.2 := by
  unfold NativeKernel.VoronoiK2.evalFacePtCAB DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB
  simp only [trFFI, trFIv_add, trFIv_sub, trFIv_mul, trFIv_sq, trFIv_scaleInt,
    trFIv_point, trFIv_pi, trFIv_sin, trFIv_sinCosPtFast_fst, and_self]

theorem nk_evalFacePtCAB_ord {p : NativeKernel.VoronoiK2.FaceIv} (hp : FaceIvOrd p) (ax ay : Int) :
    let r := NativeKernel.VoronoiK2.evalFacePtCAB p ax ay
    r.1.lo ≤ r.1.hi ∧ r.2.1.lo ≤ r.2.1.hi ∧ r.2.2.lo ≤ r.2.2.hi := by
  dsimp only [NativeKernel.VoronoiK2.evalFacePtCAB]
  have hpi : NativeKernel.VoronoiK2.FixedIv.pi.lo ≤ NativeKernel.VoronoiK2.FixedIv.pi.hi := by decide
  have hs0 := (nk_ordered_sinCosPtFast ax).1
  have hs1 := (nk_ordered_sinCosPtFast ay).1
  have hs2 := nk_ordered_sin (nk_ordered_sub hpi (show (NativeKernel.VoronoiK2.FixedIv.point (ax + ay)).lo ≤ (NativeKernel.VoronoiK2.FixedIv.point (ax + ay)).hi from le_rfl))
  refine ⟨nk_ordered_add hp.p2Pi (nk_ordered_add (nk_ordered_mul hp.dp0 le_rfl) (nk_ordered_mul hp.dp1 le_rfl)),
    nk_ordered_add (nk_ordered_add (nk_ordered_add (nk_ordered_scaleInt 2 (nk_ordered_mul (nk_ordered_mul hs0 hs1) hs2))
      (nk_ordered_mul hp.l0 (nk_ordered_sq hs0))) (nk_ordered_mul hp.l1 (nk_ordered_sq hs1)))
      (nk_ordered_mul hp.l2 (nk_ordered_sq hs2)),
    nk_ordered_add (nk_ordered_add (nk_ordered_mul hp.m0 hs0) (nk_ordered_mul hp.m1 hs1))
      (nk_ordered_mul hp.m2 hs2)⟩

theorem trStepRes_ite {α β : Type} (f : α → β) {p q : Prop} [Decidable p] [Decidable q]
    {a1 a2 : NativeKernel.VoronoiK2.StepRes α} {b1 b2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes β}
    (hpq : p ↔ q) (ht : p → trStepRes f a1 = b1) (hf : ¬p → trStepRes f a2 = b2) :
    trStepRes f (if p then a1 else a2) = (if q then b1 else b2) := by
  by_cases hp : p
  · have hq : q := hpq.mp hp
    simp only [hp, hq, ↓reduceIte]; exact ht hp
  · have hq : ¬q := fun h => hp (hpq.mpr h)
    simp only [hp, hq, ↓reduceIte]; exact hf hp

theorem trFIv_faceStepWithTrig_aux (p : NativeKernel.VoronoiK2.FaceIv) (hp : FaceIvOrd p)
    (boundRaw : Int) (b : NativeKernel.VoronoiK2.Box2)
    (s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.FixedIv)
    (hs0 : s0.lo ≤ s0.hi) (hs1 : s1.lo ≤ s1.hi) (hs2 : s2.lo ≤ s2.hi)
    (hs2f : s2f.lo ≤ s2f.hi) :
    trStepRes trBox2 (NativeKernel.VoronoiK2.faceStepWithTrig p boundRaw b
      s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceStepWithTrig (trFFI p) boundRaw (trBox2 b)
      (trFIv s0) (trFIv s1) (trFIv s2) (trFIv s0sq) (trFIv s1sq) (trFIv s2sq)
      (trFIv area2) (trFIv s2f) (trFIv s2fsq) (trFIv area2f)
      (trFIv c2_0) (trFIv s2_0) (trFIv c1_0) (trFIv c2_1) (trFIv s2_1) (trFIv c1_1)
      (trFIv c2_2) (trFIv s2_2) (trFIv c1_2) := by
  let cIv := NativeKernel.VoronoiK2.FixedIv.add p.p2Pi
    (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul p.dp0 b.x)
      (NativeKernel.VoronoiK2.FixedIv.mul p.dp1 b.y))
  let aIv := NativeKernel.VoronoiK2.FixedIv.add
    (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add area2
      (NativeKernel.VoronoiK2.FixedIv.mul p.l0 s0sq)) (NativeKernel.VoronoiK2.FixedIv.mul p.l1 s1sq))
    (NativeKernel.VoronoiK2.FixedIv.mul p.l2 s2sq)
  let bIv0 := NativeKernel.VoronoiK2.FixedIv.add
    (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul p.m0 s0)
      (NativeKernel.VoronoiK2.FixedIv.mul p.m1 s1)) (NativeKernel.VoronoiK2.FixedIv.mul p.m2 s2)
  let bF2 := NativeKernel.VoronoiK2.FixedIv.add
    (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m0 (NativeKernel.VoronoiK2.FixedIv.mul p.m2 c1_1)) s0)
    (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m1 (NativeKernel.VoronoiK2.FixedIv.mul p.m2 c1_0)) s1)
  let bF1 := NativeKernel.VoronoiK2.FixedIv.add
    (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m0 (NativeKernel.VoronoiK2.FixedIv.mul p.m1 c1_2)) s0)
    (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m2 (NativeKernel.VoronoiK2.FixedIv.mul p.m1 c1_0)) s2)
  let bF0 := NativeKernel.VoronoiK2.FixedIv.add
    (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m1 (NativeKernel.VoronoiK2.FixedIv.mul p.m0 c1_2)) s1)
    (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m2 (NativeKernel.VoronoiK2.FixedIv.mul p.m0 c1_1)) s2)
  let bIv := NativeKernel.VoronoiK2.FixedIv.inter (NativeKernel.VoronoiK2.FixedIv.inter bIv0 bF2)
    (NativeKernel.VoronoiK2.FixedIv.inter bF1 bF0)
  have hbIv0_ord : bIv0.lo ≤ bIv0.hi :=
    nk_ordered_add (nk_ordered_add (nk_ordered_mul hp.m0 hs0) (nk_ordered_mul hp.m1 hs1))
      (nk_ordered_mul hp.m2 hs2)
  have hbIv_ord : bIv.lo ≤ bIv.hi :=
    nk_ordered_inter (b := NativeKernel.VoronoiK2.FixedIv.inter bF1 bF0)
      (nk_ordered_inter (b := bF2) hbIv0_ord)
  have hqm_nat : NativeKernel.VoronoiK2.quadMax01UpperIv aIv bIv =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadMax01UpperIvFast (trFIv aIv) (trFIv bIv) :=
    nk_quadMax01UpperIv_eq hbIv_ord
  have hnat_eq : cIv.hi + NativeKernel.VoronoiK2.quadMax01UpperIv aIv bIv =
      (trFIv cIv).hi + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadMax01UpperIvFast (trFIv aIv) (trFIv bIv) := by
    rw [hqm_nat, trFIv_hi]
  have htr_c : trFIv cIv = FixedIv.add (trFIv p.p2Pi) (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.dp0) (trFIv b.x)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.dp1) (trFIv b.y))) := by simp only [cIv, trFIv_add, trFIv_mul]
  have htr_a : trFIv aIv = FixedIv.add (FixedIv.add (FixedIv.add (trFIv area2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l0) (trFIv s0sq))) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l1) (trFIv s1sq))) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l2) (trFIv s2sq)) := by simp only [aIv, trFIv_add, trFIv_mul]
  have htr_b : trFIv bIv = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast
        (FixedIv.add (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m0) (trFIv s0))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m1) (trFIv s1))) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv s2)))
        (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFIv p.m0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv c1_1))) (trFIv s0))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFIv p.m1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv c1_0))) (trFIv s1))))
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast
        (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFIv p.m0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m1) (trFIv c1_2))) (trFIv s0))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFIv p.m2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m1) (trFIv c1_0))) (trFIv s2)))
        (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFIv p.m1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m0) (trFIv c1_2))) (trFIv s1))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFIv p.m2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m0) (trFIv c1_1))) (trFIv s2)))) := by
    simp only [bIv, bIv0, bF2, bF1, bF0, trFIv_inter, trFIv_add, trFIv_mul]
  unfold NativeKernel.VoronoiK2.faceStepWithTrig DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceStepWithTrig
  refine trStepRes_ite trBox2 (by dsimp only [trFFI, trBox2]; rw [← htr_c, ← htr_a, ← htr_b, hnat_eq]) (fun _ => rfl) fun _ => ?_
  let da0 := NativeKernel.VoronoiK2.FixedIv.add c2_0 (NativeKernel.VoronoiK2.FixedIv.mul p.l0 s2_0)
  let da1 := NativeKernel.VoronoiK2.FixedIv.add c2_1 (NativeKernel.VoronoiK2.FixedIv.mul p.l1 s2_1)
  let da2 := NativeKernel.VoronoiK2.FixedIv.add c2_2 (NativeKernel.VoronoiK2.FixedIv.mul p.l2 s2_2)
  let daX := NativeKernel.VoronoiK2.FixedIv.sub da0 da2
  let daY := NativeKernel.VoronoiK2.FixedIv.sub da1 da2
  let db0 := NativeKernel.VoronoiK2.FixedIv.mul p.m0 c1_0
  let db1 := NativeKernel.VoronoiK2.FixedIv.mul p.m1 c1_1
  let db2 := NativeKernel.VoronoiK2.FixedIv.mul p.m2 c1_2
  let dbX := NativeKernel.VoronoiK2.FixedIv.sub db0 db2
  let dbY := NativeKernel.VoronoiK2.FixedIv.sub db1 db2
  let gx1 := NativeKernel.VoronoiK2.FixedIv.add p.dp0 (NativeKernel.VoronoiK2.FixedIv.add daX dbX)
  let gy1 := NativeKernel.VoronoiK2.FixedIv.add p.dp1 (NativeKernel.VoronoiK2.FixedIv.add daY dbY)
  let g101 := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sub p.dp0 p.dp1)
    (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sub da0 da1) (NativeKernel.VoronoiK2.FixedIv.sub db0 db1))
  have hgx1 : trFIv gx1 = FixedIv.add (trFIv p.dp0) (FixedIv.add
      (FixedIv.sub (FixedIv.add (trFIv c2_0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l0) (trFIv s2_0)))
        (FixedIv.add (trFIv c2_2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l2) (trFIv s2_2))))
      (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m0) (trFIv c1_0))
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv c1_2)))) := by
    simp only [gx1, daX, dbX, da0, da2, db0, db2, trFIv_add, trFIv_sub, trFIv_mul]
  have hgy1 : trFIv gy1 = FixedIv.add (trFIv p.dp1) (FixedIv.add
      (FixedIv.sub (FixedIv.add (trFIv c2_1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l1) (trFIv s2_1)))
        (FixedIv.add (trFIv c2_2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l2) (trFIv s2_2))))
      (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m1) (trFIv c1_1))
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv c1_2)))) := by
    simp only [gy1, daY, dbY, da1, da2, db1, db2, trFIv_add, trFIv_sub, trFIv_mul]
  have hg101 : trFIv g101 = FixedIv.add (FixedIv.sub (trFIv p.dp0) (trFIv p.dp1)) (FixedIv.add
      (FixedIv.sub (FixedIv.add (trFIv c2_0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l0) (trFIv s2_0)))
        (FixedIv.add (trFIv c2_1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l1) (trFIv s2_1))))
      (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m0) (trFIv c1_0))
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m1) (trFIv c1_1)))) := by
    simp only [g101, da0, da1, db0, db1, trFIv_add, trFIv_sub, trFIv_mul]
  let ax1 := NativeKernel.VoronoiK2.mvtAnchor b.x gx1
  let ay1 := NativeKernel.VoronoiK2.mvtAnchor b.y gy1
  let rx1 := NativeKernel.VoronoiK2.mvtRem b.x gx1 ax1
  let ry1 := NativeKernel.VoronoiK2.mvtRem b.y gy1 ay1
  have hax1 : ax1 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv b.x) (trFIv gx1) := nk_mvtAnchor_eq _ _
  have hay1 : ay1 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv b.y) (trFIv gy1) := nk_mvtAnchor_eq _ _
  have hrx1 : rx1 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem (trFIv b.x) (trFIv gx1) ax1 := nk_mvtRem_eq _ _ _
  have hry1 : ry1 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem (trFIv b.y) (trFIv gy1) ay1 := nk_mvtRem_eq _ _ _
  have hpt1 := trFIv_evalFacePtCAB p ax1 ay1
  have hv1a : trFIv (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add
      (NativeKernel.VoronoiK2.evalFacePtCAB p ax1 ay1).1 (NativeKernel.VoronoiK2.evalFacePtCAB p ax1 ay1).2.1)
      (NativeKernel.VoronoiK2.evalFacePtCAB p ax1 ay1).2.2) =
      FixedIv.add (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) ax1 ay1).1
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) ax1 ay1).2.1)
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) ax1 ay1).2.2 := by
    rw [trFIv_add, trFIv_add, hpt1.1, hpt1.2.1, hpt1.2.2]
  have hrho1_eq :
      (let atCorner0Pi := b.x.lo == 0 && NativeKernel.VoronoiK2.piHi ≤ b.y.hi && p.dp1.lo == 0 && p.dp1.hi == 0
       let atCornerPi0 := NativeKernel.VoronoiK2.piHi ≤ b.x.hi && b.y.lo == 0 && p.dp0.lo == 0 && p.dp0.hi == 0
       let corner1Ok := (atCorner0Pi && g101.hi ≤ 0 && 0 ≤ gy1.lo) || (atCornerPi0 && 0 ≤ g101.lo && 0 ≤ gx1.lo)
       let atEx := rx1 == 0 && ry1 == 0 && ((ax1 == 0 && ay1 == 0) ||
         (ax1 == 0 && NativeKernel.VoronoiK2.piHi ≤ ay1 && p.dp1.lo == 0 && p.dp1.hi == 0) ||
         (NativeKernel.VoronoiK2.piHi ≤ ax1 && ay1 == 0 && p.dp0.lo == 0 && p.dp0.hi == 0))
       if corner1Ok || atEx then (0 : UInt8)
       else
         let pt1 := NativeKernel.VoronoiK2.evalFacePtCAB p ax1 ay1
         let v1a := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add pt1.1 pt1.2.1) pt1.2.2
         if v1a.hi + rx1 + ry1 ≤ boundRaw then 0
         else
           let feas1 := 0 ≤ ax1 && 0 ≤ ay1 && ax1 + ay1 ≤ NativeKernel.VoronoiK2.piLo &&
             (!p.ordered || (ax1 ≤ ay1 && ax1 + 2 * ay1 ≤ NativeKernel.VoronoiK2.piLo))
           if feas1 && boundRaw < v1a.lo then 1 else 2) =
      (let atCorner0Pi := (trFIv b.x).lo == 0 && piHi ≤ (trFIv b.y).hi && (trFIv p.dp1).lo == 0 && (trFIv p.dp1).hi == 0
       let atCornerPi0 := piHi ≤ (trFIv b.x).hi && (trFIv b.y).lo == 0 && (trFIv p.dp0).lo == 0 && (trFIv p.dp0).hi == 0
       let corner1Ok := (atCorner0Pi && (trFIv g101).hi ≤ 0 && 0 ≤ (trFIv gy1).lo) ||
         (atCornerPi0 && 0 ≤ (trFIv g101).lo && 0 ≤ (trFIv gx1).lo)
       let atEx := rx1 == 0 && ry1 == 0 && ((ax1 == 0 && ay1 == 0) ||
         (ax1 == 0 && piHi ≤ ay1 && (trFIv p.dp1).lo == 0 && (trFIv p.dp1).hi == 0) ||
         (piHi ≤ ax1 && ay1 == 0 && (trFIv p.dp0).lo == 0 && (trFIv p.dp0).hi == 0))
       if corner1Ok || atEx then (0 : UInt8)
       else
         let pt1' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) ax1 ay1
         let v1a' := FixedIv.add (FixedIv.add pt1'.1 pt1'.2.1) pt1'.2.2
         if v1a'.hi + rx1 + ry1 ≤ boundRaw then 0
         else
           let feas1 := 0 ≤ ax1 && 0 ≤ ay1 && ax1 + ay1 ≤ piLo &&
             (!p.ordered || (ax1 ≤ ay1 && ax1 + 2 * ay1 ≤ piLo))
           if feas1 && boundRaw < v1a'.lo then 1 else 2) := by
    have hhi := congrArg FixedIv.hi hv1a
    have hlo := congrArg FixedIv.lo hv1a
    dsimp only at hhi hlo ⊢
    rw [trFIv_hi] at hhi; rw [trFIv_lo] at hlo
    rw [hhi, hlo]; rfl
  have hrho1_cond :
      (let atCorner0Pi := b.x.lo == 0 && NativeKernel.VoronoiK2.piHi ≤ b.y.hi && p.dp1.lo == 0 && p.dp1.hi == 0
       let atCornerPi0 := NativeKernel.VoronoiK2.piHi ≤ b.x.hi && b.y.lo == 0 && p.dp0.lo == 0 && p.dp0.hi == 0
       let corner1Ok := (atCorner0Pi && g101.hi ≤ 0 && 0 ≤ gy1.lo) || (atCornerPi0 && 0 ≤ g101.lo && 0 ≤ gx1.lo)
       let atEx := rx1 == 0 && ry1 == 0 && ((ax1 == 0 && ay1 == 0) ||
         (ax1 == 0 && NativeKernel.VoronoiK2.piHi ≤ ay1 && p.dp1.lo == 0 && p.dp1.hi == 0) ||
         (NativeKernel.VoronoiK2.piHi ≤ ax1 && ay1 == 0 && p.dp0.lo == 0 && p.dp0.hi == 0))
       if corner1Ok || atEx then (0 : UInt8)
       else
         let pt1 := NativeKernel.VoronoiK2.evalFacePtCAB p ax1 ay1
         let v1a := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add pt1.1 pt1.2.1) pt1.2.2
         if v1a.hi + rx1 + ry1 ≤ boundRaw then 0
         else
           let feas1 := 0 ≤ ax1 && 0 ≤ ay1 && ax1 + ay1 ≤ NativeKernel.VoronoiK2.piLo &&
             (!p.ordered || (ax1 ≤ ay1 && ax1 + 2 * ay1 ≤ NativeKernel.VoronoiK2.piLo))
           if feas1 && boundRaw < v1a.lo then 1 else 2) =
      (let atCorner0Pi := (trBox2 b).x.lo == 0 && piHi ≤ (trBox2 b).y.hi && (trFFI p).dp1.lo == 0 && (trFFI p).dp1.hi == 0
       let atCornerPi0 := piHi ≤ (trBox2 b).x.hi && (trBox2 b).y.lo == 0 && (trFFI p).dp0.lo == 0 && (trFFI p).dp0.hi == 0
       let gx1' := FixedIv.add (trFFI p).dp0 (FixedIv.add (FixedIv.sub (FixedIv.add (trFIv c2_0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l0 (trFIv s2_0))) (FixedIv.add (trFIv c2_2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l2 (trFIv s2_2)))) (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m0 (trFIv c1_0)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 (trFIv c1_2))))
       let gy1' := FixedIv.add (trFFI p).dp1 (FixedIv.add (FixedIv.sub (FixedIv.add (trFIv c2_1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l1 (trFIv s2_1))) (FixedIv.add (trFIv c2_2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l2 (trFIv s2_2)))) (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m1 (trFIv c1_1)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 (trFIv c1_2))))
       let g101' := FixedIv.add (FixedIv.sub (trFFI p).dp0 (trFFI p).dp1) (FixedIv.add (FixedIv.sub (FixedIv.add (trFIv c2_0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l0 (trFIv s2_0))) (FixedIv.add (trFIv c2_1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l1 (trFIv s2_1)))) (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m0 (trFIv c1_0)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m1 (trFIv c1_1))))
       let corner1Ok := (atCorner0Pi && g101'.hi ≤ 0 && 0 ≤ gy1'.lo) || (atCornerPi0 && 0 ≤ g101'.lo && 0 ≤ gx1'.lo)
       let ax1' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trBox2 b).x gx1'
       let ay1' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trBox2 b).y gy1'
       let rx1' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem (trBox2 b).x gx1' ax1'
       let ry1' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem (trBox2 b).y gy1' ay1'
       let atEx := rx1' == 0 && ry1' == 0 && ((ax1' == 0 && ay1' == 0) ||
         (ax1' == 0 && piHi ≤ ay1' && (trFFI p).dp1.lo == 0 && (trFFI p).dp1.hi == 0) ||
         (piHi ≤ ax1' && ay1' == 0 && (trFFI p).dp0.lo == 0 && (trFFI p).dp0.hi == 0))
       if corner1Ok || atEx then (0 : UInt8)
       else
         let pt1' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) ax1' ay1'
         let v1a' := FixedIv.add (FixedIv.add pt1'.1 pt1'.2.1) pt1'.2.2
         if v1a'.hi + rx1' + ry1' ≤ boundRaw then 0
         else
           let feas1 := 0 ≤ ax1' && 0 ≤ ay1' && ax1' + ay1' ≤ piLo &&
             (!(trFFI p).ordered || (ax1' ≤ ay1' && ax1' + 2 * ay1' ≤ piLo))
           if feas1 && boundRaw < v1a'.lo then 1 else 2) := by
    dsimp only [trFFI, trBox2]
    rw [← hgx1, ← hgy1, ← hg101, ← hax1, ← hay1, ← hrx1, ← hry1]
    exact hrho1_eq
  refine trStepRes_ite trBox2 (by rw [hrho1_cond]) (fun _ => rfl) fun _ => ?_
  refine trStepRes_ite trBox2 (by rw [hrho1_cond]) (fun _ => by
    dsimp only [trStepRes, trBox2]
    have hax : (FixedIv.add (trFIv p.dp0) (FixedIv.add
        (FixedIv.sub (FixedIv.add (trFIv c2_0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l0) (trFIv s2_0)))
          (FixedIv.add (trFIv c2_2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l2) (trFIv s2_2))))
        (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m0) (trFIv c1_0))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv c1_2))))).absMax = gx1.absMax := by
      rw [← hgx1, trFIv_absMax]
    have hay : (FixedIv.add (trFIv p.dp1) (FixedIv.add
        (FixedIv.sub (FixedIv.add (trFIv c2_1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l1) (trFIv s2_1)))
          (FixedIv.add (trFIv c2_2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l2) (trFIv s2_2))))
        (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m1) (trFIv c1_1))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv c1_2))))).absMax = gy1.absMax := by
      rw [← hgy1, trFIv_absMax]
    dsimp only [trFFI]
    change DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes.split _ _ = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes.split _ _
    simp only [hax, hay, nk_S_eq]; rfl) fun _ => ?_
  have hneed :
      (!p.noInt && decide (aIv.lo < 0) && decide (0 < bIv.hi) &&
        decide ((NativeKernel.VoronoiK2.FixedIv.add bIv (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 aIv)).lo < 0)) =
      (!(trFFI p).noInt && decide ((trFIv aIv).lo < 0) && decide (0 < (trFIv bIv).hi) &&
        decide ((FixedIv.add (trFIv bIv) (FixedIv.scaleInt 2 (trFIv aIv))).lo < 0)) := by
    rw [← trFIv_scaleInt 2 aIv, ← trFIv_add bIv]; rfl
  refine trStepRes_ite trBox2 (by
    rw [show _ = (!p.noInt && decide (aIv.lo < 0) && decide (0 < bIv.hi) &&
        decide ((NativeKernel.VoronoiK2.FixedIv.add bIv (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 aIv)).lo < 0)) from rfl,
      hneed, htr_a, htr_b]; rfl) (fun _ => rfl) fun _ => ?_
  refine trStepRes_ite trBox2 (by
    have hl : cIv.hi + min (-aIv.lo) (NativeKernel.VoronoiK2.cdivPos bIv.hi 2) =
        (trFIv cIv).hi + min (-(trFIv aIv).lo) (cdivPos (trFIv bIv).hi 2) := by
      rw [trFIv_hi, trFIv_lo, trFIv_hi, nk_cdivPos_eq]
    rw [show _ = cIv.hi + min (-aIv.lo) (NativeKernel.VoronoiK2.cdivPos bIv.hi 2) from rfl,
      hl, htr_c, htr_a, htr_b]; rfl)
    (fun _ => rfl) fun _ => ?_
  let aFull := NativeKernel.VoronoiK2.FixedIv.add
    (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add area2f
      (NativeKernel.VoronoiK2.FixedIv.mul p.l0 s0sq)) (NativeKernel.VoronoiK2.FixedIv.mul p.l1 s1sq))
    (NativeKernel.VoronoiK2.FixedIv.mul p.l2 s2fsq)
  let bFull := NativeKernel.VoronoiK2.FixedIv.add
    (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul p.m0 s0)
      (NativeKernel.VoronoiK2.FixedIv.mul p.m1 s1)) (NativeKernel.VoronoiK2.FixedIv.mul p.m2 s2f)
  have hbFull_ord : bFull.lo ≤ bFull.hi :=
    nk_ordered_add (nk_ordered_add (nk_ordered_mul hp.m0 hs0) (nk_ordered_mul hp.m1 hs1))
      (nk_ordered_mul hp.m2 hs2f)
  have htr_af : trFIv aFull = FixedIv.add (FixedIv.add (FixedIv.add (trFIv area2f)
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l0) (trFIv s0sq))) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l1) (trFIv s1sq)))
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l2) (trFIv s2fsq)) := by
    simp only [aFull, trFIv_add, trFIv_mul]
  have htr_bf : trFIv bFull = FixedIv.add (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m0) (trFIv s0))
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m1) (trFIv s1))) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv s2f)) := by
    simp only [bFull, trFIv_add, trFIv_mul]
  let rhoBox : NativeKernel.VoronoiK2.FixedIv :=
    if aFull.hi < 0 then
      match NativeKernel.VoronoiK2.FixedIv.div (NativeKernel.VoronoiK2.FixedIv.neg bFull)
          (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 aFull) with
      | some r => NativeKernel.VoronoiK2.FixedIv.clamp r 0 NativeKernel.VoronoiK2.S
      | none => ⟨0, NativeKernel.VoronoiK2.S⟩
    else ⟨0, NativeKernel.VoronoiK2.S⟩
  have hrhoBox : trFIv rhoBox =
      (if (trFIv aFull).hi < 0 then
        match FixedIv.div (FixedIv.neg (trFIv bFull)) (FixedIv.scaleInt 2 (trFIv aFull)) with
        | some r => FixedIv.clamp r 0 S
        | none => ⟨0, S⟩
      else ⟨0, S⟩) := by
    dsimp only [rhoBox]
    have hdiv := trFIv_div_of_ordered (a := NativeKernel.VoronoiK2.FixedIv.neg bFull)
      (b := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 aFull) (nk_ordered_neg hbFull_ord)
    rw [trFIv_neg, trFIv_scaleInt] at hdiv
    rw [trFIv_hi aFull]
    by_cases ha : aFull.hi < 0
    · simp only [ha, ↓reduceIte]
      cases hd : NativeKernel.VoronoiK2.FixedIv.div (NativeKernel.VoronoiK2.FixedIv.neg bFull)
          (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 aFull) with
      | none => rw [hd] at hdiv; dsimp only [Option.map] at hdiv; rw [← hdiv]; rfl
      | some r => rw [hd] at hdiv; dsimp only [Option.map] at hdiv; rw [← hdiv]; dsimp only; rw [trFIv_clamp, nk_S_eq]
    · simp only [ha, ↓reduceIte]; rfl
  let rho2Box := NativeKernel.VoronoiK2.FixedIv.sq rhoBox
  let gxi := NativeKernel.VoronoiK2.FixedIv.add p.dp0
    (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul rho2Box daX)
      (NativeKernel.VoronoiK2.FixedIv.mul rhoBox dbX))
  let gyi := NativeKernel.VoronoiK2.FixedIv.add p.dp1
    (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul rho2Box daY)
      (NativeKernel.VoronoiK2.FixedIv.mul rhoBox dbY))
  let gi01 := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sub p.dp0 p.dp1)
    (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul rho2Box (NativeKernel.VoronoiK2.FixedIv.sub da0 da1))
      (NativeKernel.VoronoiK2.FixedIv.mul rhoBox (NativeKernel.VoronoiK2.FixedIv.sub db0 db1)))
  have hgxi : trFIv gxi = FixedIv.add (trFIv p.dp0) (FixedIv.add
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (trFIv rhoBox))
        (FixedIv.sub (FixedIv.add (trFIv c2_0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l0) (trFIv s2_0)))
          (FixedIv.add (trFIv c2_2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l2) (trFIv s2_2)))))
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv rhoBox)
        (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m0) (trFIv c1_0))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv c1_2))))) := by
    simp only [gxi, rho2Box, daX, dbX, da0, da2, db0, db2, trFIv_add, trFIv_sub, trFIv_mul, trFIv_sq]
  have hgyi : trFIv gyi = FixedIv.add (trFIv p.dp1) (FixedIv.add
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (trFIv rhoBox))
        (FixedIv.sub (FixedIv.add (trFIv c2_1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l1) (trFIv s2_1)))
          (FixedIv.add (trFIv c2_2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l2) (trFIv s2_2)))))
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv rhoBox)
        (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m1) (trFIv c1_1))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv c1_2))))) := by
    simp only [gyi, rho2Box, daY, dbY, da1, da2, db1, db2, trFIv_add, trFIv_sub, trFIv_mul, trFIv_sq]
  have hgi01 : trFIv gi01 = FixedIv.add (FixedIv.sub (trFIv p.dp0) (trFIv p.dp1)) (FixedIv.add
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (trFIv rhoBox))
        (FixedIv.sub (FixedIv.add (trFIv c2_0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l0) (trFIv s2_0)))
          (FixedIv.add (trFIv c2_1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l1) (trFIv s2_1)))))
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv rhoBox)
        (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m0) (trFIv c1_0))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m1) (trFIv c1_1))))) := by
    simp only [gi01, rho2Box, da0, da1, db0, db1, trFIv_add, trFIv_sub, trFIv_mul, trFIv_sq]
  let axi := NativeKernel.VoronoiK2.mvtAnchor b.x gxi
  let ayi := NativeKernel.VoronoiK2.mvtAnchor b.y gyi
  let rxi := NativeKernel.VoronoiK2.mvtRem b.x gxi axi
  let ryi := NativeKernel.VoronoiK2.mvtRem b.y gyi ayi
  have haxi : axi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv b.x) (trFIv gxi) := nk_mvtAnchor_eq _ _
  have hayi : ayi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv b.y) (trFIv gyi) := nk_mvtAnchor_eq _ _
  have hrxi : rxi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem (trFIv b.x) (trFIv gxi) axi := nk_mvtRem_eq _ _ _
  have hryi : ryi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem (trFIv b.y) (trFIv gyi) ayi := nk_mvtRem_eq _ _ _
  refine trStepRes_ite trBox2 (by
    have hr_c : ((b.x.lo == 0 && NativeKernel.VoronoiK2.piHi ≤ b.y.hi && p.dp1.lo == 0 && p.dp1.hi == 0) &&
          gi01.hi ≤ 0 && 0 ≤ gyi.lo ||
          (NativeKernel.VoronoiK2.piHi ≤ b.x.hi && b.y.lo == 0 && p.dp0.lo == 0 && p.dp0.hi == 0) &&
          0 ≤ gi01.lo && 0 ≤ gxi.lo ||
          rxi == 0 && ryi == 0 && (axi == 0 && ayi == 0 ||
            axi == 0 && NativeKernel.VoronoiK2.piHi ≤ ayi && p.dp1.lo == 0 && p.dp1.hi == 0 ||
            NativeKernel.VoronoiK2.piHi ≤ axi && ayi == 0 && p.dp0.lo == 0 && p.dp0.hi == 0)) =
        (((trBox2 b).x.lo == 0 && piHi ≤ (trBox2 b).y.hi && (trFFI p).dp1.lo == 0 && (trFFI p).dp1.hi == 0) &&
          (trFIv gi01).hi ≤ 0 && 0 ≤ (trFIv gyi).lo ||
          (piHi ≤ (trBox2 b).x.hi && (trBox2 b).y.lo == 0 && (trFFI p).dp0.lo == 0 && (trFFI p).dp0.hi == 0) &&
          0 ≤ (trFIv gi01).lo && 0 ≤ (trFIv gxi).lo ||
          rxi == 0 && ryi == 0 && (axi == 0 && ayi == 0 ||
            axi == 0 && piHi ≤ ayi && (trFFI p).dp1.lo == 0 && (trFFI p).dp1.hi == 0 ||
            piHi ≤ axi && ayi == 0 && (trFFI p).dp0.lo == 0 && (trFFI p).dp0.hi == 0)) := by
      rfl
    have hci_rhs := hr_c
    exact Iff.of_eq (congrArg (· = true) (hci_rhs.trans (by rw [hrxi, hryi, haxi, hayi, hgxi, hgyi, hgi01, hrhoBox, htr_af, htr_bf]; rfl))))
    (fun _ => rfl) fun _ => ?_
  have hpi := trFIv_evalFacePtCAB p axi ayi
  have hoi := nk_evalFacePtCAB_ord hp axi ayi
  have hqm_i := nk_quadMax01UpperIv_eq (aIv := (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1) hoi.2.2
  rw [hpi.2.1, hpi.2.2] at hqm_i
  have hmvt_i : ((NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).1.hi +
      NativeKernel.VoronoiK2.quadMax01UpperIv (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1
        (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2 + rxi + ryi) =
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) axi ayi).1.hi +
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadMax01UpperIvFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) axi ayi).2.1
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) axi ayi).2.2 + rxi + ryi) := by
    rw [← trFIv_hi, hpi.1, hqm_i]
  refine trStepRes_ite trBox2 (by
    exact Iff.of_eq ((congrArg (· ≤ boundRaw) hmvt_i).trans
      (by rw [hrxi, hryi, haxi, hayi, hgxi, hgyi, hrhoBox, htr_af, htr_bf]; rfl)))
    (fun _ => rfl) fun _ => ?_
  have hdiv_i := trFIv_div_of_ordered
    (a := NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2)
    (b := NativeKernel.VoronoiK2.FixedIv.scaleInt 4 (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1)
    (nk_ordered_sq hoi.2.2)
  rw [trFIv_sq, trFIv_scaleInt, hpi.2.1, hpi.2.2] at hdiv_i
  have href :
      (let pt := NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi
       let feasInt := 0 ≤ axi && 0 ≤ ayi && axi + ayi ≤ NativeKernel.VoronoiK2.piLo &&
         (!p.ordered || (axi ≤ ayi && axi + 2 * ayi ≤ NativeKernel.VoronoiK2.piLo)) &&
         pt.2.1.hi < 0 && 0 ≤ pt.2.2.lo &&
         (NativeKernel.VoronoiK2.FixedIv.add pt.2.2 (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 pt.2.1)).hi ≤ 0
       if feasInt then
         match NativeKernel.VoronoiK2.FixedIv.div (NativeKernel.VoronoiK2.FixedIv.sq pt.2.2)
             (NativeKernel.VoronoiK2.FixedIv.scaleInt 4 pt.2.1) with
         | some qt => boundRaw < (NativeKernel.VoronoiK2.FixedIv.sub pt.1 qt).lo
         | none => false
       else false) =
      (let pt' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) axi ayi
       let feasInt := 0 ≤ axi && 0 ≤ ayi && axi + ayi ≤ piLo &&
         (!p.ordered || (axi ≤ ayi && axi + 2 * ayi ≤ piLo)) &&
         pt'.2.1.hi < 0 && 0 ≤ pt'.2.2.lo &&
         (FixedIv.add pt'.2.2 (FixedIv.scaleInt 2 pt'.2.1)).hi ≤ 0
       if feasInt then
         match FixedIv.div (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast pt'.2.2) (FixedIv.scaleInt 4 pt'.2.1) with
         | some qt => boundRaw < (FixedIv.sub pt'.1 qt).lo
         | none => false
       else false) := by
    dsimp only
    have ha_hi : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) axi ayi).2.1.hi =
        (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1.hi := congrArg FixedIv.hi hpi.2.1.symm
    have hb_lo : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) axi ayi).2.2.lo =
        (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2.lo := congrArg FixedIv.lo hpi.2.2.symm
    have hba_hi : (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) axi ayi).2.2
        (FixedIv.scaleInt 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalFacePtCAB (trFFI p) axi ayi).2.1)).hi =
        (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2
          (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1)).hi := by
      rw [← hpi.2.1, ← hpi.2.2, ← trFIv_scaleInt, ← trFIv_add, trFIv_hi]
    rw [ha_hi, hb_lo, hba_hi]
    by_cases hf : (0 ≤ axi && 0 ≤ ayi && axi + ayi ≤ NativeKernel.VoronoiK2.piLo &&
        (!p.ordered || (axi ≤ ayi && axi + 2 * ayi ≤ NativeKernel.VoronoiK2.piLo)) &&
        (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1.hi < 0 &&
        0 ≤ (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2.lo &&
        (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2
          (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1)).hi ≤ 0) = true
    · have hf' : (0 ≤ axi && 0 ≤ ayi && axi + ayi ≤ piLo &&
          (!p.ordered || (axi ≤ ayi && axi + 2 * ayi ≤ piLo)) &&
          (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1.hi < 0 &&
          0 ≤ (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2.lo &&
          (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2
            (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1)).hi ≤ 0) = true := hf
      simp only [hf, hf', ↓reduceIte]
      cases hd : NativeKernel.VoronoiK2.FixedIv.div
          (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2)
          (NativeKernel.VoronoiK2.FixedIv.scaleInt 4 (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1) with
      | none => rw [hd] at hdiv_i; dsimp only [Option.map] at hdiv_i; rw [← hdiv_i]
      | some qt =>
        rw [hd] at hdiv_i; dsimp only [Option.map] at hdiv_i; rw [← hdiv_i]; dsimp only
        rw [← hpi.1, ← trFIv_sub, trFIv_lo]
    · have hf' : (0 ≤ axi && 0 ≤ ayi && axi + ayi ≤ piLo &&
          (!p.ordered || (axi ≤ ayi && axi + 2 * ayi ≤ piLo)) &&
          (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1.hi < 0 &&
          0 ≤ (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2.lo &&
          (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.2
            (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.evalFacePtCAB p axi ayi).2.1)).hi ≤ 0) = false :=
        Bool.eq_false_iff.mpr hf
      simp only [Bool.eq_false_iff.mpr hf, hf', Bool.false_eq_true, ↓reduceIte]
  refine trStepRes_ite trBox2 (by
    exact Iff.of_eq (congrArg (· = true) (href.trans
      (by rw [haxi, hayi, hgxi, hgyi, hrhoBox, htr_af, htr_bf]; rfl))))
    (fun _ => rfl) fun _ => by
      have hax : (FixedIv.add (trFIv p.dp0) (FixedIv.add
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (trFIv rhoBox))
            (FixedIv.sub (FixedIv.add (trFIv c2_0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l0) (trFIv s2_0)))
              (FixedIv.add (trFIv c2_2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l2) (trFIv s2_2)))))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv rhoBox)
            (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m0) (trFIv c1_0))
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv c1_2)))))).absMax = gxi.absMax := by
        rw [← hgxi, trFIv_absMax]
      have hay : (FixedIv.add (trFIv p.dp1) (FixedIv.add
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (trFIv rhoBox))
            (FixedIv.sub (FixedIv.add (trFIv c2_1) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l1) (trFIv s2_1)))
              (FixedIv.add (trFIv c2_2) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.l2) (trFIv s2_2)))))
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv rhoBox)
            (FixedIv.sub (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m1) (trFIv c1_1))
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv p.m2) (trFIv c1_2)))))).absMax = gyi.absMax := by
        rw [← hgyi, trFIv_absMax]
      have hscx : (b.x.hi - b.x.lo) * (gxi.absMax + NativeKernel.VoronoiK2.S) =
          ((trFIv b.x).hi - (trFIv b.x).lo) * ((trFIv gxi).absMax + S) := by
        rw [trFIv_hi, trFIv_lo, trFIv_absMax, nk_S_eq]
      have hscy : (b.y.hi - b.y.lo) * (gyi.absMax + NativeKernel.VoronoiK2.S) =
          ((trFIv b.y).hi - (trFIv b.y).lo) * ((trFIv gyi).absMax + S) := by
        rw [trFIv_hi, trFIv_lo, trFIv_absMax, nk_S_eq]
      have hg1 := hscx.trans (by rw [hgxi, hrhoBox, htr_af, htr_bf])
      have hg2 := hscy.trans (by rw [hgyi, hrhoBox, htr_af, htr_bf])
      dsimp only [trStepRes, trBox2]
      congr 1
      have hc := congrArg₂ (· ≥ ·) hg1 hg2
      exact if_congr (Iff.of_eq hc) rfl rfl

theorem trStepRes_pair4_eq {α β : Type} (f : α → β)
    {q1 q2 : Int × Int × Int × Int}
    {g1 : Int → Int → Int → Int → NativeKernel.VoronoiK2.StepRes α}
    {g2 : Int → Int → Int → Int → DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes β}
    (hq : q1 = q2)
    (h : ∀ a b c d, q1 = (a, b, c, d) → trStepRes f (g1 a b c d) = g2 a b c d) :
    trStepRes f
      (Prod.casesOn q1 fun a p =>
        Prod.casesOn p fun b p =>
          @Prod.casesOn Int Int (fun x => (fun _ : Int × Int × Int × Int => NativeKernel.VoronoiK2.StepRes α) (a, b, x)) p fun c d =>
            g1 a b c d) =
      Prod.casesOn q2 fun a p =>
        Prod.casesOn p fun b p =>
          @Prod.casesOn Int Int (fun x => (fun _ : Int × Int × Int × Int => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes β) (a, b, x)) p fun c d =>
            g2 a b c d := by
  rcases q1 with ⟨a, b, c, d⟩; subst hq; exact h a b c d rfl

theorem trFIv_faceStepBox_else (p : NativeKernel.VoronoiK2.FaceIv) (hp : FaceIvOrd p)
    (boundRaw : Int) (b' : NativeKernel.VoronoiK2.Box2) (bR' : Box2) (hb' : trBox2 b' = bR')
    (t2Full : NativeKernel.VoronoiK2.FixedIv) (t2Full' : FixedIv)
    (ht2f : trFIv t2Full = t2Full') (ht2f_o : t2Full.lo ≤ t2Full.hi)
    (s0 s1 s2 s0sq s1sq s2sq area2 cIv aIv bIv c10 c11 : NativeKernel.VoronoiK2.FixedIv)
    (s0' s1' s2' s0sq' s1sq' s2sq' area2' cIv' aIv' bIv' c10' c11' : FixedIv)
    (ecIv : trFIv cIv = cIv') (eaIv : trFIv aIv = aIv') (ebIv : trFIv bIv = bIv') (hbO : bIv.lo ≤ bIv.hi)
    (es0 : trFIv s0 = s0') (es1 : trFIv s1 = s1') (es2 : trFIv s2 = s2')
    (es0sq : trFIv s0sq = s0sq') (es1sq : trFIv s1sq = s1sq') (es2sq : trFIv s2sq = s2sq')
    (earea2 : trFIv area2 = area2') (ec10 : trFIv c10 = c10') (ec11 : trFIv c11 = c11')
    (os0 : s0.lo ≤ s0.hi) (os1 : s1.lo ≤ s1.hi) (os2 : s2.lo ≤ s2.hi) :
    trStepRes trBox2
      (if cIv.hi + NativeKernel.VoronoiK2.quadMax01UpperIv aIv bIv ≤ boundRaw then .ok
       else
         NativeKernel.VoronoiK2.faceStepWithTrig p boundRaw b' s0 s1 s2 s0sq s1sq s2sq area2
           t2Full.sinCosIvFast.1 (NativeKernel.VoronoiK2.FixedIv.sq t2Full.sinCosIvFast.1)
           (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul s0 s1) t2Full.sinCosIvFast.1))
           (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.x)).2
           (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.x)).1 c10
           (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.y)).2
           (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.y)).1 c11
           (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 t2Full)).2
           (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 t2Full)).1
           t2Full.sinCosIvFast.2) =
    (if cIv'.hi + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadMax01UpperIvFast aIv' bIv' ≤ boundRaw then .ok
     else
       DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceStepWithTrig (trFFI p) boundRaw bR' s0' s1' s2' s0sq' s1sq' s2sq' area2'
         (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast t2Full').1
         (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast t2Full').1)
         (FixedIv.scaleInt 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast s0' s1') (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast t2Full').1))
         (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 bR'.x)).2
         (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 bR'.x)).1 c10'
         (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 bR'.y)).2
         (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 bR'.y)).1 c11'
         (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 t2Full')).2
         (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 t2Full')).1
         (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast t2Full').2) := by
  subst hb' ht2f ecIv eaIv ebIv es0 es1 es2 es0sq es1sq es2sq earea2 ec10 ec11
  refine trStepRes_ite trBox2
    (Iff.of_eq (congrArg (· ≤ boundRaw) (congrArg₂ (· + ·) rfl (nk_quadMax01UpperIv_eq hbO))))
    (fun _ => rfl) fun _ => ?_
  have hf_o := (nk_ordered_sinCosIvFast ht2f_o).1
  have h := trFIv_faceStepWithTrig_aux p hp boundRaw b'
    s0 s1 s2 s0sq s1sq s2sq area2
    t2Full.sinCosIvFast.1 t2Full.sinCosIvFast.1.sq
    (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 ((s0.mul s1).mul t2Full.sinCosIvFast.1))
    (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.x).sinCosIvFast.2
    (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.x).sinCosIvFast.1 c10
    (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.y).sinCosIvFast.2
    (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.y).sinCosIvFast.1 c11
    (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 t2Full).sinCosIvFast.2
    (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 t2Full).sinCosIvFast.1
    t2Full.sinCosIvFast.2 os0 os1 os2 hf_o
  have hs2f1 := trFIv_sinCosIvFast_fst t2Full
  have hs2f2 := trFIv_sinCosIvFast_snd t2Full
  have h20_1 : trFIv (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.x).sinCosIvFast.1 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 (trFIv b'.x))).1 := by
    rw [trFIv_sinCosIvFast_fst, trFIv_scaleInt]
  have h20_2 : trFIv (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.x).sinCosIvFast.2 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 (trFIv b'.x))).2 := by
    rw [trFIv_sinCosIvFast_snd, trFIv_scaleInt]
  have h21_1 : trFIv (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.y).sinCosIvFast.1 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 (trFIv b'.y))).1 := by
    rw [trFIv_sinCosIvFast_fst, trFIv_scaleInt]
  have h21_2 : trFIv (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.y).sinCosIvFast.2 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 (trFIv b'.y))).2 := by
    rw [trFIv_sinCosIvFast_snd, trFIv_scaleInt]
  have h22_1 : trFIv (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 t2Full).sinCosIvFast.1 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 (trFIv t2Full))).1 := by
    rw [trFIv_sinCosIvFast_fst, trFIv_scaleInt]
  have h22_2 : trFIv (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 t2Full).sinCosIvFast.2 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 (trFIv t2Full))).2 := by
    rw [trFIv_sinCosIvFast_snd, trFIv_scaleInt]
  rwa [trFIv_sq, trFIv_scaleInt, trFIv_mul, trFIv_mul, hs2f1, hs2f2, h20_1, h20_2, h21_1, h21_2, h22_1, h22_2] at h

def nkMidBody (p : NativeKernel.VoronoiK2.FaceIv) (boundRaw : Int)
    (b' : NativeKernel.VoronoiK2.Box2) (t2Full : NativeKernel.VoronoiK2.FixedIv)
    (s0 s1 s2 s0sq s1sq s2sq area2 cIv aIv bIv c10 c11 : NativeKernel.VoronoiK2.FixedIv) :
    NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Box2 :=
  if cIv.hi + NativeKernel.VoronoiK2.quadMax01UpperIv aIv bIv ≤ boundRaw then .ok
  else
    NativeKernel.VoronoiK2.faceStepWithTrig p boundRaw b' s0 s1 s2 s0sq s1sq s2sq area2
      t2Full.sinCosIvFast.1 (NativeKernel.VoronoiK2.FixedIv.sq t2Full.sinCosIvFast.1)
      (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul s0 s1) t2Full.sinCosIvFast.1))
      (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.x)).2
      (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.x)).1 c10
      (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.y)).2
      (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.y)).1 c11
      (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 t2Full)).2
      (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 t2Full)).1
      t2Full.sinCosIvFast.2

def fkMidBody (p : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FastFaceIv) (boundRaw : Int)
    (bR' : Box2) (t2Full' : FixedIv)
    (s0' s1' s2' s0sq' s1sq' s2sq' area2' cIv' aIv' bIv' c10' c11' : FixedIv) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes Box2 :=
  if cIv'.hi + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadMax01UpperIvFast aIv' bIv' ≤ boundRaw then .ok
  else
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceStepWithTrig p boundRaw bR' s0' s1' s2' s0sq' s1sq' s2sq' area2'
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast t2Full').1
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast t2Full').1)
      (FixedIv.scaleInt 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast s0' s1') (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast t2Full').1))
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 bR'.x)).2
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 bR'.x)).1 c10'
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 bR'.y)).2
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 bR'.y)).1 c11'
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 t2Full')).2
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 t2Full')).1
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast t2Full').2

theorem trFIv_faceStepBox_mid_fold (p : NativeKernel.VoronoiK2.FaceIv) (hp : FaceIvOrd p)
    (boundRaw : Int) (b' : NativeKernel.VoronoiK2.Box2)
    (hbx_o : b'.x.lo ≤ b'.x.hi) (hby_o : b'.y.lo ≤ b'.y.hi)
    (t2Full : NativeKernel.VoronoiK2.FixedIv) (t2Full' : FixedIv)
    (t2Iv : NativeKernel.VoronoiK2.FixedIv) (t2Iv' : FixedIv)
    (ht2f : trFIv t2Full = t2Full') (ht2f_o : t2Full.lo ≤ t2Full.hi)
    (ht2Iv : trFIv t2Iv = t2Iv') (ht2Iv_o : t2Iv.lo ≤ t2Iv.hi) :
    trStepRes trBox2
      (let (s0Raw, c1_0) := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast b'.x
       let (s1Raw, c1_1) := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast b'.y
       let s0 := NativeKernel.VoronoiK2.FixedIv.clampNonneg s0Raw
       let s1 := NativeKernel.VoronoiK2.FixedIv.clampNonneg s1Raw
       let s2 := NativeKernel.VoronoiK2.FixedIv.clampNonneg (NativeKernel.VoronoiK2.FixedIv.sin t2Iv)
       let s0sq := NativeKernel.VoronoiK2.FixedIv.sq s0
       let s1sq := NativeKernel.VoronoiK2.FixedIv.sq s1
       let s2sq := NativeKernel.VoronoiK2.FixedIv.sq s2
       let area2 := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul s0 s1) s2)
       let cIv := NativeKernel.VoronoiK2.FixedIv.add p.p2Pi (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul p.dp0 b'.x) (NativeKernel.VoronoiK2.FixedIv.mul p.dp1 b'.y))
       let aIv := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add area2 (NativeKernel.VoronoiK2.FixedIv.mul p.l0 s0sq)) (NativeKernel.VoronoiK2.FixedIv.mul p.l1 s1sq)) (NativeKernel.VoronoiK2.FixedIv.mul p.l2 s2sq)
       let bIv0 := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul p.m0 s0) (NativeKernel.VoronoiK2.FixedIv.mul p.m1 s1)) (NativeKernel.VoronoiK2.FixedIv.mul p.m2 s2)
       let bF2 := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m0 (NativeKernel.VoronoiK2.FixedIv.mul p.m2 c1_1)) s0) (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m1 (NativeKernel.VoronoiK2.FixedIv.mul p.m2 c1_0)) s1)
       let bIv := NativeKernel.VoronoiK2.FixedIv.inter bIv0 bF2
       nkMidBody p boundRaw b' t2Full s0 s1 s2 s0sq s1sq s2sq area2 cIv aIv bIv c1_0 c1_1) =
    (let (s0Raw, c1_0) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (trFIv b'.x)
     let (s1Raw, c1_1) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (trFIv b'.y)
     let s0 := FixedIv.clampNonneg s0Raw
     let s1 := FixedIv.clampNonneg s1Raw
     let s2 := FixedIv.clampNonneg (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast t2Iv')
     let s0sq := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast s0
     let s1sq := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast s1
     let s2sq := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast s2
     let area2 := FixedIv.scaleInt 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast s0 s1) s2)
     let cIv := FixedIv.add (trFFI p).p2Pi (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).dp0 (trFIv b'.x)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).dp1 (trFIv b'.y)))
     let aIv := FixedIv.add (FixedIv.add (FixedIv.add area2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l0 s0sq)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l1 s1sq)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l2 s2sq)
     let bIv0 := FixedIv.add (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m0 s0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m1 s1)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 s2)
     let bF2 := FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFFI p).m0 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 c1_1)) s0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFFI p).m1 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 c1_0)) s1)
     let bIv := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast bIv0 bF2
     fkMidBody (trFFI p) boundRaw (trBox2 b') t2Full' s0 s1 s2 s0sq s1sq s2sq area2 cIv aIv bIv c1_0 c1_1) := by
  subst ht2f ht2Iv
  have hs2r_o : (NativeKernel.VoronoiK2.FixedIv.sin t2Iv).lo ≤ (NativeKernel.VoronoiK2.FixedIv.sin t2Iv).hi :=
    nk_ordered_sin ht2Iv_o
  have hs0_pair := trFIv_sinCosIvFast b'.x
  have hs1_pair := trFIv_sinCosIvFast b'.y
  have h0_o := nk_ordered_sinCosIvFast hbx_o
  have h1_o := nk_ordered_sinCosIvFast hby_o
  rcases h0 : b'.x.sinCosIvFast with ⟨s0r, c10⟩
  rcases h1 : b'.y.sinCosIvFast with ⟨s1r, c11⟩
  rw [h0] at hs0_pair h0_o; rw [h1] at hs1_pair h1_o
  rw [hs0_pair.symm, hs1_pair.symm]
  dsimp (config := { zeta := false }) only
  let s0 := NativeKernel.VoronoiK2.FixedIv.clampNonneg s0r
  let s1 := NativeKernel.VoronoiK2.FixedIv.clampNonneg s1r
  let s2 := NativeKernel.VoronoiK2.FixedIv.clampNonneg (NativeKernel.VoronoiK2.FixedIv.sin t2Iv)
  let s0sq := NativeKernel.VoronoiK2.FixedIv.sq s0
  let s1sq := NativeKernel.VoronoiK2.FixedIv.sq s1
  let s2sq := NativeKernel.VoronoiK2.FixedIv.sq s2
  let area2 := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul s0 s1) s2)
  let cIv := NativeKernel.VoronoiK2.FixedIv.add p.p2Pi (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul p.dp0 b'.x) (NativeKernel.VoronoiK2.FixedIv.mul p.dp1 b'.y))
  let aIv := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add area2 (NativeKernel.VoronoiK2.FixedIv.mul p.l0 s0sq)) (NativeKernel.VoronoiK2.FixedIv.mul p.l1 s1sq)) (NativeKernel.VoronoiK2.FixedIv.mul p.l2 s2sq)
  let bIv0 := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul p.m0 s0) (NativeKernel.VoronoiK2.FixedIv.mul p.m1 s1)) (NativeKernel.VoronoiK2.FixedIv.mul p.m2 s2)
  let bF2 := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m0 (NativeKernel.VoronoiK2.FixedIv.mul p.m2 c11)) s0) (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m1 (NativeKernel.VoronoiK2.FixedIv.mul p.m2 c10)) s1)
  let bIv := NativeKernel.VoronoiK2.FixedIv.inter bIv0 bF2
  have os0 : s0.lo ≤ s0.hi := nk_ordered_clampNonneg h0_o.1
  have os1 : s1.lo ≤ s1.hi := nk_ordered_clampNonneg h1_o.1
  have os2 : s2.lo ≤ s2.hi := nk_ordered_clampNonneg hs2r_o
  have hbO : bIv.lo ≤ bIv.hi := nk_ordered_inter
    (nk_ordered_add (nk_ordered_add (nk_ordered_mul hp.m0 os0) (nk_ordered_mul hp.m1 os1)) (nk_ordered_mul hp.m2 os2))
  let s0' := FixedIv.clampNonneg (trFIv s0r)
  let s1' := FixedIv.clampNonneg (trFIv s1r)
  let s2' := FixedIv.clampNonneg (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast (trFIv t2Iv))
  let s0sq' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast s0'
  let s1sq' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast s1'
  let s2sq' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast s2'
  let area2' := FixedIv.scaleInt 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast s0' s1') s2')
  let cIv' := FixedIv.add (trFFI p).p2Pi (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).dp0 (trFIv b'.x)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).dp1 (trFIv b'.y)))
  let aIv' := FixedIv.add (FixedIv.add (FixedIv.add area2' (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l0 s0sq')) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l1 s1sq')) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l2 s2sq')
  let bIv0' := FixedIv.add (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m0 s0') (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m1 s1')) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 s2')
  let bF2' := FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFFI p).m0 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 (trFIv c11))) s0') (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFFI p).m1 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 (trFIv c10))) s1')
  let bIv' := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast bIv0' bF2'
  have es0 : trFIv s0 = s0' := trFIv_clampNonneg s0r
  have es1 : trFIv s1 = s1' := trFIv_clampNonneg s1r
  have es2 : trFIv s2 = s2' := by rw [trFIv_clampNonneg, trFIv_sin]
  have es0sq : trFIv s0sq = s0sq' := by rw [trFIv_sq, es0]
  have es1sq : trFIv s1sq = s1sq' := by rw [trFIv_sq, es1]
  have es2sq : trFIv s2sq = s2sq' := by rw [trFIv_sq, es2]
  have earea2 : trFIv area2 = area2' := by rw [trFIv_scaleInt, trFIv_mul, trFIv_mul, es0, es1, es2]
  have ecIv : trFIv cIv = cIv' := by rw [trFIv_add, trFIv_add, trFIv_mul, trFIv_mul]; rfl
  have eaIv : trFIv aIv = aIv' := by rw [trFIv_add, trFIv_add, trFIv_add, trFIv_mul, trFIv_mul, trFIv_mul, earea2, es0sq, es1sq, es2sq]; rfl
  have ebIv0 : trFIv bIv0 = bIv0' := by rw [trFIv_add, trFIv_add, trFIv_mul, trFIv_mul, trFIv_mul, es0, es1, es2]; rfl
  have ebF2 : trFIv bF2 = bF2' := by rw [trFIv_add, trFIv_mul, trFIv_mul, trFIv_add, trFIv_add, trFIv_mul, trFIv_mul, es0, es1]; rfl
  have ebIv : trFIv bIv = bIv' := by rw [trFIv_inter, ebIv0, ebF2]
  exact trFIv_faceStepBox_else p hp boundRaw b' (trBox2 b') rfl
    t2Full (trFIv t2Full) rfl ht2f_o
    s0 s1 s2 s0sq s1sq s2sq area2 cIv aIv bIv c10 c11
    s0' s1' s2' s0sq' s1sq' s2sq' area2' cIv' aIv' bIv' (trFIv c10) (trFIv c11)
    ecIv eaIv ebIv hbO es0 es1 es2 es0sq es1sq es2sq earea2 rfl rfl os0 os1 os2

theorem trFIv_faceStepBox_let (p : NativeKernel.VoronoiK2.FaceIv) (hp : FaceIvOrd p)
    (boundRaw : Int) (b' : NativeKernel.VoronoiK2.Box2) (bR' : Box2) (hb' : trBox2 b' = bR')
    (hbx_o : b'.x.lo ≤ b'.x.hi) (hby_o : b'.y.lo ≤ b'.y.hi)
    (hx0_nn : 0 ≤ b'.x.lo) (hy0_nn : 0 ≤ b'.y.lo)
    (hxy : b'.x.lo + b'.y.lo ≤ NativeKernel.VoronoiK2.piHi) :
    trStepRes trBox2
      (let t2Full := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.pi (NativeKernel.VoronoiK2.FixedIv.add b'.x b'.y)
       let t2Iv := NativeKernel.VoronoiK2.FixedIv.clamp t2Full 0 NativeKernel.VoronoiK2.piHi
       let (s0Raw, c1_0) := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast b'.x
       let (s1Raw, c1_1) := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast b'.y
       let s0 := NativeKernel.VoronoiK2.FixedIv.clampNonneg s0Raw
       let s1 := NativeKernel.VoronoiK2.FixedIv.clampNonneg s1Raw
       let s2 := NativeKernel.VoronoiK2.FixedIv.clampNonneg (NativeKernel.VoronoiK2.FixedIv.sin t2Iv)
       let s0sq := NativeKernel.VoronoiK2.FixedIv.sq s0
       let s1sq := NativeKernel.VoronoiK2.FixedIv.sq s1
       let s2sq := NativeKernel.VoronoiK2.FixedIv.sq s2
       let area2 := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul s0 s1) s2)
       let cIv := NativeKernel.VoronoiK2.FixedIv.add p.p2Pi (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul p.dp0 b'.x) (NativeKernel.VoronoiK2.FixedIv.mul p.dp1 b'.y))
       let aIv := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add area2 (NativeKernel.VoronoiK2.FixedIv.mul p.l0 s0sq)) (NativeKernel.VoronoiK2.FixedIv.mul p.l1 s1sq)) (NativeKernel.VoronoiK2.FixedIv.mul p.l2 s2sq)
       let bIv0 := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul p.m0 s0) (NativeKernel.VoronoiK2.FixedIv.mul p.m1 s1)) (NativeKernel.VoronoiK2.FixedIv.mul p.m2 s2)
       let bF2 := NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m0 (NativeKernel.VoronoiK2.FixedIv.mul p.m2 c1_1)) s0) (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.add p.m1 (NativeKernel.VoronoiK2.FixedIv.mul p.m2 c1_0)) s1)
       let bIv := NativeKernel.VoronoiK2.FixedIv.inter bIv0 bF2
       if cIv.hi + NativeKernel.VoronoiK2.quadMax01UpperIv aIv bIv ≤ boundRaw then .ok
       else
         let (s2f, c1_2) := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast t2Full
         let (s2_0, c2_0) := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.x)
         let (s2_1, c2_1) := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 b'.y)
         let (s2_2, c2_2) := NativeKernel.VoronoiK2.FixedIv.sinCosIvFast (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 t2Full)
         let s2fsq := NativeKernel.VoronoiK2.FixedIv.sq s2f
         let area2f := NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.mul s0 s1) s2f)
         NativeKernel.VoronoiK2.faceStepWithTrig p boundRaw b' s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
           c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2) =
    (let t2Full := FixedIv.sub FixedIv.pi (FixedIv.add bR'.x bR'.y)
     let t2Iv := FixedIv.clamp t2Full 0 piHi
     let (s0Raw, c1_0) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast bR'.x
     let (s1Raw, c1_1) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast bR'.y
     let s0 := FixedIv.clampNonneg s0Raw
     let s1 := FixedIv.clampNonneg s1Raw
     let s2 := FixedIv.clampNonneg (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast t2Iv)
     let s0sq := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast s0
     let s1sq := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast s1
     let s2sq := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast s2
     let area2 := FixedIv.scaleInt 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast s0 s1) s2)
     let cIv := FixedIv.add (trFFI p).p2Pi (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).dp0 bR'.x) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).dp1 bR'.y))
     let aIv := FixedIv.add (FixedIv.add (FixedIv.add area2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l0 s0sq)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l1 s1sq)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l2 s2sq)
     let bIv0 := FixedIv.add (FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m0 s0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m1 s1)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 s2)
     let bF2 := FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFFI p).m0 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 c1_1)) s0) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.add (trFFI p).m1 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 c1_0)) s1)
     let bIv := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast bIv0 bF2
     if cIv.hi + DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadMax01UpperIvFast aIv bIv ≤ boundRaw then .ok
     else
       let (s2f, c1_2) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast t2Full
       let (s2_0, c2_0) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 bR'.x)
       let (s2_1, c2_1) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 bR'.y)
       let (s2_2, c2_2) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (FixedIv.scaleInt 2 t2Full)
       let s2fsq := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast s2f
       let area2f := FixedIv.scaleInt 2 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast s0 s1) s2f)
       DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceStepWithTrig (trFFI p) boundRaw bR' s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
         c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2) := by
  subst hb'
  have hpi : NativeKernel.VoronoiK2.FixedIv.pi.lo ≤ NativeKernel.VoronoiK2.FixedIv.pi.hi := by decide
  have hpi_hi : NativeKernel.VoronoiK2.FixedIv.pi.hi = NativeKernel.VoronoiK2.piHi := by decide
  have hpi_lo : NativeKernel.VoronoiK2.FixedIv.pi.lo ≤ NativeKernel.VoronoiK2.piHi := by decide
  let t2Full := NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.pi (NativeKernel.VoronoiK2.FixedIv.add b'.x b'.y)
  let t2Iv := NativeKernel.VoronoiK2.FixedIv.clamp t2Full 0 NativeKernel.VoronoiK2.piHi
  have ht2f_o : t2Full.lo ≤ t2Full.hi := nk_ordered_sub hpi (nk_ordered_add hbx_o hby_o)
  have ht2f : trFIv t2Full = FixedIv.sub FixedIv.pi (FixedIv.add (trFIv b'.x) (trFIv b'.y)) := by
    rw [trFIv_sub, trFIv_add, trFIv_pi]
  have ht2Iv_o : t2Iv.lo ≤ t2Iv.hi :=
    nk_ordered_clamp ht2f_o
      (by dsimp only [t2Full, NativeKernel.VoronoiK2.FixedIv.sub, NativeKernel.VoronoiK2.FixedIv.add]; omega)
      (by dsimp only [t2Full, NativeKernel.VoronoiK2.FixedIv.sub, NativeKernel.VoronoiK2.FixedIv.add]; omega)
      (by decide : (0 : Int) ≤ NativeKernel.VoronoiK2.piHi)
  have ht2Iv : trFIv t2Iv = FixedIv.clamp (FixedIv.sub FixedIv.pi (FixedIv.add (trFIv b'.x) (trFIv b'.y))) 0 piHi := by
    rw [trFIv_clamp, ht2f, nk_piHi_eq]
  dsimp (config := { zeta := false }) only [trBox2]
  rw [← nkMidBody.eq_def, ← fkMidBody.eq_def]
  exact trFIv_faceStepBox_mid_fold p hp boundRaw b' hbx_o hby_o t2Full
    (FixedIv.sub FixedIv.pi (FixedIv.add (trFIv b'.x) (trFIv b'.y))) t2Iv
    (FixedIv.clamp (FixedIv.sub FixedIv.pi (FixedIv.add (trFIv b'.x) (trFIv b'.y))) 0 piHi)
    ht2f ht2f_o ht2Iv ht2Iv_o

theorem trFIv_faceStepBox (p : NativeKernel.VoronoiK2.FaceIv) (hp : FaceIvOrd p)
    (boundRaw : Int) (b : NativeKernel.VoronoiK2.Box2) :
    trStepRes trBox2 (NativeKernel.VoronoiK2.faceStepBox p boundRaw b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceStepBox (trFFI p) boundRaw (trBox2 b) := by
  have hpiE : NativeKernel.VoronoiK2.piHi = piHi := nk_piHi_eq
  have hcdE : ∀ a d : Int, NativeKernel.VoronoiK2.cdivPos a d = cdivPos a d :=
    fun a d => by rw [nk_cdivPos_eq]
  rw [NativeKernel.VoronoiK2.faceStepBox.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceStepBox.eq_def]
  refine trStepRes_ite trBox2 Iff.rfl (fun _ => rfl) fun h1 => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
  refine trStepRes_ite trBox2 (by dsimp only [trBox2, trFIv]; rw [hpiE]; exact Iff.rfl) (fun _ => rfl) fun h2 => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h2
  refine trStepRes_ite trBox2 (by dsimp only [trFFI, trBox2, trFIv]; rw [hpiE]; exact Iff.rfl) (fun _ => rfl) fun h3 => ?_
  rcases hq : (if p.ordered = true then
      have y0a := max (max 0 b.y.lo) (max 0 b.x.lo)
      have x1a := min (min b.x.hi (NativeKernel.VoronoiK2.piHi - max 0 b.y.lo))
        (min (min b.y.hi (NativeKernel.VoronoiK2.piHi - max 0 b.x.lo)) (NativeKernel.VoronoiK2.piHi - 2 * y0a))
      have y1a := min (min b.y.hi (NativeKernel.VoronoiK2.piHi - max 0 b.x.lo))
        (NativeKernel.VoronoiK2.cdivPos (NativeKernel.VoronoiK2.piHi - max 0 b.x.lo) 2)
      (max 0 b.x.lo, x1a, y0a, y1a)
    else
      (max 0 b.x.lo, min b.x.hi (NativeKernel.VoronoiK2.piHi - max 0 b.y.lo), max 0 b.y.lo,
        min b.y.hi (NativeKernel.VoronoiK2.piHi - max 0 b.x.lo))) with ⟨x0'', x1'', y0'', y1''⟩
  have hqR :
      (if (trFFI p).ordered = true then
        have y0a := max (max 0 (trBox2 b).y.lo) (max 0 (trBox2 b).x.lo)
        have x1a := min (min (trBox2 b).x.hi (piHi - max 0 (trBox2 b).y.lo))
          (min (min (trBox2 b).y.hi (piHi - max 0 (trBox2 b).x.lo)) (piHi - 2 * y0a))
        have y1a := min (min (trBox2 b).y.hi (piHi - max 0 (trBox2 b).x.lo))
          (cdivPos (piHi - max 0 (trBox2 b).x.lo) 2)
        (max 0 (trBox2 b).x.lo, x1a, y0a, y1a)
      else
        (max 0 (trBox2 b).x.lo, min (trBox2 b).x.hi (piHi - max 0 (trBox2 b).y.lo), max 0 (trBox2 b).y.lo,
          min (trBox2 b).y.hi (piHi - max 0 (trBox2 b).x.lo))) = (x0'', x1'', y0'', y1'') := by
    dsimp only [trFFI, trBox2, trFIv]
    rw [← hpiE, ← hcdE]
    exact hq
  conv_rhs => arg 2; rw [hqR]
  have hxy_ok : 0 ≤ x0'' ∧ 0 ≤ y0'' ∧ x0'' + y0'' ≤ NativeKernel.VoronoiK2.piHi := by
    by_cases ho : p.ordered = true
    · simp only [ho, ↓reduceIte, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl, rfl, rfl⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_lt, ho, true_and] at h3
      exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_left _ _), by omega⟩
    · simp only [Bool.eq_false_iff.mpr ho, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨le_max_left _ _, le_max_left _ _, by omega⟩
  clear h1 h2 h3 hq
  refine trStepRes_ite trBox2 Iff.rfl (fun _ => rfl) fun h4 => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h4
  exact trFIv_faceStepBox_let p hp boundRaw ⟨⟨x0'', x1''⟩, ⟨y0'', y1''⟩⟩ ⟨⟨x0'', x1''⟩, ⟨y0'', y1''⟩⟩
    rfl h4.1 h4.2 hxy_ok.1 hxy_ok.2.1 hxy_ok.2.2

theorem trFIv_faceCoarseSweep_step (p : NativeKernel.VoronoiK2.FaceIv) (hp : FaceIvOrd p)
    (boundRaw : Int) (maxDepth maxBoxes : Nat)
    (c : NativeKernel.VoronoiK2.FaceCell) (c' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FaceCell) (hc : trFaceCell c = c')
    (hs0 : c.s0.lo ≤ c.s0.hi) (hs1 : c.s1.lo ≤ c.s1.hi)
    (hs2 : c.s2.lo ≤ c.s2.hi) (hs2f : c.s2f.lo ≤ c.s2f.hi)
    (k1 k2 : Bool) (hk : k1 = k2) :
    (if (p.ordered && (decide (c.box.y.hi < c.box.x.lo) ||
          decide (NativeKernel.VoronoiK2.piHi < c.box.x.lo + 2 * c.box.y.lo))) = true then k1
     else if (p.p2Pi.add ((p.dp0.mul c.box.x).add (p.dp1.mul c.box.y))).hi +
          NativeKernel.VoronoiK2.quadMax01UpperIv
            (((c.area2.add (p.l0.mul c.s0sq)).add (p.l1.mul c.s1sq)).add (p.l2.mul c.s2sq))
            (((p.m0.mul c.s0).add (p.m1.mul c.s1)).add (p.m2.mul c.s2)) ≤ boundRaw then k1
     else match NativeKernel.VoronoiK2.faceStepWithTrig p boundRaw c.box
          c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
          c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 with
       | .ok => k1
       | .refute => false
       | .split ax b' =>
         if NativeKernel.VoronoiK2.worklist2Aux (NativeKernel.VoronoiK2.faceStepBox p boundRaw) maxBoxes
           [(maxDepth, (if ax == 0 then (({ x := b'.x.split.1, y := b'.y } : NativeKernel.VoronoiK2.Box2), ({ x := b'.x.split.2, y := b'.y } : NativeKernel.VoronoiK2.Box2))
                        else (({ x := b'.x, y := b'.y.split.1 } : NativeKernel.VoronoiK2.Box2), ({ x := b'.x, y := b'.y.split.2 } : NativeKernel.VoronoiK2.Box2))).1),
            (maxDepth, (if ax == 0 then (({ x := b'.x.split.1, y := b'.y } : NativeKernel.VoronoiK2.Box2), ({ x := b'.x.split.2, y := b'.y } : NativeKernel.VoronoiK2.Box2))
                        else (({ x := b'.x, y := b'.y.split.1 } : NativeKernel.VoronoiK2.Box2), ({ x := b'.x, y := b'.y.split.2 } : NativeKernel.VoronoiK2.Box2))).2)] = true
         then k1 else false) =
    (if ((trFFI p).ordered && (decide (c'.box.y.hi < c'.box.x.lo) ||
          decide (piHi < c'.box.x.lo + 2 * c'.box.y.lo))) = true then k2
     else if ((trFFI p).p2Pi.add ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).dp0 c'.box.x).add
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).dp1 c'.box.y))).hi +
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadMax01UpperIvFast
            (((c'.area2.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l0 c'.s0sq)).add
                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l1 c'.s1sq)).add
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l2 c'.s2sq))
            (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m0 c'.s0).add
                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m1 c'.s1)).add
              (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 c'.s2)) ≤ boundRaw then k2
     else match DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceStepWithTrig (trFFI p) boundRaw c'.box
          c'.s0 c'.s1 c'.s2 c'.s0sq c'.s1sq c'.s2sq c'.area2 c'.s2f c'.s2fsq c'.area2f
          c'.c2_0 c'.s2_0 c'.c1_0 c'.c2_1 c'.s2_1 c'.c1_1 c'.c2_2 c'.s2_2 c'.c1_2 with
       | .ok => k2
       | .refute => false
       | .split ax b' =>
         if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.worklist2Aux (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceStepBox (trFFI p) boundRaw) maxBoxes
           [(maxDepth, (if ax == 0 then (({ x := b'.x.split.1, y := b'.y } : Box2), ({ x := b'.x.split.2, y := b'.y } : Box2))
                        else (({ x := b'.x, y := b'.y.split.1 } : Box2), ({ x := b'.x, y := b'.y.split.2 } : Box2))).1),
            (maxDepth, (if ax == 0 then (({ x := b'.x.split.1, y := b'.y } : Box2), ({ x := b'.x.split.2, y := b'.y } : Box2))
                        else (({ x := b'.x, y := b'.y.split.1 } : Box2), ({ x := b'.x, y := b'.y.split.2 } : Box2))).2)] = true
         then k2 else false) := by
  subst hc; subst hk
  have hskip_eq :
      (p.ordered && (decide (c.box.y.hi < c.box.x.lo) ||
        decide (NativeKernel.VoronoiK2.piHi < c.box.x.lo + 2 * c.box.y.lo))) =
      ((trFFI p).ordered && (decide ((trFaceCell c).box.y.hi < (trFaceCell c).box.x.lo) ||
        decide (piHi < (trFaceCell c).box.x.lo + 2 * (trFaceCell c).box.y.lo))) := by
    rw [nk_piHi_eq]
    rfl
  refine if_congr (Iff.of_eq (congrArg (· = true) hskip_eq)) rfl ?_
  have hqm := nk_quadMax01UpperIv_eq
    (aIv := ((c.area2.add (p.l0.mul c.s0sq)).add (p.l1.mul c.s1sq)).add (p.l2.mul c.s2sq))
    (nk_ordered_add (nk_ordered_add (nk_ordered_mul hp.m0 hs0) (nk_ordered_mul hp.m1 hs1))
      (nk_ordered_mul hp.m2 hs2))
  simp only [trFIv_add, trFIv_mul] at hqm
  have hc_eq : (p.p2Pi.add ((p.dp0.mul c.box.x).add (p.dp1.mul c.box.y))).hi =
      ((trFFI p).p2Pi.add ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).dp0 (trFaceCell c).box.x).add
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).dp1 (trFaceCell c).box.y))).hi := by
    dsimp only [trFFI, trFaceCell, trBox2]
    simp only [← trFIv_hi, trFIv_add, trFIv_mul]
  have hqm' :
      NativeKernel.VoronoiK2.quadMax01UpperIv
        (((c.area2.add (p.l0.mul c.s0sq)).add (p.l1.mul c.s1sq)).add (p.l2.mul c.s2sq))
        (((p.m0.mul c.s0).add (p.m1.mul c.s1)).add (p.m2.mul c.s2)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quadMax01UpperIvFast
        ((((trFaceCell c).area2.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l0 (trFaceCell c).s0sq)).add
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l1 (trFaceCell c).s1sq)).add
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).l2 (trFaceCell c).s2sq))
        (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m0 (trFaceCell c).s0).add
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m1 (trFaceCell c).s1)).add
          (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFFI p).m2 (trFaceCell c).s2)) := by
    dsimp only [trFFI, trFaceCell]; exact hqm
  refine if_congr (Iff.of_eq (congrArg (· ≤ boundRaw) (congrArg₂ (· + ·) hc_eq hqm'))) rfl ?_
  have hst := trFIv_faceStepWithTrig_aux p hp boundRaw c.box
    c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
    c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2
    hs0 hs1 hs2 hs2f
  dsimp only [trFaceCell]
  cases hres : NativeKernel.VoronoiK2.faceStepWithTrig p boundRaw c.box
      c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
      c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 with
  | ok => rw [hres] at hst; rw [← hst]; rfl
  | refute => rw [hres] at hst; rw [← hst]; rfl
  | split ax b' =>
    rw [hres] at hst; rw [← hst]
    dsimp only [trStepRes]
    rw [nk_worklist2Aux_eq _ _ (trFIv_faceStepBox p hp boundRaw)]
    dsimp only [List.map]
    by_cases hax : (ax == 0) = true
    · simp only [hax, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr hax, Bool.false_eq_true, ↓reduceIte]; rfl

theorem trFIv_faceCoarseSweepAux (p : NativeKernel.VoronoiK2.FaceIv) (hp : FaceIvOrd p)
    (boundRaw : Int) (maxDepth maxBoxes : Nat) :
    ∀ (i : Nat),
      NativeKernel.VoronoiK2.faceCoarseSweepAux p boundRaw maxDepth maxBoxes i =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceCoarseSweepAux (trFFI p) boundRaw maxDepth maxBoxes i := by
  intro i
  induction hrem : NativeKernel.VoronoiK2.faceCoarseGrid.size - i generalizing i with
  | zero =>
    have hge : ¬(i < NativeKernel.VoronoiK2.faceCoarseGrid.size) := by omega
    have hge' : ¬(i < DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceCoarseGrid.size) := by
      rw [← trFIv_faceCoarseGrid, Array.size_map]; exact hge
    rw [NativeKernel.VoronoiK2.faceCoarseSweepAux, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceCoarseSweepAux]
    simp [hge, hge']
  | succ rem ih =>
    have hi : i < NativeKernel.VoronoiK2.faceCoarseGrid.size := by omega
    have hi' : i < DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceCoarseGrid.size := by
      rw [← trFIv_faceCoarseGrid, Array.size_map]; exact hi
    rw [NativeKernel.VoronoiK2.faceCoarseSweepAux, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceCoarseSweepAux]
    simp only [hi, hi', ↓reduceDIte]
    have hent : trFaceCell (NativeKernel.VoronoiK2.faceCoarseGrid[i]'hi) =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.faceCoarseGrid[i]'hi' :=
      array_map_getElem trFaceCell trFIv_faceCoarseGrid hi hi'
    have hord := nk_faceCoarseGrid_ord i hi
    rcases hord with ⟨_, _, hs0, hs1, hs2, _, _, _, _, hs2f, _, _, _, _, _, _, _, _, _, _, _⟩
    exact trFIv_faceCoarseSweep_step p hp boundRaw maxDepth maxBoxes _ _ hent hs0 hs1 hs2 hs2f _ _
      (ih (i + 1) (by omega))

theorem nk_autoCheckFaceBudget64_sound (sp : FaceSpec) {boundRaw : Int}
    {maxDepth maxBoxes : Nat}
    (hcmax : (toNKFaceSpec sp).toIv.cMaxHi ≤ boundRaw)
    (h : NativeKernel.VoronoiK2.autoCheckFaceBudget64 (toNKFaceSpec sp).toIv boundRaw maxDepth maxBoxes = true)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain sp.ordered ρ t0 t1 t2) :
    faceObj sp ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
  unfold NativeKernel.VoronoiK2.autoCheckFaceBudget64 at h
  rw [trFIv_faceCoarseSweepAux _ (faceIvOrd_toIv sp) boundRaw maxDepth maxBoxes 0,
      trFFI_toIv] at h
  have hcmax' : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp).cMaxHi ≤ boundRaw := by
    rw [← trFFI_toIv]; exact hcmax
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.autoCheckFaceBudget64_sound sp hcmax' h hdom

/-! ## Section 3: Direct Soundness of `NativeKernel.VoronoiK2.autoCheckFaceBudget` (`Iv48` + `S64`) -/

theorem min_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

theorem max_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

theorem int64_le_antisymm {a b : Int64} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Int64.toInt_inj.mp (le_antisymm (Int64.le_iff_toInt_le.mp h1) (Int64.le_iff_toInt_le.mp h2))

structure FaceIv48Valid (sp0 : FaceSpec)
    (p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48) : Prop where
  p0V : p48.p0.isValid = true
  p1V : p48.p1.isValid = true
  p2V : p48.p2.isValid = true
  dp0V : p48.dp0.isValid = true
  dp1V : p48.dp1.isValid = true
  p2PiV : p48.p2Pi.isValid = true
  l0V : p48.l0.isValid = true
  l1V : p48.l1.isValid = true
  l2V : p48.l2.isValid = true
  m0V : p48.m0.isValid = true
  m1V : p48.m1.isValid = true
  m2V : p48.m2.isValid = true
  p0 : nk48Encloses p48.p0 ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ)
  p1 : nk48Encloses p48.p1 ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ)
  p2 : nk48Encloses p48.p2 ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ)
  dp0 : nk48Encloses p48.dp0
    (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) -
     ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ))
  dp1 : nk48Encloses p48.dp1
    (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) -
     ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ))
  p2Pi : nk48Encloses p48.p2Pi (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) * Real.pi)
  l0 : nk48Encloses p48.l0 ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l0 : ℝ)
  l1 : nk48Encloses p48.l1 ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l1 : ℝ)
  l2 : nk48Encloses p48.l2 ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ)
  m0 : nk48Encloses p48.m0 ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m0 : ℝ)
  m1 : nk48Encloses p48.m1 ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m1 : ℝ)
  m2 : nk48Encloses p48.m2 ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ)
  cMaxLe : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤
    (p48.cMaxHi48.toInt : ℝ) / S48R
  cMaxLoLim : -2305843009213693952 ≤ p48.cMaxHi48.toInt
  cMaxHiLim : p48.cMaxHi48.toInt ≤ 2305843009213693952
  ordered_eq : p48.ordered = (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered
  noInt_sound : p48.noInt = true →
    ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m0 : ℝ) ≤ 0 ∧
    ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m1 : ℝ) ≤ 0 ∧
    ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) ≤ 0

theorem toFaceIv48_valid (sp0 : FaceSpec)
    (hv : (NativeKernel.VoronoiK2.Iv48Core.toFaceIv48 (toNKFaceSpec sp0).toIv).valid = true) :
    FaceIv48Valid sp0 (NativeKernel.VoronoiK2.Iv48Core.toFaceIv48 (toNKFaceSpec sp0).toIv) := by
  unfold NativeKernel.VoronoiK2.Iv48Core.toFaceIv48 at hv ⊢
  simp only [Bool.and_eq_true, and_assoc] at hv
  rcases hv with ⟨hp0V, hp1V, hp2V, hdp0V, hdp1V, hp2PiV, hl0V, hl1V, hl2V,
    hm0V, hm1V, hm2V, hcmaxV⟩
  have hffi := trFFI_toIv sp0
  have hto : ∀ (f : NativeKernel.VoronoiK2.FixedIv) (x : ℝ),
      (trFIv f).Contains x → nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv f) x :=
    fun _ _ hx => nk48_ofFixedIv hx
  have hp0c : (trFIv (toNKFaceSpec sp0).toIv.p0).Contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) := by
    change (trFFI (toNKFaceSpec sp0).toIv).p0.Contains _
    rw [hffi]; exact FixedIv.ofRat_contains _
  have hp1c : (trFIv (toNKFaceSpec sp0).toIv.p1).Contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) := by
    change (trFFI (toNKFaceSpec sp0).toIv).p1.Contains _
    rw [hffi]; exact FixedIv.ofRat_contains _
  have hp2c : (trFIv (toNKFaceSpec sp0).toIv.p2).Contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) := by
    change (trFFI (toNKFaceSpec sp0).toIv).p2.Contains _
    rw [hffi]; exact FixedIv.ofRat_contains _
  have hdp0c : (trFIv (toNKFaceSpec sp0).toIv.dp0).Contains
      (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) -
       ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ)) := by
    change (trFFI (toNKFaceSpec sp0).toIv).dp0.Contains _
    rw [hffi]; dsimp [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv]; simpa [Rat.cast_sub] using FixedIv.ofRat_contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 - (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2)
  have hdp1c : (trFIv (toNKFaceSpec sp0).toIv.dp1).Contains
      (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) -
       ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ)) := by
    change (trFFI (toNKFaceSpec sp0).toIv).dp1.Contains _
    rw [hffi]; dsimp [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv]; simpa [Rat.cast_sub] using FixedIv.ofRat_contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 - (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2)
  have hp2Pic : (trFIv (toNKFaceSpec sp0).toIv.p2Pi).Contains
      (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) * Real.pi) := by
    change (trFFI (toNKFaceSpec sp0).toIv).p2Pi.Contains _
    rw [hffi]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi_contains _
  have hl0c : (trFIv (toNKFaceSpec sp0).toIv.l0).Contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l0 : ℝ) := by
    change (trFFI (toNKFaceSpec sp0).toIv).l0.Contains _
    rw [hffi]; exact FixedIv.ofRat_contains _
  have hl1c : (trFIv (toNKFaceSpec sp0).toIv.l1).Contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l1 : ℝ) := by
    change (trFFI (toNKFaceSpec sp0).toIv).l1.Contains _
    rw [hffi]; exact FixedIv.ofRat_contains _
  have hl2c : (trFIv (toNKFaceSpec sp0).toIv.l2).Contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) := by
    change (trFFI (toNKFaceSpec sp0).toIv).l2.Contains _
    rw [hffi]; exact FixedIv.ofRat_contains _
  have hm0c : (trFIv (toNKFaceSpec sp0).toIv.m0).Contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m0 : ℝ) := by
    change (trFFI (toNKFaceSpec sp0).toIv).m0.Contains _
    rw [hffi]; exact FixedIv.ofRat_contains _
  have hm1c : (trFIv (toNKFaceSpec sp0).toIv.m1).Contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m1 : ℝ) := by
    change (trFFI (toNKFaceSpec sp0).toIv).m1.Contains _
    rw [hffi]; exact FixedIv.ofRat_contains _
  have hm2c : (trFIv (toNKFaceSpec sp0).toIv.m2).Contains
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) := by
    change (trFFI (toNKFaceSpec sp0).toIv).m2.Contains _
    rw [hffi]; exact FixedIv.ofRat_contains _
  have hcmax_eq : (toNKFaceSpec sp0).toIv.cMaxHi = (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi :=
    congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FastFaceIv.cMaxHi hffi
  have hcmax_encl := nk48_ofFixedIv
    (a := ⟨(toNKFaceSpec sp0).toIv.cMaxHi, (toNKFaceSpec sp0).toIv.cMaxHi⟩)
    (x := ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ))
    (by rw [hcmax_eq]; exact ⟨le_rfl, le_rfl⟩)
  have hcmax_lim := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds
    (by rw [← trIv48_isValid]; exact hcmaxV)
  have hord_eq : (toNKFaceSpec sp0).toIv.ordered =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered :=
    congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FastFaceIv.ordered hffi
  have hnoInt_eq : (toNKFaceSpec sp0).toIv.noInt = (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).noInt :=
    congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FastFaceIv.noInt hffi
  exact
    { p0V := hp0V, p1V := hp1V, p2V := hp2V, dp0V := hdp0V, dp1V := hdp1V, p2PiV := hp2PiV
      l0V := hl0V, l1V := hl1V, l2V := hl2V, m0V := hm0V, m1V := hm1V, m2V := hm2V
      p0 := hto _ _ hp0c, p1 := hto _ _ hp1c, p2 := hto _ _ hp2c
      dp0 := hto _ _ hdp0c, dp1 := hto _ _ hdp1c, p2Pi := hto _ _ hp2Pic
      l0 := hto _ _ hl0c, l1 := hto _ _ hl1c, l2 := hto _ _ hl2c
      m0 := hto _ _ hm0c, m1 := hto _ _ hm1c, m2 := hto _ _ hm2c
      cMaxLe := (nk48_le_of_valid hcmax_encl hcmaxV).2
      cMaxLoLim := by dsimp only [NativeKernel.VoronoiK2.Iv48Core.toFaceIv48, trIv48] at hcmax_lim ⊢; omega
      cMaxHiLim := by dsimp only [NativeKernel.VoronoiK2.Iv48Core.toFaceIv48, trIv48] at hcmax_lim ⊢; omega
      ordered_eq := hord_eq
      noInt_sound := fun hni => by
        rw [hnoInt_eq] at hni
        unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv at hni
        dsimp only at hni
        simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hni
        have hq_nonpos : ∀ q : Rat, q.num ≤ 0 → (q : ℝ) ≤ 0 := fun q hq => by
          rw [Rat.cast_def]
          exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hq) (by exact_mod_cast q.den_pos.le)
        exact ⟨hq_nonpos _ hni.1, hq_nonpos _ hni.2.1, hq_nonpos _ hni.2.2⟩ }

structure FaceBox48Dom (b : NativeKernel.VoronoiK2.Iv48Core.Box2_48) : Prop where
  xv : b.x.isValid = true
  yv : b.y.isValid = true
  x0 : (0 : Int64) ≤ b.x.lo
  x1 : b.x.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48
  y0 : (0 : Int64) ≤ b.y.lo
  y1 : b.y.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48

theorem faceBox48Dom_splitX {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    (hb : FaceBox48Dom b) :
    FaceBox48Dom ⟨b.x.split.1, b.y⟩ ∧ FaceBox48Dom ⟨b.x.split.2, b.y⟩ := by
  have hs := nk48_split_isValid hb.xv
  have h1b := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hs.1)
  have h2b := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hs.2)
  have hm_eq : b.x.split.1.hi = b.x.split.2.lo := rfl
  have hl_eq : b.x.split.1.lo = b.x.lo := rfl
  have hh_eq : b.x.split.2.hi = b.x.hi := rfl
  exact ⟨⟨hs.1, hb.yv, by rw [hl_eq]; exact hb.x0,
      Int64.le_iff_toInt_le.mpr (by dsimp only [trIv48] at h2b ⊢; rw [hm_eq]; exact h2b.2.1.trans (by rw [hh_eq]; exact Int64.le_iff_toInt_le.mp hb.x1)), hb.y0, hb.y1⟩,
    ⟨hs.2, hb.yv,
      Int64.le_iff_toInt_le.mpr (by have h1 := Int64.le_iff_toInt_le.mp hb.x0; have h2 : b.x.split.1.lo ≤ b.x.split.1.hi := Int64.le_iff_toInt_le.mpr h1b.2.1; rw [hl_eq, hm_eq] at h2; exact h1.trans (Int64.le_iff_toInt_le.mp h2)),
      by rw [hh_eq]; exact hb.x1, hb.y0, hb.y1⟩⟩

theorem faceBox48Dom_splitY {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    (hb : FaceBox48Dom b) :
    FaceBox48Dom ⟨b.x, b.y.split.1⟩ ∧ FaceBox48Dom ⟨b.x, b.y.split.2⟩ := by
  have hs := nk48_split_isValid hb.yv
  have h1b := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hs.1)
  have h2b := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hs.2)
  have hm_eq : b.y.split.1.hi = b.y.split.2.lo := rfl
  have hl_eq : b.y.split.1.lo = b.y.lo := rfl
  have hh_eq : b.y.split.2.hi = b.y.hi := rfl
  exact ⟨⟨hb.xv, hs.1, hb.x0, hb.x1, by rw [hl_eq]; exact hb.y0,
      Int64.le_iff_toInt_le.mpr (by dsimp only [trIv48] at h2b ⊢; rw [hm_eq]; exact h2b.2.1.trans (by rw [hh_eq]; exact Int64.le_iff_toInt_le.mp hb.y1))⟩,
    ⟨hb.xv, hs.2, hb.x0, hb.x1,
      Int64.le_iff_toInt_le.mpr (by have h1 := Int64.le_iff_toInt_le.mp hb.y0; have h2 : b.y.split.1.lo ≤ b.y.split.1.hi := Int64.le_iff_toInt_le.mpr h1b.2.1; rw [hl_eq, hm_eq] at h2; exact h1.trans (Int64.le_iff_toInt_le.mp h2)),
      by rw [hh_eq]; exact hb.y1⟩⟩

theorem faceBox48Dom_of_bounds {x0 x1 y0 y1 : Int64}
    (hx0 : (0 : Int64) ≤ x0) (hx : x0 ≤ x1) (hx1 : x1 ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48)
    (hy0 : (0 : Int64) ≤ y0) (hy : y0 ≤ y1) (hy1 : y1 ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48) :
    FaceBox48Dom ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ := by
  have hpi : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt ≤ 2305843009213693952 := by decide
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
  have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
  have xv : (⟨x0, x1⟩ : NativeKernel.VoronoiK2.Iv48Core.Iv48).isValid = true := by
    rw [trIv48_isValid, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff]
    have := Int64.le_iff_toInt_le.mp hx0; have := Int64.le_iff_toInt_le.mp hx
    have := Int64.le_iff_toInt_le.mp hx1; dsimp [trIv48]; omega
  have yv : (⟨y0, y1⟩ : NativeKernel.VoronoiK2.Iv48Core.Iv48).isValid = true := by
    rw [trIv48_isValid, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff]
    have := Int64.le_iff_toInt_le.mp hy0; have := Int64.le_iff_toInt_le.mp hy
    have := Int64.le_iff_toInt_le.mp hy1; dsimp [trIv48]; omega
  exact ⟨xv, yv, hx0, hx1, hy0, hy1⟩

/-- Trig enclosure validity for a 2D `Iv48` face cell or tightened box:
`dom` covers all quantities needing `0 ≤ t0, t1, t0 + t1 ≤ π` (including
clamped `s0, s1, s2` and `aFull, bFull` evaluated at the target feasible point);
`full` covers all unclamped `cos 2t_k, sin 2t_k, cos t_k` across the entire box `b`. -/
structure FaceTrigValid48 (b : NativeKernel.VoronoiK2.Iv48Core.Box2_48)
    (s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48) : Prop where
  dom : ∀ {t0 t1 : ℝ}, nk48Box2Contains b t0 t1 → 0 ≤ t0 → 0 ≤ t1 → t0 + t1 ≤ Real.pi →
    let t2 := Real.pi - t0 - t1
    nk48Encloses s0 (Real.sin t0) ∧ nk48Encloses s1 (Real.sin t1) ∧ nk48Encloses s2 (Real.sin t2) ∧
    nk48Encloses s0sq (Real.sin t0 ^ 2) ∧ nk48Encloses s1sq (Real.sin t1 ^ 2) ∧
    nk48Encloses s2sq (Real.sin t2 ^ 2) ∧
    nk48Encloses area2 (2 * Real.sin t0 * Real.sin t1 * Real.sin t2) ∧
    nk48Encloses s2f (Real.sin t2) ∧ nk48Encloses s2fsq (Real.sin t2 ^ 2) ∧
    nk48Encloses area2f (2 * Real.sin t0 * Real.sin t1 * Real.sin t2)
  full : ∀ {t0 t1 : ℝ}, nk48Box2Contains b t0 t1 →
    let t2 := Real.pi - t0 - t1
    nk48Encloses c2_0 (Real.cos (2 * t0)) ∧ nk48Encloses s2_0 (Real.sin (2 * t0)) ∧
    nk48Encloses c1_0 (Real.cos t0) ∧
    nk48Encloses c2_1 (Real.cos (2 * t1)) ∧ nk48Encloses s2_1 (Real.sin (2 * t1)) ∧
    nk48Encloses c1_1 (Real.cos t1) ∧
    nk48Encloses c2_2 (Real.cos (2 * t2)) ∧ nk48Encloses s2_2 (Real.sin (2 * t2)) ∧
    nk48Encloses c1_2 (Real.cos t2)

theorem nk48_t2Full_in_double_bound {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    (hb : FaceBox48Dom b) :
    let t2Full := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b.x b.y)
    (-((7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64)))) ≤ t2Full.lo ∧
    t2Full.hi ≤ (7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64)) := by
  have hx0 : (0 : Int) ≤ b.x.lo.toInt := Int64.le_iff_toInt_le.mp hb.x0
  have hx1 : b.x.hi.toInt ≤ 884279719003556 := by
    have h := Int64.le_iff_toInt_le.mp hb.x1
    have hpi : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt = 884279719003556 := by decide
    linarith
  have hy0 : (0 : Int) ≤ b.y.lo.toInt := Int64.le_iff_toInt_le.mp hb.y0
  have hy1 : b.y.hi.toInt ≤ 884279719003556 := by
    have h := Int64.le_iff_toInt_le.mp hb.y1
    have hpi : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt = 884279719003556 := by decide
    linarith
  have hxb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hb.xv)
  have hyb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hb.yv)
  have hxl : b.x.lo.toInt ≤ b.x.hi.toInt := hxb.2.1
  have hyl : b.y.lo.toInt ≤ b.y.hi.toInt := hyb.2.1
  have haddL : (b.x.lo + b.y.lo).toInt = b.x.lo.toInt + b.y.lo.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by linarith) (by linarith)
  have haddH : (b.x.hi + b.y.hi).toInt = b.x.hi.toInt + b.y.hi.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by linarith) (by linarith)
  have hlim : NativeKernel.VoronoiK2.Iv48Core.LIM48.toInt = 2305843009213693952 := by
    rw [nk48_LIM48_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
  have hnlim : NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48.toInt = -2305843009213693952 := by
    rw [nk48_NEG_LIM48_eq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
  have hadd_eq : NativeKernel.VoronoiK2.Iv48Core.Iv48.add b.x b.y =
      ⟨b.x.lo + b.y.lo, b.x.hi + b.y.hi⟩ := by
    rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.add, hb.xv, hb.yv]
    dsimp only [NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked]
    have c1 : NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ b.x.lo + b.y.lo :=
      Int64.le_iff_toInt_le.mpr (by linarith)
    have c2 : b.x.lo + b.y.lo ≤ b.x.hi + b.y.hi :=
      Int64.le_iff_toInt_le.mpr (by linarith)
    have c3 : b.x.hi + b.y.hi ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 :=
      Int64.le_iff_toInt_le.mpr (by linarith)
    simp only [c1, c2, c3, decide_true, Bool.and_self, ↓reduceIte]
  have hsumV : (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b.x b.y).isValid = true := by
    rw [hadd_eq, trIv48_isValid, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff]
    dsimp [trIv48]
    have hL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
    have hN := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
    exact ⟨by linarith, by linarith, by linarith⟩
  have hpiV : NativeKernel.VoronoiK2.Iv48Core.Iv48.pi.isValid = true := by decide
  have hpiLo : NativeKernel.VoronoiK2.Iv48Core.piLo48.toInt = 884279719003555 := by decide
  have hpiHi : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt = 884279719003556 := by decide
  have hloS : (NativeKernel.VoronoiK2.Iv48Core.piLo48 - (b.x.hi + b.y.hi)).toInt =
      884279719003555 - (b.x.hi.toInt + b.y.hi.toInt) := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by linarith) (by linarith), hpiLo, haddH]
  have hhiS : (NativeKernel.VoronoiK2.Iv48Core.piHi48 - (b.x.lo + b.y.lo)).toInt =
      884279719003556 - (b.x.lo.toInt + b.y.lo.toInt) := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by linarith) (by linarith), hpiHi, haddL]
  have hsub_eq : NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b.x b.y) =
      ⟨NativeKernel.VoronoiK2.Iv48Core.piLo48 - (b.x.hi + b.y.hi),
       NativeKernel.VoronoiK2.Iv48Core.piHi48 - (b.x.lo + b.y.lo)⟩ := by
    rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sub, hpiV, hsumV, hadd_eq]
    dsimp only [NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked, NativeKernel.VoronoiK2.Iv48Core.Iv48.pi]
    have c1 : NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 - (b.x.hi + b.y.hi) :=
      Int64.le_iff_toInt_le.mpr (by linarith)
    have c2 : NativeKernel.VoronoiK2.Iv48Core.piLo48 - (b.x.hi + b.y.hi) ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48 - (b.x.lo + b.y.lo) :=
      Int64.le_iff_toInt_le.mpr (by linarith)
    have c3 : NativeKernel.VoronoiK2.Iv48Core.piHi48 - (b.x.lo + b.y.lo) ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 :=
      Int64.le_iff_toInt_le.mpr (by linarith)
    simp only [c1, c2, c3, decide_true, Bool.and_self, ↓reduceIte]
  have hB : ((7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64))).toInt = 985162418487296 := by decide
  have hNB : (-((7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64)))).toInt = -985162418487296 := by decide
  dsimp only
  rw [hsub_eq]
  exact ⟨Int64.le_iff_toInt_le.mpr (by linarith), Int64.le_iff_toInt_le.mpr (by linarith)⟩

theorem mkFaceCell48_valid {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    (hb : FaceBox48Dom b) :
    let c := NativeKernel.VoronoiK2.Iv48Core.mkFaceCell48 b
    FaceBox48Dom c.box ∧
    FaceTrigValid48 c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
      c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 ∧
    (c.s0sq.isValid = true → c.s0.isValid = true) ∧
    (c.s1sq.isValid = true → c.s1.isValid = true) := by
  dsimp only [NativeKernel.VoronoiK2.Iv48Core.mkFaceCell48]
  have hsqV : ∀ {a : NativeKernel.VoronoiK2.Iv48Core.Iv48},
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq a).isValid = true → a.isValid = true := fun {a} h => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sq at h
    cases ha : a.isValid
    · simp only [ha, Bool.not_false, ↓reduceIte, nk48_bad_isValid] at h; cases h
    · rfl
  refine ⟨hb, ⟨?_, ?_⟩, hsqV, hsqV⟩
  · intro t0 t1 hbt ht0 ht1 hsum
    have ht2_0 : 0 ≤ Real.pi - t0 - t1 := by linarith
    have ht2_pi : Real.pi - t0 - t1 ≤ Real.pi := by linarith
    have ht2_full : nk48Encloses
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b.x b.y)) (Real.pi - t0 - t1) :=
      nk48_encloses_of_eq
        (nk48_sub nk48_pi (nk48_add (nk48_encloses_of_contains hbt.1) (nk48_encloses_of_contains hbt.2)))
        (by ring)
    have ht2_cl := nk48_clamp (lo := (0 : Int64)) (hi := NativeKernel.VoronoiK2.Iv48Core.piHi48) ht2_full
      (by change ((0 : Int) : ℝ) / S48R ≤ _; rw [Int.cast_zero, zero_div]; exact ht2_0)
      (ht2_pi.trans DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.2)
    have hs0 := nk48_clampNonneg (nk48_encloses_of_mem (nk48_sinCosIv (nk48_encloses_of_contains hbt.1)).1)
      (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith))
    have hs1 := nk48_clampNonneg (nk48_encloses_of_mem (nk48_sinCosIv (nk48_encloses_of_contains hbt.2)).1)
      (Real.sin_nonneg_of_nonneg_of_le_pi ht1 (by linarith))
    have hs2 := nk48_clampNonneg (nk48_sin ht2_cl)
      (Real.sin_nonneg_of_nonneg_of_le_pi ht2_0 ht2_pi)
    have hs2f := nk48_encloses_of_mem (nk48_sinCosIv ht2_full).1
    exact ⟨hs0, hs1, hs2, nk48_sq hs0, nk48_sq hs1, nk48_sq hs2,
      nk48_encloses_of_eq (nk48_scale2 (nk48_mul (nk48_mul hs0 hs1) hs2)) (by ring),
      hs2f, nk48_sq hs2f,
      nk48_encloses_of_eq (nk48_scale2 (nk48_mul (nk48_mul hs0 hs1) hs2f)) (by ring)⟩
  · intro t0 t1 hbt
    have hx := nk48_encloses_of_contains hbt.1
    have hy := nk48_encloses_of_contains hbt.2
    have ht2_full : nk48Encloses
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b.x b.y)) (Real.pi - t0 - t1) :=
      nk48_encloses_of_eq (nk48_sub nk48_pi (nk48_add hx hy)) (by ring)
    have h0 := nk48_sinCosIv hx
    have h1 := nk48_sinCosIv hy
    have h2 := nk48_sinCosIv ht2_full
    have h20 := nk48_sinCosIv (nk48_scale2 hx)
    have h21 := nk48_sinCosIv (nk48_scale2 hy)
    have h22 := nk48_sinCosIv (nk48_scale2 ht2_full)
    exact ⟨nk48_encloses_of_mem h20.2, nk48_encloses_of_mem h20.1, nk48_encloses_of_mem h0.2,
      nk48_encloses_of_mem h21.2, nk48_encloses_of_mem h21.1, nk48_encloses_of_mem h1.2,
      nk48_encloses_of_mem h22.2, nk48_encloses_of_mem h22.1, nk48_encloses_of_mem h2.2⟩

abbrev FaceCell48Valid (c : NativeKernel.VoronoiK2.Iv48Core.FaceCell48) : Prop :=
  FaceBox48Dom c.box ∧
  FaceTrigValid48 c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.s2f c.s2fsq c.area2f
    c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 ∧
  (c.s0sq.isValid = true → c.s0.isValid = true) ∧
  (c.s1sq.isValid = true → c.s1.isValid = true)

theorem nk48_grid_step_eq :
    NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat 16) =
      (55267482437723 : Int64) := by decide

theorem nk48_piHi48_lt_grid :
    NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt < NativeKernel.VoronoiK2.Iv48Core.piGrid16_48.toInt := by decide

theorem nk48_16_mul_step_eq :
    (16 : Int) * (55267482437723 : Int) = NativeKernel.VoronoiK2.Iv48Core.piGrid16_48.toInt := by decide

theorem nk48_grid_coord_toInt {k : Nat} (hk : k ≤ 16) :
    (Int64.ofInt (Int.ofNat k) * (55267482437723 : Int64)).toInt =
      Int.ofNat k * 55267482437723 := by
  have hk_ge : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k
  have hk_le : Int.ofNat k ≤ 16 := by change (k : Int) ≤ 16; exact_mod_cast hk
  have hk_val : (Int64.ofInt (Int.ofNat k)).toInt = Int.ofNat k :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by linarith) (by linarith)
  have hs_val : (55267482437723 : Int64).toInt = 55267482437723 := by decide
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_mul (by rw [hk_val, hs_val]; nlinarith) (by rw [hk_val, hs_val]; nlinarith), hk_val, hs_val]

theorem buildFaceGrid48Row_valid (i rem : Nat) (hi : i < 16)
    (acc : Array NativeKernel.VoronoiK2.Iv48Core.FaceCell48)
    (hacc : ∀ c ∈ acc.toList, FaceCell48Valid c) :
    ∀ c ∈ (NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Row 16 i rem acc).toList,
      FaceCell48Valid c := by
  induction rem generalizing acc with
  | zero => exact hacc
  | succ rem ih =>
    unfold NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Row
    dsimp only
    split_ifs with hij hok
    · apply ih
      intro c hc
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact hacc c hc
      · rw [hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have hj : 16 - rem - 1 < 16 := by omega
        have hx0_nn : (0 : Int64) ≤ Int64.ofInt (Int.ofNat i) *
            NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat 16) := by
          rw [nk48_grid_step_eq]
          exact Int64.le_iff_toInt_le.mpr (by rw [nk48_grid_coord_toInt (by omega)]; change (0 : Int) ≤ _; exact mul_nonneg (Int.natCast_nonneg _) (by norm_num))
        have hy0_nn : (0 : Int64) ≤ Int64.ofInt (Int.ofNat (16 - rem - 1)) *
            NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat 16) := by
          rw [nk48_grid_step_eq]
          exact Int64.le_iff_toInt_le.mpr (by rw [nk48_grid_coord_toInt (by omega)]; change (0 : Int) ≤ _; exact mul_nonneg (Int.natCast_nonneg _) (by norm_num))
        have hminL : ∀ x y : Int64, min x y ≤ x := fun x y => by
          change (if x ≤ y then x else y) ≤ x
          split_ifs with h
          · exact Int64.le_refl _
          · exact Int64.le_iff_toInt_le.mpr (by have hnt : ¬(x.toInt ≤ y.toInt) := fun h' => h (Int64.le_iff_toInt_le.mpr h'); omega)
        exact mkFaceCell48_valid (faceBox48Dom_of_bounds hx0_nn hok.1
          (Int64.le_trans (hminL _ _) (hminL _ _)) hy0_nn hok.2
          (Int64.le_trans (hminL _ _) (hminL _ _)))
    · exact ih acc hacc
    · exact ih acc hacc

theorem buildFaceGrid48Cols_valid (rem : Nat) (hrem : rem ≤ 16)
    (acc : Array NativeKernel.VoronoiK2.Iv48Core.FaceCell48)
    (hacc : ∀ c ∈ acc.toList, FaceCell48Valid c) :
    ∀ c ∈ (NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Cols 16 rem acc).toList,
      FaceCell48Valid c := by
  induction rem generalizing acc with
  | zero => exact hacc
  | succ rem ih =>
    unfold NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Cols
    exact ih (by omega) _ (buildFaceGrid48Row_valid _ 16 (by omega) acc hacc)

theorem faceCoarseGrid48_valid (i : Nat)
    (hi : i < NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.size) :
    FaceCell48Valid (NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48[i]) := by
  have hall := buildFaceGrid48Cols_valid 16 (le_refl 16) (Array.emptyWithCapacity 136) (by simp)
  exact hall _ (Array.getElem_mem_toList hi)

theorem buildFaceGrid48Row_push_mem (n i rem : Nat)
    (acc : Array NativeKernel.VoronoiK2.Iv48Core.FaceCell48)
    (c : NativeKernel.VoronoiK2.Iv48Core.FaceCell48) (hc : c ∈ acc.toList) :
    c ∈ (NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Row n i rem acc).toList := by
  induction rem generalizing acc with
  | zero => exact hc
  | succ rem ih =>
    unfold NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Row
    dsimp only
    split_ifs
    · exact ih _ (by rw [Array.toList_push]; exact List.mem_append_left _ hc)
    · exact ih acc hc
    · exact ih acc hc

theorem buildFaceGrid48Row_has (n i rem j : Nat)
    (acc : Array NativeKernel.VoronoiK2.Iv48Core.FaceCell48)
    (hj_lo : n - rem ≤ j) (hj_hi : j < n) (hij : i + j < n)
    (hx : Int64.ofInt (Int.ofNat i) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n) ≤
      min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (i + 1)) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n)))
          (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat j) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n)))
    (hy : Int64.ofInt (Int.ofNat j) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n) ≤
      min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (j + 1)) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n)))
          (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat i) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n))) :
    NativeKernel.VoronoiK2.Iv48Core.mkFaceCell48
      ⟨⟨Int64.ofInt (Int.ofNat i) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n),
        min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (i + 1)) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n)))
            (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat j) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n))⟩,
       ⟨Int64.ofInt (Int.ofNat j) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n),
        min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (j + 1)) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n)))
            (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat i) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n))⟩⟩ ∈
      (NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Row n i rem acc).toList := by
  induction rem generalizing acc with
  | zero => omega
  | succ rem ih =>
    unfold NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Row
    dsimp only
    by_cases hjeq : j = n - (rem + 1)
    · have hsub : n - rem - 1 = j := by omega
      rw [hsub]
      simp only [hij, ↓reduceIte, hx, hy, decide_true, Bool.and_self]
      apply buildFaceGrid48Row_push_mem
      rw [Array.toList_push]; simp
    · split_ifs
      · exact ih _ (by omega)
      · exact ih _ (by omega)
      · exact ih _ (by omega)

theorem buildFaceGrid48Cols_push_mem (n rem : Nat)
    (acc : Array NativeKernel.VoronoiK2.Iv48Core.FaceCell48)
    (c : NativeKernel.VoronoiK2.Iv48Core.FaceCell48) (hc : c ∈ acc.toList) :
    c ∈ (NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Cols n rem acc).toList := by
  induction rem generalizing acc with
  | zero => exact hc
  | succ rem ih =>
    unfold NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Cols
    exact ih _ (buildFaceGrid48Row_push_mem n _ n acc c hc)

theorem buildFaceGrid48Cols_has (n rem i j : Nat)
    (acc : Array NativeKernel.VoronoiK2.Iv48Core.FaceCell48)
    (hi_lo : n - rem ≤ i) (hi_hi : i < n) (hij : i + j < n)
    (hx : Int64.ofInt (Int.ofNat i) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n) ≤
      min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (i + 1)) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n)))
          (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat j) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n)))
    (hy : Int64.ofInt (Int.ofNat j) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n) ≤
      min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (j + 1)) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n)))
          (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat i) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n))) :
    NativeKernel.VoronoiK2.Iv48Core.mkFaceCell48
      ⟨⟨Int64.ofInt (Int.ofNat i) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n),
        min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (i + 1)) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n)))
            (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat j) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n))⟩,
       ⟨Int64.ofInt (Int.ofNat j) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n),
        min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (j + 1)) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n)))
            (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat i) * NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piGrid16_48 (UInt64.ofNat n))⟩⟩ ∈
      (NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Cols n rem acc).toList := by
  induction rem generalizing acc with
  | zero => omega
  | succ rem ih =>
    unfold NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Cols
    dsimp only
    by_cases hieq : i = n - (rem + 1)
    · have hsub : n - rem - 1 = i := by omega
      rw [hsub]
      apply buildFaceGrid48Cols_push_mem
      exact buildFaceGrid48Row_has n i n j acc (by omega) (by omega) hij hx hy
    · exact ih _ (by omega)

/-- **16×16 Coarse Triangle-Mesh Coverage Lemma (`Iv48`, zero table unfolding)**:
Every `(t0, t1)` with `t0 ≥ 0, t1 ≥ 0, t0 + t1 ≤ π` lies in some cell of `faceCoarseGrid48`. -/
theorem array_mem_toList_exists {α : Type} (arr : Array α) (x : α)
    (h : x ∈ arr.toList) : ∃ i : Nat, ∃ hi : i < arr.size, arr[i]'hi = x := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h
  have hi' : i < arr.size := by rwa [Array.length_toList] at hi
  exact ⟨i, hi', by rwa [Array.getElem_toList] at heq⟩

theorem faceCoarseGrid48_exists_box {i j : Nat} (hi : i < 16) (hij : i + j < 16)
    (hx_le : Int64.ofInt (Int.ofNat i) * (55267482437723 : Int64) ≤
      min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (i + 1)) * (55267482437723 : Int64)))
        (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat j) * (55267482437723 : Int64)))
    (hy_le : Int64.ofInt (Int.ofNat j) * (55267482437723 : Int64) ≤
      min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (j + 1)) * (55267482437723 : Int64)))
        (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat i) * (55267482437723 : Int64))) :
    ∃ idx : Nat, ∃ hidx : idx < NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.size,
      (NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48[idx]'hidx).box =
        ⟨⟨Int64.ofInt (Int.ofNat i) * (55267482437723 : Int64),
          min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (i + 1)) * (55267482437723 : Int64)))
            (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat j) * (55267482437723 : Int64))⟩,
         ⟨Int64.ofInt (Int.ofNat j) * (55267482437723 : Int64),
          min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (j + 1)) * (55267482437723 : Int64)))
            (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat i) * (55267482437723 : Int64))⟩⟩ := by
  have hmem : NativeKernel.VoronoiK2.Iv48Core.mkFaceCell48
      ⟨⟨Int64.ofInt (Int.ofNat i) * (55267482437723 : Int64),
        min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (i + 1)) * (55267482437723 : Int64)))
          (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat j) * (55267482437723 : Int64))⟩,
       ⟨Int64.ofInt (Int.ofNat j) * (55267482437723 : Int64),
        min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 (Int64.ofInt (Int.ofNat (j + 1)) * (55267482437723 : Int64)))
          (NativeKernel.VoronoiK2.Iv48Core.piHi48 - Int64.ofInt (Int.ofNat i) * (55267482437723 : Int64))⟩⟩ ∈
      NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.toList := by
    have hgrid : NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48 =
        NativeKernel.VoronoiK2.Iv48Core.buildFaceGrid48Cols 16 16 (Array.emptyWithCapacity 136) := rfl
    rw [hgrid]
    have hs := buildFaceGrid48Cols_has 16 16 i j (Array.emptyWithCapacity 136) (Nat.zero_le i) hi hij
    rw [nk48_grid_step_eq] at hs
    exact hs hx_le hy_le
  obtain ⟨idx, hidx, hcell⟩ := array_mem_toList_exists _ _ hmem
  have hmk : ∀ bb : NativeKernel.VoronoiK2.Iv48Core.Box2_48,
      (NativeKernel.VoronoiK2.Iv48Core.mkFaceCell48 bb).box = bb := by
    intro bb; unfold NativeKernel.VoronoiK2.Iv48Core.mkFaceCell48; rfl
  exact ⟨idx, hidx, (congrArg NativeKernel.VoronoiK2.Iv48Core.FaceCell48.box hcell).trans (hmk _)⟩

theorem faceCoarseGrid48_cover {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1)
    (hsum : t0 + t1 ≤ Real.pi) :
    ∃ idx : Nat, ∃ hidx : idx < NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.size,
      nk48Box2Contains (NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48[idx]).box t0 t1 := by
  set step : Int64 := (55267482437723 : Int64)
  have hstep_val : step.toInt = 55267482437723 := by decide
  have hstepR_pos : (0 : ℝ) < (step.toInt : ℝ) / S48R :=
    div_pos (by exact_mod_cast (by decide : (0 : Int) < step.toInt)) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
  have hpi_ub : Real.pi ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.2
  have h16stepR : Real.pi < 16 * ((step.toInt : ℝ) / S48R) := by
    have h2 : (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R <
        (NativeKernel.VoronoiK2.Iv48Core.piGrid16_48.toInt : ℝ) / S48R :=
      div_lt_div_of_pos_right (by exact_mod_cast nk48_piHi48_lt_grid) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
    have h3 : (NativeKernel.VoronoiK2.Iv48Core.piGrid16_48.toInt : ℝ) / S48R =
        16 * ((step.toInt : ℝ) / S48R) := by
      rw [← nk48_16_mul_step_eq, hstep_val, Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
    linarith
  set i : Nat := Nat.floor (t0 / ((step.toInt : ℝ) / S48R))
  set j : Nat := Nat.floor (t1 / ((step.toInt : ℝ) / S48R))
  have hi_le : (i : ℝ) ≤ t0 / ((step.toInt : ℝ) / S48R) :=
    Nat.floor_le (div_nonneg ht0 hstepR_pos.le)
  have hj_le : (j : ℝ) ≤ t1 / ((step.toInt : ℝ) / S48R) :=
    Nat.floor_le (div_nonneg ht1 hstepR_pos.le)
  have hi_lt : t0 / ((step.toInt : ℝ) / S48R) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lt : t1 / ((step.toInt : ℝ) / S48R) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hij : i + j < 16 := by
    have h1 : ((i + j : Nat) : ℝ) < 16 := by
      push_cast
      have hdiv : (t0 + t1) / ((step.toInt : ℝ) / S48R) < 16 := by
        rw [div_lt_iff₀ hstepR_pos]; linarith
      linarith [add_div t0 t1 ((step.toInt : ℝ) / S48R)]
    exact_mod_cast h1
  set x0 : Int64 := Int64.ofInt (Int.ofNat i) * step
  set y0 : Int64 := Int64.ofInt (Int.ofNat j) * step
  set x1 : Int64 := Int64.ofInt (Int.ofNat (i + 1)) * step
  set y1 : Int64 := Int64.ofInt (Int.ofNat (j + 1)) * step
  have hi_lt16 : i < 16 := Nat.lt_of_le_of_lt (Nat.le_add_right i j) hij
  have hj_lt16 : j < 16 := Nat.lt_of_le_of_lt (Nat.le_add_left j i) hij
  have hx0I : x0.toInt = Int.ofNat i * 55267482437723 := nk48_grid_coord_toInt (Nat.le_of_lt hi_lt16)
  have hy0I : y0.toInt = Int.ofNat j * 55267482437723 := nk48_grid_coord_toInt (Nat.le_of_lt hj_lt16)
  have hx1I : x1.toInt = Int.ofNat (i + 1) * 55267482437723 := nk48_grid_coord_toInt (Nat.succ_le_of_lt hi_lt16)
  have hy1I : y1.toInt = Int.ofNat (j + 1) * 55267482437723 := nk48_grid_coord_toInt (Nat.succ_le_of_lt hj_lt16)
  have hpiI : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt = 884279719003556 := by decide
  have hx0_le : (x0.toInt : ℝ) / S48R ≤ t0 := by
    have := (le_div_iff₀ hstepR_pos).mp hi_le
    rw [hx0I, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; rw [hstep_val] at this
    linarith [mul_div_assoc (i : ℝ) (55267482437723 : ℝ) S48R]
  have hy0_le : (y0.toInt : ℝ) / S48R ≤ t1 := by
    have := (le_div_iff₀ hstepR_pos).mp hj_le
    rw [hy0I, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; rw [hstep_val] at this
    linarith [mul_div_assoc (j : ℝ) (55267482437723 : ℝ) S48R]
  have hx1_ge : t0 ≤ (x1.toInt : ℝ) / S48R := by
    have := (div_lt_iff₀ hstepR_pos).mp hi_lt
    rw [hx1I, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one]; rw [hstep_val] at this
    linarith [mul_div_assoc ((i : ℝ) + 1) (55267482437723 : ℝ) S48R]
  have hy1_ge : t1 ≤ (y1.toInt : ℝ) / S48R := by
    have := (div_lt_iff₀ hstepR_pos).mp hj_lt
    rw [hy1I, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one]; rw [hstep_val] at this
    linarith [mul_div_assoc ((j : ℝ) + 1) (55267482437723 : ℝ) S48R]
  have hstepI_nn : (0 : Int) ≤ 55267482437723 := by decide
  have hy0_ge0 : (0 : Int) ≤ y0.toInt := by rw [hy0I]; exact Int.mul_nonneg (Int.natCast_nonneg j) hstepI_nn
  have hy0_le15 : y0.toInt ≤ 15 * 55267482437723 := by
    rw [hy0I]; exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.le_pred_of_lt hj_lt16)) hstepI_nn
  have hx0_ge0 : (0 : Int) ≤ x0.toInt := by rw [hx0I]; exact Int.mul_nonneg (Int.natCast_nonneg i) hstepI_nn
  have hx0_le15 : x0.toInt ≤ 15 * 55267482437723 := by
    rw [hx0I]; exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.le_pred_of_lt hi_lt16)) hstepI_nn
  have h15_le_pi : 15 * (55267482437723 : Int) ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt := by
    rw [hpiI]; decide
  have hpi_le_max : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt + 1 ≤ (2 : Int) ^ 63 := by
    rw [hpiI]; decide
  have hsubX : (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0).toInt =
      NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt - y0.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub
      (Int.le_trans (by decide : -(2 : Int) ^ 63 ≤ 0) (Int.sub_nonneg_of_le (Int.le_trans hy0_le15 h15_le_pi)))
      (Int.le_trans (Int.add_le_add_right (Int.sub_le_self _ hy0_ge0) 1) hpi_le_max)
  have hsubY : (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0).toInt =
      NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt - x0.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub
      (Int.le_trans (by decide : -(2 : Int) ^ 63 ≤ 0) (Int.sub_nonneg_of_le (Int.le_trans hx0_le15 h15_le_pi)))
      (Int.le_trans (Int.add_le_add_right (Int.sub_le_self _ hx0_ge0) 1) hpi_le_max)
  set x1' : Int64 := min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 x1)
    (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0)
  set y1' : Int64 := min (min NativeKernel.VoronoiK2.Iv48Core.piHi48 y1)
    (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0)
  have hmin_toInt : ∀ a b : Int64, (min a b).toInt = min a.toInt b.toInt := fun a b => by
    change (if a ≤ b then a else b).toInt = min a.toInt b.toInt
    split_ifs with h
    · exact (min_eq_left (Int64.le_iff_toInt_le.mp h)).symm
    · exact (min_eq_right (le_of_not_ge fun h' => h (Int64.le_iff_toInt_le.mpr h'))).symm
  have hx_mem : nk48Contains ⟨x0, x1'⟩ t0 := by
    refine ⟨hx0_le, ?_⟩
    dsimp [trIv48]
    rw [hmin_toInt, hmin_toInt, hsubX, Int.cast_min, Int.cast_min, Int.cast_sub,
      min_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le,
      min_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le, sub_div]
    exact le_min (le_min (by linarith) hx1_ge) (by linarith)
  have hy_mem : nk48Contains ⟨y0, y1'⟩ t1 := by
    refine ⟨hy0_le, ?_⟩
    dsimp [trIv48]
    rw [hmin_toInt, hmin_toInt, hsubY, Int.cast_min, Int.cast_min, Int.cast_sub,
      min_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le,
      min_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le, sub_div]
    exact le_min (le_min (by linarith) hy1_ge) (by linarith)
  have hx_le : x0 ≤ x1' := Int64.le_iff_toInt_le.mpr <| by
    have h1 := (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp (hx_mem.1.trans hx_mem.2)
    exact_mod_cast h1
  have hy_le : y0 ≤ y1' := Int64.le_iff_toInt_le.mpr <| by
    have h1 := (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp (hy_mem.1.trans hy_mem.2)
    exact_mod_cast h1
  obtain ⟨idx, hidx', hbox⟩ := faceCoarseGrid48_exists_box hi_lt16 hij hx_le hy_le
  exact ⟨idx, hidx', by rw [hbox]; exact ⟨hx_mem, hy_mem⟩⟩


end DiskCovering.N30.Lower.Residual.Oracles.FastFaceCore
