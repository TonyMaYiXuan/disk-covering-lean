module

public import DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.FastFaceCore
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

namespace DiskCovering.N30.Lower.Residual.Oracles.FastFaceSoundness


open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.CoordinateMVT (Box2)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec faceLinC faceQuadA faceQuadB faceObj FaceDomain
   two_mul_sin_prod_eq_half_sin_two_sum)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (IsSymmetricFaceSpec)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (K2FaceCert)
open DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
  (trFIv ofFIv trBox2 toNKFaceSpec ofNKFaceSpec trIv48 ofIv48 trBox2_48)

open DiskCovering.N30.Lower.Residual.Oracles.FastFaceCore

/-! ### Shared `Iv48` Face Enclosure, Edge, Corner, MVT, and Tightening Lemmas -/

private theorem faceCoeffs48_encloses {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ht : FaceTrigValid48 b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2)
    {t0 t1 : ℝ} (hbt : nk48Box2Contains b t0 t1) (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1)
    (hsum : t0 + t1 ≤ Real.pi) :
    let sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
    let t2 := Real.pi - t0 - t1
    let cIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.p2Pi
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp0 b.x)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp1 b.y))
    let aIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2sq)
    let bIv0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 s0)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 s1))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 s2)
    let bF2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_1)) s0)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_0)) s1)
    let bF1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_2)) s0)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_0)) s2)
    let bF0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_2)) s1)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_1)) s2)
    let bIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter bIv0 bF2)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter bF1 bF0)
    let aFull := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2f (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2fsq)
    let bFull := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 s0)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 s1))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 s2f)
    nk48Encloses cIv (faceLinC sp t0 t1 t2) ∧
    nk48Encloses aIv (faceQuadA sp t0 t1 t2) ∧
    nk48Encloses bIv (faceQuadB sp t0 t1 t2) ∧
    nk48Encloses aFull (faceQuadA sp t0 t1 t2) ∧
    nk48Encloses bFull (faceQuadB sp t0 t1 t2) := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  set t2 := Real.pi - t0 - t1
  have htr := ht.dom hbt ht0 ht1 hsum
  have hf := ht.full hbt
  rcases htr with ⟨hs0, hs1, hs2, hs0sq, hs1sq, hs2sq, harea2, hs2f, hs2fsq, harea2f⟩
  rcases hf with ⟨_, _, hc1_0, _, _, hc1_1, _, _, hc1_2⟩
  have hbtri := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_b_tri_identity sp (t0 := t0) (t1 := t1) (t2 := t2) (by ring)
  have hcE : nk48Encloses _ (faceLinC sp t0 t1 t2) :=
    nk48_encloses_of_eq
      (nk48_add hpV.p2Pi (nk48_add (nk48_mul hpV.dp0 (nk48_encloses_of_contains hbt.1))
        (nk48_mul hpV.dp1 (nk48_encloses_of_contains hbt.2))))
      (by unfold faceLinC; dsimp only [t2]; ring)
  have haE : nk48Encloses _ (faceQuadA sp t0 t1 t2) :=
    nk48_add (nk48_add (nk48_add harea2 (nk48_mul hpV.l0 hs0sq)) (nk48_mul hpV.l1 hs1sq))
      (nk48_mul hpV.l2 hs2sq)
  have hb0E : nk48Encloses _ (faceQuadB sp t0 t1 t2) :=
    nk48_add (nk48_add (nk48_mul hpV.m0 hs0) (nk48_mul hpV.m1 hs1)) (nk48_mul hpV.m2 hs2)
  have hb2E : nk48Encloses _ (faceQuadB sp t0 t1 t2) :=
    nk48_encloses_of_eq
      (nk48_add (nk48_mul (nk48_add hpV.m0 (nk48_mul hpV.m2 hc1_1)) hs0)
        (nk48_mul (nk48_add hpV.m1 (nk48_mul hpV.m2 hc1_0)) hs1))
      hbtri.1.symm
  have hb1E : nk48Encloses _ (faceQuadB sp t0 t1 t2) :=
    nk48_encloses_of_eq
      (nk48_add (nk48_mul (nk48_add hpV.m0 (nk48_mul hpV.m1 hc1_2)) hs0)
        (nk48_mul (nk48_add hpV.m2 (nk48_mul hpV.m1 hc1_0)) hs2))
      hbtri.2.1.symm
  have hb0F : nk48Encloses _ (faceQuadB sp t0 t1 t2) :=
    nk48_encloses_of_eq
      (nk48_add (nk48_mul (nk48_add hpV.m1 (nk48_mul hpV.m0 hc1_2)) hs1)
        (nk48_mul (nk48_add hpV.m2 (nk48_mul hpV.m0 hc1_1)) hs2))
      hbtri.2.2.symm
  have haF : nk48Encloses _ (faceQuadA sp t0 t1 t2) :=
    nk48_add (nk48_add (nk48_add harea2f (nk48_mul hpV.l0 hs0sq)) (nk48_mul hpV.l1 hs1sq))
      (nk48_mul hpV.l2 hs2fsq)
  have hbF : nk48Encloses _ (faceQuadB sp t0 t1 t2) :=
    nk48_add (nk48_add (nk48_mul hpV.m0 hs0) (nk48_mul hpV.m1 hs1)) (nk48_mul hpV.m2 hs2f)
  exact ⟨hcE, haE, nk48_inter (nk48_inter hb0E hb2E) (nk48_inter hb1E hb0F), haF, hbF⟩

private theorem faceGrad48_encloses {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ht : FaceTrigValid48 b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2)
    {rhoIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {ρ u v : ℝ}
    (hρ : nk48Encloses rhoIv ρ) (huv : nk48Box2Contains b u v) :
    let sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
    let w := Real.pi - u - v
    let da0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s2_0)
    let da1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s2_1)
    let da2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2_2)
    let db0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_0
    let db1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_1
    let db2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_2
    let rho2Iv := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq rhoIv
    let gx := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp0
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rho2Iv (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da0 da2))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db0 db2)))
    let gy := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp1
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rho2Iv (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da1 da2))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db1 db2)))
    let g01 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub p48.dp0 p48.dp1)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rho2Iv (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da0 da1))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db0 db1)))
    nk48Encloses gx (((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
      ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
        (Real.cos (2 * w) + (sp.l2 : ℝ) * Real.sin (2 * w))) +
      ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos w)) ∧
    nk48Encloses gy (((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
      ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
        (Real.cos (2 * w) + (sp.l2 : ℝ) * Real.sin (2 * w))) +
      ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos w)) ∧
    nk48Encloses g01 (((sp.p0 : ℝ) - (sp.p1 : ℝ)) +
      ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
        (Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v))) +
      ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m1 : ℝ) * Real.cos v)) := by
  rcases ht.full huv with ⟨hc2_0, hs2_0, hc1_0, hc2_1, hs2_1, hc1_1, hc2_2, hs2_2, hc1_2⟩
  have hda0 := nk48_add hc2_0 (nk48_mul hpV.l0 hs2_0)
  have hda1 := nk48_add hc2_1 (nk48_mul hpV.l1 hs2_1)
  have hda2 := nk48_add hc2_2 (nk48_mul hpV.l2 hs2_2)
  have hdb0 := nk48_mul hpV.m0 hc1_0
  have hdb1 := nk48_mul hpV.m1 hc1_1
  have hdb2 := nk48_mul hpV.m2 hc1_2
  have hρ2 := nk48_sq hρ
  exact ⟨nk48_encloses_of_eq (nk48_add hpV.dp0 (nk48_add (nk48_mul hρ2 (nk48_sub hda0 hda2))
      (nk48_mul hρ (nk48_sub hdb0 hdb2)))) (by ring),
    nk48_encloses_of_eq (nk48_add hpV.dp1 (nk48_add (nk48_mul hρ2 (nk48_sub hda1 hda2))
      (nk48_mul hρ (nk48_sub hdb1 hdb2)))) (by ring),
    nk48_encloses_of_eq (nk48_add (nk48_sub hpV.dp0 hpV.dp1)
      (nk48_add (nk48_mul hρ2 (nk48_sub hda0 hda1)) (nk48_mul hρ (nk48_sub hdb0 hdb1)))) (by ring)⟩

private theorem evalFacePtCAB48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {ax ay : Int64}
    (hax0 : (0 : Int64) ≤ ax) (hax1 : ax ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48)
    (hay0 : (0 : Int64) ≤ ay) (hay1 : ay ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48) :
    let sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
    let axR : ℝ := (ax.toInt : ℝ) / S48R
    let ayR : ℝ := (ay.toInt : ℝ) / S48R
    let azR : ℝ := Real.pi - axR - ayR
    let res := NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax ay
    nk48Encloses res.1 (faceLinC sp axR ayR azR) ∧
    nk48Encloses res.2.1 (faceQuadA sp axR ayR azR) ∧
    nk48Encloses res.2.2 (faceQuadB sp axR ayR azR) := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  set axR : ℝ := (ax.toInt : ℝ) / S48R
  set ayR : ℝ := (ay.toInt : ℝ) / S48R
  set azR : ℝ := Real.pi - axR - ayR
  have hpiI : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt = 884279719003556 := by decide
  have h0 : (0 : Int64).toInt = 0 := rfl
  have haxI := Int64.le_iff_toInt_le.mp hax0
  have haxHI := Int64.le_iff_toInt_le.mp hax1
  have hayI := Int64.le_iff_toInt_le.mp hay0
  have hayHI := Int64.le_iff_toInt_le.mp hay1
  have hsumI : (ax + ay).toInt = ax.toInt + ay.toInt := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add] <;> omega
  have haxE : nk48Encloses ⟨ax, ax⟩ axR := nk48_encloses_of_contains (nk48_point ax)
  have hayE : nk48Encloses ⟨ay, ay⟩ ayR := nk48_encloses_of_contains (nk48_point ay)
  have hsumE : nk48Encloses ⟨ax + ay, ax + ay⟩ (axR + ayR) :=
    nk48_encloses_of_contains (by
      have heq : ((ax + ay).toInt : ℝ) / S48R = axR + ayR := by
        rw [hsumI, Int.cast_add, add_div]
      exact ⟨heq.le, heq.ge⟩)
  have ht2E : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
      NativeKernel.VoronoiK2.Iv48Core.Iv48.pi ⟨ax + ay, ax + ay⟩) azR :=
    nk48_encloses_of_eq (nk48_sub nk48_pi hsumE) (by dsimp [azR]; ring)
  have hs0 : nk48Encloses (if ax == (0 : Int64) then NativeKernel.VoronoiK2.Iv48Core.Iv48.zero
      else (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt ax).1) (Real.sin axR) := by
    split_ifs with h
    · have h0eq : ax = 0 := beq_iff_eq.mp h
      subst h0eq; simp only [axR, h0, Int.cast_zero, zero_div, Real.sin_zero]; exact nk48_zero
    · exact nk48_encloses_of_mem (nk48_sinCosPt ax).1
  have hs1 : nk48Encloses (if ay == (0 : Int64) then NativeKernel.VoronoiK2.Iv48Core.Iv48.zero
      else (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt ay).1) (Real.sin ayR) := by
    split_ifs with h
    · have h0eq : ay = 0 := beq_iff_eq.mp h
      subst h0eq; simp only [ayR, h0, Int.cast_zero, zero_div, Real.sin_zero]; exact nk48_zero
    · exact nk48_encloses_of_mem (nk48_sinCosPt ay).1
  have hs2 := nk48_sin ht2E
  dsimp only [NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48]
  refine ⟨nk48_encloses_of_eq (nk48_add hpV.p2Pi (nk48_add (nk48_mul hpV.dp0 haxE) (nk48_mul hpV.dp1 hayE)))
      (by unfold faceLinC; ring),
    nk48_add (nk48_add (nk48_add
        (nk48_encloses_of_eq (nk48_scale2 (nk48_mul (nk48_mul hs0 hs1) hs2)) (by ring))
        (nk48_mul hpV.l0 (nk48_sq hs0)))
        (nk48_mul hpV.l1 (nk48_sq hs1)))
      (nk48_mul hpV.l2 (nk48_sq hs2)),
    nk48_add (nk48_add (nk48_mul hpV.m0 hs0) (nk48_mul hpV.m1 hs1)) (nk48_mul hpV.m2 hs2)⟩

private theorem nk48_sum2_le {a b bound : Int64}
    (ha0 : -2305843009213693952 ≤ a.toInt) (ha1 : a.toInt ≤ 2305843009213693952)
    (hb0 : -2305843009213693952 ≤ b.toInt) (hb1 : b.toInt ≤ 2305843009213693952)
    (h : a + b ≤ bound) : a.toInt + b.toInt ≤ bound.toInt := by
  have h1 := Int64.le_iff_toInt_le.mp h
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)] at h1
  exact h1

private theorem nk48_sum3_le {a b c bound : Int64}
    (ha0 : -2305843009213693952 ≤ a.toInt) (ha1 : a.toInt ≤ 2305843009213693952)
    (hb0 : 0 ≤ b.toInt) (hb1 : b.toInt ≤ 2305843009213693952)
    (hc0 : 0 ≤ c.toInt) (hc1 : c.toInt ≤ 2305843009213693952)
    (h : a + b + c ≤ bound) : a.toInt + b.toInt + c.toInt ≤ bound.toInt := by
  have h1 := Int64.le_iff_toInt_le.mp h
  have hab : (a + b).toInt = a.toInt + b.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega), hab] at h1
  exact h1

private theorem nk48_quadMax01Upper_nonneg {aIv bIv : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {qm : Int64} (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv = some qm) :
    0 ≤ qm.toInt := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper at h
  dsimp only at h
  have hmaxL : ∀ x y : Int64, x ≤ max x y := fun x y => by
    change x ≤ if x ≤ y then y else x
    split_ifs with hx <;> [exact hx; exact Int64.le_refl _]
  have hbase : (0 : Int64) ≤ max (0 : Int64) (NativeKernel.VoronoiK2.Iv48Core.Iv48.add aIv bIv).hi := hmaxL _ _
  by_cases hv : (!(aIv.isValid && bIv.isValid &&
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add aIv bIv).isValid &&
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).isValid)) = true
  · rw [ite_eq_left hv] at h; cases h
  rw [ite_eq_right hv] at h
  by_cases h1 : (!(aIv.lo < (0 : Int64) && (0 : Int64) < bIv.hi &&
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo < (0 : Int64))) = true
  · rw [ite_eq_left h1] at h; exact Int64.le_iff_toInt_le.mp ((Option.some.inj h) ▸ hbase)
  rw [ite_eq_right h1] at h
  by_cases h2 : aIv.hi < (0 : Int64)
  · simp only [h2, ↓reduceIte] at h
    cases hd : NativeKernel.VoronoiK2.Iv48Core.Iv48.div (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq bIv)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleInt (-4) aIv) with
    | none =>
      rw [hd] at h; dsimp only at h
      exact Int64.le_iff_toInt_le.mp ((Option.some.inj h) ▸ Int64.le_trans hbase (hmaxL _ _))
    | some q =>
      rw [hd] at h; dsimp only at h
      exact Int64.le_iff_toInt_le.mp ((Option.some.inj h) ▸ Int64.le_trans hbase (hmaxL _ _))
  · simp only [h2, ↓reduceIte] at h
    exact Int64.le_iff_toInt_le.mp ((Option.some.inj h) ▸ Int64.le_trans hbase (hmaxL _ _))

private theorem quadMax01_le_algCap {a b ρ : ℝ}
    (ha : a < 0) (hb : 0 < b) (hba : b + 2 * a < 0) (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1) :
    a * ρ ^ 2 + b * ρ ≤ min (-a) (b / 2) := by
  have hv : a * ρ ^ 2 + b * ρ ≤ -(b ^ 2) / (4 * a) := by
    have hcomp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quad_compSq_eq (a := a) (b := b) (x := ρ) ha.ne
    have hsq : a * (ρ + b / (2 * a)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)
    rw [neg_div]; linarith
  have ht0 : 0 < -b / (2 * a) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have ht1 : -b / (2 * a) < 1 := by
    rw [div_lt_one_of_neg (by linarith)]; linarith
  have h1 : -(b ^ 2) / (4 * a) ≤ -a := by
    have : -(b ^ 2) / (4 * a) = (-a) * (-b / (2 * a)) ^ 2 := by field_simp [ha.ne]; ring
    rw [this]
    have hsq1 : (-b / (2 * a)) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h2 : -(b ^ 2) / (4 * a) ≤ b / 2 := by
    have : -(b ^ 2) / (4 * a) = (b / 2) * (-b / (2 * a)) := by field_simp [ha.ne]; ring
    rw [this]
    nlinarith
  exact hv.trans (le_min h1 h2)

private theorem nk48_quad_bounds_from_valid {u : Int64} {lSum mSum : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul lSum (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨u, u⟩))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul mSum ⟨u, u⟩)).isValid = true) :
    (⟨u, u⟩ : NativeKernel.VoronoiK2.Iv48Core.Iv48).isValid = true :=
  (nk48_mul_isValid (nk48_add_isValid h).2).2

private theorem hypEdge2Ok48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {tIv pFix pFree : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {uLo uHi : Int64} {t pf pfr u : ℝ}
    (hok : NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 tIv pFix pFree uLo uHi = true)
    (ht : nk48Encloses tIv t) (hpf : nk48Encloses pFix pf) (hpfr : nk48Encloses pFree pfr)
    (huLo : (uLo.toInt : ℝ) / S48R ≤ u) (huHi : u ≤ (uHi.toInt : ℝ) / S48R) :
    let sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
    pf * Real.pi + (pfr - pf) * t +
      ((sp.l0 : ℝ) + (sp.l1 : ℝ)) * u ^ 2 +
      ((sp.m0 : ℝ) + (sp.m1 : ℝ)) * u ≤ (bound48.toInt : ℝ) / S48R := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  set L : ℝ := (sp.l0 : ℝ) + (sp.l1 : ℝ)
  set M : ℝ := (sp.m0 : ℝ) + (sp.m1 : ℝ)
  set c0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul pFix NativeKernel.VoronoiK2.Iv48Core.Iv48.pi)
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub pFree pFix) tIv)
  set lSum := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.l0 p48.l1
  set mSum := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 p48.m1
  set uIv : NativeKernel.VoronoiK2.Iv48Core.Iv48 := ⟨uLo, uHi⟩
  set fLo := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul lSum (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨uLo, uLo⟩))
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul mSum ⟨uLo, uLo⟩)
  set fHi := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul lSum (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ⟨uHi, uHi⟩))
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul mSum ⟨uHi, uHi⟩)
  unfold NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 at hok
  dsimp only at hok
  by_cases h1 : (!(c0.isValid && lSum.isValid && mSum.isValid && (0 : Int64) ≤ uLo && uLo ≤ uHi)) = true
  · rw [ite_eq_left h1] at hok; cases hok
  rw [ite_eq_right h1] at hok
  have hvalid1 : (c0.isValid && lSum.isValid && mSum.isValid && (0 : Int64) ≤ uLo && uLo ≤ uHi) = true := by
    cases hc : c0.isValid && lSum.isValid && mSum.isValid && (0 : Int64) ≤ uLo && uLo ≤ uHi
    · exfalso; apply h1; exact congrArg Bool.not hc
    · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hvalid1
  rcases hvalid1 with ⟨hc0V, hlV, hmV, hu0, hu01⟩
  by_cases h2 : (!(fLo.isValid && fHi.isValid)) = true
  · rw [ite_eq_left h2] at hok; cases hok
  rw [ite_eq_right h2] at hok
  have hfV : fLo.isValid = true ∧ fHi.isValid = true := by
    cases hf1 : fLo.isValid <;> cases hf2 : fHi.isValid <;> rw [hf1, hf2] at h2
    · exact absurd rfl h2
    · exact absurd rfl h2
    · exact absurd rfl h2
    · exact ⟨rfl, rfl⟩
  have hc0E : nk48Encloses c0 (pf * Real.pi + (pfr - pf) * t) :=
    nk48_add (nk48_mul hpf nk48_pi) (nk48_mul (nk48_sub hpfr hpf) ht)
  have hc0_le := (nk48_le_of_valid hc0E hc0V).2
  have hlE : nk48Encloses lSum L := nk48_add hpV.l0 hpV.l1
  have hmE : nk48Encloses mSum M := nk48_add hpV.m0 hpV.m1
  have hlB := nk48_le_of_valid hlE hlV
  have hmB := nk48_le_of_valid hmE hmV
  set ulR : ℝ := (uLo.toInt : ℝ) / S48R
  set uhR : ℝ := (uHi.toInt : ℝ) / S48R
  have hul0 : 0 ≤ ulR := div_nonneg (by exact_mod_cast Int64.le_iff_toInt_le.mp hu0) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
  have huh0 : 0 ≤ uhR := hul0.trans (huLo.trans huHi)
  have hfLoE : nk48Encloses fLo (L * ulR ^ 2 + M * ulR) :=
    nk48_add (nk48_mul hlE (nk48_sq (nk48_encloses_of_contains (nk48_point uLo))))
      (nk48_mul hmE (nk48_encloses_of_contains (nk48_point uLo)))
  have hfHiE : nk48Encloses fHi (L * uhR ^ 2 + M * uhR) :=
    nk48_add (nk48_mul hlE (nk48_sq (nk48_encloses_of_contains (nk48_point uHi))))
      (nk48_mul hmE (nk48_encloses_of_contains (nk48_point uHi)))
  have hfLo_le := (nk48_le_of_valid hfLoE hfV.1).2
  have hfHi_le := (nk48_le_of_valid hfHiE hfV.2).2
  have hcheck_final : ∀ {qMax : Int64},
      L * u ^ 2 + M * u ≤ (qMax.toInt : ℝ) / S48R →
      (if c0.hi < NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ||
          NativeKernel.VoronoiK2.Iv48Core.LIM48 < c0.hi ||
          qMax < NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ||
          NativeKernel.VoronoiK2.Iv48Core.LIM48 < qMax then false
       else c0.hi + qMax ≤ bound48) = true →
      pf * Real.pi + (pfr - pf) * t + L * u ^ 2 + M * u ≤ (bound48.toInt : ℝ) / S48R := by
    intro qMax hq hfin
    by_cases hbad : (c0.hi < NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ||
        NativeKernel.VoronoiK2.Iv48Core.LIM48 < c0.hi ||
        qMax < NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 ||
        NativeKernel.VoronoiK2.Iv48Core.LIM48 < qMax) = true
    · rw [ite_eq_left hbad] at hfin; cases hfin
    rw [ite_eq_right hbad] at hfin; simp only [decide_eq_true_eq] at hfin
    have hnb : ¬(c0.hi < NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48) ∧
        ¬(NativeKernel.VoronoiK2.Iv48Core.LIM48 < c0.hi) ∧
        ¬(qMax < NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48) ∧
        ¬(NativeKernel.VoronoiK2.Iv48Core.LIM48 < qMax) := by
      rw [Bool.not_eq_true] at hbad; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
      exact ⟨hbad.1.1.1, hbad.1.1.2, hbad.1.2, hbad.2⟩
    have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
    have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
    have int64_not_lt_toInt : ∀ a b : Int64, ¬(a < b) → b.toInt ≤ a.toInt := fun a b h =>
      le_of_not_gt fun h' => h (Int64.lt_iff_toInt_lt.mpr h')
    have hc_lo : -2305843009213693952 ≤ c0.hi.toInt := by
      have := int64_not_lt_toInt _ _ hnb.1; rw [nk48_NEG_LIM48_eq, hNLIM] at this; exact this
    have hc_hi : c0.hi.toInt ≤ 2305843009213693952 := by
      have := int64_not_lt_toInt _ _ hnb.2.1; rw [nk48_LIM48_eq, hLIM] at this; exact this
    have hq_lo : -2305843009213693952 ≤ qMax.toInt := by
      have := int64_not_lt_toInt _ _ hnb.2.2.1; rw [nk48_NEG_LIM48_eq, hNLIM] at this; exact this
    have hq_hi : qMax.toInt ≤ 2305843009213693952 := by
      have := int64_not_lt_toInt _ _ hnb.2.2.2; rw [nk48_LIM48_eq, hLIM] at this; exact this
    have hsum := nk48_sum2_le hc_lo hc_hi hq_lo hq_hi hfin
    have hsumR : (c0.hi.toInt : ℝ) / S48R + (qMax.toInt : ℝ) / S48R ≤ (bound48.toInt : ℝ) / S48R := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hsum) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
    linarith
  have hmax_le : ∀ a b : Int64,
      max ((a.toInt : ℝ) / S48R) ((b.toInt : ℝ) / S48R) = ((max a b).toInt : ℝ) / S48R := fun a b => by
    change max _ _ = ((if a ≤ b then b else a).toInt : ℝ) / S48R
    split_ifs with h
    · exact max_eq_right (nk48_int64_toReal_le h)
    · exact max_eq_left (nk48_int64_toReal_le (Int64.le_iff_toInt_le.mpr (le_of_not_ge fun h' => h (Int64.le_iff_toInt_le.mpr h'))))
  -- Split on the 4 branches of qMaxOpt
  by_cases hA : (lSum.hi < (0 : Int64) && (0 : Int64) ≤ mSum.lo) = true
  · simp only [lSum, mSum] at hA
    simp only [hA, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
    have hL_neg : L < 0 := lt_of_le_of_lt hlB.2
      (div_neg_of_neg_of_pos (by exact_mod_cast Int64.lt_iff_toInt_lt.mp hA.1) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos)
    have hM_nn : 0 ≤ M := le_trans
      (div_nonneg (by exact_mod_cast Int64.le_iff_toInt_le.mp hA.2) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le) hmB.1
    set gLo := NativeKernel.VoronoiK2.Iv48Core.Iv48.add mSum
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 lSum) ⟨uLo, uLo⟩)
    set gHi := NativeKernel.VoronoiK2.Iv48Core.Iv48.add mSum
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 lSum) ⟨uHi, uHi⟩)
    have hderiv : ∀ x : ℝ, HasDerivAt (fun s => L * s ^ 2 + M * s) (M + 2 * L * x) x := fun x =>
      (((hasDerivAt_pow 2 x).const_mul L).add ((hasDerivAt_id x).const_mul M)).congr_deriv (by ring)
    by_cases hgl : (gLo.isValid && gLo.hi ≤ (0 : Int64)) = true
    · simp only [hgl, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgl
      have hgLoE : nk48Encloses gLo (M + 2 * L * ulR) :=
        nk48_add hmE (nk48_mul (nk48_scale2 hlE) (nk48_encloses_of_contains (nk48_point uLo)))
      have hgLo_le : M + 2 * L * ulR ≤ 0 := (nk48_le_of_valid hgLoE hgl.1).2.trans
        (by have := Int64.le_iff_toInt_le.mp hgl.2; have h := div_le_div_of_nonneg_right (by exact_mod_cast this : (gLo.hi.toInt : ℝ) ≤ 0) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le; simpa using h)
      have hq : L * u ^ 2 + M * u ≤ L * ulR ^ 2 + M * ulR := by
        have hm := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d (f := fun s => L * s ^ 2 + M * s)
          (f' := fun s => M + 2 * L * s) (lo := ulR) (hi := uhR) (a := ulR)
          (gLo := M + 2 * L * uhR) (gHi := 0) le_rfl (huLo.trans huHi) huLo huHi
          (fun t _ => hderiv t) (fun t ht => ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩)
        simpa using hm
      exact hcheck_final (hq.trans hfLo_le) hok
    · simp only [Bool.eq_false_iff.mpr hgl, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hgh : (gHi.isValid && (0 : Int64) ≤ gHi.lo) = true
      · simp only [hgh, ↓reduceIte] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hgh
        have hgHiE : nk48Encloses gHi (M + 2 * L * uhR) :=
          nk48_add hmE (nk48_mul (nk48_scale2 hlE) (nk48_encloses_of_contains (nk48_point uHi)))
        have hgHi_ge : 0 ≤ M + 2 * L * uhR := le_trans
          (by have := Int64.le_iff_toInt_le.mp hgh.2; have hd := div_le_div_of_nonneg_right (by exact_mod_cast this : (0 : ℝ) ≤ (gHi.lo.toInt : ℝ)) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le; simpa using hd) (nk48_le_of_valid hgHiE hgh.1).1
        have hq : L * u ^ 2 + M * u ≤ L * uhR ^ 2 + M * uhR := by
          have hm := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d (f := fun s => L * s ^ 2 + M * s)
            (f' := fun s => M + 2 * L * s) (lo := ulR) (hi := uhR) (a := uhR)
            (gLo := 0) (gHi := M + 2 * L * ulR) (huLo.trans huHi) le_rfl huLo huHi
            (fun t _ => hderiv t) (fun t ht => ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩)
          simpa using hm
        exact hcheck_final (hq.trans hfHi_le) hok
      · simp only [Bool.eq_false_iff.mpr hgh, Bool.false_eq_true, ↓reduceIte] at hok
        cases hdiv : NativeKernel.VoronoiK2.Iv48Core.Iv48.div
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq mSum)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleInt (-4) lSum) with
        | none =>
          simp only [lSum, mSum] at hdiv; rw [hdiv] at hok; cases hok
        | some v =>
          have hdiv' := hdiv; simp only [lSum, mSum] at hdiv'
          rw [hdiv'] at hok; dsimp only at hok
          by_cases hv : v.isValid = true
          · rw [ite_eq_left hv] at hok
            have hdv := nk48_div (nk48_sq hmE) (nk48_scaleInt (by decide) hlE) hdiv
            have hv_le : -(M ^ 2) / (4 * L) ≤ (v.hi.toInt : ℝ) / S48R := by
              have h := (nk48_le_of_valid (nk48_encloses_of_mem hdv.1) hv).2
              have heq : M ^ 2 / (((-4 : Int64).toInt : ℝ) * L) = -(M ^ 2) / (4 * L) := by
                have h4 : ((-4 : Int64).toInt : ℝ) = -4 := by norm_num
                rw [h4, show (-4 : ℝ) * L = -(4 * L) by ring, div_neg, neg_div]
              linarith
            have hcomp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quad_compSq_eq (a := L) (b := M) (x := u) hL_neg.ne
            have hsq : L * (u + M / (2 * L)) ^ 2 ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hL_neg.le (sq_nonneg _)
            have hq : L * u ^ 2 + M * u ≤ ((max (max fLo.hi fHi.hi) v.hi).toInt : ℝ) / S48R := by
              rw [← hmax_le, ← hmax_le]
              exact le_trans (by rw [neg_div]; linarith : L * u ^ 2 + M * u ≤ -(M ^ 2) / (4 * L))
                (hv_le.trans (le_max_right _ _))
            exact hcheck_final hq hok
          · rw [ite_eq_right hv] at hok; cases hok
  · have hAF := Bool.eq_false_iff.mpr hA; simp only [lSum, mSum] at hAF
    simp only [hAF, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hB : (0 : Int64) ≤ lSum.lo
    · have hB' := hB; simp only [lSum] at hB'; rw [ite_eq_left hB'] at hok
      have hL_nn : 0 ≤ L := le_trans
        (div_nonneg (by exact_mod_cast Int64.le_iff_toInt_le.mp hB)
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le) hlB.1
      have hconv : L * u ^ 2 + M * u ≤ max (L * ulR ^ 2 + M * ulR) (L * uhR ^ 2 + M * uhR) := by
        have h1 : (uhR - u) * (u - ulR) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        by_cases hlen : uhR = ulR
        · have : u = ulR := by linarith
          subst this; exact le_max_left _ _
        · have hpos : 0 < uhR - ulR := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr hlen))
          set w : ℝ := (u - ulR) / (uhR - ulR)
          have hw0 : 0 ≤ w := div_nonneg (by linarith) hpos.le
          have hw1 : w ≤ 1 := (div_le_one hpos).mpr (by linarith)
          have hu_eq : u = (1 - w) * ulR + w * uhR := by dsimp [w]; field_simp [hpos.ne']; ring
          have hdiff : (1 - w) * (L * ulR ^ 2 + M * ulR) + w * (L * uhR ^ 2 + M * uhR) -
              (L * u ^ 2 + M * u) = L * w * (1 - w) * (uhR - ulR) ^ 2 := by rw [hu_eq]; ring
          have hnn : 0 ≤ L * w * (1 - w) * (uhR - ulR) ^ 2 := by
            exact mul_nonneg (mul_nonneg (mul_nonneg hL_nn hw0) (sub_nonneg.mpr hw1)) (sq_nonneg _)
          have hblend : (1 - w) * (L * ulR ^ 2 + M * ulR) + w * (L * uhR ^ 2 + M * uhR) ≤
              max (L * ulR ^ 2 + M * ulR) (L * uhR ^ 2 + M * uhR) := by
            have ha := le_max_left (L * ulR ^ 2 + M * ulR) (L * uhR ^ 2 + M * uhR)
            have hb := le_max_right (L * ulR ^ 2 + M * ulR) (L * uhR ^ 2 + M * uhR)
            nlinarith
          linarith
      have hq : L * u ^ 2 + M * u ≤ ((max fLo.hi fHi.hi).toInt : ℝ) / S48R := by
        rw [← hmax_le]
        exact hconv.trans (max_le_max hfLo_le hfHi_le)
      exact hcheck_final hq hok
    · have hB' := hB; simp only [lSum] at hB'; rw [ite_eq_right hB'] at hok
      by_cases hC : (lSum.hi ≤ (0 : Int64) && mSum.hi ≤ (0 : Int64)) = true
      · have hC' := hC; simp only [lSum, mSum] at hC'; rw [ite_eq_left hC'] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
        have hL_np : L ≤ 0 := hlB.2.trans (by have := Int64.le_iff_toInt_le.mp hC.1; have hd := div_le_div_of_nonneg_right (by exact_mod_cast this : (lSum.hi.toInt : ℝ) ≤ 0) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le; simpa using hd)
        have hM_np : M ≤ 0 := hmB.2.trans (by have := Int64.le_iff_toInt_le.mp hC.2; have hd := div_le_div_of_nonneg_right (by exact_mod_cast this : (mSum.hi.toInt : ℝ) ≤ 0) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le; simpa using hd)
        have hq : L * u ^ 2 + M * u ≤ L * ulR ^ 2 + M * ulR := by
          have : L * u ^ 2 + M * u - (L * ulR ^ 2 + M * ulR) =
              (u - ulR) * (L * (u + ulR) + M) := by ring
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u - ulR by linarith)
            (show L * (u + ulR) + M ≤ 0 by nlinarith)]
        exact hcheck_final (hq.trans hfLo_le) hok
      · have hC' := hC; simp only [lSum, mSum] at hC'; rw [ite_eq_right hC'] at hok
        set qIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul lSum (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq uIv))
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul mSum uIv)
        by_cases hqv : qIv.isValid = true
        · simp only [hqv, ↓reduceIte] at hok
          have hqE : nk48Encloses qIv (L * u ^ 2 + M * u) :=
            nk48_add (nk48_mul hlE (nk48_sq (nk48_encloses_of_contains ⟨huLo, huHi⟩)))
              (nk48_mul hmE (nk48_encloses_of_contains ⟨huLo, huHi⟩))
          exact hcheck_final (nk48_le_of_valid hqE hqv).2 hok
        · rw [ite_eq_right hqv] at hok; cases hok


private theorem nk48_sq_isValid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq a).isValid = true) : a.isValid = true := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sq at h
  cases ha : a.isValid
  · simp only [ha, Bool.not_false, ↓reduceIte, nk48_bad_isValid] at h; cases h
  · rfl

private theorem nk48_aIv_s_isValid {area2 l0 l1 l2 s0sq s1sq s2sq : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul l0 s0sq))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul l1 s1sq))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul l2 s2sq)).isValid = true) :
    s0sq.isValid = true ∧ s1sq.isValid = true ∧ s2sq.isValid = true := by
  have h1 := nk48_add_isValid h
  have h2 := nk48_add_isValid h1.1
  have h3 := nk48_add_isValid h2.1
  exact ⟨(nk48_mul_isValid h3.2).2, (nk48_mul_isValid h2.2).2, (nk48_mul_isValid h1.2).2⟩

private theorem nk48_clampNonneg_isValid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg a)).isValid = true) :
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg a).isValid = true :=
  nk48_sq_isValid h

private theorem nk48_real_div_eq_of_eq {a b : Int64} (h : a = b) :
    (a.toInt : ℝ) / S48R = (b.toInt : ℝ) / S48R := by rw [h]

private theorem faceHypPairOk48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48} (hbD : FaceBox48Dom b)
    {gx gy s0 s1 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hgxV : gx.isValid = true) (hgyV : gy.isValid = true)
    (hs0V : s0.isValid = true) (hs1V : s1.isValid = true)
    {ρ t0 t1 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hbt : nk48Box2Contains b t0 t1) (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (hsum : t0 + t1 ≤ Real.pi)
    (hs0 : nk48Encloses s0 (Real.sin t0)) (hs1 : nk48Encloses s1 (Real.sin t1))
    (hgx : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gx (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) +
        ρ ^ 2 * ((Real.cos (2 * u) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * (Real.pi - u - v)) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m0 : ℝ) * Real.cos u -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) * Real.cos (Real.pi - u - v))))
    (hgy : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gy (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) +
        ρ ^ 2 * ((Real.cos (2 * v) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l1 : ℝ) * Real.sin (2 * v)) -
          (Real.cos (2 * (Real.pi - u - v)) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m1 : ℝ) * Real.cos v -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) * Real.cos (Real.pi - u - v))))
    {u0I u1I : Int64}
    (hu0 : (u0I = 0) ∨ (u0I = s0.lo ∧ ρ = 1))
    (hu1 : (u1I = 0) ∨ (u1I = s1.lo ∧ ρ = 1))
    (hhyp : ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gy.lo &&
        NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.x p48.p1 p48.p0 u0I s0.hi) ||
      (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gx.lo &&
        NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.y p48.p0 p48.p1 u1I s1.hi)) = true) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 (Real.pi - t0 - t1) ≤
      (bound48.toInt : ℝ) / S48R := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  have hpi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.2
  have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
  have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
  have hxb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.xv)
  have hyb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.yv)
  dsimp [trIv48] at hxb hyb hbt
  rcases Bool.or_eq_true_iff.mp hhyp with hL | hR
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
    rcases hL with ⟨⟨hsum_ge, hgy0⟩, hedge⟩
    have hsumR : Real.pi ≤ (b.x.lo.toInt : ℝ) / S48R + (b.y.hi.toInt : ℝ) / S48R := by
      have h1 := Int64.le_iff_toInt_le.mp hsum_ge
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)] at h1
      have h2 := div_le_div_of_nonneg_right
        (by exact_mod_cast h1 : (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) ≤ (b.x.lo.toInt : ℝ) + (b.y.hi.toInt : ℝ))
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
      rw [add_div] at h2; exact hpi.trans h2
    have htop_le : Real.pi - t0 ≤ (b.y.hi.toInt : ℝ) / S48R := by linarith [show (b.x.lo.toInt : ℝ) / S48R ≤ t0 from hbt.1.1, hsumR]
    have hmono : faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤ faceObj sp ρ t0 (Real.pi - t0) 0 := by
      have h1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d (f := fun v => faceObj sp ρ t0 v (Real.pi - t0 - v))
        (f' := fun v => ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
          ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
            (Real.cos (2 * (Real.pi - t0 - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - v)))) +
          ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - t0 - v)))
        (lo := t1) (hi := Real.pi - t0) (a := Real.pi - t0)
        (gLo := 0) (gHi := (gy.hi.toInt : ℝ) / S48R)
        (by linarith) le_rfl le_rfl (by linarith)
        (fun v _ => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_faceObj_t1 sp ρ t0 v)
        (fun v hv => by
          have hbv : nk48Box2Contains b t0 v := ⟨hbt.1, ⟨hbt.2.1.trans hv.1, hv.2.trans htop_le⟩⟩
          have hg := nk48_le_of_valid (hgy t0 v hbv) hgyV
          have h0 : (0 : ℝ) ≤ (gy.lo.toInt : ℝ) / S48R :=
            div_nonneg (by exact_mod_cast Int64.le_iff_toInt_le.mp hgy0) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
          exact ⟨h0.trans hg.1, hg.2⟩)
      have hsub : Real.pi - t0 - (Real.pi - t0) = 0 := by ring
      simpa [hsub] using h1
    have hval_eq : faceObj sp ρ t0 (Real.pi - t0) 0 =
        (sp.p1 : ℝ) * Real.pi + ((sp.p0 : ℝ) - (sp.p1 : ℝ)) * t0 +
        ((sp.l0 : ℝ) + (sp.l1 : ℝ)) * (ρ * Real.sin t0) ^ 2 +
        ((sp.m0 : ℝ) + (sp.m1 : ℝ)) * (ρ * Real.sin t0) := by
      unfold faceObj faceLinC faceQuadA faceQuadB
      rw [Real.sin_pi_sub, Real.sin_zero]; ring
    have hs0B := nk48_le_of_valid hs0 hs0V
    have hsin_nn : 0 ≤ Real.sin t0 := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
    have hu_hi : ρ * Real.sin t0 ≤ (s0.hi.toInt : ℝ) / S48R := by nlinarith [hs0B.2]
    have hu_lo : (u0I.toInt : ℝ) / S48R ≤ ρ * Real.sin t0 := by
      rcases hu0 with rfl | ⟨rfl, rfl⟩
      · simpa using mul_nonneg hρ0 hsin_nn
      · simpa using hs0B.1
    exact hmono.trans ((le_of_eq hval_eq).trans
      (hypEdge2Ok48_sound hpV hedge (nk48_encloses_of_contains hbt.1) hpV.p1 hpV.p0 hu_lo hu_hi))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
    rcases hR with ⟨⟨hsum_ge, hgx0⟩, hedge⟩
    have hsumR : Real.pi ≤ (b.x.hi.toInt : ℝ) / S48R + (b.y.lo.toInt : ℝ) / S48R := by
      have h1 := Int64.le_iff_toInt_le.mp hsum_ge
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)] at h1
      have h2 := div_le_div_of_nonneg_right
        (by exact_mod_cast h1 : (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) ≤ (b.x.hi.toInt : ℝ) + (b.y.lo.toInt : ℝ))
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
      rw [add_div] at h2; exact hpi.trans h2
    have htop_le : Real.pi - t1 ≤ (b.x.hi.toInt : ℝ) / S48R := by linarith [show (b.y.lo.toInt : ℝ) / S48R ≤ t1 from hbt.2.1, hsumR]
    have hmono : faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤ faceObj sp ρ (Real.pi - t1) t1 0 := by
      have h1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d (f := fun u => faceObj sp ρ u t1 (Real.pi - u - t1))
        (f' := fun u => ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
          ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
            (Real.cos (2 * (Real.pi - u - t1)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - t1)))) +
          ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - t1)))
        (lo := t0) (hi := Real.pi - t1) (a := Real.pi - t1)
        (gLo := 0) (gHi := (gx.hi.toInt : ℝ) / S48R)
        (by linarith) le_rfl le_rfl (by linarith)
        (fun u _ => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_faceObj_t0 sp ρ u t1)
        (fun u hu => by
          have hbu : nk48Box2Contains b u t1 := ⟨⟨hbt.1.1.trans hu.1, hu.2.trans htop_le⟩, hbt.2⟩
          have hg := nk48_le_of_valid (hgx u t1 hbu) hgxV
          have h0 : (0 : ℝ) ≤ (gx.lo.toInt : ℝ) / S48R :=
            div_nonneg (by exact_mod_cast Int64.le_iff_toInt_le.mp hgx0) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
          exact ⟨h0.trans hg.1, hg.2⟩)
      have hsub : Real.pi - t1 - t1 = Real.pi - t1 - t1 := rfl
      have hz : Real.pi - (Real.pi - t1) - t1 = 0 := by ring
      simpa [hz] using h1
    have hval_eq : faceObj sp ρ (Real.pi - t1) t1 0 =
        (sp.p0 : ℝ) * Real.pi + ((sp.p1 : ℝ) - (sp.p0 : ℝ)) * t1 +
        ((sp.l0 : ℝ) + (sp.l1 : ℝ)) * (ρ * Real.sin t1) ^ 2 +
        ((sp.m0 : ℝ) + (sp.m1 : ℝ)) * (ρ * Real.sin t1) := by
      unfold faceObj faceLinC faceQuadA faceQuadB
      rw [Real.sin_pi_sub, Real.sin_zero]; ring
    have hs1B := nk48_le_of_valid hs1 hs1V
    have hsin_nn : 0 ≤ Real.sin t1 := Real.sin_nonneg_of_nonneg_of_le_pi ht1 (by linarith)
    have hu_hi : ρ * Real.sin t1 ≤ (s1.hi.toInt : ℝ) / S48R := by nlinarith [hs1B.2]
    have hu_lo : (u1I.toInt : ℝ) / S48R ≤ ρ * Real.sin t1 := by
      rcases hu1 with rfl | ⟨rfl, rfl⟩
      · simpa using mul_nonneg hρ0 hsin_nn
      · simpa using hs1B.1
    exact hmono.trans ((le_of_eq hval_eq).trans
      (hypEdge2Ok48_sound hpV hedge (nk48_encloses_of_contains hbt.2) hpV.p0 hpV.p1 hu_lo hu_hi))

private theorem faceCornerOk48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {gx gy g01 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hgxV : gx.isValid = true) (hgyV : gy.isValid = true)
    {ρ t0 t1 : ℝ} (hbt : nk48Box2Contains b t0 t1)
    (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (hsum : t0 + t1 ≤ Real.pi)
    (hgx : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gx (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) +
        ρ ^ 2 * ((Real.cos (2 * u) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * (Real.pi - u - v)) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m0 : ℝ) * Real.cos u -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) * Real.cos (Real.pi - u - v))))
    (hgy : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gy (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) +
        ρ ^ 2 * ((Real.cos (2 * v) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l1 : ℝ) * Real.sin (2 * v)) -
          (Real.cos (2 * (Real.pi - u - v)) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m1 : ℝ) * Real.cos v -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) * Real.cos (Real.pi - u - v))))
    (hg01 : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses g01 (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) +
        ρ ^ 2 * ((Real.cos (2 * u) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * v) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l1 : ℝ) * Real.sin (2 * v))) +
        ρ * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m0 : ℝ) * Real.cos u -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m1 : ℝ) * Real.cos v)))
    (hc : (((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
          p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
        g01.isValid && g01.hi ≤ (0 : Int64) && (0 : Int64) ≤ gy.lo) ||
      ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
          p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
        g01.isValid && (0 : Int64) ≤ g01.lo && (0 : Int64) ≤ gx.lo)) = true) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 (Real.pi - t0 - t1) ≤
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) * Real.pi := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  have hpi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.2
  have h0I : (0 : Int64).toInt = 0 := rfl
  rcases Bool.or_eq_true_iff.mp hc with hL | hR
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
    rcases hL with ⟨⟨⟨⟨⟨⟨hxlo, hyhi⟩, hdp1l⟩, hdp1h⟩, hg01V⟩, hg01hi⟩, hgylo⟩
    have hp12 : (sp.p1 : ℝ) = (sp.p2 : ℝ) := by
      have hb := nk48_le_of_valid hpV.dp1 hpV.dp1V
      rw [hdp1l, hdp1h, h0I] at hb; simp only [Int.cast_zero, zero_div] at hb; linarith
    have h0eq : (b.x.lo.toInt : ℝ) / S48R = 0 := by rw [hxlo, h0I]; simp
    have hsub : ∀ u v, u ∈ Set.Icc 0 ((b.x.hi.toInt : ℝ) / S48R) →
        v ∈ Set.Icc ((b.y.lo.toInt : ℝ) / S48R) ((b.y.hi.toInt : ℝ) / S48R) →
        nk48Box2Contains b u v := fun u v hu hv =>
      ⟨⟨by dsimp [trIv48]; rw [h0eq]; exact hu.1, hu.2⟩, hv⟩
    exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_tied_corner_mvt_0Pi sp ht0 hbt.1.2 hbt.2.1 hsum
      (hpi.trans (nk48_int64_toReal_le hyhi)) hp12
      (fun u hu v hv => (nk48_le_of_valid (hg01 u v (hsub u v hu hv)) hg01V).2.trans
        (by have := Int64.le_iff_toInt_le.mp hg01hi; have h := div_le_div_of_nonneg_right (by exact_mod_cast this : (g01.hi.toInt : ℝ) ≤ 0) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le; simpa using h))
      (fun u hu v hv => le_trans
        (by have := Int64.le_iff_toInt_le.mp hgylo; have hd := div_le_div_of_nonneg_right (by exact_mod_cast this : (0 : ℝ) ≤ (gy.lo.toInt : ℝ)) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le; simpa using hd)
        (nk48_le_of_valid (hgy u v (hsub u v hu hv)) hgyV).1)
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hR
    rcases hR with ⟨⟨⟨⟨⟨⟨hxhi, hylo⟩, hdp0l⟩, hdp0h⟩, hg01V⟩, hg01lo⟩, hgxlo⟩
    have hp02 : (sp.p0 : ℝ) = (sp.p2 : ℝ) := by
      have hb := nk48_le_of_valid hpV.dp0 hpV.dp0V
      rw [hdp0l, hdp0h, h0I] at hb; simp only [Int.cast_zero, zero_div] at hb; linarith
    have h0eq : (b.y.lo.toInt : ℝ) / S48R = 0 := by rw [hylo, h0I]; simp
    have hsub : ∀ u v, u ∈ Set.Icc ((b.x.lo.toInt : ℝ) / S48R) ((b.x.hi.toInt : ℝ) / S48R) →
        v ∈ Set.Icc 0 ((b.y.hi.toInt : ℝ) / S48R) →
        nk48Box2Contains b u v := fun u v hu hv =>
      ⟨hu, ⟨by dsimp [trIv48]; rw [h0eq]; exact hv.1, hv.2⟩⟩
    exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_tied_corner_mvt_Pi0 sp hbt.1.1 ht1 hbt.2.2 hsum
      (hpi.trans (nk48_int64_toReal_le hxhi)) hp02
      (fun u hu v hv => le_trans
        (by have := Int64.le_iff_toInt_le.mp hg01lo; have hd := div_le_div_of_nonneg_right (by exact_mod_cast this : (0 : ℝ) ≤ (g01.lo.toInt : ℝ)) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le; simpa using hd)
        (nk48_le_of_valid (hg01 u v (hsub u v hu hv)) hg01V).1)
      (fun u hu v hv => le_trans
        (by have := Int64.le_iff_toInt_le.mp hgxlo; have hd := div_le_div_of_nonneg_right (by exact_mod_cast this : (0 : ℝ) ≤ (gx.lo.toInt : ℝ)) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le; simpa using hd)
        (nk48_le_of_valid (hgx u v (hsub u v hu hv)) hgxV).1)

private theorem faceExactCorner48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48} (hbD : FaceBox48Dom b)
    {gx gy : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hgxV : gx.isValid = true) (hgyV : gy.isValid = true)
    {ax ay : Int64}
    (hax : b.x.lo ≤ ax ∧ ax ≤ b.x.hi) (hay : b.y.lo ≤ ay ∧ ay ≤ b.y.hi)
    (hrx : NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gx ax = 0)
    (hry : NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gy ay = 0)
    {ρ t0 t1 : ℝ} (hbt : nk48Box2Contains b t0 t1)
    (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (hsum : t0 + t1 ≤ Real.pi)
    (hgx : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gx (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) +
        ρ ^ 2 * ((Real.cos (2 * u) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * (Real.pi - u - v)) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m0 : ℝ) * Real.cos u -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) * Real.cos (Real.pi - u - v))))
    (hgy : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gy (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) +
        ρ ^ 2 * ((Real.cos (2 * v) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l1 : ℝ) * Real.sin (2 * v)) -
          (Real.cos (2 * (Real.pi - u - v)) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m1 : ℝ) * Real.cos v -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) * Real.cos (Real.pi - u - v))))
    (hcat : ((ax == (0 : Int64) && ay == (0 : Int64)) ||
      (ax == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ay &&
        p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) ||
      (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ax && ay == (0 : Int64) &&
        p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64))) = true) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 (Real.pi - t0 - t1) ≤
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) * Real.pi := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  have hpi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.2
  have h0I : (0 : Int64).toInt = 0 := rfl
  have hgx_np : ax.toInt < b.x.hi.toInt → gx.hi.toInt ≤ 0 :=
    nk48_mvtRem_zero_hi_le_zero hax hbD.xv hgxV hrx
  have hgx_nn : b.x.lo.toInt < ax.toInt → 0 ≤ gx.lo.toInt :=
    nk48_mvtRem_zero_lo_ge_zero hax hbD.xv hgxV hrx
  have hgy_np : ay.toInt < b.y.hi.toInt → gy.hi.toInt ≤ 0 :=
    nk48_mvtRem_zero_hi_le_zero hay hbD.yv hgyV hry
  have hgy_nn : b.y.lo.toInt < ay.toInt → 0 ≤ gy.lo.toInt :=
    nk48_mvtRem_zero_lo_ge_zero hay hbD.yv hgyV hry
  have hcast_le : ∀ z : Int64, z.toInt ≤ 0 → (z.toInt : ℝ) / S48R ≤ 0 := fun z hz =>
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hz) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
  have hcast_ge : ∀ z : Int64, 0 ≤ z.toInt → 0 ≤ (z.toInt : ℝ) / S48R := fun z hz =>
    div_nonneg (by exact_mod_cast hz) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
  rcases Bool.or_eq_true_iff.mp hcat with h12 | h3
  · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
    · -- Corner (0, 0, π)
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      have h0x : b.x.lo = 0 := int64_le_antisymm hax.1 hbD.x0
      have h0y : b.y.lo = 0 := int64_le_antisymm hay.1 hbD.y0
      have hbx0 : (0 : ℝ) ∈ Set.Icc ((b.x.lo.toInt : ℝ) / S48R) ((b.x.hi.toInt : ℝ) / S48R) := by
        rw [h0x, h0I]; simp only [Int.cast_zero, zero_div]
        exact ⟨le_rfl, div_nonneg (by exact_mod_cast Int64.le_iff_toInt_le.mp hax.2) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le⟩
      have hby0 : (0 : ℝ) ∈ Set.Icc ((b.y.lo.toInt : ℝ) / S48R) ((b.y.hi.toInt : ℝ) / S48R) := by
        rw [h0y, h0I]; simp only [Int.cast_zero, zero_div]
        exact ⟨le_rfl, div_nonneg (by exact_mod_cast Int64.le_iff_toInt_le.mp hay.2) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le⟩
      have step1 : faceObj sp ρ t0 t1 (Real.pi - t0 - t1) ≤ faceObj sp ρ 0 t1 (Real.pi - 0 - t1) := by
        by_cases hlt : (0 : Int64).toInt < b.x.hi.toInt
        · have hm := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d (f := fun u => faceObj sp ρ u t1 (Real.pi - u - t1))
            (f' := fun u => ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
              ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
                (Real.cos (2 * (Real.pi - u - t1)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - t1)))) +
              ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - t1)))
            (lo := 0) (hi := t0) (a := 0) (gLo := (gx.lo.toInt : ℝ) / S48R) (gHi := 0)
            le_rfl ht0 ht0 le_rfl (fun u _ => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_faceObj_t0 sp ρ u t1)
            (fun u hu => by
              have hbu : nk48Box2Contains b u t1 :=
                ⟨⟨hbx0.1.trans hu.1, hu.2.trans hbt.1.2⟩, hbt.2⟩
              have hg := nk48_le_of_valid (hgx u t1 hbu) hgxV
              exact ⟨hg.1, hg.2.trans (hcast_le _ (hgx_np hlt))⟩)
          simpa using hm
        · have hxhi0 : b.x.hi.toInt ≤ 0 := le_of_not_gt hlt
          have ht0_eq : t0 = 0 := le_antisymm (hbt.1.2.trans (hcast_le _ hxhi0)) ht0
          rw [ht0_eq]
      have step2 : faceObj sp ρ 0 t1 (Real.pi - 0 - t1) ≤ faceObj sp ρ 0 0 (Real.pi - 0 - 0) := by
        by_cases hlt : (0 : Int64).toInt < b.y.hi.toInt
        · have hm := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d (f := fun v => faceObj sp ρ 0 v (Real.pi - 0 - v))
            (f' := fun v => ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
              ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
                (Real.cos (2 * (Real.pi - 0 - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - 0 - v)))) +
              ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - 0 - v)))
            (lo := 0) (hi := t1) (a := 0) (gLo := (gy.lo.toInt : ℝ) / S48R) (gHi := 0)
            le_rfl ht1 ht1 le_rfl (fun v _ => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_faceObj_t1 sp ρ 0 v)
            (fun v hv => by
              have hbv : nk48Box2Contains b 0 v :=
                ⟨hbx0, ⟨hby0.1.trans hv.1, hv.2.trans hbt.2.2⟩⟩
              have hg := nk48_le_of_valid (hgy 0 v hbv) hgyV
              exact ⟨hg.1, hg.2.trans (hcast_le _ (hgy_np hlt))⟩)
          simpa using hm
        · have hyhi0 : b.y.hi.toInt ≤ 0 := le_of_not_gt hlt
          have ht1_eq : t1 = 0 := le_antisymm (hbt.2.2.trans (hcast_le _ hyhi0)) ht1
          rw [ht1_eq]
      have h00 : faceObj sp ρ 0 0 (Real.pi - 0 - 0) = (sp.p2 : ℝ) * Real.pi := by
        simp [faceObj, faceLinC, faceQuadA, faceQuadB]
      linarith
    · -- Corner (0, π, 0) with p1 = p2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      rcases h2 with ⟨⟨⟨rfl, hayhi⟩, hdp1l⟩, hdp1h⟩
      have hp12 : (sp.p1 : ℝ) = (sp.p2 : ℝ) := by
        have hb := nk48_le_of_valid hpV.dp1 hpV.dp1V
        rw [hdp1l, hdp1h, h0I] at hb; simp only [Int.cast_zero, zero_div] at hb; linarith
      have h0x : b.x.lo = 0 := int64_le_antisymm hax.1 hbD.x0
      have hyhi_pi : Real.pi ≤ (b.y.hi.toInt : ℝ) / S48R :=
        hpi.trans (nk48_int64_toReal_le (Int64.le_trans hayhi hay.2))
      by_cases hylt : b.y.lo.toInt < ay.toInt
      · have hgy_ge : ∀ u v, nk48Box2Contains b u v →
            0 ≤ ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
              ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
                (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
              ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v)) := fun u v huv =>
          (hcast_ge _ (hgy_nn hylt)).trans (nk48_le_of_valid (hgy u v huv) hgyV).1
        by_cases hxlt : (0 : Int64).toInt < b.x.hi.toInt
        · have hgx_le : ∀ u v, nk48Box2Contains b u v →
              ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
                ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
                  (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
                ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v)) ≤ 0 := fun u v huv =>
            (nk48_le_of_valid (hgx u v huv) hgxV).2.trans (hcast_le _ (hgx_np hxlt))
          exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_tied_corner_mvt_0Pi sp ht0 hbt.1.2 hbt.2.1 hsum hyhi_pi hp12
            (fun u hu v hv => by
              have huv : nk48Box2Contains b u v := ⟨⟨by dsimp [trIv48]; rw [h0x, h0I]; simpa using hu.1, hu.2⟩, hv⟩
              linarith [hgx_le u v huv, hgy_ge u v huv, hp12])
            (fun u hu v hv =>
              hgy_ge u v ⟨⟨by dsimp [trIv48]; rw [h0x, h0I]; simpa using hu.1, hu.2⟩, hv⟩)
        · have ht0_eq : t0 = 0 := le_antisymm (hbt.1.2.trans (hcast_le _ (le_of_not_gt hxlt))) ht0
          rw [ht0_eq]
          have hm := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d (f := fun v => faceObj sp ρ 0 v (Real.pi - 0 - v))
            (f' := fun v => ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
              ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
                (Real.cos (2 * (Real.pi - 0 - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - 0 - v)))) +
              ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - 0 - v)))
            (lo := t1) (hi := Real.pi) (a := Real.pi) (gLo := 0) (gHi := (gy.hi.toInt : ℝ) / S48R)
            (by linarith) le_rfl le_rfl (by linarith)
            (fun v _ => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_faceObj_t1 sp ρ 0 v)
            (fun v hv => by
              have huv : nk48Box2Contains b 0 v :=
                ⟨⟨by dsimp [trIv48]; rw [h0x, h0I]; simp, by rw [← ht0_eq]; exact hbt.1.2⟩,
                 ⟨hbt.2.1.trans hv.1, hv.2.trans hyhi_pi⟩⟩
              exact ⟨hgy_ge 0 v huv, (nk48_le_of_valid (hgy 0 v huv) hgyV).2⟩)
          have h0pi : faceObj sp ρ 0 Real.pi (Real.pi - 0 - Real.pi) = (sp.p2 : ℝ) * Real.pi := by
            simp [faceObj, faceLinC, faceQuadA, faceQuadB, hp12]
          rw [← h0pi]; simpa [sub_self] using hm
      · have hpi_le_y : Real.pi ≤ t1 :=
          (hpi.trans (nk48_int64_toReal_le hayhi)).trans
            ((nk48_int64_toReal_le (Int64.le_iff_toInt_le.mpr (le_of_not_gt hylt))).trans hbt.2.1)
        have ht0_eq : t0 = 0 := by linarith
        have ht1_eq : t1 = Real.pi := by linarith
        rw [ht0_eq, ht1_eq]
        simp [faceObj, faceLinC, faceQuadA, faceQuadB, hp12]
  · -- Corner (π, 0, 0) with p0 = p2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
    rcases h3 with ⟨⟨⟨haxhi, rfl⟩, hdp0l⟩, hdp0h⟩
    have hp02 : (sp.p0 : ℝ) = (sp.p2 : ℝ) := by
      have hb := nk48_le_of_valid hpV.dp0 hpV.dp0V
      rw [hdp0l, hdp0h, h0I] at hb; simp only [Int.cast_zero, zero_div] at hb; linarith
    have h0y : b.y.lo = 0 := int64_le_antisymm hay.1 hbD.y0
    have hxhi_pi : Real.pi ≤ (b.x.hi.toInt : ℝ) / S48R :=
      hpi.trans (nk48_int64_toReal_le (Int64.le_trans haxhi hax.2))
    by_cases hxlt : b.x.lo.toInt < ax.toInt
    · have hgx_ge : ∀ u v, nk48Box2Contains b u v →
          0 ≤ ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
            ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
              (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
            ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v)) := fun u v huv =>
        (hcast_ge _ (hgx_nn hxlt)).trans (nk48_le_of_valid (hgx u v huv) hgxV).1
      by_cases hylt : (0 : Int64).toInt < b.y.hi.toInt
      · have hgy_le : ∀ u v, nk48Box2Contains b u v →
            ((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
              ρ ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
                (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
              ρ * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v)) ≤ 0 := fun u v huv =>
          (nk48_le_of_valid (hgy u v huv) hgyV).2.trans (hcast_le _ (hgy_np hylt))
        exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_tied_corner_mvt_Pi0 sp hbt.1.1 ht1 hbt.2.2 hsum hxhi_pi hp02
          (fun u hu v hv => by
            have huv : nk48Box2Contains b u v := ⟨hu, ⟨by dsimp [trIv48]; rw [h0y, h0I]; simpa using hv.1, hv.2⟩⟩
            linarith [hgx_ge u v huv, hgy_le u v huv, hp02])
          (fun u hu v hv =>
            hgx_ge u v ⟨hu, ⟨by dsimp [trIv48]; rw [h0y, h0I]; simpa using hv.1, hv.2⟩⟩)
      · have ht1_eq : t1 = 0 := le_antisymm (hbt.2.2.trans (hcast_le _ (le_of_not_gt hylt))) ht1
        rw [ht1_eq]
        have hm := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_1d (f := fun u => faceObj sp ρ u 0 (Real.pi - u - 0))
          (f' := fun u => ((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
            ρ ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
              (Real.cos (2 * (Real.pi - u - 0)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - 0)))) +
            ρ * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - 0)))
          (lo := t0) (hi := Real.pi) (a := Real.pi) (gLo := 0) (gHi := (gx.hi.toInt : ℝ) / S48R)
          (by linarith) le_rfl le_rfl (by linarith)
          (fun u _ => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_faceObj_t0 sp ρ u 0)
          (fun u hu => by
            have huv : nk48Box2Contains b u 0 :=
              ⟨⟨hbt.1.1.trans hu.1, hu.2.trans hxhi_pi⟩,
               ⟨by dsimp [trIv48]; rw [h0y, h0I]; simp, by rw [← ht1_eq]; exact hbt.2.2⟩⟩
            exact ⟨hgx_ge u 0 huv, (nk48_le_of_valid (hgx u 0 huv) hgxV).2⟩)
        have hpi0 : faceObj sp ρ Real.pi 0 (Real.pi - Real.pi - 0) = (sp.p2 : ℝ) * Real.pi := by
          simp [faceObj, faceLinC, faceQuadA, faceQuadB, hp02]
        rw [← hpi0]; simpa [sub_self] using hm
    · have hpi_le_x : Real.pi ≤ t0 :=
        (hpi.trans (nk48_int64_toReal_le haxhi)).trans
          ((nk48_int64_toReal_le (Int64.le_iff_toInt_le.mpr (le_of_not_gt hxlt))).trans hbt.1.1)
      have ht0_eq : t0 = Real.pi := by linarith
      have ht1_eq : t1 = 0 := by linarith
      rw [ht0_eq, ht1_eq]
      simp [faceObj, faceLinC, faceQuadA, faceQuadB, hp02]

private theorem faceRho1_ok_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {B : ℝ}
    (hcmaxB : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ B)
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48} (hbD : FaceBox48Dom b)
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ht : FaceTrigValid48 b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2)
    (hs0V : s0.isValid = true) (hs1V : s1.isValid = true)
    {t0 t1 : ℝ} (hbt : nk48Box2Contains b t0 t1)
    (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (hsum : t0 + t1 ≤ Real.pi)
    (hres :
      let da0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s2_0)
      let da1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s2_1)
      let da2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2_2)
      let db0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_0
      let db1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_1
      let db2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_2
      let gx1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp0
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da0 da2)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db0 db2))
      let gy1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp1
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da1 da2)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db1 db2))
      let g101 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub p48.dp0 p48.dp1)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da0 da1)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db0 db1))
      let ax1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gx1
      let ay1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gy1
      let rx1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gx1 ax1
      let ry1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gy1 ay1
      let ok1 := rx1 != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 && ry1 != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48
      let v1a := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax1 ay1).1
          (NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax1 ay1).2.1)
        (NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax1 ay1).2.2
      gx1.isValid = true ∧ gy1.isValid = true ∧
      ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gy1.lo &&
          NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.x p48.p1 p48.p0 s0.lo s0.hi) ||
        (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gx1.lo &&
          NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.y p48.p0 p48.p1 s1.lo s1.hi) ||
        ((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
            p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
          g101.isValid && g101.hi ≤ (0 : Int64) && (0 : Int64) ≤ gy1.lo) ||
        ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
            p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
          g101.isValid && (0 : Int64) ≤ g101.lo && (0 : Int64) ≤ gx1.lo) ||
        (ok1 && rx1 == (0 : Int64) && ry1 == (0 : Int64) &&
          ((ax1 == (0 : Int64) && ay1 == (0 : Int64)) ||
           (ax1 == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ay1 &&
              p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) ||
           (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ax1 && ay1 == (0 : Int64) &&
              p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)))) ||
        (ok1 && v1a.isValid && v1a.hi + rx1 + ry1 ≤ bound48)) = true) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) 1 t0 t1 (Real.pi - t0 - t1) ≤ B := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  rcases hres with ⟨hgxV, hgyV, hor⟩
  have hp2B : (sp.p2 : ℝ) * Real.pi ≤ B := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_p2Pi_le_cMaxHi sp0).trans hcmaxB
  have htr := ht.dom hbt ht0 ht1 hsum
  have hgx1 : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp0
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s2_0))
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2_2)))
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_0)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_2))))
        (((sp.p0 : ℝ) - (sp.p2 : ℝ)) +
          1 ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
            (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
          1 * ((sp.m0 : ℝ) * Real.cos u - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v))) := by
    intro u v huv
    rcases ht.full huv with ⟨hc2_0, hs2_0, hc1_0, _, _, _, hc2_2, hs2_2, hc1_2⟩
    exact nk48_encloses_of_eq
      (nk48_add hpV.dp0 (nk48_add
        (nk48_sub (nk48_add hc2_0 (nk48_mul hpV.l0 hs2_0)) (nk48_add hc2_2 (nk48_mul hpV.l2 hs2_2)))
        (nk48_sub (nk48_mul hpV.m0 hc1_0) (nk48_mul hpV.m2 hc1_2))))
      (by ring)
  have hgy1 : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp1
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s2_1))
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2_2)))
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_1)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_2))))
        (((sp.p1 : ℝ) - (sp.p2 : ℝ)) +
          1 ^ 2 * ((Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v)) -
            (Real.cos (2 * (Real.pi - u - v)) + (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
          1 * ((sp.m1 : ℝ) * Real.cos v - (sp.m2 : ℝ) * Real.cos (Real.pi - u - v))) := by
    intro u v huv
    rcases ht.full huv with ⟨_, _, _, hc2_1, hs2_1, hc1_1, hc2_2, hs2_2, hc1_2⟩
    exact nk48_encloses_of_eq
      (nk48_add hpV.dp1 (nk48_add
        (nk48_sub (nk48_add hc2_1 (nk48_mul hpV.l1 hs2_1)) (nk48_add hc2_2 (nk48_mul hpV.l2 hs2_2)))
        (nk48_sub (nk48_mul hpV.m1 hc1_1) (nk48_mul hpV.m2 hc1_2))))
      (by ring)
  have hg101 : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub p48.dp0 p48.dp1)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s2_0))
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s2_1)))
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_0)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_1))))
        (((sp.p0 : ℝ) - (sp.p1 : ℝ)) +
          1 ^ 2 * ((Real.cos (2 * u) + (sp.l0 : ℝ) * Real.sin (2 * u)) -
            (Real.cos (2 * v) + (sp.l1 : ℝ) * Real.sin (2 * v))) +
          1 * ((sp.m0 : ℝ) * Real.cos u - (sp.m1 : ℝ) * Real.cos v)) := by
    intro u v huv
    rcases ht.full huv with ⟨hc2_0, hs2_0, hc1_0, hc2_1, hs2_1, hc1_1, _, _, _⟩
    exact nk48_encloses_of_eq
      (nk48_add (nk48_sub hpV.dp0 hpV.dp1) (nk48_add
        (nk48_sub (nk48_add hc2_0 (nk48_mul hpV.l0 hs2_0)) (nk48_add hc2_1 (nk48_mul hpV.l1 hs2_1)))
        (nk48_sub (nk48_mul hpV.m0 hc1_0) (nk48_mul hpV.m1 hc1_1))))
      (by ring)
  have htr := ht.dom hbt ht0 ht1 hsum
  have hxb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.xv)
  have hyb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.yv)
  dsimp [trIv48] at hxb hyb hbt
  set gx1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp0
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s2_0))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2_2)))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_0)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_2)))
  set gy1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp1
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s2_1))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2_2)))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_1)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_2)))
  rcases Bool.or_eq_true_iff.mp hor with hprev | hmvt
  · rcases Bool.or_eq_true_iff.mp hprev with hprev2 | hEX
    · rcases Bool.or_eq_true_iff.mp hprev2 with hprev3 | hC2
      · rcases Bool.or_eq_true_iff.mp hprev3 with hprev4 | hC1
        · exact (faceHypPairOk48_sound hpV hbD hgxV hgyV hs0V hs1V (by norm_num) le_rfl hbt ht0 ht1 hsum
            htr.1 htr.2.1 hgx1 hgy1 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hprev4).trans hb48B
        · exact (faceCornerOk48_sound hpV hgxV hgyV hbt ht0 ht1 hsum hgx1 hgy1 hg101
            (Bool.or_eq_true_iff.mpr (Or.inl hC1))).trans hp2B
      · exact (faceCornerOk48_sound hpV hgxV hgyV hbt ht0 ht1 hsum hgx1 hgy1 hg101
          (Bool.or_eq_true_iff.mpr (Or.inr hC2))).trans hp2B
    · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc] at hEX
      rcases hEX with ⟨_, _, hrx0, hry0, hcat⟩
      have hax := nk48_mvtAnchor_mem (g := gx1) (Int64.le_iff_toInt_le.mpr hxb.2.1)
      have hay := nk48_mvtAnchor_mem (g := gy1) (Int64.le_iff_toInt_le.mpr hyb.2.1)
      exact (faceExactCorner48_sound hpV hbD hgxV hgyV hax hay hrx0 hry0 hbt ht0 ht1 hsum hgx1 hgy1 hcat).trans hp2B
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc] at hmvt
    rcases hmvt with ⟨hrxN, hryN, hvV, hle⟩
    have hax := nk48_mvtAnchor_mem (g := gx1) (Int64.le_iff_toInt_le.mpr hxb.2.1)
    have hay := nk48_mvtAnchor_mem (g := gy1) (Int64.le_iff_toInt_le.mpr hyb.2.1)
    have hpt := evalFacePtCAB48_sound hpV (Int64.le_trans hbD.x0 hax.1) (Int64.le_trans hax.2 hbD.x1)
      (Int64.le_trans hbD.y0 hay.1) (Int64.le_trans hay.2 hbD.y1)
    have hvE := nk48_add (nk48_add hpt.1 hpt.2.1) hpt.2.2
    have hvB := nk48_le_of_valid hvE hvV
    have hvL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hvV)
    dsimp [trIv48] at hvL
    have hrxS := nk48_mvtRem_sound hax hbD.xv hgxV hrxN hbt.1 (nk48_contains_of_valid (hgx1 _ _ hbt) hgxV)
    have hryS := nk48_mvtRem_sound hay hbD.yv hgyV hryN hbt.2 (nk48_contains_of_valid (hgy1 _ _ hbt) hgyV)
    have hrxB := nk48_mvtRem_bound hax hbD.xv hgxV hrxN
    have hryB := nk48_mvtRem_bound hay hbD.yv hgyV hryN
    have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
    have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
    set ax1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gx1
    set ay1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gy1
    set pt1 := NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax1 ay1
    set v1a := NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.add pt1.1 pt1.2.1) pt1.2.2
    set rx1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gx1 ax1
    set ry1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gy1 ay1
    have hsumI := nk48_sum3_le (by omega) (by omega) hrxS.2.1 hrxS.2.2 hryS.2.1 hryS.2.2 hle
    have hsumR : (v1a.hi.toInt : ℝ) / S48R + (rx1.toInt : ℝ) / S48R + (ry1.toInt : ℝ) / S48R ≤ (bound48.toInt : ℝ) / S48R := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hsumI) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
    have h2d := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_2d (f := fun u v => faceObj sp 1 u v (Real.pi - u - v))
      (xLo := (b.x.lo.toInt : ℝ) / S48R) (xHi := (b.x.hi.toInt : ℝ) / S48R)
      (yLo := (b.y.lo.toInt : ℝ) / S48R) (yHi := (b.y.hi.toInt : ℝ) / S48R)
      (ax := ((NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gx1).toInt : ℝ) / S48R)
      (ay := ((NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gy1).toInt : ℝ) / S48R)
      (gxLo := (gx1.lo.toInt : ℝ) / S48R) (gxHi := (gx1.hi.toInt : ℝ) / S48R)
      (gyLo := (gy1.lo.toInt : ℝ) / S48R) (gyHi := (gy1.hi.toInt : ℝ) / S48R)
      (nk48_int64_toReal_le hax.1) (nk48_int64_toReal_le hax.2)
      (nk48_int64_toReal_le hay.1) (nk48_int64_toReal_le hay.2)
      hbt.1.1 hbt.1.2 hbt.2.1 hbt.2.2
      (fun u _ v _ => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_faceObj_t0 sp 1 u v)
      (fun u _ v _ => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_faceObj_t1 sp 1 u v)
      (fun u hu v hv => nk48_le_of_valid (hgx1 u v ⟨hu, hv⟩) hgxV)
      (fun u hu v hv => nk48_le_of_valid (hgy1 u v ⟨hu, hv⟩) hgyV)
    have hanc_eq : faceObj sp 1 ((ax1.toInt : ℝ) / S48R) ((ay1.toInt : ℝ) / S48R)
        (Real.pi - (ax1.toInt : ℝ) / S48R - (ay1.toInt : ℝ) / S48R) =
        faceLinC sp ((ax1.toInt : ℝ) / S48R) ((ay1.toInt : ℝ) / S48R)
          (Real.pi - (ax1.toInt : ℝ) / S48R - (ay1.toInt : ℝ) / S48R) +
        faceQuadA sp ((ax1.toInt : ℝ) / S48R) ((ay1.toInt : ℝ) / S48R)
          (Real.pi - (ax1.toInt : ℝ) / S48R - (ay1.toInt : ℝ) / S48R) +
        faceQuadB sp ((ax1.toInt : ℝ) / S48R) ((ay1.toInt : ℝ) / S48R)
          (Real.pi - (ax1.toInt : ℝ) / S48R - (ay1.toInt : ℝ) / S48R) := by
      unfold faceObj; ring
    linarith [h2d, hanc_eq, hvB.2, hrxB, hryB, hsumR, hb48B]


private theorem faceTightenBox48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {ρ t0 t1 t2 : ℝ}
    (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hbt : nk48Box2Contains b t0 t1) :
    ¬(b.x.hi < b.x.lo || b.y.hi < b.y.lo) = true ∧
    let x0 := max (0 : Int64) b.x.lo
    let y0 := max (0 : Int64) b.y.lo
    let x1 := min b.x.hi (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0)
    let y1 := min b.y.hi (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0)
    ¬(x1 < x0 || y1 < y0) = true ∧
    ¬(p48.ordered && (y1 < x0 || NativeKernel.VoronoiK2.Iv48Core.piHi48 < x0 + y0 + y0)) = true ∧
    ∀ x0' x1' y0' y1',
      (if p48.ordered = true then
        let y0a := max y0 x0
        let x1a := min x1 (min y1 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0a - y0a))
        let y1a := min y1 (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) 2)
        (x0, x1a, y0a, y1a)
      else (x0, x1, y0, y1)) = (x0', x1', y0', y1') →
      ¬(x1' < x0' || y1' < y0') = true ∧
      FaceBox48Dom ⟨⟨x0', x1'⟩, ⟨y0', y1'⟩⟩ ∧
      nk48Box2Contains ⟨⟨x0', x1'⟩, ⟨y0', y1'⟩⟩ t0 t1 := by
  rcases hdom with ⟨_, _, ht0, ht1, ht2, hsum, hord⟩
  have hpi : Real.pi ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.2
  have int64_not_lt : ∀ a b : Int64, a ≤ b → ¬(b < a) := fun a b h hlt =>
    absurd (Int64.lt_iff_toInt_lt.mp hlt) (not_lt_of_ge (Int64.le_iff_toInt_le.mp h))
  have hpiI : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt = 884279719003556 := by decide
  have hmaxL : ∀ x y : Int64, x ≤ max x y := fun x y => by
    change x ≤ if x ≤ y then y else x; split_ifs with h <;> [exact h; exact Int64.le_refl _]
  have hminL : ∀ x y : Int64, min x y ≤ x := fun x y => by
    change (if x ≤ y then x else y) ≤ x; split_ifs with h <;> [exact Int64.le_refl _; exact Int64.le_iff_toInt_le.mpr (le_of_not_ge fun h' => h (Int64.le_iff_toInt_le.mpr h'))]
  have hpiI : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt = 884279719003556 := by decide
  have h0I : (0 : Int64).toInt = 0 := rfl
  have hmax_i : ∀ a b : Int64, (max a b).toInt = max a.toInt b.toInt := fun a b => by
    change (if a ≤ b then b else a).toInt = max a.toInt b.toInt
    split_ifs with h
    · exact (max_eq_right (Int64.le_iff_toInt_le.mp h)).symm
    · exact (max_eq_left (le_of_not_ge fun h' => h (Int64.le_iff_toInt_le.mpr h'))).symm
  have hmin_i : ∀ a b : Int64, (min a b).toInt = min a.toInt b.toInt := fun a b => by
    change (if a ≤ b then a else b).toInt = min a.toInt b.toInt
    split_ifs with h
    · exact (min_eq_left (Int64.le_iff_toInt_le.mp h)).symm
    · exact (min_eq_right (le_of_not_ge fun h' => h (Int64.le_iff_toInt_le.mpr h'))).symm
  have hx_le : b.x.lo ≤ b.x.hi := Int64.le_iff_toInt_le.mpr <| by
    exact_mod_cast (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp (hbt.1.1.trans hbt.1.2)
  have hy_le : b.y.lo ≤ b.y.hi := Int64.le_iff_toInt_le.mpr <| by
    exact_mod_cast (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp (hbt.2.1.trans hbt.2.2)
  have hnot_empty : ¬(b.x.hi < b.x.lo || b.y.hi < b.y.lo) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨int64_not_lt _ _ hx_le, int64_not_lt _ _ hy_le⟩
  set x0 := max (0 : Int64) b.x.lo
  set y0 := max (0 : Int64) b.y.lo
  have hx0_nn : (0 : Int64) ≤ x0 := hmaxL _ _
  have hy0_nn : (0 : Int64) ≤ y0 := hmaxL _ _
  have hx0_le : (x0.toInt : ℝ) / S48R ≤ t0 := by
    rw [hmax_i, Int.cast_max, max_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le]
    exact max_le (by simpa using ht0) hbt.1.1
  have hy0_le : (y0.toInt : ℝ) / S48R ≤ t1 := by
    rw [hmax_i, Int.cast_max, max_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le]
    exact max_le (by simpa using ht1) hbt.2.1
  have hx0_pi : x0.toInt ≤ 884279719003556 := by
    have : (x0.toInt : ℝ) ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) :=
      (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp
        (hx0_le.trans ((by linarith : t0 ≤ Real.pi).trans hpi))
    have : x0.toInt ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt := by exact_mod_cast this
    omega
  have hy0_pi : y0.toInt ≤ 884279719003556 := by
    have : (y0.toInt : ℝ) ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) :=
      (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp
        (hy0_le.trans ((by linarith : t1 ≤ Real.pi).trans hpi))
    have : y0.toInt ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt := by exact_mod_cast this
    omega
  have hx0_ge0 : 0 ≤ x0.toInt := by have := Int64.le_iff_toInt_le.mp hx0_nn; omega
  have hy0_ge0 : 0 ≤ y0.toInt := by have := Int64.le_iff_toInt_le.mp hy0_nn; omega
  have hsub_y0 : (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0).toInt =
      NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt - y0.toInt := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by omega) (by omega)]
  have hsub_x0 : (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0).toInt =
      NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt - x0.toInt := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by omega) (by omega)]
  set x1 := min b.x.hi (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0)
  set y1 := min b.y.hi (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0)
  have hx1_ge : t0 ≤ (x1.toInt : ℝ) / S48R := by
    rw [hmin_i, Int.cast_min, min_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le,
      hsub_y0, Int.cast_sub, sub_div]
    exact le_min hbt.1.2 (by change t0 ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R - (y0.toInt : ℝ) / S48R; linarith [hpi, hy0_le, ht0, ht1, ht2, hsum])
  have hy1_ge : t1 ≤ (y1.toInt : ℝ) / S48R := by
    rw [hmin_i, Int.cast_min, min_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le,
      hsub_x0, Int.cast_sub, sub_div]
    exact le_min hbt.2.2 (by change t1 ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R - (x0.toInt : ℝ) / S48R; linarith [hpi, hx0_le, ht0, ht1, ht2, hsum])
  have hx01 : x0 ≤ x1 := Int64.le_iff_toInt_le.mpr <| by
    exact_mod_cast (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp (hx0_le.trans hx1_ge)
  have hy01 : y0 ≤ y1 := Int64.le_iff_toInt_le.mpr <| by
    exact_mod_cast (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp (hy0_le.trans hy1_ge)
  have hnot_d1 : ¬(x1 < x0 || y1 < y0) = true := by simp [int64_not_lt _ _ hx01, int64_not_lt _ _ hy01]
  have hminR : ∀ x y : Int64, min x y ≤ y := fun x y => by
    change (if x ≤ y then x else y) ≤ y; split_ifs with h <;> [exact h; exact Int64.le_refl _]
  have hx1_pi : x1 ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48 :=
    Int64.le_trans (hminR _ _) (Int64.le_iff_toInt_le.mpr (by omega))
  have hy1_pi : y1 ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48 :=
    Int64.le_trans (hminR _ _) (Int64.le_iff_toInt_le.mpr (by omega))
  have hnot_ord : ¬(p48.ordered && (y1 < x0 || NativeKernel.VoronoiK2.Iv48Core.piHi48 < x0 + y0 + y0)) = true := by
    rw [hpV.ordered_eq]
    cases ho : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered
    · simp
    · obtain ⟨h01, h12⟩ := hord ho
      have hx0_y1 : x0 ≤ y1 := Int64.le_iff_toInt_le.mpr <| by
        exact_mod_cast (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp (hx0_le.trans (h01.trans hy1_ge))
      have hadd1 : (x0 + y0).toInt = x0.toInt + y0.toInt :=
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)
      have hadd2 : (x0 + y0 + y0).toInt = x0.toInt + y0.toInt + y0.toInt := by
        rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega), hadd1]
      have hsum_le : x0 + y0 + y0 ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48 := Int64.le_iff_toInt_le.mpr <| by
        have h1 : (x0.toInt + y0.toInt + y0.toInt : ℝ) / S48R ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R := by
          rw [add_div, add_div]
          exact (by linarith : _ ≤ t0 + t1 + t1).trans ((by linarith : t0 + t1 + t1 ≤ Real.pi).trans hpi)
        have h2 := (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp h1
        rw [hadd2]; exact_mod_cast h2
      simp [int64_not_lt _ _ hx0_y1, int64_not_lt _ _ hsum_le]
  refine ⟨hnot_empty, hnot_d1, hnot_ord, fun x0' x1' y0' y1' hq => ?_⟩
  cases ho : p48.ordered
  · simp only [ho, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨hnot_d1, faceBox48Dom_of_bounds hx0_nn hx01 hx1_pi hy0_nn hy01 hy1_pi, ⟨⟨hx0_le, hx1_ge⟩, ⟨hy0_le, hy1_ge⟩⟩⟩
  · simp only [ho, ↓reduceIte, Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨h01, h12⟩ := hord (hpV.ordered_eq.symm.trans ho)
    set y0a := max y0 x0
    have hy0a_le : (y0a.toInt : ℝ) / S48R ≤ t1 := by
      rw [hmax_i, Int.cast_max, max_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le]
      exact max_le hy0_le (hx0_le.trans h01)
    have hy0a_ge0 : 0 ≤ y0a.toInt := by
      have h := Int64.le_iff_toInt_le.mp (Int64.le_trans hy0_nn (hmaxL y0 x0))
      exact h
    have hy0a_pi : y0a.toInt ≤ 884279719003556 := by
      have : (y0a.toInt : ℝ) ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) :=
        (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp
          (hy0a_le.trans ((by linarith : t1 ≤ Real.pi).trans hpi))
      have : y0a.toInt ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt := by exact_mod_cast this
      omega
    have hsub1 : (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0a).toInt =
        NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt - y0a.toInt := by
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by omega) (by omega)]
    have hsub2 : (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0a - y0a).toInt =
        NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt - y0a.toInt - y0a.toInt := by
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by omega) (by omega), hsub1]
    set x1a := min x1 (min y1 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0a - y0a))
    have hx1a_ge : t0 ≤ (x1a.toInt : ℝ) / S48R := by
      simp only [x1a, hmin_i, Int.cast_min,
        min_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le,
        hsub2, Int.cast_sub, sub_div]
      exact le_min hx1_ge (le_min (h01.trans hy1_ge) (by
        change t0 ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R - (y0a.toInt : ℝ) / S48R - (y0a.toInt : ℝ) / S48R
        linarith [hpi, h01, h12, hsum, hy0a_le]))
    have hcdiv_ge : t1 ≤ ((NativeKernel.VoronoiK2.Iv48Core.cdivPos64
        (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) 2).toInt : ℝ) / S48R := by
      rw [nk48_cdivPos64_eq]
      have hsp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64_spec
        (a := NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) (d := (2 : UInt64)) (by rw [hsub_x0]; omega) (by decide)
      have h2 : ((2 : UInt64).toNat : Int) = 2 := rfl
      rw [h2, hsub_x0] at hsp
      have hleI : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt - x0.toInt ≤ 2 * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) 2).toInt := by linarith [hsp.1]
      have hleR : ((NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) - (x0.toInt : ℝ)) ≤ 2 * ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) 2).toInt : ℝ) := by exact_mod_cast hleI
      have hleRd : ((NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) - (x0.toInt : ℝ)) / S48R ≤
          2 * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) 2).toInt : ℝ) / S48R) := by
        have hd := div_le_div_of_nonneg_right hleR DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
        rwa [mul_div_assoc] at hd
      have h2t1 : 2 * t1 ≤ ((NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) - (x0.toInt : ℝ)) / S48R := by
        rw [sub_div]; linarith [hpi, hx0_le, h12, hsum]
      linarith [hleRd, h2t1]
    set y1a := min y1 (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) 2)
    have hy1a_ge : t1 ≤ (y1a.toInt : ℝ) / S48R := by
      rw [hmin_i, Int.cast_min, min_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le]
      exact le_min hy1_ge hcdiv_ge
    have hx_ord : x0 ≤ x1a := Int64.le_iff_toInt_le.mpr <| by
      exact_mod_cast (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp (hx0_le.trans hx1a_ge)
    have hy_ord : y0a ≤ y1a := Int64.le_iff_toInt_le.mpr <| by
      exact_mod_cast (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp (hy0a_le.trans hy1a_ge)
    have hnot_d2 : ¬(x1a < x0 || y1a < y0a) = true := by simp [int64_not_lt _ _ hx_ord, int64_not_lt _ _ hy_ord]
    exact ⟨hnot_d2,
      faceBox48Dom_of_bounds hx0_nn hx_ord (Int64.le_trans (hminL _ _) hx1_pi)
        (Int64.le_trans hy0_nn (hmaxL _ _)) hy_ord (Int64.le_trans (hminL _ _) hy1_pi),
      ⟨⟨hx0_le, hx1a_ge⟩, ⟨hy0a_le, hy1a_ge⟩⟩⟩


private theorem quad_le_max_endpoints {a b ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hnot_int : ¬(a < 0 ∧ 0 < b ∧ b + 2 * a < 0)) :
    a * ρ ^ 2 + b * ρ ≤ max 0 (a + b) := by
  by_cases ha : 0 ≤ a
  · have hconv : a * ρ ^ 2 + b * ρ ≤ (1 - ρ) * 0 + ρ * (a + b) := by
      have heq : (1 - ρ) * 0 + ρ * (a + b) - (a * ρ ^ 2 + b * ρ) = a * ρ * (1 - ρ) := by ring
      have hnn : 0 ≤ a * ρ * (1 - ρ) := mul_nonneg (mul_nonneg ha hρ0) (sub_nonneg.mpr hρ1)
      linarith
    linarith [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (a + b)) hρ0,
      mul_le_mul_of_nonneg_left (le_max_left (0 : ℝ) (a + b)) (sub_nonneg.mpr hρ1)]
  · push Not at ha
    by_cases hb : b ≤ 0
    · have : a * ρ ^ 2 + b * ρ ≤ 0 := by nlinarith [sq_nonneg ρ]
      exact this.trans (le_max_left _ _)
    · push Not at hb
      have hba : 0 ≤ b + 2 * a := by
        by_contra h; exact hnot_int ⟨ha, hb, lt_of_not_ge h⟩
      have : a + b - (a * ρ ^ 2 + b * ρ) = (1 - ρ) * (a * (1 + ρ) + b) := by ring
      have : 0 ≤ a * (1 + ρ) + b := by nlinarith
      have : a * ρ ^ 2 + b * ρ ≤ a + b := by nlinarith
      exact this.trans (le_max_right _ _)

private theorem faceAlgCap48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {B : ℝ}
    (hcmaxB : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ B)
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    {cIv aIv bIv : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hcV : cIv.isValid = true) (haV : aIv.isValid = true) (hbV : bIv.isValid = true)
    (hb2aV : (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).isValid = true)
    {ρ t0 t1 t2 : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = Real.pi)
    (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hcan : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered = false →
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) ∧
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ))
    (hcE : nk48Encloses cIv (faceLinC (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) t0 t1 t2))
    (haE : nk48Encloses aIv (faceQuadA (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) t0 t1 t2))
    (hbE : nk48Encloses bIv (faceQuadB (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) t0 t1 t2))
    (hf1 : faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) 1 t0 t1 t2 ≤ B)
    (hskip : (!p48.noInt && aIv.lo < (0 : Int64) && (0 : Int64) < bIv.hi &&
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo < (0 : Int64)) = false ∨
      cIv.hi + min (-aIv.lo) (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 bIv.hi 2) ≤ bound48) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ B ∨
      (faceQuadA (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) t0 t1 t2 < 0 ∧
       0 < faceQuadB (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) t0 t1 t2 ∧
       faceQuadB (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) t0 t1 t2 +
         2 * faceQuadA (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) t0 t1 t2 < 0) := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  set c := faceLinC sp t0 t1 t2
  set a := faceQuadA sp t0 t1 t2
  set b := faceQuadB sp t0 t1 t2
  by_cases hint : a < 0 ∧ 0 < b ∧ b + 2 * a < 0
  · left
    rcases hint with ⟨ha_neg, hb_pos, hba_neg⟩
    have haB := nk48_le_of_valid haE haV
    have hbB := nk48_le_of_valid hbE hbV
    have hcB := nk48_le_of_valid hcE hcV
    have ha_lo : aIv.lo < (0 : Int64) := Int64.lt_iff_toInt_lt.mpr <| by
      have : (aIv.lo.toInt : ℝ) / S48R < 0 := lt_of_le_of_lt haB.1 ha_neg
      have : (aIv.lo.toInt : ℝ) < 0 := by
        nlinarith [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos, div_mul_cancel₀ (aIv.lo.toInt : ℝ) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne']
      exact_mod_cast this
    have hb_hi : (0 : Int64) < bIv.hi := Int64.lt_iff_toInt_lt.mpr <| by
      have : 0 < (bIv.hi.toInt : ℝ) / S48R := lt_of_lt_of_le hb_pos hbB.2
      have : 0 < (bIv.hi.toInt : ℝ) := by
        nlinarith [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos, div_mul_cancel₀ (bIv.hi.toInt : ℝ) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne']
      exact_mod_cast this
    have hni_false : p48.noInt = false := by
      cases hni : p48.noInt
      · rfl
      · rcases hpV.noInt_sound hni with ⟨hm0, hm1, hm2⟩
        have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
        have hs1 := Real.sin_nonneg_of_nonneg_of_le_pi ht1 (by linarith)
        have hs2 := Real.sin_nonneg_of_nonneg_of_le_pi ht2 (by linarith)
        have hbn : b ≤ 0 := by unfold b faceQuadB; nlinarith
        linarith
    have h2aV : (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo < (0 : Int64) := by
      have hbaE := nk48_add hbE (nk48_scale2 haE)
      have hlo := (nk48_le_of_valid hbaE hb2aV).1
      have : ((NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo.toInt : ℝ) < 0 := by
        have : ((NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo.toInt : ℝ) / S48R < 0 := lt_of_le_of_lt hlo hba_neg
        nlinarith [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos,
          div_mul_cancel₀ ((NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo.toInt : ℝ)
            DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne']
      exact Int64.lt_iff_toInt_lt.mpr (by change _ < (0 : Int); exact_mod_cast this)
    rcases hskip with hf | hle
    · simp [hni_false, ha_lo, hb_hi, h2aV] at hf
    · have haL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact haV)
      have hbL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbV)
      have hcL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hcV)
      have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
      have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
      dsimp [trIv48] at haL hbL hcL
      have hneg_a : (-aIv.lo).toInt = -aIv.lo.toInt :=
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_neg (by omega)
      have hcd_sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64_spec (a := bIv.hi) (d := (2 : UInt64)) (by omega) (by decide)
      rw [nk48_cdivPos64_eq] at hle
      have h2 : ((2 : UInt64).toNat : Int) = 2 := rfl
      rw [h2] at hcd_sp
      have hmin_le : ∀ x y : Int64, (min x y).toInt = min x.toInt y.toInt := fun x y => by
        change (if x ≤ y then x else y).toInt = min x.toInt y.toInt
        split_ifs with h
        · exact (min_eq_left (Int64.le_iff_toInt_le.mp h)).symm
        · exact (min_eq_right (le_of_not_ge fun h' => h (Int64.le_iff_toInt_le.mpr h'))).symm
      have hminI := hmin_le (-aIv.lo) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2)
      have hcd_hi : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2).toInt ≤ 2305843009213693952 := by
        have := Int64.lt_iff_toInt_lt.mp hb_hi; omega
      have hcd_lo : 0 ≤ (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2).toInt := by
        have : (0 : Int) < bIv.hi.toInt := Int64.lt_iff_toInt_lt.mp hb_hi; linarith [hcd_sp.1]
      have hna_lo : 0 ≤ (-aIv.lo).toInt := by
        have : aIv.lo.toInt < (0 : Int) := Int64.lt_iff_toInt_lt.mp ha_lo; linarith [hneg_a]
      have hna_hi : (-aIv.lo).toInt ≤ 2305843009213693952 := by omega
      have hsumI := nk48_sum2_le (by omega) (by omega) (by omega) (by omega) hle
      have halgR : min (-a) (b / 2) ≤ ((min (-aIv.lo) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2)).toInt : ℝ) / S48R := by
        rw [hminI, Int.cast_min, min_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le]
        refine min_le_min ?_ ?_
        · rw [hneg_a, Int.cast_neg, neg_div]; linarith [haB.1]
        · have hle2I : bIv.hi.toInt ≤ 2 * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2).toInt := by linarith [hcd_sp.1]
          have hle2 : (bIv.hi.toInt : ℝ) ≤ 2 * ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2).toInt : ℝ) := by exact_mod_cast hle2I
          have hle2d := div_le_div_of_nonneg_right hle2 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
          rw [mul_div_assoc] at hle2d; linarith [hbB.2]
      have hsumR : (cIv.hi.toInt : ℝ) / S48R +
          ((min (-aIv.lo) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2)).toInt : ℝ) / S48R ≤
          (bound48.toInt : ℝ) / S48R := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsumI) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
      have hq := quadMax01_le_algCap ha_neg hb_pos hba_neg hρ0 hρ1
      unfold faceObj; linarith [hcB.2, hq, halgR, hsumR, hb48B]
  · left
    have h0B : c ≤ B := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_c_le_cMaxHi sp0 hdom hcan).trans hcmaxB
    have h1B : c + a + b ≤ B := by unfold faceObj at hf1; linarith
    have hq : a * ρ ^ 2 + b * ρ ≤ max 0 (a + b) := quad_le_max_endpoints hρ0 hρ1 hint
    have hobj : faceObj sp ρ t0 t1 t2 ≤ max c (c + a + b) := by
      unfold faceObj
      rcases le_total (0 : ℝ) (a + b) with hc | hc
      · rw [max_eq_right hc] at hq; exact le_trans (by linarith) (le_max_right _ _)
      · rw [max_eq_left hc] at hq; exact le_trans (by linarith) (le_max_left _ _)
    exact hobj.trans (max_le h0B h1B)


private theorem nk48_quadMax01Upper_b2a_isValid {aIv bIv : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {qm : Int64} (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv = some qm) :
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).isValid = true := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper at h
  dsimp only at h
  by_cases hv : (!(aIv.isValid && bIv.isValid &&
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add aIv bIv).isValid &&
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).isValid)) = true
  · rw [ite_eq_left hv] at h; cases h
  · simp only [Bool.not_eq_true'] at hv
    have hv' : (aIv.isValid && bIv.isValid &&
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add aIv bIv).isValid &&
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).isValid) = true := by
      cases hc : aIv.isValid && bIv.isValid &&
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add aIv bIv).isValid &&
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).isValid <;>
        simp_all
    exact (Bool.and_eq_true_iff.mp hv').2

private theorem nk48_bool_and3_true {x y z : Bool} (h : (!(x && y && z)) = false) :
    x = true ∧ y = true ∧ z = true := by
  cases x <;> cases y <;> cases z <;> simp_all

private theorem nk48_bool_and2_true {x y : Bool} (h : (!(x && y)) = false) :
    x = true ∧ y = true := by
  cases x <;> cases y <;> simp_all

private theorem faceRhoI_mvt_bound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48} (hbD : FaceBox48Dom b)
    {gxi gyi : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hgxV : gxi.isValid = true) (hgyV : gyi.isValid = true)
    {ρ t0 t1 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hbt : nk48Box2Contains b t0 t1)
    (hgx : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gxi (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) +
        ρ ^ 2 * ((Real.cos (2 * u) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * (Real.pi - u - v)) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m0 : ℝ) * Real.cos u -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) * Real.cos (Real.pi - u - v))))
    (hgy : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gyi (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) +
        ρ ^ 2 * ((Real.cos (2 * v) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l1 : ℝ) * Real.sin (2 * v)) -
          (Real.cos (2 * (Real.pi - u - v)) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρ * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m1 : ℝ) * Real.cos v -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) * Real.cos (Real.pi - u - v))))
    {qm : Int64} {B : ℝ}
    (hcaiV : (NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi)).1.isValid = true)
    (hrxN : NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi) ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48)
    (hryN : NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi) ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48)
    (hqm : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper
      (NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi)).2.1
      (NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi)).2.2 = some qm)
    (hsum : (((NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi)).1.hi.toInt +
      qm.toInt +
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi)).toInt +
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi)).toInt : Int) : ℝ) / S48R ≤ B) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 (Real.pi - t0 - t1) ≤ B := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  have hxb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.xv)
  have hyb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.yv)
  dsimp [trIv48] at hxb hyb
  set axi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi
  set ayi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi
  have hax := nk48_mvtAnchor_mem (g := gxi) (Int64.le_iff_toInt_le.mpr hxb.2.1)
  have hay := nk48_mvtAnchor_mem (g := gyi) (Int64.le_iff_toInt_le.mpr hyb.2.1)
  have hpt := evalFacePtCAB48_sound hpV (Int64.le_trans hbD.x0 hax.1) (Int64.le_trans hax.2 hbD.x1)
    (Int64.le_trans hbD.y0 hay.1) (Int64.le_trans hay.2 hbD.y1)
  have hrxB := nk48_mvtRem_bound hax hbD.xv hgxV hrxN
  have hryB := nk48_mvtRem_bound hay hbD.yv hgyV hryN
  have hcB := nk48_le_of_valid hpt.1 hcaiV
  have hmvt := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_uniform_rho_mvt sp hρ0 hρ1
    (nk48_int64_toReal_le hax.1) (nk48_int64_toReal_le hax.2)
    (nk48_int64_toReal_le hay.1) (nk48_int64_toReal_le hay.2)
    hbt.1.1 hbt.1.2 hbt.2.1 hbt.2.2
    (fun u hu v hv => nk48_le_of_valid (hgx u v ⟨hu, hv⟩) hgxV)
    (fun u hu v hv => nk48_le_of_valid (hgy u v ⟨hu, hv⟩) hgyV)
  have hqm_le : DiskCovering.N30.Lower.Exact.CoordinateMVT.quadMax01
      (faceQuadA sp ((axi.toInt : ℝ) / S48R) ((ayi.toInt : ℝ) / S48R)
        (Real.pi - (axi.toInt : ℝ) / S48R - (ayi.toInt : ℝ) / S48R))
      (faceQuadB sp ((axi.toInt : ℝ) / S48R) ((ayi.toInt : ℝ) / S48R)
        (Real.pi - (axi.toInt : ℝ) / S48R - (ayi.toInt : ℝ) / S48R)) ≤
      (qm.toInt : ℝ) / S48R := by
    set aq := faceQuadA sp ((axi.toInt : ℝ) / S48R) ((ayi.toInt : ℝ) / S48R)
      (Real.pi - (axi.toInt : ℝ) / S48R - (ayi.toInt : ℝ) / S48R)
    set bq := faceQuadB sp ((axi.toInt : ℝ) / S48R) ((ayi.toInt : ℝ) / S48R)
      (Real.pi - (axi.toInt : ℝ) / S48R - (ayi.toInt : ℝ) / S48R)
    have h0 := nk48_quadMax01Upper hpt.2.1 hpt.2.2 (ρ := 0) le_rfl (by norm_num) hqm
    have h1 := nk48_quadMax01Upper hpt.2.1 hpt.2.2 (ρ := 1) (by norm_num) le_rfl hqm
    have h0' : 0 ≤ (qm.toInt : ℝ) / S48R := by have := h0.1; linarith
    have h1' : aq + bq ≤ (qm.toInt : ℝ) / S48R := by have := h1.1; linarith
    unfold DiskCovering.N30.Lower.Exact.CoordinateMVT.quadMax01
    by_cases hi : aq < 0 ∧ 0 ≤ bq ∧ bq + 2 * aq ≤ 0
    · simp only [hi, and_self, ↓reduceIte]
      have hρs0 : 0 ≤ -bq / (2 * aq) := div_nonneg_of_nonpos (by linarith [hi.2.1]) (by linarith [hi.1])
      have hρs1 : -bq / (2 * aq) ≤ 1 := by rw [div_le_one_of_neg (by linarith [hi.1])]; linarith [hi.2.2]
      have hv := nk48_quadMax01Upper hpt.2.1 hpt.2.2 hρs0 hρs1 hqm
      have hval : -(bq ^ 2) / (4 * aq) ≤ (qm.toInt : ℝ) / S48R :=
        calc -(bq ^ 2) / (4 * aq)
            = aq * (-bq / (2 * aq)) ^ 2 + bq * (-bq / (2 * aq)) := by field_simp [hi.1.ne]; ring
          _ ≤ (qm.toInt : ℝ) / S48R := hv.1
      exact max_le h0' (max_le h1' hval)
    · simp only [hi, ↓reduceIte]
      exact max_le h0' (max_le h1' h0')
  have hsum_split :
      (((NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi).1.hi.toInt +
        qm.toInt +
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi axi).toInt +
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi ayi).toInt : Int) : ℝ) / S48R =
      ((NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi).1.hi.toInt : ℝ) / S48R +
      (qm.toInt : ℝ) / S48R +
      ((NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi axi).toInt : ℝ) / S48R +
      ((NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi ayi).toInt : ℝ) / S48R := by
    push_cast; ring
  rw [hsum_split] at hsum; linarith [hmvt, hcB.2, hqm_le, hrxB, hryB, hsum]

private theorem faceRhoBox48_encloses {aFull bFull : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {a b : ℝ} (ha : nk48Encloses aFull a) (hb : nk48Encloses bFull b)
    (ha_neg : a < 0) (hb_pos : 0 < b) (hba_neg : b + 2 * a < 0) :
    let rhoBox : NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
      if aFull.isValid && bFull.isValid && aFull.hi < (0 : Int64) then
        match NativeKernel.VoronoiK2.Iv48Core.Iv48.div
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg bFull)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aFull) with
        | some r => NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp r 0 NativeKernel.VoronoiK2.Iv48Core.S48
        | none => NativeKernel.VoronoiK2.Iv48Core.Iv48.unit01
      else NativeKernel.VoronoiK2.Iv48Core.Iv48.unit01
    nk48Encloses rhoBox (-b / (2 * a)) := by
  have hρ0 : 0 ≤ -b / (2 * a) := div_nonneg_of_nonpos (by linarith) (by linarith)
  have hρ1 : -b / (2 * a) ≤ 1 := by rw [div_le_one_of_neg (by linarith)]; linarith
  have hS48Eq : (NativeKernel.VoronoiK2.Iv48Core.S48.toInt : ℝ) / S48R = 1 := by
    rw [nk48_S48_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48_toInt_eq]
    unfold S48R DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R; norm_num
  dsimp only
  split_ifs
  · cases hd : NativeKernel.VoronoiK2.Iv48Core.Iv48.div
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg bFull)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aFull) with
    | none => exact nk48_unit01 hρ0 hρ1
    | some r =>
      have hdv := nk48_div (nk48_neg hb) (nk48_scale2 ha) hd
      exact nk48_clamp (nk48_encloses_of_mem hdv.1) (by simpa using hρ0) (by rw [hS48Eq]; exact hρ1)
  · exact nk48_unit01 hρ0 hρ1

private theorem faceStepBox48_trig_valid {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    (hb : FaceBox48Dom b) :
    let t2Full := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b.x b.y)
    let t2In := (0 : Int64) ≤ t2Full.lo && t2Full.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48
    let (s0Raw, c1_0, s2_0, c2_0) := NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b.x
    let (s1Raw, c1_1, s2_1, c2_1) := NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b.y
    let (s2f, c1_2, s2_2, c2_2) := NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv t2Full
    let s0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg s0Raw
    let s1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg s1Raw
    let s2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg
      (if t2In then s2f else NativeKernel.VoronoiK2.Iv48Core.Iv48.sin
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp t2Full 0 NativeKernel.VoronoiK2.Iv48Core.piHi48))
    let s0sq := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s0
    let s1sq := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s1
    let s2sq := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s2
    let area2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul s0 s1) s2)
    let s2fsq := if t2In then s2sq else NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s2f
    let area2f := if t2In then area2 else NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul s0 s1) s2f)
    FaceTrigValid48 b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 := by
  have hnb0 : -((7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64))) ≤ (0 : Int64) := by decide
  have hpiB : NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤
      (7 : Int64) * (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 >>> (1 : Int64)) := by decide
  have hdb2 := nk48_t2Full_in_double_bound hb
  dsimp only at hdb2 ⊢
  set t2Full := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b.x b.y)
  rcases hsc0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b.x with ⟨s0r, c1_0v, s2_0v, c2_0v⟩
  rcases hsc1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b.y with ⟨s1r, c1_1v, s2_1v, c2_1v⟩
  rcases hsc2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv t2Full with ⟨s2fv, c1_2v, s2_2v, c2_2v⟩
  dsimp only
  constructor
  · intro t0 t1 hbt ht0 ht1 hsum
    have ht2_0 : 0 ≤ Real.pi - t0 - t1 := by linarith
    have ht2_pi : Real.pi - t0 - t1 ≤ Real.pi := by linarith
    have ht2_full : nk48Encloses _ (Real.pi - t0 - t1) :=
      nk48_encloses_of_eq
        (nk48_sub nk48_pi (nk48_add (nk48_encloses_of_contains hbt.1) (nk48_encloses_of_contains hbt.2)))
        (by ring)
    have h0 := nk48_sinCosWithDouble (Int64.le_trans hnb0 hb.x0) (Int64.le_trans hb.x1 hpiB) (nk48_encloses_of_contains hbt.1)
    have h1 := nk48_sinCosWithDouble (Int64.le_trans hnb0 hb.y0) (Int64.le_trans hb.y1 hpiB) (nk48_encloses_of_contains hbt.2)
    have h2 := nk48_sinCosWithDouble hdb2.1 hdb2.2 ht2_full
    rw [hsc0] at h0; rw [hsc1] at h1; rw [hsc2] at h2
    have hs0 : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg s0r) (Real.sin t0) :=
      nk48_clampNonneg (nk48_encloses_of_mem h0.1) (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith))
    have hs1 : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg s1r) (Real.sin t1) :=
      nk48_clampNonneg (nk48_encloses_of_mem h1.1) (Real.sin_nonneg_of_nonneg_of_le_pi ht1 (by linarith))
    have hs2f : nk48Encloses s2fv (Real.sin (Real.pi - t0 - t1)) := nk48_encloses_of_mem h2.1
    have hs2 : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg
        (if ((0 : Int64) ≤ t2Full.lo && t2Full.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48) then s2fv
        else NativeKernel.VoronoiK2.Iv48Core.Iv48.sin
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp t2Full 0 NativeKernel.VoronoiK2.Iv48Core.piHi48)))
        (Real.sin (Real.pi - t0 - t1)) := by
      by_cases ht2i : ((0 : Int64) ≤ t2Full.lo && t2Full.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48) = true
      · rw [ite_eq_left ht2i]
        exact nk48_clampNonneg hs2f (Real.sin_nonneg_of_nonneg_of_le_pi ht2_0 ht2_pi)
      · rw [ite_eq_right ht2i]
        exact nk48_clampNonneg
          (nk48_sin (nk48_clamp (lo := (0 : Int64)) (hi := NativeKernel.VoronoiK2.Iv48Core.piHi48) ht2_full
            (by change ((0 : Int) : ℝ) / S48R ≤ _; rw [Int.cast_zero, zero_div]; exact ht2_0)
            (ht2_pi.trans DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.2)))
          (Real.sin_nonneg_of_nonneg_of_le_pi ht2_0 ht2_pi)

    by_cases ht2i : ((0 : Int64) ≤ t2Full.lo && t2Full.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48) = true
    · refine ⟨hs0, hs1, hs2, nk48_sq hs0, nk48_sq hs1, nk48_sq hs2,
        nk48_encloses_of_eq (nk48_scale2 (nk48_mul (nk48_mul hs0 hs1) hs2)) (by ring),
        hs2f, ?_, ?_⟩
      · rw [ite_eq_left ht2i]; exact nk48_sq hs2
      · rw [ite_eq_left ht2i]; exact nk48_encloses_of_eq (nk48_scale2 (nk48_mul (nk48_mul hs0 hs1) hs2)) (by ring)
    · refine ⟨hs0, hs1, hs2, nk48_sq hs0, nk48_sq hs1, nk48_sq hs2,
        nk48_encloses_of_eq (nk48_scale2 (nk48_mul (nk48_mul hs0 hs1) hs2)) (by ring),
        hs2f, ?_, ?_⟩
      · rw [ite_eq_right ht2i]; exact nk48_sq hs2f
      · rw [ite_eq_right ht2i]; exact nk48_encloses_of_eq (nk48_scale2 (nk48_mul (nk48_mul hs0 hs1) hs2f)) (by ring)
  · intro t0 t1 hbt
    have hx := nk48_encloses_of_contains hbt.1
    have hy := nk48_encloses_of_contains hbt.2
    have ht2_full : nk48Encloses _ (Real.pi - t0 - t1) :=
      nk48_encloses_of_eq (nk48_sub nk48_pi (nk48_add hx hy)) (by ring)
    have h0 := nk48_sinCosWithDouble (Int64.le_trans hnb0 hb.x0) (Int64.le_trans hb.x1 hpiB) hx
    have h1 := nk48_sinCosWithDouble (Int64.le_trans hnb0 hb.y0) (Int64.le_trans hb.y1 hpiB) hy
    have h2 := nk48_sinCosWithDouble hdb2.1 hdb2.2 ht2_full
    rw [hsc0] at h0; rw [hsc1] at h1; rw [hsc2] at h2
    exact ⟨nk48_encloses_of_mem h0.2.2.2, nk48_encloses_of_mem h0.2.2.1, nk48_encloses_of_mem h0.2.1,
      nk48_encloses_of_mem h1.2.2.2, nk48_encloses_of_mem h1.2.2.1, nk48_encloses_of_mem h1.2.1,
      nk48_encloses_of_mem h2.2.2.2, nk48_encloses_of_mem h2.2.2.1, nk48_encloses_of_mem h2.2.1⟩

private theorem faceBoxHi48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ht : FaceTrigValid48 b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2)
    {h : Int64}
    (hhi : NativeKernel.VoronoiK2.Iv48Core.faceBoxHi48 p48 b
      s0 s1 s2 s0sq s1sq s2sq area2 c1_0 c1_1 c1_2 = some h)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hbt : nk48Box2Contains b t0 t1) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ (h.toInt : ℝ) / S48R ∧
    -2305843009213693952 ≤ h.toInt ∧ h.toInt ≤ 4611686018427387904 := by
  rcases hdom with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, _⟩
  have ht2_eq : t2 = Real.pi - t0 - t1 := by linarith
  have hcoeff := faceCoeffs48_encloses hpV ht hbt ht0 ht1 (by linarith)
  unfold NativeKernel.VoronoiK2.Iv48Core.faceBoxHi48 at hhi
  dsimp only at hhi
  set cIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.p2Pi
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp0 b.x)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp1 b.y))
  set aIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2sq)
  set bIv0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 s0)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 s1))
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 s2)
  set bF2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_1)) s0)
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_0)) s1)
  set bF1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_2)) s0)
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_0)) s2)
  set bF0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_2)) s1)
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_1)) s2)
  set bIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.inter (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter bIv0 bF2)
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter bF1 bF0)
  by_cases hv : (cIv.isValid && aIv.isValid && bIv.isValid) = true
  · simp only [hv, ↓reduceIte] at hhi
    simp only [Bool.and_eq_true, and_assoc] at hv
    rcases hv with ⟨hcV, haV, hbV⟩
    cases hqm : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv with
    | none => rw [hqm] at hhi; cases hhi
    | some qm =>
      rw [hqm] at hhi; dsimp only at hhi; rw [Option.some.injEq] at hhi; subst hhi
      have hcB := nk48_le_of_valid hcoeff.1 hcV
      have hcL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hcV)
      dsimp [trIv48] at hcL
      have hqs := nk48_quadMax01Upper hcoeff.2.1 hcoeff.2.2.1 hρ0 hρ1 hqm
      have hqnn := nk48_quadMax01Upper_nonneg hqm
      have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
      have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
      have hadd : (cIv.hi + qm).toInt = cIv.hi.toInt + qm.toInt :=
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)
      refine ⟨?_, by rw [hadd]; omega, by rw [hadd]; omega⟩
      rw [hadd, Int.cast_add, add_div, ht2_eq]
      unfold faceObj; linarith [hcB.2, hqs.1]
  · rw [ite_eq_right hv] at hhi; cases hhi

private theorem faceRho1_pair_aux {α : Type}
    (ev : Int64 → Int64 → α × α × α) (ax1 ay1 : Int64)
    (c1 c1_alt c2 hf : Bool) (hc1_imp : c1 = true → c1_alt = true)
    (hnot1 : (if c1 then (0 : UInt8) else if c2 then 0 else if hf then 1 else 2) ≠ 1)
    (hnot2 : (if c1 then (0 : UInt8) else if c2 then 0 else if hf then 1 else 2) ≠ 2) :
    (c1_alt || c2) = true ∧
    (if c1 then (0, none)
     else if c2 then (0, some ((ev ax1 ay1).1, (ev ax1 ay1).2.1, (ev ax1 ay1).2.2))
     else if hf then (1, none)
     else (2, none)).1 = 0 ∧
    (∀ u v, Option.rec (ev u v) (fun val => if (u == ax1 && v == ay1) = true then val else ev u v)
      (if c1 then (0, none)
       else if c2 then (0, some ((ev ax1 ay1).1, (ev ax1 ay1).2.1, (ev ax1 ay1).2.2))
       else if hf then (1, none)
       else (2, none)).2 = ev u v) := by
  cases c1
  · cases c2
    · cases hf
      · exact absurd rfl hnot2
      · exact absurd rfl hnot1
    · refine ⟨Bool.or_true _, rfl, fun u v => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hh : (u == ax1 && v == ay1) = true
      · rcases Bool.and_eq_true_iff.mp hh with ⟨h1, h2⟩
        rw [ite_eq_left hh, eq_of_beq h1, eq_of_beq h2]
      · rw [ite_eq_right hh]
  · exact ⟨by rw [hc1_imp rfl]; rfl, rfl, fun _ _ => rfl⟩

private theorem faceStepWithTrig48_int_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {B : ℝ}
    (hcmaxB : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ B)
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48} (hbD : FaceBox48Dom b)
    {s0 s1 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hs0V : s0.isValid = true) (hs1V : s1.isValid = true)
    {ρs t0 t1 : ℝ} (hρs0 : 0 ≤ ρs) (hρs1 : ρs ≤ 1)
    (hbt : nk48Box2Contains b t0 t1) (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (hsum_le : t0 + t1 ≤ Real.pi)
    (hs0E : nk48Encloses s0 (Real.sin t0)) (hs1E : nk48Encloses s1 (Real.sin t1))
    {gxi gyi gi01 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hgxiV : gxi.isValid = true) (hgyiV : gyi.isValid = true)
    (hgxI : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gxi (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) +
        ρs ^ 2 * ((Real.cos (2 * u) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * (Real.pi - u - v)) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρs * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m0 : ℝ) * Real.cos u -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) * Real.cos (Real.pi - u - v))))
    (hgyI : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gyi (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) +
        ρs ^ 2 * ((Real.cos (2 * v) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l1 : ℝ) * Real.sin (2 * v)) -
          (Real.cos (2 * (Real.pi - u - v)) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l2 : ℝ) * Real.sin (2 * (Real.pi - u - v)))) +
        ρs * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m1 : ℝ) * Real.cos v -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m2 : ℝ) * Real.cos (Real.pi - u - v))))
    (hgi01I : ∀ u v, nk48Box2Contains b u v →
      nk48Encloses gi01 (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) -
        ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) +
        ρs ^ 2 * ((Real.cos (2 * u) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l0 : ℝ) * Real.sin (2 * u)) -
          (Real.cos (2 * v) + ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).l1 : ℝ) * Real.sin (2 * v))) +
        ρs * (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m0 : ℝ) * Real.cos u -
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).m1 : ℝ) * Real.cos v)))
    (hok_int :
      let axi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi
      let ayi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi
      let rxi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi axi
      let ryi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi ayi
      let oki := rxi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 && ryi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48
      ((((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gyi.lo &&
              NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.x p48.p1 p48.p0 0 s0.hi) ||
            (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gxi.lo &&
              NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.y p48.p0 p48.p1 0 s1.hi)) ||
          ((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
              p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
            gi01.isValid && gi01.hi ≤ (0 : Int64) && (0 : Int64) ≤ gyi.lo) ||
          ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
              p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
            gi01.isValid && (0 : Int64) ≤ gi01.lo && (0 : Int64) ≤ gxi.lo)) ||
        (oki && (rxi == (0 : Int64) && ryi == (0 : Int64) &&
          ((axi == (0 : Int64) && ayi == (0 : Int64)) ||
           (axi == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ayi &&
              p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) ||
           (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ axi && ayi == (0 : Int64) &&
              p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)))))) = true ∨
      (let pt := NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi
       ∃ qm, rxi ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 ∧
         ryi ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 ∧
         pt.1.isValid = true ∧
         NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper pt.2.1 pt.2.2 = some qm ∧
         NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 pt.1.hi qm rxi ryi bound48 = true)) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρs t0 t1 (Real.pi - t0 - t1) ≤ B := by
  have hp2B : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) * Real.pi ≤ B :=
    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_p2Pi_le_cMaxHi sp0).trans hcmaxB
  have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
  have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
  have hxb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.xv)
  have hyb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.yv)
  dsimp [trIv48] at hxb hyb
  set axi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi
  set ayi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi
  set rxi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi axi
  set ryi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi ayi
  set pt := NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi
  rcases hok_int with hci | ⟨qm, hrxN, hryN, hcaiV, hqm, hs4b⟩
  · rcases Bool.or_eq_true_iff.mp hci with hc12 | hEX
    · rcases Bool.or_eq_true_iff.mp hc12 with hc1 | hC2
      · rcases Bool.or_eq_true_iff.mp hc1 with hH | hC1
        · exact (faceHypPairOk48_sound hpV hbD hgxiV hgyiV hs0V hs1V hρs0 hρs1 hbt ht0 ht1 hsum_le
            hs0E hs1E hgxI hgyI (Or.inl rfl) (Or.inl rfl) hH).trans hb48B
        · exact (faceCornerOk48_sound hpV hgxiV hgyiV hbt ht0 ht1 hsum_le hgxI hgyI hgi01I
            (Bool.or_eq_true_iff.mpr (Or.inl hC1))).trans hp2B
      · exact (faceCornerOk48_sound hpV hgxiV hgyiV hbt ht0 ht1 hsum_le hgxI hgyI hgi01I
          (Bool.or_eq_true_iff.mpr (Or.inr hC2))).trans hp2B
    · rcases Bool.and_eq_true_iff.mp hEX with ⟨_, hEX1⟩
      rcases Bool.and_eq_true_iff.mp hEX1 with ⟨hxy0, hcat⟩
      rcases Bool.and_eq_true_iff.mp hxy0 with ⟨hrx0b, hry0b⟩
      have hrx0 : rxi = 0 := beq_iff_eq.mp hrx0b
      have hry0 : ryi = 0 := beq_iff_eq.mp hry0b
      have hax := nk48_mvtAnchor_mem (g := gxi) (Int64.le_iff_toInt_le.mpr hxb.2.1)
      have hay := nk48_mvtAnchor_mem (g := gyi) (Int64.le_iff_toInt_le.mpr hyb.2.1)
      exact (faceExactCorner48_sound hpV hbD hgxiV hgyiV hax hay hrx0 hry0 hbt ht0 ht1 hsum_le
        hgxI hgyI hcat).trans hp2B
  · have hs4 := sum4Le48_sound hs4b
    exact faceRhoI_mvt_bound hpV hbD hgxiV hgyiV hρs0 hρs1 hbt hgxI hgyI
      hcaiV hrxN hryN hqm ((div_le_div_of_nonneg_right (by exact_mod_cast hs4)
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le).trans hb48B)

private theorem nk48_algCap_real_le {cIv aIv bIv : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {bound48 : Int64} {c a b ρ B : ℝ}
    (hcV : cIv.isValid = true) (haV : aIv.isValid = true) (hbV : bIv.isValid = true)
    (hcB : c ≤ (cIv.hi.toInt : ℝ) / S48R)
    (haB : (aIv.lo.toInt : ℝ) / S48R ≤ a)
    (hbB : b ≤ (bIv.hi.toInt : ℝ) / S48R)
    (halg : cIv.hi + min (-aIv.lo) (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 bIv.hi 2) ≤ bound48)
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    (hq : a * ρ ^ 2 + b * ρ ≤ min (-a) (b / 2)) :
    c + a * ρ ^ 2 + b * ρ ≤ B := by
  have hcL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hcV)
  have haL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact haV)
  have hbL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbV)
  dsimp [trIv48] at hcL haL hbL
  have hneg_a : (-aIv.lo).toInt = -aIv.lo.toInt := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_neg (by omega)
  have hcd_sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64_spec (a := bIv.hi) (d := (2 : UInt64)) (by omega) (by decide)
  rw [nk48_cdivPos64_eq] at halg
  have h2 : ((2 : UInt64).toNat : Int) = 2 := rfl; rw [h2] at hcd_sp
  have hmin_i : ∀ x y : Int64, (min x y).toInt = min x.toInt y.toInt := fun x y => by
    change (if x ≤ y then x else y).toInt = min x.toInt y.toInt
    split_ifs with h
    · exact (min_eq_left (Int64.le_iff_toInt_le.mp h)).symm
    · exact (min_eq_right (le_of_not_ge fun h' => h (Int64.le_iff_toInt_le.mpr h'))).symm
  have hsumI := nk48_sum2_le (by omega) (by omega) (by rw [hmin_i]; omega) (by rw [hmin_i]; omega) halg
  have hminR : min (-a) (b / 2) ≤
      ((min (-aIv.lo) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2)).toInt : ℝ) / S48R := by
    rw [hmin_i, Int.cast_min, min_div_of_nonneg _ _ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le]
    exact min_le_min
      (by rw [hneg_a, Int.cast_neg, neg_div]; linarith only [haB])
      (by
        have h2le : (bIv.hi.toInt : ℝ) ≤ 2 * ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2).toInt : ℝ) := by
          have hc : (bIv.hi.toInt : ℝ) ≤ (((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2).toInt * 2 : Int) : ℝ) :=
            Int.cast_le.mpr hcd_sp.1
          rw [Int.cast_mul, Int.cast_ofNat] at hc; linarith only [hc]
        have hSpos := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
        have hdiv : (bIv.hi.toInt : ℝ) / S48R / 2 ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2).toInt : ℝ) / S48R := by
          rw [div_div, div_le_div_iff₀ (mul_pos hSpos two_pos) hSpos]; nlinarith only [h2le, hSpos]
        linarith only [hbB, hdiv])
  have hsumR : (cIv.hi.toInt : ℝ) / S48R +
      ((min (-aIv.lo) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 bIv.hi 2)).toInt : ℝ) / S48R ≤
      (bound48.toInt : ℝ) / S48R := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsumI) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
  linarith only [hcB, hq, hminR, hsumR, hb48B]

private theorem nk48_int_div_some_ne_ok {α : Type} {fe : Bool}
    {v : NativeKernel.VoronoiK2.Iv48Core.Iv48} {b48 : Int64} {ax : Nat} {b : α}
    (h : (if fe = true then
            (if (v.isValid && decide (b48 + 2 < v.lo)) = true
             then NativeKernel.VoronoiK2.StepRes.refute
             else NativeKernel.VoronoiK2.StepRes.split ax b)
          else NativeKernel.VoronoiK2.StepRes.split ax b) = .ok) : False := by
  by_cases h1 : fe = true
  · rw [ite_eq_left h1] at h
    by_cases h2 : (v.isValid && decide (b48 + 2 < v.lo)) = true
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h; cases h
  · rw [ite_eq_right h1] at h; cases h

private theorem nk48_int_tail_ok {α : Type}
    {c a b0 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {bound48 rxi ryi : Int64} {oki feas : Bool} {ax : Nat} {bx : α}
    (hoki : oki = (rxi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 &&
      ryi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48))
    (hok :
      (if (oki && c.isValid && a.isValid && b0.isValid &&
            match NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper a b0 with
            | some qm => NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 c.hi qm rxi ryi bound48
            | none => false) = true
       then NativeKernel.VoronoiK2.StepRes.ok
       else if feas = true then
         match NativeKernel.VoronoiK2.Iv48Core.Iv48.div
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq b0)
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 a) with
         | some qt =>
           if ((NativeKernel.VoronoiK2.Iv48Core.Iv48.sub c qt).isValid &&
               decide (bound48 + (2 : Int64) < (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub c qt).lo)) = true
           then NativeKernel.VoronoiK2.StepRes.refute
           else NativeKernel.VoronoiK2.StepRes.split ax bx
         | none => NativeKernel.VoronoiK2.StepRes.split ax bx
       else NativeKernel.VoronoiK2.StepRes.split ax bx) = .ok) :
    ∃ qm, rxi ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 ∧
      ryi ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 ∧
      c.isValid = true ∧
      NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper a b0 = some qm ∧
      NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 c.hi qm rxi ryi bound48 = true := by
  by_cases hq :
      (oki && c.isValid && a.isValid && b0.isValid &&
        match NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper a b0 with
        | some qm => NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 c.hi qm rxi ryi bound48
        | none => false) = true
  · rcases Bool.and_eq_true_iff.mp hq with ⟨hq1, hm⟩
    rcases Bool.and_eq_true_iff.mp hq1 with ⟨hq2, _⟩
    rcases Bool.and_eq_true_iff.mp hq2 with ⟨hq3, _⟩
    rcases Bool.and_eq_true_iff.mp hq3 with ⟨hoki', hcV⟩
    rw [hoki] at hoki'
    rcases Bool.and_eq_true_iff.mp hoki' with ⟨hrxNb, hryNb⟩
    cases hqm : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper a b0 with
    | none => rw [hqm] at hm; cases hm
    | some qm =>
      rw [hqm] at hm
      exact ⟨qm, bne_iff_ne.mp hrxNb, bne_iff_ne.mp hryNb, hcV, rfl, hm⟩
  · rw [ite_eq_right hq] at hok
    cases hdiv : NativeKernel.VoronoiK2.Iv48Core.Iv48.div
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq b0)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 a) with
    | none =>
      rw [hdiv] at hok
      by_cases hf : feas = true <;> simp [hf] at hok
    | some qt =>
      rw [hdiv] at hok
      exact False.elim (nk48_int_div_some_ne_ok hok)

private theorem nk48_int_step_extract
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} {bound48 : Int64}
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {s0 s1 gxi gyi gi01 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {pt1Cache : Option (NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48)}
    {ax1 ay1 : Int64}
    (hcache : ∀ v, pt1Cache = some v → v = NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax1 ay1)
    (hok :
      (if !(gxi.isValid && gyi.isValid) then NativeKernel.VoronoiK2.StepRes.split 0 b
       else
         let axi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi
         let ayi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi
         let rxi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi axi
         let ryi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi ayi
         let oki := rxi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 && ryi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48
         let cI :=
           (((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gyi.lo &&
               NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.x p48.p1 p48.p0 0 s0.hi) ||
             (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gxi.lo &&
               NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.y p48.p0 p48.p1 0 s1.hi)) ||
           ((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
               p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
             gi01.isValid && gi01.hi ≤ (0 : Int64) && (0 : Int64) ≤ gyi.lo) ||
           ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
               p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
             gi01.isValid && (0 : Int64) ≤ gi01.lo && (0 : Int64) ≤ gxi.lo)) ||
           (oki && (rxi == (0 : Int64) && ryi == (0 : Int64) &&
             ((axi == (0 : Int64) && ayi == (0 : Int64)) ||
              (axi == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ayi &&
                 p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) ||
              (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ axi && ayi == (0 : Int64) &&
                 p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)))))
         if cI then NativeKernel.VoronoiK2.StepRes.ok
         else
           let (cai, aai, bai) :=
             match pt1Cache with
             | some pt1 => if axi == ax1 && ayi == ay1 then pt1 else NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi
             | none => NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi
           let okQmI := oki && cai.isValid && aai.isValid && bai.isValid &&
             match NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aai bai with
             | some qm => NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 cai.hi qm rxi ryi bound48
             | none => false
           if okQmI then NativeKernel.VoronoiK2.StepRes.ok
           else
             let feasI := (0 : Int64) ≤ axi && (0 : Int64) ≤ ayi && axi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
               (!p48.ordered || (axi ≤ ayi && axi + ayi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48)) &&
               aai.isValid && bai.isValid && cai.isValid &&
               aai.hi < (0 : Int64) && (0 : Int64) ≤ bai.lo &&
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bai (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aai)).hi ≤ (0 : Int64)
             if feasI then
               match NativeKernel.VoronoiK2.Iv48Core.Iv48.div
                   (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq bai)
                   (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 aai) with
               | some qt =>
                 let vinta := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub cai qt
                 if vinta.isValid && bound48 + (2 : Int64) < vinta.lo then NativeKernel.VoronoiK2.StepRes.refute
                 else NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
                   (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
                   (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b
               | none => NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
                 (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
                 (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b
             else NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b) = .ok) :
    gxi.isValid = true ∧ gyi.isValid = true ∧
      (let axi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi
       let ayi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi
       let rxi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi axi
       let ryi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi ayi
       let oki := rxi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 && ryi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48
       ((((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gyi.lo &&
               NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.x p48.p1 p48.p0 0 s0.hi) ||
             (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gxi.lo &&
               NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.y p48.p0 p48.p1 0 s1.hi)) ||
           ((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
               p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
             gi01.isValid && gi01.hi ≤ (0 : Int64) && (0 : Int64) ≤ gyi.lo) ||
           ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
               p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
             gi01.isValid && (0 : Int64) ≤ gi01.lo && (0 : Int64) ≤ gxi.lo)) ||
         (oki && (rxi == (0 : Int64) && ryi == (0 : Int64) &&
           ((axi == (0 : Int64) && ayi == (0 : Int64)) ||
            (axi == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ayi &&
               p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) ||
            (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ axi && ayi == (0 : Int64) &&
               p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)))))) = true ∨
       (let pt := NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi
        ∃ qm, rxi ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 ∧
          ryi ≠ NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 ∧
          pt.1.isValid = true ∧
          NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper pt.2.1 pt.2.2 = some qm ∧
          NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 pt.1.hi qm rxi ryi bound48 = true)) := by
  by_cases hgv : (!(gxi.isValid && gyi.isValid)) = true
  · rw [ite_eq_left hgv] at hok; cases hok
  · rw [ite_eq_right hgv] at hok
    rcases nk48_bool_and2_true (Bool.eq_false_iff.mpr hgv) with ⟨hgxV, hgyV⟩
    refine ⟨hgxV, hgyV, ?_⟩
    dsimp (config := { zeta := false }) only at hok ⊢
    by_cases hcI :
        ((((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gyi.lo &&
              NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.x p48.p1 p48.p0 0 s0.hi) ||
            (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gxi.lo &&
              NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.y p48.p0 p48.p1 0 s1.hi)) ||
          ((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
              p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
            gi01.isValid && gi01.hi ≤ (0 : Int64) && (0 : Int64) ≤ gyi.lo) ||
          ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
              p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
            gi01.isValid && (0 : Int64) ≤ gi01.lo && (0 : Int64) ≤ gxi.lo)) ||
          ((NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi) !=
              NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 &&
            NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi) !=
              NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48) &&
           ((NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi) == (0 : Int64) &&
             NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi) == (0 : Int64)) &&
            ((NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi == (0 : Int64) &&
              NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi == (0 : Int64)) ||
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi == (0 : Int64) &&
              NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi &&
              p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) ||
             (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi &&
              NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi == (0 : Int64) &&
              p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)))))) = true
    · exact Or.inl hcI
    · right
      rw [ite_eq_right hcI] at hok
      cases pt1Cache with
      | none =>
        dsimp (config := { zeta := false }) only at hok
        cases hpt : NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi) with
        | mk c r => cases r with | mk a b0 =>
          rw [hpt] at hok
          dsimp (config := { zeta := false }) only at hok ⊢
          exact nk48_int_tail_ok rfl hok
      | some val =>
        dsimp (config := { zeta := false }) only at hok
        have hval := hcache val rfl
        have hite_val :
            (if (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi == ax1 &&
                  NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi == ay1) = true
             then val
             else NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi)
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi)) =
            NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi)
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi) := by
          by_cases hxy : (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi == ax1 &&
              NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi == ay1) = true
          · rw [ite_eq_left hxy, hval]
            rcases Bool.and_eq_true_iff.mp hxy with ⟨h1, h2⟩
            rw [← eq_of_beq h1, ← eq_of_beq h2]
          · rw [ite_eq_right hxy]
        simp only [hite_val] at hok
        cases hpt : NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi) with
        | mk c r => cases r with | mk a b0 =>
          rw [hpt] at hok
          dsimp (config := { zeta := false }) only at hok ⊢
          exact nk48_int_tail_ok rfl hok

private theorem faceStepWithTrig48_int_branch_ok {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {B : ℝ}
    (hcmaxB : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ B)
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48} (hbD : FaceBox48Dom b)
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 rhoVal : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {pt1Cache : Option (NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48)}
    {ax1 ay1 : Int64}
    (hs0V : s0.isValid = true) (hs1V : s1.isValid = true)
    {ρs t0 t1 : ℝ} (hρs0 : 0 ≤ ρs) (hρs1 : ρs ≤ 1)
    (hbt : nk48Box2Contains b t0 t1) (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (hsum_le : t0 + t1 ≤ Real.pi)
    (hs0E : nk48Encloses s0 (Real.sin t0)) (hs1E : nk48Encloses s1 (Real.sin t1))
    (ht : FaceTrigValid48 b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2)
    (hρE : nk48Encloses rhoVal ρs)
    (hcache : ∀ v, pt1Cache = some v → v = NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax1 ay1)
    (hokV :
      (let gxi := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp0
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq rhoVal)
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s2_0))
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2_2))))
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoVal
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_0)
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_2))))
       let gyi := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp1
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq rhoVal)
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s2_1))
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2_2))))
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoVal
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_1)
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_2))))
       let gi01 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub p48.dp0 p48.dp1)
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq rhoVal)
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s2_0))
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s2_1))))
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoVal
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_0)
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_1))))
       (if !(gxi.isValid && gyi.isValid) then NativeKernel.VoronoiK2.StepRes.split 0 b
        else
          let axi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi
          let ayi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi
          let rxi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi axi
          let ryi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi ayi
          let oki := rxi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 && ryi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48
          let cI :=
            (((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gyi.lo &&
                NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.x p48.p1 p48.p0 0 s0.hi) ||
              (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gxi.lo &&
                NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.y p48.p0 p48.p1 0 s1.hi)) ||
            ((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
                p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
              gi01.isValid && gi01.hi ≤ (0 : Int64) && (0 : Int64) ≤ gyi.lo) ||
            ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
                p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
              gi01.isValid && (0 : Int64) ≤ gi01.lo && (0 : Int64) ≤ gxi.lo)) ||
            (oki && (rxi == (0 : Int64) && ryi == (0 : Int64) &&
              ((axi == (0 : Int64) && ayi == (0 : Int64)) ||
               (axi == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ayi &&
                  p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) ||
               (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ axi && ayi == (0 : Int64) &&
                  p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)))))
          if cI then NativeKernel.VoronoiK2.StepRes.ok
          else
            let (cai, aai, bai) :=
              match pt1Cache with
              | some pt1 => if axi == ax1 && ayi == ay1 then pt1 else NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi
              | none => NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi
            let okQmI := oki && cai.isValid && aai.isValid && bai.isValid &&
              match NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aai bai with
              | some qm => NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 cai.hi qm rxi ryi bound48
              | none => false
            if okQmI then NativeKernel.VoronoiK2.StepRes.ok
            else
              let feasI := (0 : Int64) ≤ axi && (0 : Int64) ≤ ayi && axi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
                (!p48.ordered || (axi ≤ ayi && axi + ayi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48)) &&
                aai.isValid && bai.isValid && cai.isValid &&
                aai.hi < (0 : Int64) && (0 : Int64) ≤ bai.lo &&
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bai (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aai)).hi ≤ (0 : Int64)
              if feasI then
                match NativeKernel.VoronoiK2.Iv48Core.Iv48.div
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq bai)
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 aai) with
                | some qt =>
                  let vinta := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub cai qt
                  if vinta.isValid && bound48 + (2 : Int64) < vinta.lo then NativeKernel.VoronoiK2.StepRes.refute
                  else NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b
                | none => NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b
              else NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b)) = .ok) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρs t0 t1 (Real.pi - t0 - t1) ≤ B := by
  have hgI := fun (u v : ℝ) (huv : nk48Box2Contains b u v) =>
    faceGrad48_encloses hpV ht hρE huv
  rcases nk48_int_step_extract (s0 := s0) (s1 := s1) hcache hokV with ⟨hgxiV, hgyiV, hok_i⟩
  exact faceStepWithTrig48_int_sound hpV hcmaxB hb48B hbD hs0V hs1V hρs0 hρs1 hbt ht0 ht1 hsum_le
    hs0E hs1E hgxiV hgyiV
    (fun u v h => (hgI u v h).1) (fun u v h => (hgI u v h).2.1) (fun u v h => (hgI u v h).2.2)
    hok_i

private theorem nk48_int_pt_bridge (o : Option (NativeKernel.VoronoiK2.Iv48Core.Iv48 ×
      NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48))
    (p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48) (bound48 : Int64)
    (b : NativeKernel.VoronoiK2.Iv48Core.Box2_48) (gxi gyi : NativeKernel.VoronoiK2.Iv48Core.Iv48)
    (ax1 ay1 axi ayi rxi ryi : Int64) (oki : Bool)
    (hok :
      (let (cai, aai, bai) :=
         match o with
         | some pt1 => if axi == ax1 && ayi == ay1 then pt1 else NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi
         | none => NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi
       let okQmI := oki && cai.isValid && aai.isValid && bai.isValid &&
         match NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aai bai with
         | some qm => NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 cai.hi qm rxi ryi bound48
         | none => false
       if okQmI then NativeKernel.VoronoiK2.StepRes.ok
       else
         let feasI := (0 : Int64) ≤ axi && (0 : Int64) ≤ ayi && axi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
           (!p48.ordered || (axi ≤ ayi && axi + ayi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48)) &&
           aai.isValid && bai.isValid && cai.isValid &&
           aai.hi < (0 : Int64) && (0 : Int64) ≤ bai.lo &&
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bai (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aai)).hi ≤ (0 : Int64)
         if feasI then
           match NativeKernel.VoronoiK2.Iv48Core.Iv48.div
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq bai)
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 aai) with
           | some qt =>
             let vinta := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub cai qt
             if vinta.isValid && bound48 + (2 : Int64) < vinta.lo then NativeKernel.VoronoiK2.StepRes.refute
             else NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b
           | none => NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b
         else NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b) =
      NativeKernel.VoronoiK2.StepRes.ok) :
      (let pt : NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
         Option.rec (NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi)
           (fun val => if (axi == ax1 && ayi == ay1) = true then val
             else NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi) o
       let okQmI := oki && pt.1.isValid && pt.2.1.isValid && pt.2.2.isValid &&
         match NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper pt.2.1 pt.2.2 with
         | some qm => NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 pt.1.hi qm rxi ryi bound48
         | none => false
       if okQmI then NativeKernel.VoronoiK2.StepRes.ok
       else
         let feasI := (0 : Int64) ≤ axi && (0 : Int64) ≤ ayi && axi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
           (!p48.ordered || (axi ≤ ayi && axi + ayi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48)) &&
           pt.2.1.isValid && pt.2.2.isValid && pt.1.isValid &&
           pt.2.1.hi < (0 : Int64) && (0 : Int64) ≤ pt.2.2.lo &&
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.add pt.2.2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 pt.2.1)).hi ≤ (0 : Int64)
         if feasI then
           match NativeKernel.VoronoiK2.Iv48Core.Iv48.div
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq pt.2.2)
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 pt.2.1) with
           | some qt =>
             let vinta := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub pt.1 qt
             if vinta.isValid && bound48 + (2 : Int64) < vinta.lo then NativeKernel.VoronoiK2.StepRes.refute
             else NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
               (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b
           | none => NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b
         else NativeKernel.VoronoiK2.StepRes.split (if NativeKernel.VoronoiK2.Iv48Core.le128U
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.y gyi)
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.splitScore b.x gxi) then 0 else 1) b) =
      NativeKernel.VoronoiK2.StepRes.ok := by
  cases o with
  | none =>
    cases hpt0 : NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi with
    | mk cai r => cases r with | mk aai bai =>
      dsimp (config := { zeta := false }) only at hok ⊢
      simp (config := { zeta := false }) only [hpt0] at hok ⊢
      cases NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aai bai <;>
        cases NativeKernel.VoronoiK2.Iv48Core.Iv48.div (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq bai)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 aai) <;>
        exact hok
  | some val =>
    cases hpt0 : (if (axi == ax1 && ayi == ay1) = true then val
      else NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi) with
    | mk cai r => cases r with | mk aai bai =>
      dsimp (config := { zeta := false }) only at hok ⊢
      simp (config := { zeta := false }) only [hpt0] at hok ⊢
      cases NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aai bai <;>
        cases NativeKernel.VoronoiK2.Iv48Core.Iv48.div (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq bai)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 aai) <;>
        exact hok

private theorem faceStepWithTrig48_ok_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {B : ℝ}
    (hcmaxB : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ B)
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48} (hbD : FaceBox48Dom b)
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ht : FaceTrigValid48 b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2)
    (hs0_sq : s0sq.isValid = true → s0.isValid = true)
    (hs1_sq : s1sq.isValid = true → s1.isValid = true)
    (hok : NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrig48 p48 bound48 b
      s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 = .ok)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hcan : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered = false →
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) ∧
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ))
    (hbt : nk48Box2Contains b t0 t1) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ B := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  have hdom0 := hdom
  rcases hdom with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, hord⟩
  have ht2_eq : t2 = Real.pi - t0 - t1 := by linarith
  have hsum_le : t0 + t1 ≤ Real.pi := by linarith
  have hp2B : (sp.p2 : ℝ) * Real.pi ≤ B := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_p2Pi_le_cMaxHi sp0).trans hcmaxB
  have hcoeff := faceCoeffs48_encloses hpV ht hbt ht0 ht1 hsum_le
  have htr := ht.dom hbt ht0 ht1 hsum_le
  have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
  have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
  have hxb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.xv)
  have hyb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.yv)
  dsimp [trIv48] at hxb hyb
  unfold NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrig48 at hok
  dsimp (config := { zeta := false }) only at hok
  set cIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.p2Pi
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp0 b.x)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp1 b.y))
  set aIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2sq)
  set bIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 s0)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 s1))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 s2))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_1)) s0)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_0)) s1)))
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_2)) s0)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_0)) s2))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_2)) s1)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_1)) s2)))
  by_cases hvalid : (!(cIv.isValid && aIv.isValid && bIv.isValid)) = true
  · rw [ite_eq_left hvalid] at hok; cases hok
  have hvalidF : (!(cIv.isValid && aIv.isValid && bIv.isValid)) = false := Bool.eq_false_iff.mpr hvalid
  rcases nk48_bool_and3_true hvalidF with ⟨hcV, haV, hbV⟩
  have ⟨hs0sqV, hs1sqV, _⟩ := nk48_aIv_s_isValid haV
  have hs0V := hs0_sq hs0sqV
  have hs1V := hs1_sq hs1sqV
  rw [ite_eq_right hvalid] at hok
  cases hqm0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv with
  | none =>
    rw [hqm0] at hok
    exact absurd hok (by intro h; simp only [Option.isNone_none, ↓reduceIte] at h; cases h)
  | some qm0 =>
    have hb2aV := nk48_quadMax01Upper_b2a_isValid hqm0
    rw [hqm0] at hok
    have hok_q : ∀ {x y : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48},
        (let qm0Opt : Option Int64 := some qm0
         if qm0Opt.isNone then x else if cIv.hi + qm0Opt.getD 0 ≤ bound48 then .ok else y) = .ok →
        (if cIv.hi + qm0 ≤ bound48 then .ok else y) = .ok := fun h => h
    replace hok := hok_q hok
    have hcB := nk48_le_of_valid hcoeff.1 hcV
    have hcL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hcV)
    dsimp [trIv48] at hcL
    by_cases hnat : cIv.hi + qm0 ≤ bound48
    · have hqs := nk48_quadMax01Upper hcoeff.2.1 hcoeff.2.2.1 hρ0 hρ1 hqm0
      have hqnn := nk48_quadMax01Upper_nonneg hqm0
      have hsumI := nk48_sum2_le (by omega) (by omega) (by omega) hqs.2 hnat
      have hsumR : (cIv.hi.toInt : ℝ) / S48R + (qm0.toInt : ℝ) / S48R ≤ (bound48.toInt : ℝ) / S48R := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsumI) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
      rw [ht2_eq]; unfold faceObj; linarith [hcB.2, hqs.1, hsumR, hb48B]
    rw [ite_eq_right hnat] at hok
    let da0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s2_0)
    let da1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s2_1)
    let da2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2_2)
    let db0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_0
    let db1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_1
    let db2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_2
    let daX := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da0 da2
    let daY := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da1 da2
    let dbX := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db0 db2
    let dbY := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db1 db2
    let gx1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add daX dbX)
    let gy1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add daY dbY)
    by_cases hgv1 : (!(gx1.isValid && gy1.isValid)) = true
    · rw [ite_eq_left hgv1] at hok; cases hok
    have hgv1F : (!(gx1.isValid && gy1.isValid)) = false := Bool.eq_false_iff.mpr hgv1
    rcases nk48_bool_and2_true hgv1F with ⟨hgx1V, hgy1V⟩
    rw [ite_eq_right (by rw [hgv1F]; decide)] at hok
    -- Prove rho1Res = 0 and faceObj sp 1 t0 t1 t2 ≤ B
    set ax1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gx1
    set ay1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gy1
    set rx1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gx1 ax1
    set ry1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gy1 ay1
    set ok1 := rx1 != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 && ry1 != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48
    set g101 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub p48.dp0 p48.dp1)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da0 da1)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db0 db1))
    set corner1Ok :=
      ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gy1.lo &&
          NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.x p48.p1 p48.p0 s0.lo s0.hi) ||
        (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gx1.lo &&
          NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.y p48.p0 p48.p1 s1.lo s1.hi)) ||
      ((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
          p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
        g101.isValid && g101.hi ≤ (0 : Int64) && (0 : Int64) ≤ gy1.lo) ||
      ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
          p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
        g101.isValid && (0 : Int64) ≤ g101.lo && (0 : Int64) ≤ gx1.lo)
    have hnot_rho1 : ∀ (r : UInt8) (sp rest : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48),
        sp ≠ .ok →
        (if (r == 1) = true then .refute else if (r == 2) = true then sp else rest) = .ok →
        r ≠ 1 ∧ r ≠ 2 := by
      intro r sp rest hsp hh
      constructor
      · intro h1; subst h1; simp at hh
      · intro h2; subst h2; simp at hh; exact hsp hh
    let pt1_ := NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax1 ay1
    let v1a_ := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add pt1_.1 pt1_.2.1) pt1_.2.2
    let c1_ := corner1Ok ||
      ok1 && (rx1 == (0 : Int64) && ry1 == (0 : Int64) &&
        (ax1 == (0 : Int64) && ay1 == (0 : Int64) ||
          ax1 == (0 : Int64) && decide (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ay1) &&
            p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64) ||
          decide (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ax1) && ay1 == (0 : Int64) &&
            p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)))
    let c2_ := ok1 && v1a_.isValid && decide (v1a_.hi + rx1 + ry1 ≤ bound48)
    let feas1_ := decide ((0 : Int64) ≤ ax1) && decide ((0 : Int64) ≤ ay1) &&
      decide (ax1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48) &&
      (!p48.ordered || (decide (ax1 ≤ ay1) && decide (ax1 + ay1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48)))
    let hf_ := feas1_ && v1a_.isValid && decide (bound48 + (2 : Int64) < v1a_.lo)
    have hnot12 := hnot_rho1
      (if c1_ then (0, none)
       else if c2_ then (0, some (pt1_.1, pt1_.2.1, pt1_.2.2))
       else if hf_ then (1, none)
       else (2, none)).1
      _ _ (fun hh => by cases hh) hok
    have hrho1_pair := faceRho1_pair_aux (NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48) ax1 ay1
      c1_
      (corner1Ok || (ok1 && rx1 == (0 : Int64) && ry1 == (0 : Int64) &&
        ((ax1 == (0 : Int64) && ay1 == (0 : Int64)) ||
         (ax1 == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ay1 &&
            p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) ||
         (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ax1 && ay1 == (0 : Int64) &&
            p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)))))
      c2_ hf_
      (fun h => by dsimp only [c1_] at h; simp only [Bool.or_eq_true, Bool.and_assoc] at h ⊢; exact h)
      (by
        have h := hnot12.1
        cases hc1 : c1_ <;> cases hc2 : c2_ <;> cases hhf : hf_ <;>
          simp [hc1, hc2, hhf] at h ⊢)
      (by
        have h := hnot12.2
        cases hc1 : c1_ <;> cases hc2 : c2_ <;> cases hhf : hf_ <;>
          simp [hc1, hc2, hhf] at h ⊢)
    have hpt1_ok := hrho1_pair.1
    have hrho1_r0 := hrho1_pair.2.1
    have hpt1_cache := hrho1_pair.2.2
    dsimp only [c1_, c2_, hf_, feas1_, v1a_, pt1_] at hrho1_r0 hpt1_cache
    have hstep_ok : ∀ (r1 : UInt8)
        (sp rest : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48),
        (if (r1 == 1) = true then .refute else if (r1 == 2) = true then sp else rest) = .ok →
        r1 ≠ 1 → r1 ≠ 2 → rest = .ok := by
      intro r1 sp rest hh h1 h2
      have hb1 : (r1 == 1) = false := Bool.eq_false_iff.mpr fun e => h1 (beq_iff_eq.mp e)
      have hb2 : (r1 == 2) = false := Bool.eq_false_iff.mpr fun e => h2 (beq_iff_eq.mp e)
      rw [hb1, hb2] at hh; simp only [Bool.false_eq_true, ↓reduceIte] at hh; exact hh
    have hok_int := hstep_ok _ _ _ hok hnot12.1 hnot12.2
    have hf1 : faceObj sp 1 t0 t1 t2 ≤ B := by
      rw [ht2_eq]
      exact faceRho1_ok_sound hpV hcmaxB hb48B hbD ht hs0V hs1V hbt ht0 ht1 hsum_le
        ⟨hgx1V, hgy1V, hpt1_ok⟩
    by_cases hni : (!p48.noInt && aIv.lo < (0 : Int64) && (0 : Int64) < bIv.hi &&
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo < (0 : Int64)) = false
    · rcases faceAlgCap48_sound hpV hcmaxB hb48B hcV haV hbV hb2aV hρ0 hρ1 ht0 ht1 ht2 hsum hdom0 hcan
        (by rw [ht2_eq]; exact hcoeff.1) (by rw [ht2_eq]; exact hcoeff.2.1) (by rw [ht2_eq]; exact hcoeff.2.2.1)
        hf1 (Or.inl hni) with hokB | ⟨ha_n, hb_p, hba_n⟩
      · exact hokB
      · exfalso
        have haB := nk48_le_of_valid hcoeff.2.1 haV
        have hbB := nk48_le_of_valid hcoeff.2.2.1 hbV
        have hbaB := nk48_le_of_valid (nk48_add hcoeff.2.2.1 (nk48_scale2 hcoeff.2.1)) hb2aV
        rw [← ht2_eq] at haB hbB hbaB
        have ha_l : aIv.lo < (0 : Int64) := Int64.lt_iff_toInt_lt.mpr <| by
          have : (aIv.lo.toInt : ℝ) < 0 := by nlinarith only [haB.1, ha_n, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos, div_mul_cancel₀ (aIv.lo.toInt : ℝ) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne']
          exact_mod_cast this
        have hb_h : (0 : Int64) < bIv.hi := Int64.lt_iff_toInt_lt.mpr <| by
          have : 0 < (bIv.hi.toInt : ℝ) := by nlinarith only [hbB.2, hb_p, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos, div_mul_cancel₀ (bIv.hi.toInt : ℝ) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne']
          exact_mod_cast this
        have hba_l : (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo < (0 : Int64) :=
          Int64.lt_iff_toInt_lt.mpr <| by
            have : ((NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo.toInt : ℝ) < 0 := by
              nlinarith only [hbaB.1, hba_n, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos,
                div_mul_cancel₀ ((NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo.toInt : ℝ)
                  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne']
            exact_mod_cast this
        have hni_f : p48.noInt = false := by
          cases hn : p48.noInt
          · rfl
          · rcases hpV.noInt_sound hn with ⟨hm0, hm1, hm2⟩
            have hs0nn := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith only [hsum, ht1, ht2])
            have hs1nn := Real.sin_nonneg_of_nonneg_of_le_pi ht1 (by linarith only [hsum, ht0, ht2])
            have hs2nn := Real.sin_nonneg_of_nonneg_of_le_pi ht2 (by linarith only [hsum, ht0, ht1])
            unfold faceQuadB at hb_p
            nlinarith only [hb_p, hm0, hm1, hm2, hs0nn, hs1nn, hs2nn]
        simp [hni_f, ha_l, hb_h, hba_l] at hni
    · have hni_e : ∀ {x : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48},
          (let needInt := !p48.noInt && aIv.lo < (0 : Int64) && (0 : Int64) < bIv.hi &&
             (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo < (0 : Int64)
           if (!needInt) = true then .ok else x) = .ok → x = .ok := by
        intro x hx; dsimp only at hx
        rw [Bool.eq_true_of_not_eq_false hni] at hx
        exact hx
      replace hok_int := hni_e hok_int
      by_cases halg : cIv.hi + min (-aIv.lo) (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 bIv.hi 2) ≤ bound48
      · rcases faceAlgCap48_sound hpV hcmaxB hb48B hcV haV hbV hb2aV hρ0 hρ1 ht0 ht1 ht2 hsum hdom0 hcan
          (by rw [ht2_eq]; exact hcoeff.1) (by rw [ht2_eq]; exact hcoeff.2.1) (by rw [ht2_eq]; exact hcoeff.2.2.1)
          hf1 (Or.inr halg) with hokB | ⟨ha_n, hb_p, hba_n⟩
        · exact hokB
        · have hq := quadMax01_le_algCap ha_n hb_p hba_n hρ0 hρ1
          have hV := nk48_le_of_valid hcoeff.2.1 haV
          have hW := nk48_le_of_valid hcoeff.2.2.1 hbV
          rw [ht2_eq] at hq ⊢; unfold faceObj
          exact nk48_algCap_real_le hcV haV hbV hcB.2 hV.1 hW.2 halg hb48B hq
      · -- Interior MVT branch at ρ* = -b / (2a)
        by_cases hint : faceQuadA sp t0 t1 t2 < 0 ∧ 0 < faceQuadB sp t0 t1 t2 ∧
            faceQuadB sp t0 t1 t2 + 2 * faceQuadA sp t0 t1 t2 < 0
        · rcases hint with ⟨ha_neg, hb_pos, hba_neg⟩
          rw [ht2_eq] at ha_neg hb_pos hba_neg
          set ρs : ℝ := -faceQuadB sp t0 t1 (Real.pi - t0 - t1) /
            (2 * faceQuadA sp t0 t1 (Real.pi - t0 - t1))
          have hρs0 : 0 ≤ ρs := div_nonneg_of_nonpos (by linarith) (by linarith)
          have hρs1 : ρs ≤ 1 := by rw [div_le_one_of_neg (by linarith)]; linarith
          have hle_ρs : faceObj sp ρ t0 t1 t2 ≤ faceObj sp ρs t0 t1 (Real.pi - t0 - t1) := by
            rw [ht2_eq]; unfold faceObj
            have hcomp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quad_compSq_eq
              (a := faceQuadA sp t0 t1 (Real.pi - t0 - t1))
              (b := faceQuadB sp t0 t1 (Real.pi - t0 - t1)) (x := ρ) ha_neg.ne
            have hcomp2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quad_compSq_eq
              (a := faceQuadA sp t0 t1 (Real.pi - t0 - t1))
              (b := faceQuadB sp t0 t1 (Real.pi - t0 - t1)) (x := ρs) ha_neg.ne
            have h0 : ρs + faceQuadB sp t0 t1 (Real.pi - t0 - t1) /
                (2 * faceQuadA sp t0 t1 (Real.pi - t0 - t1)) = 0 := by dsimp [ρs]; field_simp [ha_neg.ne]; ring
            rw [h0] at hcomp2
            have hsq : faceQuadA sp t0 t1 (Real.pi - t0 - t1) *
                (ρ + faceQuadB sp t0 t1 (Real.pi - t0 - t1) /
                  (2 * faceQuadA sp t0 t1 (Real.pi - t0 - t1))) ^ 2 ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg ha_neg.le (sq_nonneg _)
            linarith
          have hρE := faceRhoBox48_encloses hcoeff.2.2.2.1 hcoeff.2.2.2.2 ha_neg hb_pos hba_neg
          have halg_e : ∀ {x : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48},
              (let algCap := min (-aIv.lo) (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 bIv.hi 2)
               if cIv.hi + algCap ≤ bound48 then .ok else x) = .ok → x = .ok := by
            intro x hx; dsimp only at hx; rw [ite_eq_right halg] at hx; exact hx
          replace hok_int := halg_e hok_int
          have hpt1C_eq :
              (if c1_ then ((0 : UInt8), (none : Option (NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48)))
               else if c2_ then (0, some (pt1_.1, pt1_.2.1, pt1_.2.2))
               else if hf_ then (1, none)
               else (2, none)).2 =
              (if c1_ then none else some (pt1_.1, pt1_.2.1, pt1_.2.2)) := by
            have h12_or : c1_ = true ∨ c2_ = true := by
              have h1 := hnot12.1; have h2 := hnot12.2
              cases hc1 : c1_ <;> cases hc2 : c2_ <;> cases hhf : hf_ <;>
                simp [hc1, hc2, hhf] at h1 h2 ⊢
            rcases h12_or with h1 | h2
            · rw [h1]; rfl
            · cases hc1 : c1_
              · rw [ite_eq_right Bool.false_ne_true, ite_eq_left h2, ite_eq_right Bool.false_ne_true]
              · rfl
          have hpt1_def : pt1_ = NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax1 ay1 := rfl
          have hcache_ok : ∀ v,
              (if c1_ then ((0 : UInt8), (none : Option (NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48)))
               else if c2_ then (0, some (pt1_.1, pt1_.2.1, pt1_.2.2))
               else if hf_ then (1, none)
               else (2, none)).2 = some v →
              v = NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax1 ay1 := by
            intro v hv
            rw [hpt1C_eq] at hv
            by_cases hc1 : c1_ = true
            · rw [ite_eq_left hc1] at hv; cases hv
            · rw [ite_eq_right hc1] at hv; cases hv
              exact ((congrArg (Prod.mk pt1_.1) (Prod.mk.eta (p := pt1_.2))).trans (Prod.mk.eta (p := pt1_))).trans hpt1_def
          have hρs_B : faceObj sp ρs t0 t1 (Real.pi - t0 - t1) ≤ B := by
            clear hnot12 hpt1C_eq hcoeff hcB hcL hnat hgv1 hgv1F hgx1V hgy1V hqm0 hb2aV hni halg hf1
            generalize
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2f (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2fsq)) = aF at hρE hok_int
            generalize
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 s0) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 s1))
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 s2f)) = bF at hρE hok_int
            dsimp only at hok_int
            cases hc_rb : (aF.isValid && bF.isValid && decide (aF.hi < (0 : Int64)))
            · rw [hc_rb] at hρE hok_int
              rw [ite_eq_right Bool.false_ne_true] at hρE hok_int
              exact faceStepWithTrig48_int_branch_ok hpV hcmaxB hb48B hbD hs0V hs1V hρs0 hρs1 hbt ht0 ht1 hsum_le
                htr.1 htr.2.1 ht hρE hcache_ok hok_int
            · rw [hc_rb] at hρE hok_int
              rw [ite_eq_left rfl] at hρE hok_int
              cases hd_rb : NativeKernel.VoronoiK2.Iv48Core.Iv48.div
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg bF)
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aF) with
              | none =>
                rw [hd_rb] at hρE hok_int; dsimp (config := { zeta := false }) only at hρE hok_int
                exact faceStepWithTrig48_int_branch_ok hpV hcmaxB hb48B hbD hs0V hs1V hρs0 hρs1 hbt ht0 ht1 hsum_le
                  htr.1 htr.2.1 ht hρE hcache_ok hok_int
              | some r =>
                rw [hd_rb] at hρE hok_int; dsimp (config := { zeta := false }) only at hρE hok_int
                exact faceStepWithTrig48_int_branch_ok hpV hcmaxB hb48B hbD hs0V hs1V hρs0 hρs1 hbt ht0 ht1 hsum_le
                  htr.1 htr.2.1 ht hρE hcache_ok hok_int
          exact hle_ρs.trans hρs_B
        · have h0B : faceLinC sp t0 t1 t2 ≤ B :=
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_c_le_cMaxHi sp0 hdom0 hcan).trans hcmaxB
          have h1B : faceLinC sp t0 t1 t2 + faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2 ≤ B := by
            unfold faceObj at hf1; linarith
          have hq := quad_le_max_endpoints hρ0 hρ1 hint
          unfold faceObj
          rcases le_total (0 : ℝ) (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) with hc | hc <;>
            simp [hc] at hq <;> linarith

private theorem faceStepWithTrig48_split_box {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48}
    {bound48 : Int64} {b b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48} {ax : Nat}
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrig48 p48 bound48 b
      s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 = .split ax b') :
    b' = b := by
  let Good (r : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48) : Prop :=
    r = .ok ∨ r = .refute ∨ (∃ a, r = .split a b)
  have hall : ∀ r, Good r → r = .split ax b' → b' = b := by
    intro r hr he
    rcases hr with rfl | rfl | ⟨_, rfl⟩
    · cases he
    · cases he
    · cases he; rfl
  apply hall _ _ h
  unfold NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrig48
  dsimp only
  have hite : ∀ {P : Prop} [Decidable P] {x y : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48},
      Good x → Good y → Good (if P then x else y) := by
    intro P _ x y hx hy; by_cases hp : P <;> simp only [hp, ↓reduceIte] <;> assumption
  have hok : Good .ok := Or.inl rfl
  have hrf : Good .refute := Or.inr (Or.inl rfl)
  have hsp : ∀ a, Good (.split a b) := fun a => Or.inr (Or.inr ⟨a, rfl⟩)
  apply hite (hsp _); apply hite (hsp _); apply hite hok; apply hite (hsp _)
  apply hite hrf; apply hite (hsp _); apply hite hok; apply hite hok; apply hite (hsp _)
  apply hite hok; apply hite hok; apply hite _ (hsp _)
  cases NativeKernel.VoronoiK2.Iv48Core.Iv48.div _ _ with
  | none => exact hsp _
  | some qt => dsimp only; exact hite hrf (hsp _)

private theorem faceStepBox48_ok_nat {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {B : ℝ}
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    {b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48} (_hb'D : FaceBox48Dom b')
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ht : FaceTrigValid48 b' s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2)
    (hnat :
      (let cIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.p2Pi
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp0 b'.x)
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp1 b'.y))
       let aIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2sq)
       let bIv0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 s0)
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 s1))
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 s2)
       let bF2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_1)) s0)
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_0)) s1)
       let bF1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_2)) s0)
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_0)) s2)
       let bF0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_2)) s1)
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_1)) s2)
       let bIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.inter (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter bIv0 bF2)
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter bF1 bF0)
       cIv.isValid = true ∧ aIv.isValid = true ∧ bIv.isValid = true ∧
         ∃ qm, NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv = some qm ∧
           cIv.hi + qm ≤ bound48))
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hb'C : nk48Box2Contains b' t0 t1) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ B := by
  rcases hdom with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, hord⟩
  have ht2_eq : t2 = Real.pi - t0 - t1 := by linarith
  have hcoeff := faceCoeffs48_encloses hpV ht hb'C ht0 ht1 (by linarith)
  rcases hnat with ⟨hcV, haV, hbV, qm, hqm, hle⟩
  have hcB := nk48_le_of_valid hcoeff.1 hcV
  have hcL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hcV)
  dsimp [trIv48] at hcL
  have hqs := nk48_quadMax01Upper hcoeff.2.1 hcoeff.2.2.1 hρ0 hρ1 hqm
  have hqnn := nk48_quadMax01Upper_nonneg hqm
  have hsumI := nk48_sum2_le
    (Int.le_trans hcL.1 hcL.2.1)
    hcL.2.2
    (Int.le_trans (by decide : -2305843009213693952 ≤ 0) hqnn)
    hqs.2 hle
  have hsumR : (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.p2Pi
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp0 b'.x)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp1 b'.y))).hi.toInt / S48R +
      (qm.toInt : ℝ) / S48R ≤ (bound48.toInt : ℝ) / S48R := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsumI) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
  rw [ht2_eq]; unfold faceObj; linarith [hcB.2, hqs.1, hsumR, hb48B]

private theorem faceStepBox48_body_elim {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48}
    {bound48 : Int64} {b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {res : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    (hst :
      (let cIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.p2Pi
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp0 b'.x)
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp1 b'.y))
       let aIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2sq)
       let bIv0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 s0)
           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 s1))
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 s2)
       let bF2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_1)) s0)
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_0)) s1)
       let bF1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_2)) s0)
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_0)) s2)
       let bF0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_2)) s1)
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_1)) s2)
       let bIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.inter (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter bIv0 bF2)
         (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter bF1 bF0)
       let okNat48 :=
         if cIv.isValid && aIv.isValid && bIv.isValid then
           match NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv with
           | some qm => cIv.hi + qm ≤ bound48
           | none => false
         else false
       if okNat48 then NativeKernel.VoronoiK2.StepRes.ok
       else NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrig48 p48 bound48 b'
         s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
         c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2) = res) :
    res = .ok ∨
    NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrig48 p48 bound48 b'
      s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 = res := by
  dsimp only at hst
  have h_ite : ∀ (c : Bool) (t e : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48),
      (if c = true then t else e) = res → res = t ∨ e = res := by
    intro c t e hh; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hh
    · exact Or.inr hh
    · exact Or.inl hh.symm
  exact h_ite _ _ _ hst

private theorem nk48_tighten_step_false {α : Type} {ordered : Bool} (ho : ordered = false)
    (x0 y0 x1 y1 : Int64) (ok : α) (f : NativeKernel.VoronoiK2.Iv48Core.Box2_48 → α)
    (h4 : ¬(x1 < x0 || y1 < y0) = true) :
    (let (x0', x1', y0', y1') :=
       if ordered then
         let y0a := max y0 x0
         let x1a := min x1 (min y1 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0a - y0a))
         let y1a := min y1 (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) 2)
         (x0, x1a, y0a, y1a)
       else (x0, x1, y0, y1)
     if x1' < x0' || y1' < y0' then ok
     else
       let b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48 := ⟨⟨x0', x1'⟩, ⟨y0', y1'⟩⟩
       f b') = f ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ := by
  subst ho; dsimp only; exact ite_eq_right h4

private theorem nk48_tighten_step_true {α : Type} {ordered : Bool} (ho : ordered = true)
    (x0 y0 x1 y1 : Int64) (ok : α) (f : NativeKernel.VoronoiK2.Iv48Core.Box2_48 → α)
    (h4 :
      let y0a := max y0 x0
      let x1a := min x1 (min y1 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0a - y0a))
      let y1a := min y1 (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) 2)
      ¬(x1a < x0 || y1a < y0a) = true) :
    (let (x0', x1', y0', y1') :=
       if ordered then
         let y0a := max y0 x0
         let x1a := min x1 (min y1 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0a - y0a))
         let y1a := min y1 (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) 2)
         (x0, x1a, y0a, y1a)
       else (x0, x1, y0, y1)
     if x1' < x0' || y1' < y0' then ok
     else
       let b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48 := ⟨⟨x0', x1'⟩, ⟨y0', y1'⟩⟩
       f b') =
    f (let y0a := max y0 x0
       let x1a := min x1 (min y1 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - y0a - y0a))
       let y1a := min y1 (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 (NativeKernel.VoronoiK2.Iv48Core.piHi48 - x0) 2)
       ⟨⟨x0, x1a⟩, ⟨y0a, y1a⟩⟩) := by
  subst ho; dsimp only; exact ite_eq_right h4

private theorem faceStepBox48_trig_valid_proj {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    (hb : FaceBox48Dom b)
    {t2Full : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ht2 : t2Full = NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b.x b.y))
    {s0Raw c1_0 s2_0 c2_0 s1Raw c1_1 s2_1 c2_1 s2f c1_2 s2_2 c2_2 s2fb : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (hsc0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b.x = (s0Raw, c1_0, s2_0, c2_0))
    (hsc1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b.y = (s1Raw, c1_1, s2_1, c2_1))
    (hsc2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv t2Full = (s2f, c1_2, s2_2, c2_2))
    (hs2fb : NativeKernel.VoronoiK2.Iv48Core.Iv48.sin
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp t2Full 0 NativeKernel.VoronoiK2.Iv48Core.piHi48) = s2fb) :
    let t2In := (0 : Int64) ≤ t2Full.lo && t2Full.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48
    let s0 := s0Raw.clampNonneg; let s1 := s1Raw.clampNonneg
    let s2 := (if t2In then s2f else s2fb).clampNonneg
    let s0sq := s0.sq; let s1sq := s1.sq; let s2sq := s2.sq
    let area2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 ((s0.mul s1).mul s2)
    FaceTrigValid48 b s0 s1 s2 s0sq s1sq s2sq area2 s2f
      (if t2In then s2sq else s2f.sq)
      (if t2In then area2 else NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 ((s0.mul s1).mul s2f))
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 := by
  subst ht2; subst hs2fb
  have h := faceStepBox48_trig_valid hb
  dsimp only at h
  rw [hsc0, hsc1, hsc2] at h
  exact h

private abbrev nk48FaceBox48Tail :=
  NativeKernel.VoronoiK2.Iv48Core.faceStepBox48Tail

private abbrev nk48FaceBox48TailGen :=
  NativeKernel.VoronoiK2.Iv48Core.faceStepBox48TailGen

private theorem faceStepBox48_tighten_eq {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {ρ t0 t1 t2 : ℝ}
    (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hbt : nk48Box2Contains b t0 t1) :
    ∃ b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48,
      FaceBox48Dom b' ∧ nk48Box2Contains b' t0 t1 ∧
      NativeKernel.VoronoiK2.Iv48Core.faceStepBox48 p48 bound48 b =
        nk48FaceBox48Tail p48 bound48 b' := by
  obtain ⟨h1, h2, h3, htight⟩ := faceTightenBox48_sound hpV hdom hbt
  cases ho : p48.ordered
  · obtain ⟨h4, hb'D, hb'C⟩ := htight _ _ _ _ (by simp only [ho, Bool.false_eq_true, ↓reduceIte]; rfl)
    refine ⟨⟨⟨max (0 : Int64) b.x.lo, min b.x.hi (NativeKernel.VoronoiK2.Iv48Core.piHi48 - max (0 : Int64) b.y.lo)⟩,
             ⟨max (0 : Int64) b.y.lo, min b.y.hi (NativeKernel.VoronoiK2.Iv48Core.piHi48 - max (0 : Int64) b.x.lo)⟩⟩,
            hb'D, hb'C, ?_⟩
    rw [NativeKernel.VoronoiK2.Iv48Core.faceStepBox48.eq_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    exact nk48_tighten_step_false ho _ _ _ _ NativeKernel.VoronoiK2.StepRes.ok (nk48FaceBox48Tail p48 bound48) h4
  · obtain ⟨h4, hb'D, hb'C⟩ := htight _ _ _ _ (by simp only [ho, ↓reduceIte]; rfl)
    refine ⟨_, hb'D, hb'C, ?_⟩
    rw [NativeKernel.VoronoiK2.Iv48Core.faceStepBox48.eq_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    exact nk48_tighten_step_true ho _ _ _ _ NativeKernel.VoronoiK2.StepRes.ok (nk48FaceBox48Tail p48 bound48) h4

private theorem nk48FaceBox48Tail_eq_gen (p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48)
    (bound48 : Int64) (b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48) :
    nk48FaceBox48Tail p48 bound48 b' =
    (let t2Full := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
       (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y)
     nk48FaceBox48TailGen p48 bound48 b' t2Full
       (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.x)
       (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.y)
       (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv t2Full)) := rfl

private theorem faceStepBox48_ok_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {B : ℝ}
    (hcmaxB : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ B)
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    (hok : NativeKernel.VoronoiK2.Iv48Core.faceStepBox48 p48 bound48 b = .ok)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hcan : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered = false →
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) ∧
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ))
    (hbt : nk48Box2Contains b t0 t1) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ B := by
  obtain ⟨b', hb'D, hb'C, heq⟩ := faceStepBox48_tighten_eq hpV hdom hbt
  rw [heq, nk48FaceBox48Tail_eq_gen] at hok
  have hok' :
      nk48FaceBox48TailGen p48 bound48 b'
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.x)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.y)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y))) = .ok := hok
  rcases hsc0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.x with ⟨s0Raw, c1_0, s2_0, c2_0⟩
  rcases hsc1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.y with ⟨s1Raw, c1_1, s2_1, c2_1⟩
  rcases hsc2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y)) with ⟨s2f, c1_2, s2_2, c2_2⟩
  rw [hsc0, hsc1, hsc2] at hok'
  unfold nk48FaceBox48TailGen NativeKernel.VoronoiK2.Iv48Core.faceStepBox48TailGen at hok'
  dsimp (config := { zeta := false }) only at hok'
  extract_lets t2In s0 s1 s2 s0sq s1sq s2sq area2 cIv aIv bIv0 bF2 bF1 bF0 bIv okNat48 at hok'
  have ht := faceStepBox48_trig_valid_proj hb'D rfl hsc0 hsc1 hsc2 rfl
  have h_ite_ok : ∀ (c : Bool) (e : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48),
      (if c = true then .ok else e) = .ok → c = true ∨ e = .ok := by
    intro c e hh; cases c
    · rw [ite_eq_right Bool.false_ne_true] at hh; exact Or.inr hh
    · exact Or.inl rfl
  rcases h_ite_ok okNat48 _ hok' with hnat | htr
  · dsimp only [okNat48] at hnat
    by_cases hv : (cIv.isValid && aIv.isValid && bIv.isValid) = true
    · rw [ite_eq_left hv] at hnat
      cases hqm : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv with
      | none => rw [hqm] at hnat; cases hnat
      | some qm =>
        rw [hqm] at hnat; dsimp only at hnat; rw [decide_eq_true_eq] at hnat
        rcases Bool.and_eq_true_iff.mp hv with ⟨hv1, hbV⟩
        rcases Bool.and_eq_true_iff.mp hv1 with ⟨hcV, haV⟩
        exact faceStepBox48_ok_nat hpV hb48B hb'D ht ⟨hcV, haV, hbV, qm, hqm, hnat⟩ hdom hb'C
    · rw [ite_eq_right hv] at hnat; cases hnat
  · exact faceStepWithTrig48_ok_sound hpV hcmaxB hb48B hb'D ht nk48_sq_isValid nk48_sq_isValid htr hdom hcan hb'C

private theorem faceStepBox48_split_dom {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {b b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48} {ax : Nat}
    (hst : NativeKernel.VoronoiK2.Iv48Core.faceStepBox48 p48 bound48 b = .split ax b')
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hbt : nk48Box2Contains b t0 t1) :
    FaceBox48Dom b' ∧ nk48Box2Contains b' t0 t1 := by
  obtain ⟨b'', hb'D, hb'C, heq⟩ := faceStepBox48_tighten_eq hpV hdom hbt
  rw [heq, nk48FaceBox48Tail_eq_gen] at hst
  have hst' :
      nk48FaceBox48TailGen p48 bound48 b''
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b''.x b''.y))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.x)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.y)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b''.x b''.y))) = .split ax b' := hst
  rcases hsc0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.x with ⟨s0Raw, c1_0, s2_0, c2_0⟩
  rcases hsc1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.y with ⟨s1Raw, c1_1, s2_1, c2_1⟩
  rcases hsc2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b''.x b''.y)) with ⟨s2f, c1_2, s2_2, c2_2⟩
  rw [hsc0, hsc1, hsc2] at hst'
  unfold nk48FaceBox48TailGen NativeKernel.VoronoiK2.Iv48Core.faceStepBox48TailGen at hst'
  dsimp (config := { zeta := false }) only at hst'
  have h_ite : ∀ (c : Bool) (t e : NativeKernel.VoronoiK2.StepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48),
      (if c = true then t else e) = .split ax b' →
      .split ax b' = t ∨ e = .split ax b' := by
    intro c t e hh; cases c
    · rw [ite_eq_right Bool.false_ne_true] at hh; exact Or.inr hh
    · rw [ite_eq_left rfl] at hh; exact Or.inl hh.symm
  rcases h_ite _ _ _ hst' with hok | htr
  · cases hok
  · have hb_eq := faceStepWithTrig48_split_box htr; subst hb_eq; exact ⟨hb'D, hb'C⟩

private theorem faceCoarseSweep48Aux_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {B : ℝ}
    (hcmaxB : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ B)
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    (maxDepth maxBoxes : Nat)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hcan : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered = false →
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) ∧
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ)) :
    ∀ (rem i : Nat),
      NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48Aux
        NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48 p48 bound48 maxDepth maxBoxes rem i = 0 →
      ∀ idx : Nat, i ≤ idx → idx < i + rem →
        (hidx : idx < NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.size) →
        nk48Box2Contains (NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48[idx]).box t0 t1 →
        faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ B := by
  intro rem
  induction rem with
  | zero => intro i _ idx hle hlt; omega
  | succ rem ih =>
    intro i hsweep idx hle hlt hidx hin
    unfold NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48Aux at hsweep
    have hi : i < NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.size := by omega
    simp only [hi, ↓reduceDIte] at hsweep
    by_cases heq : i = idx
    · subst heq
      have hvalid := faceCoarseGrid48_valid i hi
      generalize hcell_eq : NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48[i]'hi = cell at hsweep hvalid hin
      obtain ⟨hbD, ht, hs0_v, hs1_v⟩ := hvalid
      rcases hdom with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, hord⟩
      have hdom0 : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2 :=
        ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, hord⟩
      have hnot_skip : (p48.ordered &&
          (cell.box.y.hi < cell.box.x.lo ||
           NativeKernel.VoronoiK2.Iv48Core.piHi48 < cell.box.x.lo + cell.box.y.lo + cell.box.y.lo)) = false := by
        rw [hpV.ordered_eq]
        cases ho : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered
        · simp
        · obtain ⟨h01, h12⟩ := hord ho
          have h1 : cell.box.x.lo ≤ cell.box.y.hi :=
            Int64.le_iff_toInt_le.mpr <| by
              exact_mod_cast (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp
                (hin.1.1.trans (h01.trans hin.2.2))
          have hpiI : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt = 884279719003556 := by decide
          have hx0 := Int64.le_iff_toInt_le.mp hbD.x0
          have hx1 := Int64.le_iff_toInt_le.mp hbD.x1
          have hy0 := Int64.le_iff_toInt_le.mp hbD.y0
          have hy1 := Int64.le_iff_toInt_le.mp hbD.y1
          have hxb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.xv)
          have hyb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.yv)
          dsimp [trIv48] at hxb hyb
          have h0I : (0 : Int64).toInt = 0 := rfl
          have hadd1 : (cell.box.x.lo + cell.box.y.lo).toInt = cell.box.x.lo.toInt + cell.box.y.lo.toInt :=
            DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)
          have hadd2 : (cell.box.x.lo + cell.box.y.lo + cell.box.y.lo).toInt =
              cell.box.x.lo.toInt + cell.box.y.lo.toInt + cell.box.y.lo.toInt := by
            rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega), hadd1]
          have h2 : cell.box.x.lo + cell.box.y.lo + cell.box.y.lo ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48 :=
            Int64.le_iff_toInt_le.mpr <| by
              have hsumR : ((cell.box.x.lo.toInt : ℝ) + (cell.box.y.lo.toInt : ℝ) + (cell.box.y.lo.toInt : ℝ)) / S48R ≤
                  (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R := by
                rw [add_div, add_div]
                have hpi' : Real.pi ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.2
                have hx0R : (cell.box.x.lo.toInt : ℝ) / S48R ≤ t0 := hin.1.1
                have hy0R : (cell.box.y.lo.toInt : ℝ) / S48R ≤ t1 := hin.2.1
                linarith
              rw [hadd2]; exact_mod_cast (div_le_div_iff_of_pos_right DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos).mp hsumR
          have hnl1 : ¬(cell.box.y.hi < cell.box.x.lo) := fun hlt =>
            absurd (Int64.lt_iff_toInt_lt.mp hlt) (not_lt_of_ge (Int64.le_iff_toInt_le.mp h1))
          have hnl2 : ¬(NativeKernel.VoronoiK2.Iv48Core.piHi48 < cell.box.x.lo + cell.box.y.lo + cell.box.y.lo) := fun hlt =>
            absurd (Int64.lt_iff_toInt_lt.mp hlt) (not_lt_of_ge (Int64.le_iff_toInt_le.mp h2))
          simp [hnl1, hnl2]
      rw [hnot_skip] at hsweep
      simp only [Bool.false_eq_true, ↓reduceIte] at hsweep
      have hcoeff := faceCoeffs48_encloses hpV ht hin ht0 ht1 (by linarith)
      have ht2_eq : t2 = Real.pi - t0 - t1 := by linarith
      set cIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.p2Pi
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp0 cell.box.x)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp1 cell.box.y))
      set aIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add cell.area2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 cell.s0sq))
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 cell.s1sq))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 cell.s2sq)
      set bIv0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 cell.s0)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 cell.s1))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 cell.s2)
      set bF2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 cell.c1_1)) cell.s0)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 cell.c1_0)) cell.s1)
      set bF1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 cell.c1_2)) cell.s0)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 cell.c1_0)) cell.s2)
      set bF0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 cell.c1_2)) cell.s1)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 cell.c1_1)) cell.s2)
      set bIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.inter (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter bIv0 bF2)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter bF1 bF0)
      have hokN_eq : ∀ (f : Bool) (t e : UInt8),
          (if f = true then t else e) = 0 → (f = true ∧ t = 0) ∨ e = 0 := by
        intro f t e hh; cases f
        · exact Or.inr hh
        · exact Or.inl ⟨rfl, hh⟩
      rcases hokN_eq _ _ _ hsweep with ⟨hnat, _⟩ | hrest
      · by_cases hv : (cIv.isValid && aIv.isValid && bIv.isValid) = true
        · rw [ite_eq_left hv] at hnat
          rcases Bool.and_eq_true_iff.mp hv with ⟨hv1, hbV⟩
          rcases Bool.and_eq_true_iff.mp hv1 with ⟨hcV, haV⟩
          cases hqm : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv with
          | none => rw [hqm] at hnat; cases hnat
          | some qm =>
            rw [hqm] at hnat; dsimp only at hnat; rw [decide_eq_true_eq] at hnat
            have hcB := nk48_le_of_valid hcoeff.1 hcV
            have hcL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hcV)
            dsimp [trIv48] at hcL
            have hqs := nk48_quadMax01Upper hcoeff.2.1 hcoeff.2.2.1 hρ0 hρ1 hqm
            have hqnn := nk48_quadMax01Upper_nonneg hqm
            have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
            have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
            have hsumI := nk48_sum2_le
              (by omega) (by omega)
              (by have := hqnn; omega)
              hqs.2 hnat
            have hsumR : (cIv.hi.toInt : ℝ) / S48R + (qm.toInt : ℝ) / S48R ≤ (bound48.toInt : ℝ) / S48R := by
              rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsumI) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le
            rw [ht2_eq]; unfold faceObj; linarith [hcB.2, hqs.1, hsumR, hb48B]
        · rw [ite_eq_right hv] at hnat; cases hnat
      · cases hst : NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrig48 p48 bound48
            cell.box cell.s0 cell.s1 cell.s2 cell.s0sq cell.s1sq cell.s2sq cell.area2
            cell.s2f cell.s2fsq cell.area2f cell.c2_0 cell.s2_0 cell.c1_0
            cell.c2_1 cell.s2_1 cell.c1_1 cell.c2_2 cell.s2_2 cell.c1_2 with
        | ok =>
          exact faceStepWithTrig48_ok_sound hpV hcmaxB hb48B hbD ht hs0_v hs1_v hst hdom0 hcan hin
        | refute =>
          rw [hst] at hrest; cases hrest
        | split ax b' =>
          rw [hst] at hrest
          have hsweep' : (let w1 : NativeKernel.VoronoiK2.Iv48Core.Box2_48 := if ax == 0 then ⟨b'.x.split.1, b'.y⟩ else ⟨b'.x, b'.y.split.1⟩
            let w2 : NativeKernel.VoronoiK2.Iv48Core.Box2_48 := if ax == 0 then ⟨b'.x.split.2, b'.y⟩ else ⟨b'.x, b'.y.split.2⟩
            if NativeKernel.VoronoiK2.Iv48Core.worklist2_48
              (NativeKernel.VoronoiK2.Iv48Core.faceStepBox48 p48 bound48) maxBoxes
              [(maxDepth, w1), (maxDepth, w2)] == 0 then
              NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48Aux
                NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48 p48 bound48 maxDepth maxBoxes rem (i + 1)
            else NativeKernel.VoronoiK2.Iv48Core.worklist2_48
              (NativeKernel.VoronoiK2.Iv48Core.faceStepBox48 p48 bound48) maxBoxes
              [(maxDepth, w1), (maxDepth, w2)]) = 0 := by
            cases ha0 : (ax == 0) <;>
              (simp only [ha0, Bool.false_eq_true, ↓reduceIte] at hrest ⊢; exact hrest)
          have hb'_eq := faceStepWithTrig48_split_box hst
          subst hb'_eq
          have hwl_ok : ∀ (w1 w2 : NativeKernel.VoronoiK2.Iv48Core.Box2_48),
              NativeKernel.VoronoiK2.Iv48Core.worklist2_48
                (NativeKernel.VoronoiK2.Iv48Core.faceStepBox48 p48 bound48) maxBoxes
                [(maxDepth, w1), (maxDepth, w2)] = 0 →
              (nk48Box2Contains w1 t0 t1 ∨ nk48Box2Contains w2 t0 t1) →
              faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ B := by
            intro w1 w2 hwl hor
            have hres := nk48_worklist2_48_sound
              (step := NativeKernel.VoronoiK2.Iv48Core.faceStepBox48 p48 bound48)
              (BoxOk := fun bx => nk48Box2Contains bx t0 t1 →
                faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ B)
              (fun bx hs hc => faceStepBox48_ok_sound hpV hcmaxB hb48B hs hdom0 hcan hc)
              (fun bx _ bx' hs hok hc => hok (faceStepBox48_split_dom hpV hs hdom0 hc).2)
              (fun bx h1 h2 hc => by
                rcases nk48_split_cover hc.1 with hx1 | hx2
                · exact h1 ⟨hx1, hc.2⟩
                · exact h2 ⟨hx2, hc.2⟩)
              (fun bx h1 h2 hc => by
                rcases nk48_split_cover hc.2 with hy1 | hy2
                · exact h1 ⟨hc.1, hy1⟩
                · exact h2 ⟨hc.1, hy2⟩)
              maxBoxes [(maxDepth, w1), (maxDepth, w2)] hwl
            rcases hor with h1 | h2
            · exact hres (maxDepth, w1) (by simp) h1
            · exact hres (maxDepth, w2) (by simp) h2
          by_cases hax : (ax == 0) = true
          · simp only [hax, ↓reduceIte] at hsweep'
            by_cases hr0 : (NativeKernel.VoronoiK2.Iv48Core.worklist2_48
                (NativeKernel.VoronoiK2.Iv48Core.faceStepBox48 p48 bound48) maxBoxes
                [(maxDepth, ⟨cell.box.x.split.1, cell.box.y⟩), (maxDepth, ⟨cell.box.x.split.2, cell.box.y⟩)] == 0) = true
            · exact hwl_ok _ _ (beq_iff_eq.mp hr0) (by
                rcases nk48_split_cover hin.1 with hx1 | hx2
                · exact Or.inl ⟨hx1, hin.2⟩
                · exact Or.inr ⟨hx2, hin.2⟩)
            · simp [hr0] at hsweep'
              exact hwl_ok _ _ hsweep' (by
                rcases nk48_split_cover hin.1 with hx1 | hx2
                · exact Or.inl ⟨hx1, hin.2⟩
                · exact Or.inr ⟨hx2, hin.2⟩)
          · simp only [Bool.eq_false_iff.mpr hax, Bool.false_eq_true, ↓reduceIte] at hsweep'
            by_cases hr0 : (NativeKernel.VoronoiK2.Iv48Core.worklist2_48
                (NativeKernel.VoronoiK2.Iv48Core.faceStepBox48 p48 bound48) maxBoxes
                [(maxDepth, ⟨cell.box.x, cell.box.y.split.1⟩), (maxDepth, ⟨cell.box.x, cell.box.y.split.2⟩)] == 0) = true
            · exact hwl_ok _ _ (beq_iff_eq.mp hr0) (by
                rcases nk48_split_cover hin.2 with hy1 | hy2
                · exact Or.inl ⟨hin.1, hy1⟩
                · exact Or.inr ⟨hin.1, hy2⟩)
            · simp [hr0] at hsweep'
              exact hwl_ok _ _ hsweep' (by
                rcases nk48_split_cover hin.2 with hy1 | hy2
                · exact Or.inl ⟨hin.1, hy1⟩
                · exact Or.inr ⟨hin.1, hy2⟩)
    · have hnext : NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48Aux
          NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48 p48 bound48 maxDepth maxBoxes rem (i + 1) = 0 := by
        generalize NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48[i]'hi = cell at hsweep
        by_cases hsk : (p48.ordered &&
            (cell.box.y.hi < cell.box.x.lo ||
             NativeKernel.VoronoiK2.Iv48Core.piHi48 < cell.box.x.lo + cell.box.y.lo + cell.box.y.lo)) = true
        · rw [ite_eq_left hsk] at hsweep; exact hsweep
        · rw [ite_eq_right hsk] at hsweep
          have h_ite_next : ∀ (c : Bool) (r : UInt8),
              (if c = true then
                NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48Aux
                  NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48 p48 bound48 maxDepth maxBoxes rem (i + 1)
               else r) = 0 →
              NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48Aux
                NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48 p48 bound48 maxDepth maxBoxes rem (i + 1) = 0 ∨ r = 0 := by
            intro c r hh; cases c
            · rw [ite_eq_right Bool.false_ne_true] at hh; exact Or.inr hh
            · rw [ite_eq_left rfl] at hh; exact Or.inl hh
          rcases h_ite_next _ _ hsweep with hnext' | hsweep
          · exact hnext'
          · cases hst : NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrig48 p48 bound48 cell.box
                cell.s0 cell.s1 cell.s2 cell.s0sq cell.s1sq cell.s2sq cell.area2 cell.s2f cell.s2fsq cell.area2f
                cell.c2_0 cell.s2_0 cell.c1_0 cell.c2_1 cell.s2_1 cell.c1_1 cell.c2_2 cell.s2_2 cell.c1_2 with
            | ok => rw [hst] at hsweep; exact hsweep
            | refute => rw [hst] at hsweep; cases hsweep
            | split ax b' =>
              rw [hst] at hsweep; dsimp only at hsweep
              by_cases hwl : (NativeKernel.VoronoiK2.Iv48Core.worklist2_48
                  (NativeKernel.VoronoiK2.Iv48Core.faceStepBox48 p48 bound48) maxBoxes
                  [(maxDepth, (if ax == 0 then (⟨b'.x.split.1, b'.y⟩, ⟨b'.x.split.2, b'.y⟩)
                    else (⟨b'.x, b'.y.split.1⟩, ⟨b'.x, b'.y.split.2⟩) : NativeKernel.VoronoiK2.Iv48Core.Box2_48 × NativeKernel.VoronoiK2.Iv48Core.Box2_48).1),
                   (maxDepth, (if ax == 0 then (⟨b'.x.split.1, b'.y⟩, ⟨b'.x.split.2, b'.y⟩)
                    else (⟨b'.x, b'.y.split.1⟩, ⟨b'.x, b'.y.split.2⟩) : NativeKernel.VoronoiK2.Iv48Core.Box2_48 × NativeKernel.VoronoiK2.Iv48Core.Box2_48).2)] == 0) = true
              · rw [ite_eq_left hwl] at hsweep; exact hsweep
              · rw [ite_eq_right hwl] at hsweep; exact absurd (beq_iff_eq.mpr hsweep) hwl
      exact ih (i + 1) hnext idx (by omega) (by omega) hidx hin

private theorem faceCoarseSweep48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 : Int64} {B : ℝ}
    (hcmaxB : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ B)
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    {maxDepth maxBoxes : Nat}
    (h : NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48 p48 bound48 maxDepth maxBoxes = 0)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain sp0.ordered ρ t0 t1 t2) :
    faceObj sp0 ρ t0 t1 t2 ≤ B := by
  obtain ⟨u0, u1, u2, hdomC, hobjEq, hcan⟩ := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec_sound sp0 hdom
  rw [← hobjEq]
  rcases hdomC with ⟨hρ0, hρ1, hu0, hu1, hu2, hsum, hord⟩
  obtain ⟨idx, hidx, hin⟩ := faceCoarseGrid48_cover hu0 hu1 (by linarith)
  exact faceCoarseSweep48Aux_sound hpV hcmaxB hb48B maxDepth maxBoxes
    ⟨hρ0, hρ1, hu0, hu1, hu2, hsum, hord⟩ hcan
    NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.size 0 h idx (Nat.zero_le _) (by omega) hidx hin

/-- Direct kernel-checked soundness of `NativeKernel.VoronoiK2.autoCheckFaceBudget`
(both the fast `Iv48` path and the exact `S = 2^64` fallback).
Matches `Bridges.NativeFlowDuality.VoronoiK2FastSound.face_budget_sound` directly. -/
theorem native_autoCheckFaceBudget_sound (sp : FaceSpec) {boundRaw : Int}
    {maxDepth maxBoxes : Nat}
    (h : NativeKernel.VoronoiK2.autoCheckFaceBudget (toNKFaceSpec sp) boundRaw maxDepth maxBoxes = true) :
    ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
      faceObj sp ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
  intro ρ t0 t1 t2 hdom
  unfold NativeKernel.VoronoiK2.autoCheckFaceBudget at h
  dsimp only at h
  set p := (toNKFaceSpec sp).toIv
  by_cases hcm : boundRaw < p.cMaxHi
  · simp [hcm] at h
  simp only [hcm, ↓reduceIte] at h
  have hcmax_le : p.cMaxHi ≤ boundRaw := not_lt.mp hcm
  have hcmaxB : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp).cMaxHi : ℝ) / (S : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
    have heq : p.cMaxHi = (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp).cMaxHi :=
      congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FastFaceIv.cMaxHi (trFFI_toIv sp)
    rw [← heq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hcmax_le) FixedIv.S_pos_real.le
  set b48I := NativeKernel.VoronoiK2.fdivPos boundRaw 65536
  generalize hp48 : NativeKernel.VoronoiK2.Iv48Core.toFaceIv48 p = p48 at h
  by_cases hfast : (p48.valid && decide (-2305843009213693952 ≤ b48I) &&
      decide (b48I ≤ 2305843009213693952)) = true
  · simp only [hfast, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hfast
    rcases hfast with ⟨hpV_b, hbLo, hbHi⟩
    have hpV := toFaceIv48_valid sp (hp48 ▸ hpV_b)
    rw [hp48] at hpV
    set res := NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48 p48 (Int64.ofInt b48I) maxDepth maxBoxes
    by_cases hr0 : (res == 0) = true
    · exact faceCoarseSweep48_sound hpV hcmaxB (nk48_bound_le_S hbLo hbHi rfl) (beq_iff_eq.mp hr0) hdom
    · simp only [Bool.eq_false_iff.mpr hr0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hr1 : (res == 1) = true
      · simp [hr1] at h
      · simp only [Bool.eq_false_iff.mpr hr1, Bool.false_eq_true, ↓reduceIte] at h
        exact nk_autoCheckFaceBudget64_sound sp hcmax_le h hdom
  · simp only [Bool.eq_false_iff.mpr hfast, Bool.false_eq_true, ↓reduceIte] at h
    exact nk_autoCheckFaceBudget64_sound sp hcmax_le h hdom

/-- Direct kernel-checked soundness of `NativeKernel.VoronoiK2.autoCheckFace`.
Matches `Bridges.NativeFlowDuality.VoronoiK2FastSound.face_sound` directly. -/
theorem native_autoCheckFace_sound (sp : FaceSpec) {boundRaw : Int} {depth : Nat}
    (h : NativeKernel.VoronoiK2.autoCheckFace (toNKFaceSpec sp) boundRaw depth = true) :
    ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
      faceObj sp ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ) :=
  native_autoCheckFaceBudget_sound sp h


/-! ## Section 4: Direct Soundness of `NativeKernel.VoronoiK2.evalFaceUpperOnline` -/

private theorem faceStepWithTrigUB48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 hiCap48 : Int64} {B : ℝ}
    (hcmaxB : ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ B)
    (hb48B : (bound48.toInt : ℝ) / S48R ≤ B)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48} (hbD : FaceBox48Dom b)
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ht : FaceTrigValid48 b s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2)
    (hs0_sq : s0sq.isValid = true → s0.isValid = true)
    (hs1_sq : s1sq.isValid = true → s1.isValid = true)
    (hres : NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48 p48 bound48 hiCap48 b
      s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 = .ok ∨
      ∃ h, NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48 p48 bound48 hiCap48 b
        s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
        c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 = .raiseHi h ∧ (h.toInt : ℝ) / S48R ≤ B)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hcan : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered = false →
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) ∧
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ))
    (hbt : nk48Box2Contains b t0 t1) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ B := by
  set sp := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0
  have hdom0 := hdom
  rcases hdom with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, hord⟩
  have ht2_eq : t2 = Real.pi - t0 - t1 := by linarith
  have hsum_le : t0 + t1 ≤ Real.pi := by linarith
  have hp2B : (sp.p2 : ℝ) * Real.pi ≤ B := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_p2Pi_le_cMaxHi sp0).trans hcmaxB
  have hcoeff := faceCoeffs48_encloses hpV ht hbt ht0 ht1 hsum_le
  have htr := ht.dom hbt ht0 ht1 hsum_le
  have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
  have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
  have hxb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.xv)
  have hyb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.yv)
  dsimp [trIv48] at hxb hyb
  -- Unfold step body once using a unified match hypothesis
  have hstep : ∀ st, st = NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48 p48 bound48 hiCap48 b
      s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 →
      (st = .ok ∨ ∃ h, st = .raiseHi h ∧ (h.toInt : ℝ) / S48R ≤ B) →
      faceObj sp ρ t0 t1 t2 ≤ B := by
    intro st hst hkind
    rw [NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48.eq_def] at hst
    dsimp only at hst
    set cIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.p2Pi
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp0 b.x)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.dp1 b.y))
    set aIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2sq)
    set bIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 s0)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 s1))
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 s2))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_1)) s0)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_0)) s1)))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_2)) s0)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_0)) s2))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_2)) s1)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.m2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_1)) s2)))
    have hnot_split : ∀ ax bx, st = .split ax bx → False := by
      intro ax bx hs; rcases hkind with h1 | ⟨_, h2, _⟩
      · rw [hs] at h1; cases h1
      · rw [hs] at h2; cases h2
    have hnot_raiseLo : ∀ lo bx, st = .raiseLo lo bx → False := by
      intro lo bx hs; rcases hkind with h1 | ⟨_, h2, _⟩
      · rw [hs] at h1; cases h1
      · rw [hs] at h2; cases h2
    by_cases hvalid : (!(cIv.isValid && aIv.isValid && bIv.isValid)) = true
    · simp only [cIv, aIv, bIv, hvalid, ↓reduceIte] at hst; exact absurd hst (hnot_split _ _)
    have hvalidF := Bool.eq_false_iff.mpr hvalid
    rcases nk48_bool_and3_true hvalidF with ⟨hcV, haV, hbV⟩
    have ⟨hs0sqV, hs1sqV, _⟩ := nk48_aIv_s_isValid haV
    have hs0V := hs0_sq hs0sqV
    have hs1V := hs1_sq hs1sqV
    simp only [cIv, aIv, bIv, hvalidF, Bool.false_eq_true, ↓reduceIte] at hst
    cases hqm0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv with
    | none => rw [hqm0] at hst; simp only [Option.isNone_none, ↓reduceIte] at hst; exact absurd hst (hnot_split _ _)
    | some qm0 =>
      have hb2aV := nk48_quadMax01Upper_b2a_isValid hqm0
      rw [hqm0] at hst; simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.getD_some] at hst
      have hcB := nk48_le_of_valid hcoeff.1 hcV
      have hcL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hcV)
      dsimp [trIv48] at hcL
      have hqs := nk48_quadMax01Upper hcoeff.2.1 hcoeff.2.2.1 hρ0 hρ1 hqm0
      have hqnn := nk48_quadMax01Upper_nonneg hqm0
      have hnat_bound : faceObj sp ρ t0 t1 t2 ≤ ((cIv.hi + qm0).toInt : ℝ) / S48R := by
        have hadd : (cIv.hi + qm0).toInt = cIv.hi.toInt + qm0.toInt :=
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)
        rw [hadd, Int.cast_add, add_div, ht2_eq]; unfold faceObj; linarith [hcB.2, hqs.1]
      by_cases hnat : cIv.hi + qm0 ≤ bound48
      · exact hnat_bound.trans ((nk48_int64_toReal_le hnat).trans hb48B)
      simp only [cIv] at hnat
      simp only [hnat, ↓reduceIte] at hst
      let da0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s2_0)
      let da1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s2_1)
      let da2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add c2_2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2_2)
      let db0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 c1_0
      let db1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 c1_1
      let db2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 c1_2
      let daX := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da0 da2
      let daY := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da1 da2
      let dbX := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db0 db2
      let dbY := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db1 db2
      let gx1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp0 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add daX dbX)
      let gy1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp1 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add daY dbY)
      by_cases hgv1 : (!(gx1.isValid && gy1.isValid)) = true
      · dsimp only [gx1, gy1, daX, daY, dbX, dbY, da0, da1, da2, db0, db1, db2] at hgv1; rw [ite_eq_left hgv1] at hst; exact absurd hst (hnot_split _ _)
      have hgv1F := Bool.eq_false_iff.mpr hgv1
      rcases nk48_bool_and2_true hgv1F with ⟨hgx1V, hgy1V⟩
      dsimp only [gx1, gy1, daX, daY, dbX, dbY, da0, da1, da2, db0, db1, db2] at hgv1F
      rw [ite_eq_right (by rw [hgv1F]; decide)] at hst
      -- Split on whether rho1St == 0, 1, or 2
      set ax1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gx1
      set ay1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gy1
      set rx1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gx1 ax1
      set ry1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gy1 ay1
      set ok1 := rx1 != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 && ry1 != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48
      set g101 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub p48.dp0 p48.dp1)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da0 da1)
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db0 db1))
      set c1A :=
        ((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
            p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
          g101.isValid && g101.hi ≤ (0 : Int64) && (0 : Int64) ≤ gy1.lo) ||
        ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
            p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
          g101.isValid && (0 : Int64) ≤ g101.lo && (0 : Int64) ≤ gx1.lo)
      set c1Ex := ok1 && (rx1 == (0 : Int64) && ry1 == (0 : Int64) &&
        ((ax1 == (0 : Int64) && ay1 == (0 : Int64)) ||
         (ax1 == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ay1 &&
            p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) ||
         (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ax1 && ay1 == (0 : Int64) &&
            p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64))))
      set pt1 := NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax1 ay1
      set v1a := NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.add pt1.1 pt1.2.1) pt1.2.2
      have hbranch2_nat : cIv.hi + qm0 ≤ hiCap48 →
          st = .raiseHi (cIv.hi + qm0) → faceObj sp ρ t0 t1 t2 ≤ B := by
        intro _ heq
        rcases hkind with h1 | ⟨h, h2, hB⟩
        · rw [heq] at h1; cases h1
        · rw [heq] at h2; cases h2; exact hnat_bound.trans hB
      by_cases h1ok : (c1A || c1Ex) = true ∨ (ok1 && v1a.isValid && v1a.hi + rx1 + ry1 ≤ bound48) = true
      · -- rho1St = 0: prove faceObj sp 1 t0 t1 t2 ≤ B, then check interior branch.
        have hf1 : faceObj sp 1 t0 t1 t2 ≤ B := by
          rw [ht2_eq]
          have hor_bool :
              ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gy1.lo &&
                  NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.x p48.p1 p48.p0 s0.lo s0.hi) ||
                (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gx1.lo &&
                  NativeKernel.VoronoiK2.Iv48Core.hypEdge2Ok48 p48 bound48 b.y p48.p0 p48.p1 s1.lo s1.hi) ||
                ((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
                    p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
                  g101.isValid && g101.hi ≤ (0 : Int64) && (0 : Int64) ≤ gy1.lo) ||
                ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
                    p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
                  g101.isValid && (0 : Int64) ≤ g101.lo && (0 : Int64) ≤ gx1.lo) ||
                c1Ex ||
                (ok1 && v1a.isValid && v1a.hi + rx1 + ry1 ≤ bound48)) = true := by
            rcases h1ok with h | h
            · rcases Bool.or_eq_true_iff.mp h with hc | hex
              · rcases Bool.or_eq_true_iff.mp hc with hL | hR
                · simp only [hL, Bool.true_or, Bool.or_true]
                · simp only [hR, Bool.or_true, Bool.true_or]
              · simp only [hex, Bool.or_true, Bool.true_or]
            · simp only [h, Bool.or_true]
          exact faceRho1_ok_sound hpV hcmaxB hb48B hbD ht hs0V hs1V hbt ht0 ht1 hsum_le
            ⟨hgx1V, hgy1V, by simpa only [Bool.or_assoc, Bool.and_assoc, c1Ex, ok1, pt1, v1a] using hor_bool⟩
        have hst_int := by
          have hr1_eq :
              (if c1A || c1Ex then ((0 : UInt8), (0 : Int64), (none : Option _))
               else if ok1 && v1a.isValid && v1a.hi + rx1 + ry1 ≤ bound48 then (0, 0, some (pt1.1, pt1.2.1, pt1.2.2))
               else if ((0 : Int64) ≤ ax1 && (0 : Int64) ≤ ay1 && ax1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
                   (!p48.ordered || (ax1 ≤ ay1 && ax1 + ay1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48))) &&
                   v1a.isValid && bound48 + (2 : Int64) < v1a.lo
                 then (1, v1a.lo, some (pt1.1, pt1.2.1, pt1.2.2))
               else (2, 0, some (pt1.1, pt1.2.1, pt1.2.2))).1 = 0 := by
            rcases h1ok with h1 | h2
            · rw [h1]; rfl
            · cases hc1 : (c1A || c1Ex)
              · rw [ite_eq_right Bool.false_ne_true, ite_eq_left h2]
              · rfl
          have hr2_eq :
              (if c1A || c1Ex then ((0 : UInt8), (0 : Int64), (none : Option _))
               else if ok1 && v1a.isValid && v1a.hi + rx1 + ry1 ≤ bound48 then (0, 0, some (pt1.1, pt1.2.1, pt1.2.2))
               else if ((0 : Int64) ≤ ax1 && (0 : Int64) ≤ ay1 && ax1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
                   (!p48.ordered || (ax1 ≤ ay1 && ax1 + ay1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48))) &&
                   v1a.isValid && bound48 + (2 : Int64) < v1a.lo
                 then (1, v1a.lo, some (pt1.1, pt1.2.1, pt1.2.2))
               else (2, 0, some (pt1.1, pt1.2.1, pt1.2.2))).2.2 =
              (if c1A || c1Ex then none else some (pt1.1, pt1.2.1, pt1.2.2)) := by
            rcases h1ok with h1 | h2
            · simp [h1]
            · cases hc1 : (c1A || c1Ex)
              · rw [ite_eq_right Bool.false_ne_true, ite_eq_left h2, ite_eq_right Bool.false_ne_true]
              · rfl
          have hst' := hst.symm
          generalize hr1_val :
              (if c1A || c1Ex then ((0 : UInt8), (0 : Int64), (none : Option _))
               else if ok1 && v1a.isValid && v1a.hi + rx1 + ry1 ≤ bound48 then (0, 0, some (pt1.1, pt1.2.1, pt1.2.2))
               else if ((0 : Int64) ≤ ax1 && (0 : Int64) ≤ ay1 && ax1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
                   (!p48.ordered || (ax1 ≤ ay1 && ax1 + ay1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48))) &&
                   v1a.isValid && bound48 + (2 : Int64) < v1a.lo
                 then (1, v1a.lo, some (pt1.1, pt1.2.1, pt1.2.2))
               else (2, 0, some (pt1.1, pt1.2.1, pt1.2.2))) = r1 at hst' hr1_eq hr2_eq
          rw [hr1_eq] at hst'
          rw [show ((0 : UInt8) == 1) = false by decide, show ((0 : UInt8) == 2) = false by decide] at hst'
          rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hr2_eq] at hst'
          exact hst'.symm
        have hcache_if : ∀ (axi ayi : Int64),
            (if (axi == ax1 && ayi == ay1) = true then (pt1.1, pt1.2.1, pt1.2.2)
             else NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi) =
            NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi := by
          intro axi ayi
          by_cases hxy : (axi == ax1 && ayi == ay1) = true
          · rw [ite_eq_left hxy]
            rcases Bool.and_eq_true_iff.mp hxy with ⟨hx, hy⟩
            rw [beq_iff_eq.mp hx, beq_iff_eq.mp hy]
          · rw [ite_eq_right hxy]
        by_cases hni : (!p48.noInt && aIv.lo < (0 : Int64) && (0 : Int64) < bIv.hi &&
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo < (0 : Int64)) = false
        · rcases faceAlgCap48_sound hpV hcmaxB hb48B hcV haV hbV hb2aV hρ0 hρ1 ht0 ht1 ht2 hsum hdom0 hcan
            (by rw [ht2_eq]; exact hcoeff.1) (by rw [ht2_eq]; exact hcoeff.2.1) (by rw [ht2_eq]; exact hcoeff.2.2.1)
            hf1 (Or.inl hni) with hokB | ⟨ha_n, hb_p, hba_n⟩
          · exact hokB
          · exfalso
            have haB := nk48_le_of_valid hcoeff.2.1 haV
            have hbB := nk48_le_of_valid hcoeff.2.2.1 hbV
            have hbaB := nk48_le_of_valid (nk48_add hcoeff.2.2.1 (nk48_scale2 hcoeff.2.1)) hb2aV
            rw [← ht2_eq] at haB hbB hbaB
            have ha_l : aIv.lo < (0 : Int64) := Int64.lt_iff_toInt_lt.mpr <| by
              have : (aIv.lo.toInt : ℝ) < 0 := by nlinarith only [haB.1, ha_n, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos, div_mul_cancel₀ (aIv.lo.toInt : ℝ) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne']
              exact_mod_cast this
            have hb_h : (0 : Int64) < bIv.hi := Int64.lt_iff_toInt_lt.mpr <| by
              have : 0 < (bIv.hi.toInt : ℝ) := by nlinarith only [hbB.2, hb_p, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos, div_mul_cancel₀ (bIv.hi.toInt : ℝ) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne']
              exact_mod_cast this
            have hba_l : (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo < (0 : Int64) :=
              Int64.lt_iff_toInt_lt.mpr <| by
                have : ((NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo.toInt : ℝ) < 0 := by
                  nlinarith only [hbaB.1, hba_n, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos,
                    div_mul_cancel₀ ((NativeKernel.VoronoiK2.Iv48Core.Iv48.add bIv (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aIv)).lo.toInt : ℝ)
                      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne']
                exact_mod_cast this
            have hni_f : p48.noInt = false := by
              cases hn : p48.noInt
              · rfl
              · rcases hpV.noInt_sound hn with ⟨hm0, hm1, hm2⟩
                have hs0nn := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith only [hsum, ht1, ht2])
                have hs1nn := Real.sin_nonneg_of_nonneg_of_le_pi ht1 (by linarith only [hsum, ht0, ht2])
                have hs2nn := Real.sin_nonneg_of_nonneg_of_le_pi ht2 (by linarith only [hsum, ht0, ht1])
                unfold faceQuadB at hb_p; nlinarith only [hb_p, hm0, hm1, hm2, hs0nn, hs1nn, hs2nn]
            rw [hni_f, decide_eq_true ha_l, decide_eq_true hb_h, decide_eq_true hba_l] at hni
            cases hni
        · have hni_t := Bool.eq_true_of_not_eq_false hni
          rw [ite_eq_right (by rw [hni_t]; decide)] at hst_int
          by_cases halg : cIv.hi + min (-aIv.lo) (NativeKernel.VoronoiK2.Iv48Core.cdivPos64 bIv.hi 2) ≤ bound48
          · rcases faceAlgCap48_sound hpV hcmaxB hb48B hcV haV hbV hb2aV hρ0 hρ1 ht0 ht1 ht2 hsum hdom0 hcan
              (by rw [ht2_eq]; exact hcoeff.1) (by rw [ht2_eq]; exact hcoeff.2.1) (by rw [ht2_eq]; exact hcoeff.2.2.1)
              hf1 (Or.inr halg) with hokB | ⟨ha_n, hb_p, hba_n⟩
            · exact hokB
            · -- already covered.
              have hq := quadMax01_le_algCap ha_n hb_p hba_n hρ0 hρ1
              have hV := nk48_le_of_valid hcoeff.2.1 haV
              have hW := nk48_le_of_valid hcoeff.2.2.1 hbV
              rw [ht2_eq] at hq ⊢; unfold faceObj
              exact nk48_algCap_real_le hcV haV hbV hcB.2 hV.1 hW.2 halg hb48B hq
          · rw [ite_eq_right halg] at hst_int
            by_cases hint : faceQuadA sp t0 t1 t2 < 0 ∧ 0 < faceQuadB sp t0 t1 t2 ∧
                faceQuadB sp t0 t1 t2 + 2 * faceQuadA sp t0 t1 t2 < 0
            · rcases hint with ⟨ha_neg, hb_pos, hba_neg⟩
              rw [ht2_eq] at ha_neg hb_pos hba_neg
              set ρs : ℝ := -faceQuadB sp t0 t1 (Real.pi - t0 - t1) /
                (2 * faceQuadA sp t0 t1 (Real.pi - t0 - t1))
              have hρs0 : 0 ≤ ρs := div_nonneg_of_nonpos (by linarith) (by linarith)
              have hρs1 : ρs ≤ 1 := by rw [div_le_one_of_neg (by linarith)]; linarith
              have hle_ρs : faceObj sp ρ t0 t1 t2 ≤ faceObj sp ρs t0 t1 (Real.pi - t0 - t1) := by
                rw [ht2_eq]; unfold faceObj
                have hc1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quad_compSq_eq (a := faceQuadA sp t0 t1 (Real.pi - t0 - t1))
                  (b := faceQuadB sp t0 t1 (Real.pi - t0 - t1)) (x := ρ) ha_neg.ne
                have hc2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.quad_compSq_eq (a := faceQuadA sp t0 t1 (Real.pi - t0 - t1))
                  (b := faceQuadB sp t0 t1 (Real.pi - t0 - t1)) (x := ρs) ha_neg.ne
                have hz : ρs + faceQuadB sp t0 t1 (Real.pi - t0 - t1) /
                    (2 * faceQuadA sp t0 t1 (Real.pi - t0 - t1)) = 0 := by dsimp [ρs]; field_simp [ha_neg.ne]; ring
                rw [hz] at hc2
                have hsq := mul_nonpos_of_nonpos_of_nonneg ha_neg.le
                  (sq_nonneg (ρ + faceQuadB sp t0 t1 (Real.pi - t0 - t1) /
                    (2 * faceQuadA sp t0 t1 (Real.pi - t0 - t1))))
                linarith
              have hρE := faceRhoBox48_encloses hcoeff.2.2.2.1 hcoeff.2.2.2.2 ha_neg hb_pos hba_neg
              by_cases hcond_rb :
                  ((NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2f (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2fsq)).isValid &&
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 s0) (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 s1))
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 s2f)).isValid &&
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2f (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2fsq)).hi < (0 : Int64)) = true <;>
                first
                | (rw [ite_eq_left hcond_rb] at hρE hst_int
                   cases hd_rb : NativeKernel.VoronoiK2.Iv48Core.Iv48.div
                       (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
                         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m0 s0)
                           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m1 s1))
                         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.m2 s2f)))
                       (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
                         (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
                           (NativeKernel.VoronoiK2.Iv48Core.Iv48.add area2f (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l0 s0sq))
                           (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l1 s1sq))
                         (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.l2 s2fsq))) <;>
                     (rw [hd_rb] at hρE hst_int; dsimp (config := { zeta := false }) only at hρE hst_int) <;>
                     first
                     | (rename_i r
                        have hchk : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp r 0 NativeKernel.VoronoiK2.Iv48Core.S48) ρs := hρE
                        clear hchk
                        let rhoBox : NativeKernel.VoronoiK2.Iv48Core.Iv48 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp r 0 NativeKernel.VoronoiK2.Iv48Core.S48)
                     | (let rhoBox : NativeKernel.VoronoiK2.Iv48Core.Iv48 := NativeKernel.VoronoiK2.Iv48Core.Iv48.unit01))
                | (rw [ite_eq_right hcond_rb] at hρE hst_int
                   let rhoBox : NativeKernel.VoronoiK2.Iv48Core.Iv48 := NativeKernel.VoronoiK2.Iv48Core.Iv48.unit01)
              all_goals
                by_cases hgvi : (!((NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp0
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq rhoBox) daX)
                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoBox dbX))).isValid &&
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp1
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq rhoBox) daY)
                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoBox dbY))).isValid)) = true
                · have hgvi' := hgvi; dsimp only [rhoBox] at hgvi'
                  rw [ite_eq_left hgvi'] at hst_int; exact absurd hst_int (hnot_split _ _)
                have hgviF := Bool.eq_false_iff.mpr hgvi
                rcases nk48_bool_and2_true hgviF with ⟨hgxiV, hgyiV⟩
                have hgvi' := hgvi; dsimp only [rhoBox] at hgvi'
                rw [ite_eq_right hgvi'] at hst_int
                let gxi := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp0
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq rhoBox) daX)
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoBox dbX))
                let gyi := NativeKernel.VoronoiK2.Iv48Core.Iv48.add p48.dp1
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq rhoBox) daY)
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoBox dbY))
                have hgI := fun (u v : ℝ) (huv : nk48Box2Contains b u v) =>
                  faceGrad48_encloses hpV ht hρE huv
                let gi01 := NativeKernel.VoronoiK2.Iv48Core.Iv48.add
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub p48.dp0 p48.dp1)
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.add
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq rhoBox) (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub da0 da1))
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul rhoBox (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub db0 db1)))
                let cornerIOk :=
                  ((b.x.lo == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.y.hi &&
                      p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) &&
                    gi01.isValid && gi01.hi ≤ (0 : Int64) && (0 : Int64) ≤ gyi.lo) ||
                  ((NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) &&
                      p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)) &&
                    gi01.isValid && (0 : Int64) ≤ gi01.lo && (0 : Int64) ≤ gxi.lo)
                let axi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gxi
                let ayi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gyi
                let rxi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gxi axi
                let ryi := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gyi ayi
                let oki := rxi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 && ryi != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48
                by_cases hci : (cornerIOk || (oki && (rxi == (0 : Int64) && ryi == (0 : Int64) &&
                    ((axi == (0 : Int64) && ayi == (0 : Int64)) ||
                     (axi == (0 : Int64) && NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ ayi &&
                        p48.dp1.lo == (0 : Int64) && p48.dp1.hi == (0 : Int64)) ||
                     (NativeKernel.VoronoiK2.Iv48Core.piHi48 ≤ axi && ayi == (0 : Int64) &&
                        p48.dp0.lo == (0 : Int64) && p48.dp0.hi == (0 : Int64)))))) = true
                · rw [ite_eq_left hci] at hst_int
                  rcases Bool.or_eq_true_iff.mp hci with hC | hEX
                  · exact hle_ρs.trans ((faceCornerOk48_sound hpV hgxiV hgyiV hbt ht0 ht1 hsum_le
                      (fun u v h => (hgI u v h).1) (fun u v h => (hgI u v h).2.1)
                      (fun u v h => (hgI u v h).2.2) hC).trans hp2B)
                  · simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hEX
                    rcases hEX with ⟨_, hrx0, hry0, hcat⟩
                    have hax := nk48_mvtAnchor_mem (g := gxi) (Int64.le_iff_toInt_le.mpr hxb.2.1)
                    have hay := nk48_mvtAnchor_mem (g := gyi) (Int64.le_iff_toInt_le.mpr hyb.2.1)
                    exact hle_ρs.trans ((faceExactCorner48_sound hpV hbD hgxiV hgyiV hax hay hrx0 hry0 hbt
                      ht0 ht1 hsum_le (fun u v h => (hgI u v h).1) (fun u v h => (hgI u v h).2.1) hcat).trans hp2B)
                · rw [ite_eq_right hci] at hst_int
                  have hhi_use : ∀ (cai aai bai : NativeKernel.VoronoiK2.Iv48Core.Iv48) (qm hsum4 : Int64),
                      NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi = (cai, aai, bai) →
                      oki = true → cai.isValid = true →
                      NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aai bai = some qm →
                      NativeKernel.VoronoiK2.Iv48Core.Iv48.checkedSum4 cai.hi qm rxi ryi = some hsum4 →
                      (hsum4 ≤ bound48 ∨ ∃ h, st = .raiseHi h ∧ h = hsum4) →
                      faceObj sp ρ t0 t1 t2 ≤ B := by
                    intro cai aai bai qm hsum4 hpt0 hoki hcaiV hqm hcs hdisj
                    have hcsE := (checkedSum4_sound hcs).2.2
                    simp only [oki, Bool.and_eq_true, bne_iff_ne] at hoki
                    rcases hoki with ⟨hrxN, hryN⟩
                    rcases hdisj with hle | ⟨h, hst_hi, hheq⟩
                    · exact hle_ρs.trans (faceRhoI_mvt_bound hpV hbD hgxiV hgyiV hρs0 hρs1 hbt
                        (fun u v h => (hgI u v h).1) (fun u v h => (hgI u v h).2.1) (by rw [hpt0]; exact hcaiV) hrxN hryN
                        (by rw [hpt0]; exact hqm)
                        (by rw [hpt0, ← hcsE]; exact (nk48_int64_toReal_le hle).trans hb48B))
                    · rcases hkind with h1 | ⟨h', h2, hB⟩
                      · rw [hst_hi] at h1; cases h1
                      · rw [hst_hi] at h2; cases h2
                        exact hle_ρs.trans (faceRhoI_mvt_bound hpV hbD hgxiV hgyiV hρs0 hρs1 hbt
                          (fun u v h => (hgI u v h).1) (fun u v h => (hgI u v h).2.1) (by rw [hpt0]; exact hcaiV) hrxN hryN
                          (by rw [hpt0]; exact hqm)
                          (by rw [hpt0, ← hcsE, ← hheq]; exact hB))
                  by_cases hc_pt : (c1A || c1Ex) = true
                  · rw [ite_eq_left hc_pt] at hst_int
                    dsimp (config := { zeta := false }) only at hst_int
                    cases hpt0 : NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi with
                    | mk cai r => cases r with | mk aai bai =>
                      have hpt0' := hpt0
                      dsimp only [axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hpt0'
                      simp (config := { zeta := false }) only [hpt0'] at hst_int
                      by_cases hokp : (oki && cai.isValid && aai.isValid && bai.isValid) = true
                      · rw [ite_eq_left hokp] at hst_int
                        simp only [Bool.and_eq_true, and_assoc] at hokp
                        rcases hokp with ⟨hoki, hcaiV, _, _⟩
                        cases hqm : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aai bai with
                        | none => simp only [hqm] at hst_int; exact absurd hst_int (hnot_split _ _)
                        | some qm =>
                          simp only [hqm] at hst_int
                          cases hcs : NativeKernel.VoronoiK2.Iv48Core.Iv48.checkedSum4 cai.hi qm rxi ryi with
                          | none =>
                            have hcs' := hcs
                            dsimp only [rxi, ryi, axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hcs'
                            rw [hcs'] at hst_int; exact absurd hst_int (hnot_split _ _)
                          | some hsum4 =>
                            have hcs' := hcs
                            dsimp only [rxi, ryi, axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hcs'
                            rw [hcs'] at hst_int
                            refine hhi_use cai aai bai qm hsum4 hpt0 hoki hcaiV hqm hcs ?_
                            by_cases hle : hsum4 ≤ bound48
                            · exact Or.inl hle
                            · simp only [hle, ↓reduceIte] at hst_int
                              cases hdiv : bai.sq.div aai.scale4 with
                              | none =>
                                rw [hdiv] at hst_int
                                simp (config := { zeta := false }) only [ite_self] at hst_int
                                by_cases hh : hsum4 ≤ hiCap48
                                · rw [ite_eq_left hh] at hst_int; exact Or.inr ⟨hsum4, hst_int, rfl⟩
                                · rw [ite_eq_right hh] at hst_int; exact absurd hst_int (hnot_split _ _)
                              | some qt =>
                                rw [hdiv] at hst_int
                                dsimp (config := { zeta := false }) only at hst_int
                                by_cases hfe : ((0 : Int64) ≤ axi && (0 : Int64) ≤ ayi &&
                                    axi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
                                    (!p48.ordered || (axi ≤ ayi && axi + ayi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48)) &&
                                    aai.hi < (0 : Int64) && (0 : Int64) ≤ bai.lo &&
                                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bai
                                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aai)).hi ≤ (0 : Int64)) = true
                                · have hfe' := hfe
                                  dsimp only [axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hfe'
                                  rw [ite_eq_left hfe'] at hst_int
                                  by_cases hv : ((cai.sub qt).isValid && decide (bound48 + 2 < (cai.sub qt).lo)) = true
                                  · rw [ite_eq_left hv] at hst_int; exact absurd hst_int (hnot_raiseLo _ _)
                                  · rw [ite_eq_right hv] at hst_int
                                    by_cases hh : hsum4 ≤ hiCap48
                                    · rw [ite_eq_left hh] at hst_int; exact Or.inr ⟨hsum4, hst_int, rfl⟩
                                    · rw [ite_eq_right hh] at hst_int; exact absurd hst_int (hnot_split _ _)
                                · have hfe' := hfe
                                  dsimp only [axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hfe'
                                  rw [ite_eq_right hfe'] at hst_int
                                  by_cases hh : hsum4 ≤ hiCap48
                                  · rw [ite_eq_left hh] at hst_int; exact Or.inr ⟨hsum4, hst_int, rfl⟩
                                  · rw [ite_eq_right hh] at hst_int; exact absurd hst_int (hnot_split _ _)
                      · rw [ite_eq_right hokp] at hst_int; exact absurd hst_int (hnot_split _ _)
                  · rw [ite_eq_right hc_pt] at hst_int
                    dsimp (config := { zeta := false }) only at hst_int
                    by_cases hhit : (axi == ax1 && ayi == ay1) = true
                    · have hhit' := hhit
                      dsimp only [axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hhit'
                      rw [hhit'] at hst_int
                      simp (config := { zeta := false }) only [ite_true] at hst_int
                      rcases Bool.and_eq_true_iff.mp hhit with ⟨hx, hy⟩
                      have hpt_eq : NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi = pt1 := by
                        rw [eq_of_beq hx, eq_of_beq hy]
                      cases hpt1_v : pt1 with
                      | mk cai r => cases r with | mk aai bai =>
                        rw [hpt1_v] at hpt_eq
                        simp (config := { zeta := false }) only [hpt1_v] at hst_int
                        by_cases hokp : (oki && cai.isValid && aai.isValid && bai.isValid) = true
                        · rw [ite_eq_left hokp] at hst_int
                          simp only [Bool.and_eq_true, and_assoc] at hokp
                          rcases hokp with ⟨hoki, hcaiV, _, _⟩
                          cases hqm : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aai bai with
                          | none => simp only [hqm] at hst_int; exact absurd hst_int (hnot_split _ _)
                          | some qm =>
                            simp only [hqm] at hst_int
                            cases hcs : NativeKernel.VoronoiK2.Iv48Core.Iv48.checkedSum4 cai.hi qm rxi ryi with
                            | none =>
                              have hcs' := hcs
                              dsimp only [rxi, ryi, axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hcs'
                              rw [hcs'] at hst_int; exact absurd hst_int (hnot_split _ _)
                            | some hsum4 =>
                              have hcs' := hcs
                              dsimp only [rxi, ryi, axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hcs'
                              rw [hcs'] at hst_int
                              refine hhi_use cai aai bai qm hsum4 hpt_eq hoki hcaiV hqm hcs ?_
                              by_cases hle : hsum4 ≤ bound48
                              · exact Or.inl hle
                              · simp only [hle, ↓reduceIte] at hst_int
                                cases hdiv : bai.sq.div aai.scale4 with
                                | none =>
                                  rw [hdiv] at hst_int
                                  simp (config := { zeta := false }) only [ite_self] at hst_int
                                  by_cases hh : hsum4 ≤ hiCap48
                                  · rw [ite_eq_left hh] at hst_int; exact Or.inr ⟨hsum4, hst_int, rfl⟩
                                  · rw [ite_eq_right hh] at hst_int; exact absurd hst_int (hnot_split _ _)
                                | some qt =>
                                  rw [hdiv] at hst_int
                                  dsimp (config := { zeta := false }) only at hst_int
                                  by_cases hfe : ((0 : Int64) ≤ axi && (0 : Int64) ≤ ayi &&
                                      axi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
                                      (!p48.ordered || (axi ≤ ayi && axi + ayi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48)) &&
                                      aai.hi < (0 : Int64) && (0 : Int64) ≤ bai.lo &&
                                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bai
                                        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aai)).hi ≤ (0 : Int64)) = true
                                  · have hfe' := hfe
                                    dsimp only [axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hfe'
                                    rw [ite_eq_left hfe'] at hst_int
                                    by_cases hv : ((cai.sub qt).isValid && decide (bound48 + 2 < (cai.sub qt).lo)) = true
                                    · rw [ite_eq_left hv] at hst_int; exact absurd hst_int (hnot_raiseLo _ _)
                                    · rw [ite_eq_right hv] at hst_int
                                      by_cases hh : hsum4 ≤ hiCap48
                                      · rw [ite_eq_left hh] at hst_int; exact Or.inr ⟨hsum4, hst_int, rfl⟩
                                      · rw [ite_eq_right hh] at hst_int; exact absurd hst_int (hnot_split _ _)
                                  · have hfe' := hfe
                                    dsimp only [axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hfe'
                                    rw [ite_eq_right hfe'] at hst_int
                                    by_cases hh : hsum4 ≤ hiCap48
                                    · rw [ite_eq_left hh] at hst_int; exact Or.inr ⟨hsum4, hst_int, rfl⟩
                                    · rw [ite_eq_right hh] at hst_int; exact absurd hst_int (hnot_split _ _)
                        · rw [ite_eq_right hokp] at hst_int; exact absurd hst_int (hnot_split _ _)
                    · have hhit' := hhit
                      dsimp only [axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hhit'
                      rw [Bool.eq_false_iff.mpr hhit'] at hst_int
                      simp (config := { zeta := false }) only [Bool.false_eq_true, ite_false] at hst_int
                      cases hpt0 : NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 axi ayi with
                      | mk cai r => cases r with | mk aai bai =>
                        have hpt0' := hpt0
                        dsimp only [axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hpt0'
                        simp (config := { zeta := false }) only [hpt0'] at hst_int
                        by_cases hokp : (oki && cai.isValid && aai.isValid && bai.isValid) = true
                        · rw [ite_eq_left hokp] at hst_int
                          simp only [Bool.and_eq_true, and_assoc] at hokp
                          rcases hokp with ⟨hoki, hcaiV, _, _⟩
                          cases hqm : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aai bai with
                          | none => simp only [hqm] at hst_int; exact absurd hst_int (hnot_split _ _)
                          | some qm =>
                            simp only [hqm] at hst_int
                            cases hcs : NativeKernel.VoronoiK2.Iv48Core.Iv48.checkedSum4 cai.hi qm rxi ryi with
                            | none =>
                              have hcs' := hcs
                              dsimp only [rxi, ryi, axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hcs'
                              rw [hcs'] at hst_int; exact absurd hst_int (hnot_split _ _)
                            | some hsum4 =>
                              have hcs' := hcs
                              dsimp only [rxi, ryi, axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hcs'
                              rw [hcs'] at hst_int
                              refine hhi_use cai aai bai qm hsum4 hpt0 hoki hcaiV hqm hcs ?_
                              by_cases hle : hsum4 ≤ bound48
                              · exact Or.inl hle
                              · simp only [hle, ↓reduceIte] at hst_int
                                cases hdiv : bai.sq.div aai.scale4 with
                                | none =>
                                  rw [hdiv] at hst_int
                                  simp (config := { zeta := false }) only [ite_self] at hst_int
                                  by_cases hh : hsum4 ≤ hiCap48
                                  · rw [ite_eq_left hh] at hst_int; exact Or.inr ⟨hsum4, hst_int, rfl⟩
                                  · rw [ite_eq_right hh] at hst_int; exact absurd hst_int (hnot_split _ _)
                                | some qt =>
                                  rw [hdiv] at hst_int
                                  dsimp (config := { zeta := false }) only at hst_int
                                  by_cases hfe : ((0 : Int64) ≤ axi && (0 : Int64) ≤ ayi &&
                                      axi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
                                      (!p48.ordered || (axi ≤ ayi && axi + ayi + ayi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48)) &&
                                      aai.hi < (0 : Int64) && (0 : Int64) ≤ bai.lo &&
                                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add bai
                                        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aai)).hi ≤ (0 : Int64)) = true
                                  · have hfe' := hfe
                                    dsimp only [axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hfe'
                                    rw [ite_eq_left hfe'] at hst_int
                                    by_cases hv : ((cai.sub qt).isValid && decide (bound48 + 2 < (cai.sub qt).lo)) = true
                                    · rw [ite_eq_left hv] at hst_int; exact absurd hst_int (hnot_raiseLo _ _)
                                    · rw [ite_eq_right hv] at hst_int
                                      by_cases hh : hsum4 ≤ hiCap48
                                      · rw [ite_eq_left hh] at hst_int; exact Or.inr ⟨hsum4, hst_int, rfl⟩
                                      · rw [ite_eq_right hh] at hst_int; exact absurd hst_int (hnot_split _ _)
                                  · have hfe' := hfe
                                    dsimp only [axi, ayi, gxi, gyi, rhoBox, daX, dbX, daY, dbY, da0, da1, da2, db0, db1, db2] at hfe'
                                    rw [ite_eq_right hfe'] at hst_int
                                    by_cases hh : hsum4 ≤ hiCap48
                                    · rw [ite_eq_left hh] at hst_int; exact Or.inr ⟨hsum4, hst_int, rfl⟩
                                    · rw [ite_eq_right hh] at hst_int; exact absurd hst_int (hnot_split _ _)
                        · rw [ite_eq_right hokp] at hst_int; exact absurd hst_int (hnot_split _ _)
            · have h0B : faceLinC sp t0 t1 t2 ≤ B :=
                (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.face_c_le_cMaxHi sp0 hdom0 hcan).trans hcmaxB
              have h1B : faceLinC sp t0 t1 t2 + faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2 ≤ B := by
                unfold faceObj at hf1; linarith
              have hq := quad_le_max_endpoints hρ0 hρ1 hint
              unfold faceObj
              rcases le_total (0 : ℝ) (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) with hc | hc <;>
                simp [hc] at hq <;> linarith
      · -- rho1St == 1 or 2
        have hrho1_else : ∀ (c1 c2 c3 : Bool) (v1lo : Int64)
            (pt : NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48)
            (e2 rest : NativeKernel.VoronoiK2.Iv48Core.UBStepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48),
            c1 = false → c2 = false →
            st = (let r := if c1 then ((0 : UInt8), (0 : Int64), none)
                    else if c2 then (0, 0, some (pt.1, pt.2.1, pt.2.2))
                    else if c3 then (1, v1lo, some (pt.1, pt.2.1, pt.2.2))
                    else (2, 0, some (pt.1, pt.2.1, pt.2.2))
                  if r.1 == 1 then .raiseLo r.2.1 b
                  else if r.1 == 2 then e2
                  else rest) →
            (c3 = true → st = .raiseLo v1lo b) ∧ (c3 = false → st = e2) := by
          intro c1 c2 c3 v1lo pt e2 rest hc1 hc2 hh
          subst hc1 hc2; cases c3 <;> simp at hh <;> exact ⟨by simp [hh], by simp [hh]⟩
        have h12 := hrho1_else (c1A || c1Ex) (ok1 && v1a.isValid && v1a.hi + rx1 + ry1 ≤ bound48)
          (((0 : Int64) ≤ ax1 && (0 : Int64) ≤ ay1 && ax1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
            (!p48.ordered || (ax1 ≤ ay1 && ax1 + ay1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48))) &&
            v1a.isValid && bound48 + (2 : Int64) < v1a.lo)
          v1a.lo pt1 _ _
          (Bool.eq_false_iff.mpr fun h => h1ok (Or.inl h))
          (Bool.eq_false_iff.mpr fun h => h1ok (Or.inr h)) hst
        by_cases hc3 : ((decide ((0 : Int64) ≤ ax1) && decide ((0 : Int64) ≤ ay1) &&
            decide (ax1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48) &&
            (!p48.ordered || (decide (ax1 ≤ ay1) && decide (ax1 + ay1 + ay1 ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48)))) &&
            v1a.isValid && decide (bound48 + (2 : Int64) < v1a.lo)) = true
        · exact absurd (h12.1 hc3) (hnot_raiseLo _ _)
        · have h2r := h12.2 (Bool.eq_false_iff.mpr hc3)
          by_cases hcap : cIv.hi + qm0 ≤ hiCap48
          · rw [ite_eq_left hcap] at h2r; exact hbranch2_nat hcap h2r
          · rw [ite_eq_right hcap] at h2r; exact absurd h2r (hnot_split _ _)
  exact hstep _ rfl hres

private theorem faceStepWithTrigUB48_raiseLo_or_split {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48}
    {bound48 hiCap48 : Int64} {b b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48} :
    (∀ lo, NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48 p48 bound48 hiCap48 b
      s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 = .raiseLo lo b' → b' = b) ∧
    (∀ ax, NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48 p48 bound48 hiCap48 b
      s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 = .split ax b' → b' = b) := by
  let Good (r : NativeKernel.VoronoiK2.Iv48Core.UBStepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48) : Prop :=
    r = .ok ∨ (∃ h, r = .raiseHi h) ∨ (∃ lo, r = .raiseLo lo b) ∨ (∃ ax, r = .split ax b)
  have hall : ∀ (r : NativeKernel.VoronoiK2.Iv48Core.UBStepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48),
      Good r → (∀ lo, r = .raiseLo lo b' → b' = b) ∧ (∀ ax, r = .split ax b' → b' = b) := by
    intro r hr
    rcases hr with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨(fun _ he => by cases he), (fun _ he => by cases he)⟩
    · exact ⟨(fun _ he => by cases he), (fun _ he => by cases he)⟩
    · exact ⟨(fun _ he => by cases he; rfl), (fun _ he => by cases he)⟩
    · exact ⟨(fun _ he => by cases he), (fun _ he => by cases he; rfl)⟩
  apply hall
  unfold NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48
  dsimp only
  have hite : ∀ {P : Prop} [Decidable P] {x y : NativeKernel.VoronoiK2.Iv48Core.UBStepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48},
      Good x → Good y → Good (if P then x else y) := by
    intro P _ x y hx hy; by_cases hp : P <;> simp only [hp, ↓reduceIte] <;> assumption
  have hok : Good .ok := Or.inl rfl
  have hhi : ∀ v, Good (.raiseHi v) := fun v => Or.inr (Or.inl ⟨v, rfl⟩)
  have hlo : ∀ v, Good (.raiseLo v b) := fun v => Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
  have hsp : ∀ a, Good (.split a b) := fun a => Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))
  apply hite (hsp _); apply hite (hsp _); apply hite hok; apply hite (hsp _)
  apply hite (hlo _); apply hite (hite (hhi _) (hsp _))
  apply hite hok; apply hite hok; apply hite (hsp _); apply hite hok
  split
  · apply hite hok
    split
    · exact hlo _
    · exact hite (hhi _) (hsp _)
  · exact hsp _

private theorem faceLeafHi48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48} (hbD : FaceBox48Dom b)
    {h : Int64} (hhi : NativeKernel.VoronoiK2.Iv48Core.faceLeafHi48 p48 b = some h)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hbt : nk48Box2Contains b t0 t1) :
    faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤ (h.toInt : ℝ) / S48R :=
  (faceBoxHi48_sound hpV (faceStepBox48_trig_valid hbD) hhi hdom hbt).1

private theorem nk48_raiseLo_ge {curBound lo tol48 : Int64}
    (hcur0 : -2305843009213693952 ≤ curBound.toInt)
    (hcur1 : curBound.toInt ≤ 2305843009213693952)
    (htol0 : 0 < tol48.toInt) (htol1 : tol48.toInt ≤ 2305843009213693952) :
    curBound ≤ max (curBound + max (1 : Int64) (NativeKernel.VoronoiK2.Iv48Core.fdivPos64 tol48 4))
      (lo + tol48) := by
  rw [nk48_fdivPos64_eq]
  have hf := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64_spec (a := tol48) (d := (4 : UInt64)) (by omega) (by decide)
  have h4 : ((4 : UInt64).toNat : Int) = 4 := rfl
  rw [h4] at hf
  have hmax_i : ∀ a b : Int64, (max a b).toInt = max a.toInt b.toInt := fun a b => by
    change (if a ≤ b then b else a).toInt = max a.toInt b.toInt
    split_ifs with h
    · exact (max_eq_right (Int64.le_iff_toInt_le.mp h)).symm
    · exact (max_eq_left (le_of_not_ge fun h' => h (Int64.le_iff_toInt_le.mpr h'))).symm
  have h1I : (1 : Int64).toInt = 1 := rfl
  have hm := hmax_i (1 : Int64) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 tol48 4)
  have hf4 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64_spec (a := tol48) (d := (4 : UInt64)) (by omega) (by decide)
  have h4 : ((4 : UInt64).toNat : Int) = 4 := rfl; rw [h4] at hf4
  have hadd : (curBound + max (1 : Int64) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 tol48 4)).toInt =
      curBound.toInt + (max (1 : Int64) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 tol48 4)).toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)
  have hmaxL : ∀ x y : Int64, x ≤ max x y := fun x y => by change x ≤ if x ≤ y then y else x; split_ifs with h <;> [exact h; exact Int64.le_refl _]
  exact Int64.le_trans (Int64.le_iff_toInt_le.mpr (by omega)) (hmaxL _ _)

private def nk48FaceBoxUB48Tail (p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48)
    (bound48 hiCap48 : Int64) (b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48) :
    NativeKernel.VoronoiK2.Iv48Core.UBStepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48 :=
  let t2Full := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y)
  let t2In := (0 : Int64) ≤ t2Full.lo && t2Full.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48
  let (s0Raw, c1_0, s2_0, c2_0) := NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.x
  let (s1Raw, c1_1, s2_1, c2_1) := NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.y
  let (s2f, c1_2, s2_2, c2_2) := NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv t2Full
  let s0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg s0Raw
  let s1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg s1Raw
  let s2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg (if t2In then s2f else
    NativeKernel.VoronoiK2.Iv48Core.Iv48.sin (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp t2Full 0 NativeKernel.VoronoiK2.Iv48Core.piHi48))
  let s0sq := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s0
  let s1sq := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s1
  let s2sq := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s2
  let area2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul s0 s1) s2)
  match NativeKernel.VoronoiK2.Iv48Core.faceBoxHi48 p48 b' s0 s1 s2 s0sq s1sq s2sq area2 c1_0 c1_1 c1_2 with
  | some h =>
    if h ≤ bound48 then .ok
    else
      let s2fsq := if t2In then s2sq else NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s2f
      let area2f := if t2In then area2 else NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul s0 s1) s2f)
      NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48 p48 bound48 hiCap48 b' s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
        c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2
  | none => .split 0 b'

private def nk48FaceBoxUB48TailGen (p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48)
    (bound48 hiCap48 : Int64) (b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48)
    (t2Full : NativeKernel.VoronoiK2.Iv48Core.Iv48)
    (sc0 sc1 sc2 : NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 ×
      NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.UBStepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48 :=
  let t2In := (0 : Int64) ≤ t2Full.lo && t2Full.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piHi48
  let (s0Raw, c1_0, s2_0, c2_0) := sc0
  let (s1Raw, c1_1, s2_1, c2_1) := sc1
  let (s2f, c1_2, s2_2, c2_2) := sc2
  let s0 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg s0Raw
  let s1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg s1Raw
  let s2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg (if t2In then s2f else
    NativeKernel.VoronoiK2.Iv48Core.Iv48.sin (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp t2Full 0 NativeKernel.VoronoiK2.Iv48Core.piHi48))
  let s0sq := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s0
  let s1sq := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s1
  let s2sq := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s2
  let area2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul s0 s1) s2)
  match NativeKernel.VoronoiK2.Iv48Core.faceBoxHi48 p48 b' s0 s1 s2 s0sq s1sq s2sq area2 c1_0 c1_1 c1_2 with
  | some h =>
    if h ≤ bound48 then .ok
    else
      let s2fsq := if t2In then s2sq else NativeKernel.VoronoiK2.Iv48Core.Iv48.sq s2f
      let area2f := if t2In then area2 else NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul s0 s1) s2f)
      NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48 p48 bound48 hiCap48 b' s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
        c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2
  | none => .split 0 b'

private theorem nk48FaceBoxUB48Tail_eq_gen (p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48)
    (bound48 hiCap48 : Int64) (b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48) :
    nk48FaceBoxUB48Tail p48 bound48 hiCap48 b' =
    (let t2Full := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
       (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y)
     nk48FaceBoxUB48TailGen p48 bound48 hiCap48 b' t2Full
       (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.x)
       (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.y)
       (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv t2Full)) := by
  unfold nk48FaceBoxUB48Tail nk48FaceBoxUB48TailGen
  cases NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.x with | mk s0Raw r0 =>
  cases r0 with | mk c1_0 r0 => cases r0 with | mk s2_0 c2_0 =>
  cases NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.y with | mk s1Raw r1 =>
  cases r1 with | mk c1_1 r1 => cases r1 with | mk s2_1 c2_1 =>
  cases NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y)) with | mk s2f r2 =>
  cases r2 with | mk c1_2 r2 => cases r2 with | mk s2_2 c2_2 =>
  rfl

private theorem faceStepBoxUB48_tighten_eq {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {bound48 hiCap48 : Int64} {b : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {ρ t0 t1 t2 : ℝ}
    (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hbt : nk48Box2Contains b t0 t1) :
    ∃ b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48,
      FaceBox48Dom b' ∧ nk48Box2Contains b' t0 t1 ∧
      NativeKernel.VoronoiK2.Iv48Core.faceStepBoxUB48 p48 bound48 hiCap48 b =
        nk48FaceBoxUB48Tail p48 bound48 hiCap48 b' := by
  obtain ⟨h1, h2, h3, htight⟩ := faceTightenBox48_sound hpV hdom hbt
  cases ho : p48.ordered
  · obtain ⟨h4, hb'D, hb'C⟩ := htight _ _ _ _ (by simp only [ho, Bool.false_eq_true, ↓reduceIte]; rfl)
    refine ⟨⟨⟨max (0 : Int64) b.x.lo, min b.x.hi (NativeKernel.VoronoiK2.Iv48Core.piHi48 - max (0 : Int64) b.y.lo)⟩,
             ⟨max (0 : Int64) b.y.lo, min b.y.hi (NativeKernel.VoronoiK2.Iv48Core.piHi48 - max (0 : Int64) b.x.lo)⟩⟩,
            hb'D, hb'C, ?_⟩
    rw [NativeKernel.VoronoiK2.Iv48Core.faceStepBoxUB48.eq_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    exact nk48_tighten_step_false ho _ _ _ _ NativeKernel.VoronoiK2.Iv48Core.UBStepRes.ok
      (nk48FaceBoxUB48Tail p48 bound48 hiCap48) h4
  · obtain ⟨h4, hb'D, hb'C⟩ := htight _ _ _ _ (by simp only [ho, ↓reduceIte]; rfl)
    refine ⟨_, hb'D, hb'C, ?_⟩
    rw [NativeKernel.VoronoiK2.Iv48Core.faceStepBoxUB48.eq_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    exact nk48_tighten_step_true ho _ _ _ _ NativeKernel.VoronoiK2.Iv48Core.UBStepRes.ok
      (nk48FaceBoxUB48Tail p48 bound48 hiCap48) h4

private theorem faceStepBoxUB48_body_elim
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48}
    {bound48 hiCap48 : Int64} {b' : NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    {s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {res : NativeKernel.VoronoiK2.Iv48Core.UBStepRes NativeKernel.VoronoiK2.Iv48Core.Box2_48}
    (hst :
      (match NativeKernel.VoronoiK2.Iv48Core.faceBoxHi48 p48 b' s0 s1 s2 s0sq s1sq s2sq area2 c1_0 c1_1 c1_2 with
       | some h =>
         if h ≤ bound48 then .ok
         else NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48 p48 bound48 hiCap48 b'
           s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
           c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2
       | none => .split 0 b') = res) :
    (res = .split 0 b') ∨
    (∃ hv, NativeKernel.VoronoiK2.Iv48Core.faceBoxHi48 p48 b' s0 s1 s2 s0sq s1sq s2sq area2 c1_0 c1_1 c1_2 = some hv ∧
      ((hv ≤ bound48 ∧ res = .ok) ∨
       (¬(hv ≤ bound48) ∧
         NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48 p48 bound48 hiCap48 b'
           s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
           c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 = res))) := by
  cases hbh : NativeKernel.VoronoiK2.Iv48Core.faceBoxHi48 p48 b' s0 s1 s2 s0sq s1sq s2sq area2 c1_0 c1_1 c1_2 with
  | none => rw [hbh] at hst; dsimp only at hst; exact Or.inl hst.symm
  | some hv =>
    rw [hbh] at hst; dsimp only at hst
    by_cases hle : hv ≤ bound48
    · rw [ite_eq_left hle] at hst; exact Or.inr ⟨hv, rfl, Or.inl ⟨hle, hst.symm⟩⟩
    · rw [ite_eq_right hle] at hst; exact Or.inr ⟨hv, rfl, Or.inr ⟨hle, hst⟩⟩

private theorem worklist2UB48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {tol48 : Int64} (htol0 : 0 < tol48.toInt) (htol1 : tol48.toInt ≤ 2305843009213693952) :
    ∀ (fuel : Nat) (curBound baseBound : Int64)
      (wl : List (Nat × NativeKernel.VoronoiK2.Iv48Core.Box2_48))
      (finalBound finalBase : Int64),
      p48.cMaxHi48 ≤ curBound → curBound ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 →
      NativeKernel.VoronoiK2.Iv48Core.worklist2UB48 p48 tol48 fuel curBound baseBound wl =
        some (finalBound, finalBase) →
      curBound ≤ finalBound ∧ finalBound ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 ∧
      (∀ item ∈ wl, FaceBox48Dom item.2 →
        ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2 →
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered = false →
            ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) ∧
            ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ)) →
          nk48Box2Contains item.2 t0 t1 →
          faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤
            (finalBound.toInt : ℝ) / S48R) := by
  intro fuel
  induction fuel with
  | zero =>
    intro curBound baseBound wl finalBound finalBase hcm hlim h
    cases wl with
    | nil =>
      simp only [NativeKernel.VoronoiK2.Iv48Core.worklist2UB48, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨Int64.le_refl _, hlim, fun _ hm => nomatch hm⟩
    | cons _ _ => simp [NativeKernel.VoronoiK2.Iv48Core.worklist2UB48] at h
  | succ fuel ih =>
    intro curBound baseBound wl finalBound finalBase hcm hlim h
    cases wl with
    | nil =>
      simp only [NativeKernel.VoronoiK2.Iv48Core.worklist2UB48, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨Int64.le_refl _, hlim, fun _ hm => nomatch hm⟩
    | cons hd rest =>
      rcases hd with ⟨d, b⟩
      dsimp only [NativeKernel.VoronoiK2.Iv48Core.worklist2UB48] at h
      have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
      have hcur0 : -2305843009213693952 ≤ curBound.toInt :=
        hpV.cMaxLoLim.trans (Int64.le_iff_toInt_le.mp hcm)
      have hcur1 : curBound.toInt ≤ 2305843009213693952 := by
        have := Int64.le_iff_toInt_le.mp hlim; rw [nk48_LIM48_eq, hLIM] at this; exact this
      have hmaxL : ∀ x y : Int64, x ≤ max x y := fun x y => by
        change x ≤ if x ≤ y then y else x; split_ifs with hx <;> [exact hx; exact Int64.le_refl _]
      have hmaxR : ∀ x y : Int64, y ≤ max x y := fun x y => by
        change y ≤ if x ≤ y then y else x; split_ifs with hx <;> [exact Int64.le_refl _; exact Int64.le_iff_toInt_le.mpr (le_of_not_ge fun h' => hx (Int64.le_iff_toInt_le.mpr h'))]
      have hcmax_of_le : ∀ fb : Int64, curBound ≤ fb →
          ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastFaceIv sp0).cMaxHi : ℝ) / (S : ℝ) ≤ (fb.toInt : ℝ) / S48R :=
        fun fb hfb => hpV.cMaxLe.trans (nk48_int64_toReal_le (Int64.le_trans hcm hfb))
      cases hst : NativeKernel.VoronoiK2.Iv48Core.faceStepBoxUB48 p48 curBound
          (baseBound + NativeKernel.VoronoiK2.Iv48Core.fdivPos64 tol48 2) b with
      | ok =>
        rw [hst] at h; dsimp only at h
        obtain ⟨hcf, hfl, hall⟩ := ih curBound baseBound rest finalBound finalBase hcm hlim h
        refine ⟨hcf, hfl, fun item hm hdomB ρ t0 t1 t2 hdom hcan hbt => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · obtain ⟨b', hb'D, hb'C, heqUB⟩ := faceStepBoxUB48_tighten_eq hpV hdom hbt
          rw [heqUB, nk48FaceBoxUB48Tail_eq_gen] at hst
          have hst' :
              nk48FaceBoxUB48TailGen p48 curBound
                (baseBound + NativeKernel.VoronoiK2.Iv48Core.fdivPos64 tol48 2) b'
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y))
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.x)
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.y)
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y))) = .ok := hst
          rcases hsc0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.x with ⟨s0Raw, c1_0, s2_0, c2_0⟩
          rcases hsc1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.y with ⟨s1Raw, c1_1, s2_1, c2_1⟩
          rcases hsc2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y)) with ⟨s2f, c1_2, s2_2, c2_2⟩
          rw [hsc0, hsc1, hsc2] at hst'
          unfold nk48FaceBoxUB48TailGen at hst'
          dsimp (config := { zeta := false }) only at hst'
          have ht := faceStepBox48_trig_valid_proj hb'D rfl hsc0 hsc1 hsc2 rfl
          rcases faceStepBoxUB48_body_elim hst' with hsp | ⟨hv, hbh, ⟨hle, _⟩ | ⟨_, htr⟩⟩
          · cases hsp
          · exact (faceBoxHi48_sound hpV ht hbh hdom hb'C).1.trans (nk48_int64_toReal_le (Int64.le_trans hle hcf))
          · exact faceStepWithTrigUB48_sound hpV (hcmax_of_le finalBound hcf) (nk48_int64_toReal_le hcf)
              hb'D ht nk48_sq_isValid nk48_sq_isValid (Or.inl htr) hdom hcan hb'C
        · exact hall item hrest hdomB hdom hcan hbt
      | raiseHi hi =>
        rw [hst] at h; dsimp only at h
        by_cases hnb : max curBound hi ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48
        · simp only [hnb, ↓reduceIte] at h
          have hge : curBound ≤ max curBound hi := hmaxL _ _
          have hgeH : hi ≤ max curBound hi := hmaxR _ _
          obtain ⟨hbf, hfl, hall⟩ := ih (max curBound hi) baseBound rest finalBound finalBase (Int64.le_trans hcm hge) hnb h
          refine ⟨Int64.le_trans hge hbf, hfl, fun item hm hdomB ρ t0 t1 t2 hdom hcan hbt => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hrest
          · obtain ⟨b', hb'D, hb'C, heqUB⟩ := faceStepBoxUB48_tighten_eq hpV hdom hbt
            rw [heqUB, nk48FaceBoxUB48Tail_eq_gen] at hst
            have hst' :
                nk48FaceBoxUB48TailGen p48 curBound
                  (baseBound + NativeKernel.VoronoiK2.Iv48Core.fdivPos64 tol48 2) b'
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y))
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.x)
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.y)
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y))) = .raiseHi hi := hst
            rcases hsc0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.x with ⟨s0Raw, c1_0, s2_0, c2_0⟩
            rcases hsc1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b'.y with ⟨s1Raw, c1_1, s2_1, c2_1⟩
            rcases hsc2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b'.x b'.y)) with ⟨s2f, c1_2, s2_2, c2_2⟩
            rw [hsc0, hsc1, hsc2] at hst'
            unfold nk48FaceBoxUB48TailGen at hst'
            dsimp (config := { zeta := false }) only at hst'
            have ht := faceStepBox48_trig_valid_proj hb'D rfl hsc0 hsc1 hsc2 rfl
            rcases faceStepBoxUB48_body_elim hst' with hsp | ⟨hv, _, ⟨_, hok⟩ | ⟨_, htr⟩⟩
            · cases hsp
            · cases hok
            · exact faceStepWithTrigUB48_sound hpV (hcmax_of_le finalBound (Int64.le_trans hge hbf))
                (nk48_int64_toReal_le (Int64.le_trans hge hbf)) hb'D ht nk48_sq_isValid nk48_sq_isValid
                (Or.inr ⟨hi, htr, nk48_int64_toReal_le (Int64.le_trans hgeH hbf)⟩) hdom hcan hb'C
          · exact hall item hrest hdomB hdom hcan hbt
        · simp [hnb] at h
      | raiseLo lo b' =>
        rw [hst] at h; dsimp only at h
        set nb0 := max (curBound + max (1 : Int64) (NativeKernel.VoronoiK2.Iv48Core.fdivPos64 tol48 4))
          (lo + tol48)
        by_cases hnb : nb0 ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48
        · simp only [hnb, ↓reduceIte] at h
          have hge := nk48_raiseLo_ge hcur0 hcur1 htol0 htol1 (lo := lo)
          obtain ⟨hbf, hfl, hall⟩ := ih nb0 _ ((d, b') :: rest) finalBound finalBase (Int64.le_trans hcm hge) hnb h
          refine ⟨Int64.le_trans hge hbf, hfl, fun item hm hdomB ρ t0 t1 t2 hdom hcan hbt => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hrest
          · obtain ⟨b'', hb'D, hb'C, heqUB⟩ := faceStepBoxUB48_tighten_eq hpV hdom hbt
            rw [heqUB, nk48FaceBoxUB48Tail_eq_gen] at hst
            have hst' :
                nk48FaceBoxUB48TailGen p48 curBound
                  (baseBound + NativeKernel.VoronoiK2.Iv48Core.fdivPos64 tol48 2) b''
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b''.x b''.y))
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.x)
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.y)
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b''.x b''.y))) = .raiseLo lo b' := hst
            rcases hsc0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.x with ⟨s0Raw, c1_0, s2_0, c2_0⟩
            rcases hsc1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.y with ⟨s1Raw, c1_1, s2_1, c2_1⟩
            rcases hsc2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b''.x b''.y)) with ⟨s2f, c1_2, s2_2, c2_2⟩
            rw [hsc0, hsc1, hsc2] at hst'
            unfold nk48FaceBoxUB48TailGen at hst'
            dsimp (config := { zeta := false }) only at hst'
            rcases faceStepBoxUB48_body_elim hst' with hsp | ⟨hv, _, ⟨_, hok⟩ | ⟨_, htr⟩⟩
            · cases hsp
            · cases hok
            · have heq := faceStepWithTrigUB48_raiseLo_or_split.1 lo htr
              subst heq
              exact hall (d, b') (by simp) hb'D hdom hcan hb'C
          · exact hall item (by simp [hrest]) hdomB hdom hcan hbt
        · simp [hnb] at h
      | split ax b' =>
        rw [hst] at h; dsimp only at h
        have hdom' : ∀ ρ t0 t1 t2, FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2 →
            nk48Box2Contains b t0 t1 → FaceBox48Dom b' ∧ nk48Box2Contains b' t0 t1 := by
          intro ρ t0 t1 t2 hdom hbt
          obtain ⟨b'', hb'D, hb'C, heqUB⟩ := faceStepBoxUB48_tighten_eq hpV hdom hbt
          rw [heqUB, nk48FaceBoxUB48Tail_eq_gen] at hst
          have hst' :
              nk48FaceBoxUB48TailGen p48 curBound
                (baseBound + NativeKernel.VoronoiK2.Iv48Core.fdivPos64 tol48 2) b''
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b''.x b''.y))
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.x)
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.y)
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b''.x b''.y))) = .split ax b' := hst
          rcases hsc0 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.x with ⟨s0Raw, c1_0, s2_0, c2_0⟩
          rcases hsc1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv b''.y with ⟨s1Raw, c1_1, s2_1, c2_1⟩
          rcases hsc2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosWithDoubleIv
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub NativeKernel.VoronoiK2.Iv48Core.Iv48.pi
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.add b''.x b''.y)) with ⟨s2f, c1_2, s2_2, c2_2⟩
          rw [hsc0, hsc1, hsc2] at hst'
          unfold nk48FaceBoxUB48TailGen at hst'
          dsimp (config := { zeta := false }) only at hst'
          rcases faceStepBoxUB48_body_elim hst' with hsp | ⟨hv, _, ⟨_, hok⟩ | ⟨_, htr⟩⟩
          · cases hsp; exact ⟨hb'D, hb'C⟩
          · cases hok
          · have heq := faceStepWithTrigUB48_raiseLo_or_split.2 ax htr
            subst heq; exact ⟨hb'D, hb'C⟩
        by_cases hstop : (d == 0 || (b'.x.hi - b'.x.lo ≤ (1 : Int64) && b'.y.hi - b'.y.lo ≤ (1 : Int64))) = true
        · simp only [hstop, ↓reduceIte] at h
          cases hlf : NativeKernel.VoronoiK2.Iv48Core.faceLeafHi48 p48 b' with
          | none => simp [hlf] at h
          | some hv =>
            simp only [hlf] at h
            by_cases hnb : max curBound hv ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48
            · simp only [hnb, ↓reduceIte] at h
              have hge : curBound ≤ max curBound hv := hmaxL _ _
              have hgeH : hv ≤ max curBound hv := hmaxR _ _
              obtain ⟨hbf, hfl, hall⟩ := ih (max curBound hv) baseBound rest finalBound finalBase (Int64.le_trans hcm hge) hnb h
              refine ⟨Int64.le_trans hge hbf, hfl, fun item hm hdomB ρ t0 t1 t2 hdom hcan hbt => ?_⟩
              rcases List.mem_cons.mp hm with rfl | hrest
              · obtain ⟨hb'D, hb'C⟩ := hdom' ρ t0 t1 t2 hdom hbt
                exact (faceLeafHi48_sound hpV hb'D hlf hdom hb'C).trans (nk48_int64_toReal_le (Int64.le_trans hgeH hbf))
              · exact hall item hrest hdomB hdom hcan hbt
            · simp [hnb] at h
        · simp only [Bool.eq_false_iff.mpr hstop, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hu : (if ax == 0 then b'.x.hi - b'.x.lo > (1 : Int64) else b'.y.hi - b'.y.lo ≤ (1 : Int64))
          · simp only [hu, ↓reduceIte] at h
            obtain ⟨hcf, hfl, hall⟩ := ih curBound baseBound _ finalBound finalBase hcm hlim h
            refine ⟨hcf, hfl, fun item hm hdomB ρ t0 t1 t2 hdom hcan hbt => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hrest
            · obtain ⟨hb'D, hb'C⟩ := hdom' ρ t0 t1 t2 hdom hbt
              obtain ⟨hd1, hd2⟩ := faceBox48Dom_splitX hb'D
              rcases nk48_split_cover hb'C.1 with hx1 | hx2
              · exact hall (d - 1, _) (by simp) hd1 hdom hcan ⟨hx1, hb'C.2⟩
              · exact hall (d - 1, _) (by simp) hd2 hdom hcan ⟨hx2, hb'C.2⟩
            · exact hall item (by simp [hrest]) hdomB hdom hcan hbt
          · simp only [hu, ↓reduceIte] at h
            obtain ⟨hcf, hfl, hall⟩ := ih curBound baseBound _ finalBound finalBase hcm hlim h
            refine ⟨hcf, hfl, fun item hm hdomB ρ t0 t1 t2 hdom hcan hbt => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hrest
            · obtain ⟨hb'D, hb'C⟩ := hdom' ρ t0 t1 t2 hdom hbt
              obtain ⟨hd1, hd2⟩ := faceBox48Dom_splitY hb'D
              rcases nk48_split_cover hb'C.2 with hy1 | hy2
              · exact hall (d - 1, _) (by simp) hd1 hdom hcan ⟨hb'C.1, hy1⟩
              · exact hall (d - 1, _) (by simp) hd2 hdom hcan ⟨hb'C.1, hy2⟩
            · exact hall item (by simp [hrest]) hdomB hdom hcan hbt

private theorem faceCoarseSweepUB48Aux_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {tol48 : Int64} (htol0 : 0 < tol48.toInt) (htol1 : tol48.toInt ≤ 2305843009213693952)
    (maxDepth maxBoxes : Nat)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered ρ t0 t1 t2)
    (hcan : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered = false →
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p0 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ) ∧
      ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p1 : ℝ) ≤ ((DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).p2 : ℝ)) :
    ∀ (rem i : Nat) (curBound baseBound finalBound : Int64),
      p48.cMaxHi48 ≤ curBound → curBound ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 →
      NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweepUB48Aux
        NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48 p48 tol48 maxDepth maxBoxes
        rem i curBound baseBound = some finalBound →
      curBound ≤ finalBound ∧ finalBound ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 ∧
      (∀ idx : Nat, i ≤ idx → idx < i + rem →
        (hidx : idx < NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.size) →
        nk48Box2Contains (NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48[idx]).box t0 t1 →
        faceObj (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0) ρ t0 t1 t2 ≤
          (finalBound.toInt : ℝ) / S48R) := by
  intro rem
  induction rem with
  | zero =>
    intro i curBound baseBound finalBound hcm hlim h
    simp only [NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweepUB48Aux, Option.some.injEq] at h
    subst h; exact ⟨Int64.le_refl _, hlim, fun _ h1 h2 => by omega⟩
  | succ rem ih =>
    intro i curBound baseBound finalBound hcm hlim h
    unfold NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweepUB48Aux at h
    by_cases hi : i < NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.size
    · simp only [hi, ↓reduceDIte] at h
      have hmaxL : ∀ x y : Int64, x ≤ max x y := fun x y => by
        change x ≤ if x ≤ y then y else x; split_ifs with hx <;> [exact hx; exact Int64.le_refl _]
      have hmaxR : ∀ x y : Int64, y ≤ max x y := fun x y => by
        change y ≤ if x ≤ y then y else x; split_ifs with hx <;> [exact Int64.le_refl _; exact Int64.le_iff_toInt_le.mpr (le_of_not_ge fun h' => hx (Int64.le_iff_toInt_le.mpr h'))]
      have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
      have hcur0 : -2305843009213693952 ≤ curBound.toInt :=
        hpV.cMaxLoLim.trans (Int64.le_iff_toInt_le.mp hcm)
      have hcur1 : curBound.toInt ≤ 2305843009213693952 := by
        have := Int64.le_iff_toInt_le.mp hlim; rw [nk48_LIM48_eq, hLIM] at this; exact this
      have hvalid := faceCoarseGrid48_valid i hi
      generalize hcell_eq : NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48[i]'hi = cell at h hvalid
      obtain ⟨hbD, ht, hs0_v, hs1_v⟩ := hvalid
      have hin_cell : ∀ (hidx : i < NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.size),
          nk48Box2Contains (NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48[i]'hidx).box t0 t1 →
          nk48Box2Contains cell.box t0 t1 := fun hidx hin => by rwa [← hcell_eq]
      by_cases hskip : (p48.ordered &&
          (cell.box.y.hi < cell.box.x.lo ||
           NativeKernel.VoronoiK2.Iv48Core.piHi48 < cell.box.x.lo + cell.box.y.lo + cell.box.y.lo)) = true
      · rw [ite_eq_left hskip] at h
        obtain ⟨hcf, hfl, hrest⟩ := ih (i + 1) curBound baseBound finalBound hcm hlim h
        refine ⟨hcf, hfl, fun idx hle hlt hidx hin => ?_⟩
        by_cases heq : i = idx
        · subst heq
          have hin' := hin_cell hidx hin
          exfalso
          rcases hdom with ⟨_, _, _, _, _, hsum, hord⟩
          rw [hpV.ordered_eq] at hskip
          cases ho : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec sp0).ordered
          · simp [ho] at hskip
          · simp only [ho, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hskip
            obtain ⟨h01, h12⟩ := hord ho
            rcases hskip with h1 | h2
            · have : cell.box.y.hi.toInt < cell.box.x.lo.toInt := Int64.lt_iff_toInt_lt.mp h1
              have : (cell.box.y.hi.toInt : ℝ) < (cell.box.x.lo.toInt : ℝ) := by exact_mod_cast this
              have hltR : (cell.box.y.hi.toInt : ℝ) / S48R < (cell.box.x.lo.toInt : ℝ) / S48R := div_lt_div_of_pos_right this DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
              dsimp only [nk48Box2Contains, nk48Contains, trIv48] at hin'
              linarith [hltR, hin'.1.1, hin'.2.2, h01]
            · have hpiI : NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt = 884279719003556 := by decide
              have hx0 := Int64.le_iff_toInt_le.mp hbD.x0; have hx1 := Int64.le_iff_toInt_le.mp hbD.x1
              have hy0 := Int64.le_iff_toInt_le.mp hbD.y0; have hy1 := Int64.le_iff_toInt_le.mp hbD.y1
              have hxb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.xv)
              have hyb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbD.yv)
              dsimp [trIv48] at hxb hyb
              have h0I : (0 : Int64).toInt = 0 := rfl
              have ha1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (a := cell.box.x.lo) (b := cell.box.y.lo) (by omega) (by omega)
              have ha2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (a := cell.box.x.lo + cell.box.y.lo) (b := cell.box.y.lo) (by omega) (by omega)
              have hltI := Int64.lt_iff_toInt_lt.mp h2; rw [ha2, ha1] at hltI
              have hltR : (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R <
                  (cell.box.x.lo.toInt : ℝ) / S48R + (cell.box.y.lo.toInt : ℝ) / S48R + (cell.box.y.lo.toInt : ℝ) / S48R := by
                rw [← add_div, ← add_div]
                exact div_lt_div_of_pos_right (by exact_mod_cast hltI) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
              have hpi' : Real.pi ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.2
              dsimp only [nk48Box2Contains, nk48Contains, trIv48] at hin'
              linarith [hpi', hltR, hin'.1.1, hin'.2.1, h01, h12, hsum]
        · exact hrest idx (by omega) (by omega) hidx hin
      · rw [ite_eq_right hskip] at h
        cases hbh : NativeKernel.VoronoiK2.Iv48Core.faceBoxHi48 p48 cell.box
            cell.s0 cell.s1 cell.s2 cell.s0sq cell.s1sq cell.s2sq cell.area2 cell.c1_0 cell.c1_1 cell.c1_2 with
        | none => rw [hbh] at h; cases h
        | some hiV =>
          rw [hbh] at h; dsimp only at h
          by_cases hle : hiV ≤ curBound
          · rw [ite_eq_left hle] at h
            obtain ⟨hcf, hfl, hrest⟩ := ih (i + 1) curBound baseBound finalBound hcm hlim h
            refine ⟨hcf, hfl, fun idx hleI hltI hidx hin => ?_⟩
            by_cases heq : i = idx
            · subst heq
              exact (faceBoxHi48_sound hpV ht hbh hdom (hin_cell hidx hin)).1.trans
                (nk48_int64_toReal_le (Int64.le_trans hle hcf))
            · exact hrest idx (by omega) (by omega) hidx hin
          · rw [ite_eq_right hle] at h
            cases hst : NativeKernel.VoronoiK2.Iv48Core.faceStepWithTrigUB48 p48 curBound (baseBound + NativeKernel.VoronoiK2.Iv48Core.fdivPos64 tol48 2) cell.box
                cell.s0 cell.s1 cell.s2 cell.s0sq cell.s1sq cell.s2sq cell.area2 cell.s2f cell.s2fsq cell.area2f
                cell.c2_0 cell.s2_0 cell.c1_0 cell.c2_1 cell.s2_1 cell.c1_1 cell.c2_2 cell.s2_2 cell.c1_2 with
            | ok =>
              rw [hst] at h; dsimp only at h
              obtain ⟨hcf, hfl, hrest⟩ := ih (i + 1) curBound baseBound finalBound hcm hlim h
              refine ⟨hcf, hfl, fun idx hleI hltI hidx hin => ?_⟩
              by_cases heq : i = idx
              · subst heq
                have hcB := hpV.cMaxLe.trans (nk48_int64_toReal_le (Int64.le_trans hcm hcf))
                have hfB := nk48_int64_toReal_le hcf
                have hin' := hin_cell hidx hin
                exact faceStepWithTrigUB48_sound hpV hcB hfB hbD ht hs0_v hs1_v (Or.inl hst) hdom hcan hin'
              · exact hrest idx (by omega) (by omega) hidx hin
            | raiseHi h1 =>
              rw [hst] at h; dsimp only at h
              by_cases hnb : max curBound h1 ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48
              · rw [ite_eq_left hnb] at h
                have hge : curBound ≤ max curBound h1 := hmaxL _ _
                have hgeH : h1 ≤ max curBound h1 := hmaxR _ _
                obtain ⟨hbf, hfl, hrest⟩ := ih (i + 1) (max curBound h1) baseBound finalBound (Int64.le_trans hcm hge) hnb h
                refine ⟨Int64.le_trans hge hbf, hfl, fun idx hleI hltI hidx hin => ?_⟩
                by_cases heq : i = idx
                · subst heq
                  exact faceStepWithTrigUB48_sound hpV
                    (hpV.cMaxLe.trans (nk48_int64_toReal_le (Int64.le_trans (Int64.le_trans hcm hge) hbf)))
                    (nk48_int64_toReal_le (Int64.le_trans hge hbf)) hbD ht hs0_v hs1_v
                    (Or.inr ⟨h1, hst, nk48_int64_toReal_le (Int64.le_trans hgeH hbf)⟩) hdom hcan (hin_cell hidx hin)
                · exact hrest idx (by omega) (by omega) hidx hin
              · rw [ite_eq_right hnb] at h; cases h
            | raiseLo lo b' =>
              rw [hst] at h; dsimp only at h
              set nb := max (curBound + max (1 : Int64) (NativeKernel.VoronoiK2.Iv48Core.fdivPos64 tol48 4))
                (lo + tol48)
              by_cases hnb : nb ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48
              · rw [ite_eq_left hnb] at h
                cases hwl : NativeKernel.VoronoiK2.Iv48Core.worklist2UB48 p48 tol48 maxBoxes nb _ [(maxDepth, b')] with
                | none => rw [hwl] at h; cases h
                | some p =>
                  rcases p with ⟨nb2, nBase2⟩
                  rw [hwl] at h; dsimp only at h
                  have hge := nk48_raiseLo_ge hcur0 hcur1 htol0 htol1 (lo := lo)
                  obtain ⟨h1, h2, hall⟩ := worklist2UB48_sound hpV htol0 htol1 maxBoxes nb _ [(maxDepth, b')] nb2 nBase2 (Int64.le_trans hcm hge) hnb hwl
                  obtain ⟨h3, h4, hrest⟩ := ih (i + 1) nb2 nBase2 finalBound (Int64.le_trans (Int64.le_trans hcm hge) h1) h2 h
                  refine ⟨Int64.le_trans (Int64.le_trans hge h1) h3, h4, fun idx hleI hltI hidx hin => ?_⟩
                  by_cases heq : i = idx
                  · subst heq
                    have hb'_eq := faceStepWithTrigUB48_raiseLo_or_split.1 lo hst
                    subst hb'_eq
                    exact (hall (maxDepth, _) (by simp) hbD hdom hcan (hin_cell hidx hin)).trans (nk48_int64_toReal_le h3)
                  · exact hrest idx (by omega) (by omega) hidx hin
              · rw [ite_eq_right hnb] at h; cases h
            | split ax b' =>
              rw [hst] at h; dsimp only at h
              have hb'_eq := faceStepWithTrigUB48_raiseLo_or_split.2 ax hst
              subst hb'_eq
              by_cases hax : (ax == 0) = true
              · simp only [hax, ↓reduceIte] at h
                cases hwl : NativeKernel.VoronoiK2.Iv48Core.worklist2UB48 p48 tol48 maxBoxes curBound baseBound _ with
                | none => rw [hwl] at h; cases h
                | some p =>
                  rcases p with ⟨nb2, nBase2⟩
                  rw [hwl] at h; dsimp only at h
                  obtain ⟨h1, h2, hall⟩ := worklist2UB48_sound hpV htol0 htol1 maxBoxes curBound baseBound _ nb2 nBase2 hcm hlim hwl
                  obtain ⟨h3, h4, hrest⟩ := ih (i + 1) nb2 nBase2 finalBound (Int64.le_trans hcm h1) h2 h
                  refine ⟨Int64.le_trans h1 h3, h4, fun idx hleI hltI hidx hin => ?_⟩
                  by_cases heq : i = idx
                  · subst heq
                    have hin' := hin_cell hidx hin
                    obtain ⟨hd1, hd2⟩ := faceBox48Dom_splitX hbD
                    rcases nk48_split_cover hin'.1 with hx1 | hx2
                    · exact (hall (maxDepth, _) (by simp) hd1 hdom hcan ⟨hx1, hin'.2⟩).trans (nk48_int64_toReal_le h3)
                    · exact (hall (maxDepth, _) (by simp) hd2 hdom hcan ⟨hx2, hin'.2⟩).trans (nk48_int64_toReal_le h3)
                  · exact hrest idx (by omega) (by omega) hidx hin
              · simp only [Bool.eq_false_iff.mpr hax, Bool.false_eq_true, ↓reduceIte] at h
                cases hwl : NativeKernel.VoronoiK2.Iv48Core.worklist2UB48 p48 tol48 maxBoxes curBound baseBound _ with
                | none => rw [hwl] at h; cases h
                | some p =>
                  rcases p with ⟨nb2, nBase2⟩
                  rw [hwl] at h; dsimp only at h
                  obtain ⟨h1, h2, hall⟩ := worklist2UB48_sound hpV htol0 htol1 maxBoxes curBound baseBound _ nb2 nBase2 hcm hlim hwl
                  obtain ⟨h3, h4, hrest⟩ := ih (i + 1) nb2 nBase2 finalBound (Int64.le_trans hcm h1) h2 h
                  refine ⟨Int64.le_trans h1 h3, h4, fun idx hleI hltI hidx hin => ?_⟩
                  by_cases heq : i = idx
                  · subst heq
                    have hin' := hin_cell hidx hin
                    obtain ⟨hd1, hd2⟩ := faceBox48Dom_splitY hbD
                    rcases nk48_split_cover hin'.2 with hy1 | hy2
                    · exact (hall (maxDepth, _) (by simp) hd1 hdom hcan ⟨hin'.1, hy1⟩).trans (nk48_int64_toReal_le h3)
                    · exact (hall (maxDepth, _) (by simp) hd2 hdom hcan ⟨hin'.1, hy2⟩).trans (nk48_int64_toReal_le h3)
                  · exact hrest idx (by omega) (by omega) hidx hin
    · simp only [hi, ↓reduceDIte, Option.some.injEq] at h
      subst h; exact ⟨Int64.le_refl _, hlim, fun idx hle _ hidx => by omega⟩

private theorem solveFaceUpper48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {tol48 b48 : Int64} (htol1 : tol48.toInt ≤ 2305843009213693952)
    {maxDepth maxBoxes : Nat}
    (h : NativeKernel.VoronoiK2.Iv48Core.solveFaceUpper48 p48 tol48 maxDepth maxBoxes = some b48)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain sp0.ordered ρ t0 t1 t2) :
    faceObj sp0 ρ t0 t1 t2 ≤ (b48.toInt : ℝ) / S48R := by
  unfold NativeKernel.VoronoiK2.Iv48Core.solveFaceUpper48 at h
  dsimp only at h
  by_cases hbad : (!p48.valid || tol48 ≤ (0 : Int64)) = true
  · simp [hbad] at h
  simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte] at h
  have htol0 : 0 < tol48.toInt := by
    have : ¬(tol48 ≤ (0 : Int64)) := by
      intro hle; exact hbad (by simp [hle])
    exact Int64.lt_iff_toInt_lt.mp (by rw [Int64.lt_iff_toInt_lt]; exact lt_of_not_ge fun h' => this (Int64.le_iff_toInt_le.mpr h'))
  split_ifs at h with hlim
  · obtain ⟨u0, u1, u2, hdomC, hobjEq, hcan⟩ := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.canonicalizeFaceSpec_sound sp0 hdom
    rw [← hobjEq]
    rcases hdomC with ⟨hρ0, hρ1, hu0, hu1, hu2, hsum, hord⟩
    obtain ⟨idx, hidx, hin⟩ := faceCoarseGrid48_cover hu0 hu1 (by linarith)
    exact (faceCoarseSweepUB48Aux_sound hpV htol0 htol1 maxDepth maxBoxes
      ⟨hρ0, hρ1, hu0, hu1, hu2, hsum, hord⟩ hcan
      NativeKernel.VoronoiK2.Iv48Core.faceCoarseGrid48.size 0 _ _ b48
      (by change p48.cMaxHi48 ≤ if p48.cMaxHi48 ≤ _ then _ else p48.cMaxHi48; split_ifs with hx <;> [exact hx; exact Int64.le_refl _]) hlim h).2.2 idx (Nat.zero_le _) (by omega) hidx hin

private theorem bisectBound48Aux_sound {chk : Int64 → UInt8} :
    ∀ (fuel : Nat) (lo hi tol v : Int64),
      chk hi = 0 →
      NativeKernel.VoronoiK2.Iv48Core.bisectBound48Aux chk lo hi tol fuel = some v →
      chk v = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi tol v hhi h
    unfold NativeKernel.VoronoiK2.Iv48Core.bisectBound48Aux at h
    simp [hhi] at h; subst h; exact hhi
  | succ fuel ih =>
    intro lo hi tol v hhi h
    unfold NativeKernel.VoronoiK2.Iv48Core.bisectBound48Aux at h
    dsimp only at h
    split_ifs at h with hstop hmid
    · simp only [Option.some.injEq] at h; subst h; exact hhi
    · exact ih lo _ tol v (beq_iff_eq.mp hmid) h
    · exact ih _ hi tol v hhi h

private theorem expandHi48Aux_sound {chk : Int64 → UInt8} :
    ∀ (fuel : Nat) (cur step lo hi : Int64),
      NativeKernel.VoronoiK2.Iv48Core.expandHi48Aux chk cur step fuel = some (lo, hi) →
      chk hi = 0 := by
  intro fuel
  induction fuel with
  | zero => intro cur step lo hi h; cases h
  | succ fuel ih =>
    intro cur step lo hi h
    unfold NativeKernel.VoronoiK2.Iv48Core.expandHi48Aux at h
    dsimp only at h
    split_ifs at h with hov hc1 hc2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact beq_iff_eq.mp hc1
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact beq_iff_eq.mp hc2
    · exact ih _ _ lo hi h
    · exact ih _ _ lo hi h

private theorem solveFaceBisect48_sound {sp0 : FaceSpec}
    {p48 : NativeKernel.VoronoiK2.Iv48Core.FaceIv48} (hpV : FaceIv48Valid sp0 p48)
    {tol48 b48 : Int64} (htol1 : tol48.toInt ≤ 2305843009213693952)
    (h : NativeKernel.VoronoiK2.Iv48Core.solveFaceBisect48 p48 tol48 = some b48)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain sp0.ordered ρ t0 t1 t2) :
    faceObj sp0 ρ t0 t1 t2 ≤ (b48.toInt : ℝ) / S48R := by
  unfold NativeKernel.VoronoiK2.Iv48Core.solveFaceBisect48 at h
  dsimp only at h
  by_cases hbad : (!p48.valid || tol48 ≤ (0 : Int64)) = true
  · simp [hbad] at h
  simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte] at h
  have htol0 : 0 < tol48.toInt := by
    have : ¬(tol48 ≤ (0 : Int64)) := fun hle => hbad (by simp [hle])
    exact Int64.lt_iff_toInt_lt.mp (by rw [Int64.lt_iff_toInt_lt]; exact lt_of_not_ge fun h' => this (Int64.le_iff_toInt_le.mpr h'))
  have hmaxL : ∀ x y : Int64, x ≤ max x y := fun x y => by
    change x ≤ if x ≤ y then y else x; split_ifs with hx <;> [exact hx; exact Int64.le_refl _]
  set third := NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piLo48 3
  set fourth := NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piLo48 4
  set sixth := NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.piLo48 6
  set l7 := NativeKernel.VoronoiK2.Iv48Core.faceSampleLo48 p48 fourth (fourth + fourth)
    (NativeKernel.VoronoiK2.Iv48Core.faceSampleLo48 p48 (fourth + fourth) fourth
      (NativeKernel.VoronoiK2.Iv48Core.faceSampleLo48 p48 third sixth
        (NativeKernel.VoronoiK2.Iv48Core.faceSampleLo48 p48 sixth third
          (NativeKernel.VoronoiK2.Iv48Core.faceSampleLo48 p48 sixth sixth
            (NativeKernel.VoronoiK2.Iv48Core.faceSampleLo48 p48 fourth fourth
              (NativeKernel.VoronoiK2.Iv48Core.faceSampleLo48 p48 third third p48.p2Pi.lo))))))
  set lo0 := max p48.cMaxHi48 l7
  by_cases h0 : (NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48 p48 lo0 60 65536 == 0) = true
  · rw [ite_eq_left h0] at h
    simp only [Option.some.injEq] at h
    have hcmax : p48.cMaxHi48 ≤ b48 := by rw [← h]; exact hmaxL _ _
    have hlo0 : NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48 p48 b48 60 65536 = 0 := by
      rw [← h]; exact beq_iff_eq.mp h0
    exact faceCoarseSweep48_sound hpV (hpV.cMaxLe.trans (nk48_int64_toReal_le hcmax)) le_rfl hlo0 hdom
  · rw [ite_eq_right h0] at h
    cases hexp : NativeKernel.VoronoiK2.Iv48Core.expandHi48Aux
        (fun b => NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48 p48 b 60 65536)
        lo0 (max tol48 (NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.S48 1000)) 24 with
    | none => rw [hexp] at h; cases h
    | some p =>
      rcases p with ⟨lo, hi⟩
      rw [hexp] at h; dsimp only at h
      generalize hchk : (fun b => NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48 p48 b 60 65536) = chk at hexp h
      have hhi0 := expandHi48Aux_sound (chk := chk) 24 lo0
        (max tol48 (NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.S48 1000)) lo hi hexp
      have hb0 : chk b48 = 0 := bisectBound48Aux_sound (chk := chk) 32 lo hi (max (1 : Int64) tol48) b48 hhi0 h
      have hb0' : NativeKernel.VoronoiK2.Iv48Core.faceCoarseSweep48 p48 b48 60 65536 = 0 := by rwa [← hchk] at hb0
      have hLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
      have hNLIM := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
      have hstep0 : 0 < (max tol48 (NativeKernel.VoronoiK2.Iv48Core.fdivPos64
          NativeKernel.VoronoiK2.Iv48Core.S48 1000)).toInt := by
        have : tol48 ≤ max tol48 (NativeKernel.VoronoiK2.Iv48Core.fdivPos64
            NativeKernel.VoronoiK2.Iv48Core.S48 1000) := hmaxL tol48 _
        exact lt_of_lt_of_le htol0 (Int64.le_iff_toInt_le.mp this)
      have hstep1 : (max tol48 (NativeKernel.VoronoiK2.Iv48Core.fdivPos64
          NativeKernel.VoronoiK2.Iv48Core.S48 1000)).toInt ≤ 2305843009213693952 := by
        have hf : NativeKernel.VoronoiK2.Iv48Core.fdivPos64
            NativeKernel.VoronoiK2.Iv48Core.S48 1000 = (281474976710 : Int64) := by decide
        rw [hf]
        change (if tol48 ≤ (281474976710 : Int64) then (281474976710 : Int64) else tol48).toInt ≤ _
        split_ifs
        · decide
        · exact htol1
      have hfaceSample_le : ∀ (ax ay cur : Int64), cur.toInt ≤ 6917529027641081856 →
          (NativeKernel.VoronoiK2.Iv48Core.faceSampleLo48 p48 ax ay cur).toInt ≤ 6917529027641081856 := by
        intro ax ay cur hcur
        have hmax_le : ∀ a b : Int64, a.toInt ≤ 6917529027641081856 →
            b.toInt ≤ 6917529027641081856 → (max a b).toInt ≤ 6917529027641081856 := by
          intro a b ha hb
          change (if a ≤ b then b else a).toInt ≤ 6917529027641081856
          split_ifs <;> assumption
        unfold NativeKernel.VoronoiK2.Iv48Core.faceSampleLo48
        rcases hpt : NativeKernel.VoronoiK2.Iv48Core.evalFacePtCAB48 p48 ax ay with ⟨ca, aa, ba⟩
        dsimp only
        by_cases h1 : ((0 : Int64) ≤ ax && (0 : Int64) ≤ ay && ax + ay ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48 &&
            (!p48.ordered || (ax ≤ ay && ax + ay + ay ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48))) = true
        · rw [ite_eq_left h1]
          by_cases h2 : (ca.isValid && aa.isValid && ba.isValid) = true
          · rw [ite_eq_left h2]
            rcases Bool.and_eq_true_iff.mp h2 with ⟨h2a, hbaV⟩
            rcases Bool.and_eq_true_iff.mp h2a with ⟨hcaV, haaV⟩
            have hcaB := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hcaV)
            have haaB := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact haaV)
            have hbaB := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hbaV)
            dsimp [trIv48] at hcaB haaB hbaB
            have hc1 : (max ca.lo (ca.lo + aa.lo + ba.lo)).toInt ≤ 6917529027641081856 := by
              refine hmax_le _ _ (by omega) ?_
              have ha1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (a := ca.lo) (b := aa.lo) (by omega) (by omega)
              have ha2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (a := ca.lo + aa.lo) (b := ba.lo) (by omega) (by omega)
              omega
            by_cases h3 : (!p48.noInt && aa.hi < (0 : Int64) && (0 : Int64) ≤ ba.lo &&
                (NativeKernel.VoronoiK2.Iv48Core.Iv48.add ba (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 aa)).hi ≤ (0 : Int64)) = true
            · rw [ite_eq_left h3]
              cases hd : NativeKernel.VoronoiK2.Iv48Core.Iv48.div
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq ba)
                  (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 aa) with
              | none => exact hmax_le _ _ hcur hc1
              | some qt =>
                dsimp only
                by_cases hv : (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub ca qt).isValid = true
                · rw [ite_eq_left hv]
                  have hvB := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hv)
                  dsimp [trIv48] at hvB
                  exact hmax_le _ _ hcur (hmax_le _ _ hc1 (by omega))
                · rw [ite_eq_right hv]; exact hmax_le _ _ hcur hc1
            · rw [ite_eq_right h3]; exact hmax_le _ _ hcur hc1
          · rw [ite_eq_right h2]; exact hcur
        · rw [ite_eq_right h1]; exact hcur
      have hlo0_hi : lo0.toInt ≤ 6917529027641081856 := by
        have hp2B := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hpV.p2PiV)
        dsimp [trIv48] at hp2B
        have hl7_hi : l7.toInt ≤ 6917529027641081856 :=
          hfaceSample_le _ _ _ (hfaceSample_le _ _ _ (hfaceSample_le _ _ _
            (hfaceSample_le _ _ _ (hfaceSample_le _ _ _ (hfaceSample_le _ _ _
              (hfaceSample_le _ _ _ (by omega)))))))
        change (if p48.cMaxHi48 ≤ l7 then l7 else p48.cMaxHi48).toInt ≤ 6917529027641081856
        split_ifs
        · exact hl7_hi
        · exact hpV.cMaxHiLim.trans (by decide)
      have hexp_ge : ∀ (fuel : Nat) (cur step l r : Int64),
          p48.cMaxHi48 ≤ cur → cur.toInt ≤ 6917529027641081856 → 0 < step.toInt → step.toInt ≤ 2305843009213693952 →
          NativeKernel.VoronoiK2.Iv48Core.expandHi48Aux chk cur step fuel = some (l, r) →
          p48.cMaxHi48 ≤ r ∧ r ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 ∧
            l.toInt ≤ 6917529027641081856 ∧ (l ≤ r → p48.cMaxHi48 ≤ l) := by
        intro fuel
        induction fuel with
        | zero => intro cur step l r _ _ _ _ h; cases h
        | succ fuel ih =>
          intro cur step l r hcm hcur_hi hs0 hs1 h
          unfold NativeKernel.VoronoiK2.Iv48Core.expandHi48Aux at h; dsimp only at h
          have hLIM' : NativeKernel.VoronoiK2.Iv48Core.LIM48.toInt = 2305843009213693952 := by
            rw [nk48_LIM48_eq, hLIM]
          have hsubL := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub
            (a := NativeKernel.VoronoiK2.Iv48Core.LIM48) (b := step) (by rw [hLIM']; omega) (by rw [hLIM']; omega)
          by_cases hov : NativeKernel.VoronoiK2.Iv48Core.LIM48 - step < cur
          · simp only [hov, ↓reduceIte] at h
            by_cases hc1 : (chk NativeKernel.VoronoiK2.Iv48Core.LIM48 == 0) = true
            · simp only [hc1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hcmL : p48.cMaxHi48 ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 :=
                Int64.le_iff_toInt_le.mpr (by rw [nk48_LIM48_eq, hLIM]; exact hpV.cMaxHiLim)
              exact ⟨hcmL, Int64.le_refl _, hcur_hi, fun _ => hcm⟩
            · simp [hc1] at h
          · simp only [hov, ↓reduceIte] at h
            have hcur0 := hpV.cMaxLoLim.trans (Int64.le_iff_toInt_le.mp hcm)
            have hcur1 : cur.toInt ≤ 2305843009213693952 - step.toInt := by
              have := Int64.le_iff_toInt_le.mp (Int64.le_iff_toInt_le.mpr (le_of_not_gt fun h' => hov (Int64.lt_iff_toInt_lt.mpr h')))
              rw [hsubL, hLIM'] at this; exact this
            have hadd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (a := cur) (b := step) (by omega) (by omega)
            by_cases hc2 : (chk (cur + step) == 0) = true
            · simp only [hc2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨Int64.le_trans hcm (Int64.le_iff_toInt_le.mpr (by omega)),
                Int64.le_iff_toInt_le.mpr (by rw [nk48_LIM48_eq, hLIM]; omega),
                hcur_hi, fun _ => hcm⟩
            · simp only [Bool.eq_false_iff.mpr hc2, Bool.false_eq_true, ↓reduceIte] at h
              have hf2 : NativeKernel.VoronoiK2.Iv48Core.fdivPos64
                  NativeKernel.VoronoiK2.Iv48Core.LIM48 2 = (1152921504606846976 : Int64) := by decide
              have hns0 : 0 < (if step > NativeKernel.VoronoiK2.Iv48Core.fdivPos64
                  NativeKernel.VoronoiK2.Iv48Core.LIM48 2 then step else step + step).toInt := by
                split_ifs with hgt
                · exact hs0
                · have hle2 : step.toInt ≤ (NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.LIM48 2).toInt :=
                    le_of_not_gt fun h' => hgt (Int64.lt_iff_toInt_lt.mpr h')
                  rw [hf2] at hle2
                  have : (1152921504606846976 : Int64).toInt = 1152921504606846976 := by decide
                  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)]; omega
              have hns1 : (if step > NativeKernel.VoronoiK2.Iv48Core.fdivPos64
                  NativeKernel.VoronoiK2.Iv48Core.LIM48 2 then step else step + step).toInt ≤ 2305843009213693952 := by
                split_ifs with hgt
                · exact hs1
                · have hle2 : step.toInt ≤ (NativeKernel.VoronoiK2.Iv48Core.fdivPos64 NativeKernel.VoronoiK2.Iv48Core.LIM48 2).toInt :=
                    le_of_not_gt fun h' => hgt (Int64.lt_iff_toInt_lt.mpr h')
                  rw [hf2] at hle2
                  have : (1152921504606846976 : Int64).toInt = 1152921504606846976 := by decide
                  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (by omega) (by omega)]; omega
              exact ih (cur + step) _ l r (Int64.le_trans hcm (Int64.le_iff_toInt_le.mpr (by omega)))
                (by omega) hns0 hns1 h
      have hbis_ge : ∀ (fuel : Nat) (l r tol v : Int64),
          p48.cMaxHi48 ≤ r → r ≤ NativeKernel.VoronoiK2.Iv48Core.LIM48 →
          l.toInt ≤ 6917529027641081856 → (l ≤ r → p48.cMaxHi48 ≤ l) →
          0 ≤ tol.toInt →
          NativeKernel.VoronoiK2.Iv48Core.bisectBound48Aux chk l r tol fuel = some v →
          p48.cMaxHi48 ≤ v := by
        intro fuel
        induction fuel with
        | zero =>
          intro l r tol v hrm _ _ _ _ h
          unfold NativeKernel.VoronoiK2.Iv48Core.bisectBound48Aux at h
          split_ifs at h; simp only [Option.some.injEq] at h; subst h; exact hrm
        | succ fuel ih =>
          intro l r tol v hrm hlim hl_hi hlm htol_nn h
          unfold NativeKernel.VoronoiK2.Iv48Core.bisectBound48Aux at h; dsimp only at h
          by_cases hstop : r - l ≤ tol
          · simp only [hstop, ↓reduceIte, Option.some.injEq] at h; subst h; exact hrm
          · simp only [hstop, ↓reduceIte] at h
            by_cases hlr : l ≤ r
            · have hcmL := hlm hlr
              have hl0 := hpV.cMaxLoLim.trans (Int64.le_iff_toInt_le.mp hcmL)
              have hr1 : r.toInt ≤ 2305843009213693952 := by
                have := Int64.le_iff_toInt_le.mp hlim; rw [nk48_LIM48_eq, hLIM] at this; exact this
              have hlrI := Int64.le_iff_toInt_le.mp hlr
              have hsub := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (a := r) (b := l) (by omega) (by omega)
              rw [nk48_fdivPos64_eq] at h
              have hf := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64_spec (a := r - l) (d := (2 : UInt64)) (by omega) (by decide)
              have h2 : ((2 : UInt64).toNat : Int) = 2 := rfl; rw [h2, hsub] at hf
              have hadd := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_add (a := l)
                (b := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 (r - l) 2) (by omega) (by omega)
              split_ifs at h
              · exact ih l _ tol v (Int64.le_trans hcmL (Int64.le_iff_toInt_le.mpr (by omega)))
                  (Int64.le_iff_toInt_le.mpr (by rw [nk48_LIM48_eq, hLIM]; omega)) hl_hi (fun _ => hcmL) htol_nn h
              · exact ih _ r tol v hrm hlim (by omega)
                  (fun _ => Int64.le_trans hcmL (Int64.le_iff_toInt_le.mpr (by omega))) htol_nn h
            · have hlt : r.toInt < l.toInt := by
                by_contra hge; exact hlr (Int64.le_iff_toInt_le.mpr (by omega))
              have hr_lo := hpV.cMaxLoLim.trans (Int64.le_iff_toInt_le.mp hrm)
              have hr_hi : r.toInt ≤ 2305843009213693952 := by
                have := Int64.le_iff_toInt_le.mp hlim; rw [nk48_LIM48_eq, hLIM] at this; exact this
              exfalso; apply hstop
              refine Int64.le_iff_toInt_le.mpr ?_
              rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_sub (by omega) (by omega)]
              omega
      have ⟨hhiM, hhiL, hlo_hi, hloM⟩ := hexp_ge 24 _ _ lo hi (hmaxL _ _) hlo0_hi hstep0 hstep1 hexp
      have htol1_nn : 0 ≤ (max (1 : Int64) tol48).toInt := by
        have := Int64.le_iff_toInt_le.mp (hmaxL (1 : Int64) tol48)
        exact Int.le_trans (by decide : (0 : Int) ≤ (1 : Int64).toInt) this
      have hcmax_le := hbis_ge 32 lo hi _ b48 hhiM hhiL hlo_hi hloM htol1_nn h
      exact faceCoarseSweep48_sound hpV (hpV.cMaxLe.trans (nk48_int64_toReal_le hcmax_le)) le_rfl hb0' hdom

private theorem bisectBoundAux_sound {chk : Int → Bool} :
    ∀ (fuel : Nat) (lo hi tol v : Int),
      chk hi = true →
      NativeKernel.VoronoiK2.bisectBoundAux chk lo hi tol fuel = some v →
      chk v = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi tol v hhi h
    unfold NativeKernel.VoronoiK2.bisectBoundAux at h
    simp [hhi] at h; subst h; exact hhi
  | succ fuel ih =>
    intro lo hi tol v hhi h
    unfold NativeKernel.VoronoiK2.bisectBoundAux at h; dsimp only at h
    split_ifs at h with hstop hmid
    · simp only [Option.some.injEq] at h; subst h; exact hhi
    · exact ih lo _ tol v hmid h
    · exact ih _ hi tol v hhi h

private theorem expandHiAux_sound {chk : Int → Bool} :
    ∀ (fuel : Nat) (cur step lo hi : Int),
      NativeKernel.VoronoiK2.expandHiAux chk cur step fuel = some (lo, hi) →
      chk hi = true := by
  intro fuel
  induction fuel with
  | zero => intro cur step lo hi h; cases h
  | succ fuel ih =>
    intro cur step lo hi h
    unfold NativeKernel.VoronoiK2.expandHiAux at h; dsimp only at h
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hc
    · exact ih _ _ lo hi h

private theorem expandHiAux_ge {chk : Int → Bool} :
    ∀ (fuel : Nat) (cur step lo hi : Int), 0 ≤ step →
      NativeKernel.VoronoiK2.expandHiAux chk cur step fuel = some (lo, hi) →
      cur ≤ lo ∧ lo ≤ hi := by
  intro fuel
  induction fuel with
  | zero => intro cur step lo hi _ h; cases h
  | succ fuel ih =>
    intro cur step lo hi hs h
    unfold NativeKernel.VoronoiK2.expandHiAux at h; dsimp only at h
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨le_rfl, by omega⟩
    · have := ih _ _ lo hi (by omega) h; exact ⟨by omega, this.2⟩

private theorem bisectBoundAux_ge {chk : Int → Bool} :
    ∀ (fuel : Nat) (lo hi tol v : Int), lo ≤ hi →
      NativeKernel.VoronoiK2.bisectBoundAux chk lo hi tol fuel = some v →
      lo ≤ v := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi tol v hlr h
    unfold NativeKernel.VoronoiK2.bisectBoundAux at h
    split_ifs at h; simp only [Option.some.injEq] at h; subst h; exact hlr
  | succ fuel ih =>
    intro lo hi tol v hlr h
    unfold NativeKernel.VoronoiK2.bisectBoundAux at h; dsimp only at h
    have hmid : lo ≤ NativeKernel.VoronoiK2.fdivPos (lo + hi) 2 ∧
        NativeKernel.VoronoiK2.fdivPos (lo + hi) 2 ≤ hi := by
      rw [nk_fdivPos_eq]; unfold fdivPos; omega
    split_ifs at h
    · simp only [Option.some.injEq] at h; subst h; exact hlr
    · exact ih lo _ tol v hmid.1 h
    · exact hmid.1.trans (ih _ hi tol v hmid.2 h)

/-- Direct kernel-checked soundness of `NativeKernel.VoronoiK2.evalFaceUpperOnline`
across both the fast `Iv48` solver/bisection path and the exact `S = 2^64` fallback.
Matches the exact face field of `Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound`,
`Bridges.NativeSectorDP.VoronoiK2SectorSound`, `OneDeep.OnlineVerifier`, and `CyclicDP.RingAndTreeWiring`. -/
theorem evalFaceUpperOnline_sound
    (sp : NativeKernel.VoronoiK2.FaceSpec)
    (tolRaw v : Int) (fb : Bool)
    (h : NativeKernel.VoronoiK2.evalFaceUpperOnline sp tolRaw = some (v, fb)) :
    ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain (ofNKFaceSpec sp).ordered ρ t0 t1 t2 →
      faceObj (ofNKFaceSpec sp) ρ t0 t1 t2 ≤ (v : ℝ) / (S : ℝ) := by
  intro ρ t0 t1 t2 hdom
  set sp0 := ofNKFaceSpec sp
  have hsp : sp = toNKFaceSpec sp0 := rfl
  rw [hsp] at h
  unfold NativeKernel.VoronoiK2.evalFaceUpperOnline at h
  dsimp only at h
  set p := (toNKFaceSpec sp0).toIv
  set tol48I := max 1 (NativeKernel.VoronoiK2.fdivPos tolRaw 65536)
  generalize hp48 : NativeKernel.VoronoiK2.Iv48Core.toFaceIv48 p = p48 at h
  have hfallback :
      (if NativeKernel.VoronoiK2.autoCheckFaceBudget64 p p.cMaxHi 32 8192 = true then some (p.cMaxHi, true)
       else match NativeKernel.VoronoiK2.expandHiAux
           (fun b => NativeKernel.VoronoiK2.autoCheckFaceBudget64 p b 32 8192)
           p.cMaxHi (max tolRaw (NativeKernel.VoronoiK2.S / 1000)) 32 with
       | some (lo, hi) => (NativeKernel.VoronoiK2.bisectBoundAux
           (fun b => NativeKernel.VoronoiK2.autoCheckFaceBudget64 p b 32 8192)
           lo hi (max 1 tolRaw) 40).map (·, true)
       | none => none) = some (v, fb) →
      faceObj sp0 ρ t0 t1 t2 ≤ (v : ℝ) / (S : ℝ) := by
    intro hf
    by_cases h0 : NativeKernel.VoronoiK2.autoCheckFaceBudget64 p p.cMaxHi 32 8192 = true
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨rfl, _⟩
      exact nk_autoCheckFaceBudget64_sound sp0 le_rfl h0 hdom
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at hf
      cases hexp : NativeKernel.VoronoiK2.expandHiAux
          (fun b => NativeKernel.VoronoiK2.autoCheckFaceBudget64 p b 32 8192)
          p.cMaxHi (max tolRaw (NativeKernel.VoronoiK2.S / 1000)) 32 with
      | none => rw [hexp] at hf; cases hf
      | some lh =>
        rcases lh with ⟨lo, hi⟩
        simp only [hexp, Option.map_eq_some_iff, Prod.mk.injEq] at hf
        rcases hf with ⟨w, hbis, rfl, _⟩
        have hstep_nn : 0 ≤ max tolRaw (NativeKernel.VoronoiK2.S / 1000) :=
          le_trans (by decide : (0 : Int) ≤ NativeKernel.VoronoiK2.S / 1000) (le_max_right _ _)
        have ⟨hlo_ge, hlo_hi⟩ := expandHiAux_ge 32 _ _ lo hi hstep_nn hexp
        have hhi_ok := expandHiAux_sound 32 _ _ lo hi hexp
        have hv_ok := bisectBoundAux_sound 40 lo hi _ w hhi_ok hbis
        have hv_ge := bisectBoundAux_ge 40 lo hi _ w hlo_hi hbis
        exact nk_autoCheckFaceBudget64_sound sp0 (hlo_ge.trans hv_ge) hv_ok hdom
  by_cases hc48 : (p48.valid && decide (tol48I ≤ 2305843009213693952)) = true
  · rw [ite_eq_left hc48] at h
    have hpV := toFaceIv48_valid sp0 (hp48 ▸ (Bool.and_eq_true_iff.mp hc48).1)
    rw [hp48] at hpV
    have htol1 : (Int64.ofInt tol48I).toInt ≤ 2305843009213693952 := by
      have htol_lo : 1 ≤ tol48I := le_max_left _ _
      have htol_hi : tol48I ≤ 2305843009213693952 := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hc48).2
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_ofInt (by omega) (by omega)]
      exact htol_hi
    cases hu1 : NativeKernel.VoronoiK2.Iv48Core.solveFaceUpper48 p48 (Int64.ofInt tol48I) 52 16384 with
    | some b48 =>
      rw [hu1] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      rw [← nk48_val_eq_mul65536_S b48]
      exact solveFaceUpper48_sound hpV htol1 hu1 hdom
    | none =>
      rw [hu1] at h; dsimp only at h
      cases hu2 : NativeKernel.VoronoiK2.Iv48Core.solveFaceUpper48 p48 (Int64.ofInt tol48I) 60 65536 with
      | some b48 =>
        rw [hu2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        rw [← nk48_val_eq_mul65536_S b48]
        exact solveFaceUpper48_sound hpV htol1 hu2 hdom
      | none =>
        rw [hu2] at h; dsimp only at h
        cases hb3 : NativeKernel.VoronoiK2.Iv48Core.solveFaceBisect48 p48 (Int64.ofInt tol48I) with
        | some b48 =>
          rw [hb3] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          rw [← nk48_val_eq_mul65536_S b48]
          exact solveFaceBisect48_sound hpV htol1 hb3 hdom
        | none =>
          rw [hb3] at h; exact hfallback h
  · rw [ite_eq_right hc48] at h; exact hfallback h

/-- Direct `Oracles.OracleAdapter.K2FaceCert` adapter from `evalFaceUpperOnline`. -/
theorem evalFaceUpperOnline_toK2FaceCert {sp : FaceSpec} {tolRaw v : Int} {fb : Bool}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (h : NativeKernel.VoronoiK2.evalFaceUpperOnline (toNKFaceSpec sp) tolRaw = some (v, fb)) :
    K2FaceCert sp v :=
  ⟨hord, fun hdom => evalFaceUpperOnline_sound (toNKFaceSpec sp) tolRaw v fb h hdom⟩

/-- Direct `Oracles.OracleAdapter.K2FaceCert` adapter from `autoCheckFaceBudget`. -/
theorem autoCheckFaceBudget_toK2FaceCert {sp : FaceSpec} {boundRaw : Int}
    {maxDepth maxBoxes : Nat}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (h : NativeKernel.VoronoiK2.autoCheckFaceBudget (toNKFaceSpec sp) boundRaw maxDepth maxBoxes = true) :
    K2FaceCert sp boundRaw :=
  ⟨hord, fun hdom => native_autoCheckFaceBudget_sound sp h hdom⟩

end DiskCovering.N30.Lower.Residual.Oracles.FastFaceSoundness
