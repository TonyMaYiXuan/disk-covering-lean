module

public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Oracles.FastSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
import Mathlib.Tactic

@[expose] public section

/-!
Direct kernel-checked soundness of the remaining top-level `Iv48` and online
upper-bound `VoronoiK2` driver functions in `DiskCovering.N30.Lower.NativeKernel`,
built directly on top of `DiskCovering.N30.Lower.Residual.Oracles.FastSoundness` with
zero mirrored kernel code.

All arithmetic is exact (`Nat`, `Int`, `Int64`, `UInt64`, `ℚ`, `Bool`) with zero
floating-point values, unproven placeholders, custom axioms, unsafe code, or
`native_decide`.
-/

namespace DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness

open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.CoordinateMVT
  (Box1 Box2 Box3 sinHalfSq)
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
open DiskCovering.N30.Lower.Residual.Interface (Q0)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (AtScaleU30 IsSymmetricFaceSpec)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (PadParams)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (CertifiedK2Oracle)

/-! ## Section 1: Direct Structural Transport (`NativeKernel.VoronoiK2` ↔ `Oracles.FastSoundness`) -/

/-! ### 1.1 Exact Spec & Interval Bijections -/

/-- Exact bijection from `NativeKernel.VoronoiK2.FixedIv` to `FixedInterval.FixedIv`. -/
@[inline] def trFIv (a : NativeKernel.VoronoiK2.FixedIv) : FixedIv := ⟨a.lo, a.hi⟩

/-- Exact bijection from `FixedInterval.FixedIv` to `NativeKernel.VoronoiK2.FixedIv`. -/
@[inline] def ofFIv (a : FixedIv) : NativeKernel.VoronoiK2.FixedIv := ⟨a.lo, a.hi⟩

/-- Exact bijection from `NativeKernel.VoronoiK2.Box1` to `CoordinateMVT.Box1`. -/
@[inline] def trBox1 (b : NativeKernel.VoronoiK2.Box1) : Box1 := ⟨trFIv b.x⟩

/-- Exact bijection from `NativeKernel.VoronoiK2.Box2` to `CoordinateMVT.Box2`. -/
@[inline] def trBox2 (b : NativeKernel.VoronoiK2.Box2) : Box2 := ⟨trFIv b.x, trFIv b.y⟩

/-- Exact bijection from `NativeKernel.VoronoiK2.Box3` to `CoordinateMVT.Box3`. -/
@[inline] def trBox3 (b : NativeKernel.VoronoiK2.Box3) : Box3 := ⟨trFIv b.x, trFIv b.y, trFIv b.z⟩

/-- Exact bijection from formal `FaceSpec` to `NativeKernel.VoronoiK2.FaceSpec`. -/
@[inline] def toNKFaceSpec (sp : FaceSpec) : NativeKernel.VoronoiK2.FaceSpec :=
  { p0 := sp.p0, p1 := sp.p1, p2 := sp.p2
    l0 := sp.l0, l1 := sp.l1, l2 := sp.l2
    m0 := sp.m0, m1 := sp.m1, m2 := sp.m2
    ordered := sp.ordered }

/-- Exact bijection from `NativeKernel.VoronoiK2.FaceSpec` to formal `FaceSpec`. -/
@[inline] def ofNKFaceSpec (sp : NativeKernel.VoronoiK2.FaceSpec) : FaceSpec :=
  { p0 := sp.p0, p1 := sp.p1, p2 := sp.p2
    l0 := sp.l0, l1 := sp.l1, l2 := sp.l2
    m0 := sp.m0, m1 := sp.m1, m2 := sp.m2
    ordered := sp.ordered }

/-- Exact bijection from formal `BoundarySpec` to `NativeKernel.VoronoiK2.BoundarySpec`. -/
@[inline] def toNKBoundarySpec (sp : BoundarySpec) : NativeKernel.VoronoiK2.BoundarySpec :=
  { qNum := sp.qNum, qDen := sp.qDen
    L := sp.L, pi := sp.pi, pj := sp.pj, lx := sp.lx, le := sp.le
    p1i := sp.p1i, p1j := sp.p1j, p2i := sp.p2i, p2j := sp.p2j
    wi := sp.wi, wj := sp.wj
    enforceLo := sp.enforceLo, cutMult := sp.cutMult, lMaxSq := sp.lMaxSq }

/-- Exact bijection from `NativeKernel.VoronoiK2.BoundarySpec` to formal `BoundarySpec`. -/
@[inline] def ofNKBoundarySpec (sp : NativeKernel.VoronoiK2.BoundarySpec) : BoundarySpec :=
  { qNum := sp.qNum, qDen := sp.qDen
    L := sp.L, pi := sp.pi, pj := sp.pj, lx := sp.lx, le := sp.le
    p1i := sp.p1i, p1j := sp.p1j, p2i := sp.p2i, p2j := sp.p2j
    wi := sp.wi, wj := sp.wj
    enforceLo := sp.enforceLo, cutMult := sp.cutMult, lMaxSq := sp.lMaxSq }

/-- Exact bijection from formal `PadSpec` to `NativeKernel.VoronoiK2.PadSpec`. -/
@[inline] def toNKPadSpec (sp : PadSpec) : NativeKernel.VoronoiK2.PadSpec :=
  { pP := sp.pP, pA := sp.pA, pD := sp.pD
    lxAD := sp.lxAD, leAD := sp.leAD
    lxD := sp.lxD, leD := sp.leD
    lxA := sp.lxA, leA := sp.leA
    ccw := sp.ccw }

/-- Exact bijection from `NativeKernel.VoronoiK2.PadSpec` to formal `PadSpec`. -/
@[inline] def ofNKPadSpec (sp : NativeKernel.VoronoiK2.PadSpec) : PadSpec :=
  { pP := sp.pP, pA := sp.pA, pD := sp.pD
    lxAD := sp.lxAD, leAD := sp.leAD
    lxD := sp.lxD, leD := sp.leD
    lxA := sp.lxA, leA := sp.leA
    ccw := sp.ccw }

/-- Exact bijection from `NativeKernel.VoronoiK2.Iv48Core.Iv48` to `Oracles.FastSoundness.Iv48Core.Iv48`. -/
@[inline] def trIv48 (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 := ⟨a.lo, a.hi⟩

/-- Exact bijection from `Oracles.FastSoundness.Iv48Core.Iv48` to `NativeKernel.VoronoiK2.Iv48Core.Iv48`. -/
@[inline] def ofIv48 (a : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48 := ⟨a.lo, a.hi⟩

/-- Exact bijection on `Box2_48`. -/
@[inline] def trBox2_48 (b : NativeKernel.VoronoiK2.Iv48Core.Box2_48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Box2_48 := ⟨trIv48 b.x, trIv48 b.y⟩

/-- Exact bijection on `Box3_48`. -/
@[inline] def trBox3_48 (b : NativeKernel.VoronoiK2.Iv48Core.Box3_48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Box3_48 := ⟨trIv48 b.x, trIv48 b.y, trIv48 b.z⟩

/-- Exact bijection on `QuadCoeff48`. -/
@[inline] def trQC48 (q : NativeKernel.VoronoiK2.Iv48Core.QuadCoeff48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.QuadCoeff48 :=
  ⟨trIv48 q.a, trIv48 q.b, q.hasComp, trIv48 q.shift, trIv48 q.vert⟩

@[simp] theorem trFIv_ofFIv (a : FixedIv) : trFIv (ofFIv a) = a := rfl
@[simp] theorem ofFIv_trFIv (a : NativeKernel.VoronoiK2.FixedIv) : ofFIv (trFIv a) = a := rfl
@[simp] theorem trIv48_ofIv48 (a : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48) : trIv48 (ofIv48 a) = a := rfl
@[simp] theorem ofIv48_trIv48 (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) : ofIv48 (trIv48 a) = a := rfl
@[simp] theorem ofNKFaceSpec_toNKFaceSpec (sp : FaceSpec) : ofNKFaceSpec (toNKFaceSpec sp) = sp := rfl
@[simp] theorem toNKFaceSpec_ofNKFaceSpec (sp : NativeKernel.VoronoiK2.FaceSpec) :
    toNKFaceSpec (ofNKFaceSpec sp) = sp := rfl
@[simp] theorem ofNKBoundarySpec_toNKBoundarySpec (sp : BoundarySpec) :
    ofNKBoundarySpec (toNKBoundarySpec sp) = sp := rfl
@[simp] theorem toNKBoundarySpec_ofNKBoundarySpec (sp : NativeKernel.VoronoiK2.BoundarySpec) :
    toNKBoundarySpec (ofNKBoundarySpec sp) = sp := rfl
@[simp] theorem ofNKPadSpec_toNKPadSpec (sp : PadSpec) : ofNKPadSpec (toNKPadSpec sp) = sp := rfl
@[simp] theorem toNKPadSpec_ofNKPadSpec (sp : NativeKernel.VoronoiK2.PadSpec) :
    toNKPadSpec (ofNKPadSpec sp) = sp := rfl

private theorem array_map_emptyWithCapacity {α β : Type} (f : α → β) (n : Nat) :
    (Array.emptyWithCapacity n).map f = Array.emptyWithCapacity n := by
  simp [Array.emptyWithCapacity]

/-! ### 1.2 Exact `S64` Primitive Equivalence Lemmas -/

private theorem nk_S_eq : NativeKernel.VoronoiK2.S = S := rfl
private theorem nk_S2_eq : NativeKernel.VoronoiK2.S2 = S2 := rfl
private theorem nk_piLo_eq : NativeKernel.VoronoiK2.piLo = piLo := rfl
private theorem nk_piHi_eq : NativeKernel.VoronoiK2.piHi = piHi := rfl
private theorem nk_halfPiLo_eq : NativeKernel.VoronoiK2.halfPiLo = halfPiLo := rfl
private theorem nk_halfPiHi_eq : NativeKernel.VoronoiK2.halfPiHi = halfPiHi := rfl
private theorem nk_fdivPos_eq : NativeKernel.VoronoiK2.fdivPos = fdivPos := rfl
private theorem nk_cdivPos_eq : NativeKernel.VoronoiK2.cdivPos = cdivPos := rfl
private theorem nk_fdivS_eq : NativeKernel.VoronoiK2.fdivS = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fdivS := rfl
private theorem nk_cdivS_eq : NativeKernel.VoronoiK2.cdivS = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cdivS := rfl
private theorem nk_sqrtHiAux_eq : NativeKernel.VoronoiK2.FixedIv.sqrtHiAux = FixedIv.sqrtHiAux := rfl
private theorem nk_trigStep_eq : NativeKernel.VoronoiK2.FixedIv.trigStep = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigStep := rfl

@[simp] private theorem trFIv_zero : trFIv NativeKernel.VoronoiK2.FixedIv.zero = FixedIv.zero := rfl
@[simp] private theorem trFIv_one : trFIv NativeKernel.VoronoiK2.FixedIv.one = FixedIv.one := rfl
@[simp] private theorem trFIv_pi : trFIv NativeKernel.VoronoiK2.FixedIv.pi = FixedIv.pi := rfl
@[simp] private theorem trFIv_halfPi : trFIv NativeKernel.VoronoiK2.FixedIv.halfPi = FixedIv.halfPi := rfl
@[simp] private theorem trFIv_twoPi : trFIv NativeKernel.VoronoiK2.FixedIv.twoPi = FixedIv.twoPi := rfl
@[simp] private theorem trFIv_point (r : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.point r) = FixedIv.point r := rfl
@[simp] private theorem trFIv_ofInt (k : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.ofInt k) = FixedIv.ofInt k := rfl
@[simp] private theorem trFIv_ofFrac (n d : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.ofFrac n d) = FixedIv.ofFrac n d := by
  unfold NativeKernel.VoronoiK2.FixedIv.ofFrac FixedIv.ofFrac
  simp only [apply_ite trFIv]; rfl
@[simp] private theorem trFIv_ofRat (q : Rat) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.ofRat q) = FixedIv.ofRat q :=
  trFIv_ofFrac q.num (Int.ofNat q.den)
@[simp] private theorem trFIv_mulRatPi (q : Rat) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.mulRatPi q) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi q := by
  unfold NativeKernel.VoronoiK2.FixedIv.mulRatPi DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi
  simp only [apply_ite trFIv]; rfl
@[simp] private theorem trFIv_add (a b : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.add a b) = FixedIv.add (trFIv a) (trFIv b) := rfl
@[simp] private theorem trFIv_neg (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.neg a) = FixedIv.neg (trFIv a) := rfl
@[simp] private theorem trFIv_sub (a b : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sub a b) = FixedIv.sub (trFIv a) (trFIv b) := rfl
@[simp] private theorem trFIv_scaleInt (k : Int) (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.scaleInt k a) = FixedIv.scaleInt k (trFIv a) := by
  unfold NativeKernel.VoronoiK2.FixedIv.scaleInt FixedIv.scaleInt
  simp only [apply_ite trFIv]; rfl
@[simp] private theorem trFIv_divPosInt (a : NativeKernel.VoronoiK2.FixedIv) (d : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.divPosInt a d) = FixedIv.divPosInt (trFIv a) d := rfl
@[simp] private theorem trFIv_mul (a b : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.mul a b) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv a) (trFIv b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.FixedIv.mul DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast
  simp only [apply_ite trFIv]; rfl
@[simp] private theorem trFIv_sq (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sq a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (trFIv a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.FixedIv.sq DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast
  simp only [apply_ite trFIv]; rfl
@[simp] private theorem trFIv_absMax (a : NativeKernel.VoronoiK2.FixedIv) :
    NativeKernel.VoronoiK2.FixedIv.absMax a = FixedIv.absMax (trFIv a) := rfl
@[simp] private theorem trFIv_hull (a b : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.hull a b) = FixedIv.hull (trFIv a) (trFIv b) := rfl
@[simp] private theorem trFIv_inter (a b : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.inter a b) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast (trFIv a) (trFIv b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.FixedIv.inter DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.interFast
  simp only [apply_ite trFIv]; rfl
@[simp] private theorem trFIv_clampNonneg (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.clampNonneg a) = FixedIv.clampNonneg (trFIv a) := rfl
@[simp] private theorem trFIv_clampUnit (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.clampUnit a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.clampUnitFast (trFIv a) := rfl
@[simp] private theorem trFIv_clamp (a : NativeKernel.VoronoiK2.FixedIv) (lo hi : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.clamp a lo hi) = FixedIv.clamp (trFIv a) lo hi := rfl
@[simp] private theorem trFIv_midpoint (a : NativeKernel.VoronoiK2.FixedIv) :
    NativeKernel.VoronoiK2.FixedIv.midpoint a = FixedIv.midpoint (trFIv a) := rfl
@[simp] private theorem trFIv_halfWidth (a : NativeKernel.VoronoiK2.FixedIv) :
    NativeKernel.VoronoiK2.FixedIv.halfWidth a = FixedIv.halfWidth (trFIv a) := rfl
@[simp] private theorem trFIv_split (a : NativeKernel.VoronoiK2.FixedIv) :
    let p := NativeKernel.VoronoiK2.FixedIv.split a
    let q := FixedIv.split (trFIv a)
    trFIv p.1 = q.1 ∧ trFIv p.2 = q.2 := ⟨rfl, rfl⟩

private theorem mulFast_eq_mul_of_ordered {a b : FixedIv}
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

private theorem sqFast_eq_sq_of_ordered {a : FixedIv} (ha : a.lo ≤ a.hi) :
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

@[simp] private theorem trFIv_inv (a : NativeKernel.VoronoiK2.FixedIv) :
    Option.map trFIv (NativeKernel.VoronoiK2.FixedIv.inv a) = FixedIv.inv (trFIv a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.FixedIv.inv FixedIv.inv
  simp only [apply_ite (Option.map trFIv)]; rfl

private theorem inv_ordered {a r : FixedIv} (h : FixedIv.inv a = some r) : r.lo ≤ r.hi := by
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

private theorem trFIv_div_of_ordered {a b : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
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

private theorem nat_shiftLeft64_eq_mul_S (n : Nat) : n <<< 64 = n * S.toNat := by
  have hS : S.toNat = 2 ^ 64 := by decide
  rw [Nat.shiftLeft_eq, hS]

@[simp] private theorem trFIv_sqrt (a : NativeKernel.VoronoiK2.FixedIv) :
    Option.map trFIv (NativeKernel.VoronoiK2.FixedIv.sqrt a) = FixedIv.sqrt (trFIv a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.FixedIv.sqrt FixedIv.sqrt
  dsimp only [trFIv]
  rw [nk_sqrtHiAux_eq, nat_shiftLeft64_eq_mul_S, nat_shiftLeft64_eq_mul_S]
  simp only [apply_ite (Option.map trFIv)]; rfl

private theorem ordered_mul {a b : FixedIv} (_ha : a.lo ≤ a.hi) (_hb : b.lo ≤ b.hi) :
    (FixedIv.mul a b).lo ≤ (FixedIv.mul a b).hi := by
  unfold FixedIv.mul
  have hmn : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤
      max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hf := FixedIv.fdivPos_mul_le (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) S FixedIv.S_pos
  have hc := FixedIv.le_cdivPos_mul (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) S FixedIv.S_pos
  nlinarith [FixedIv.S_pos]

private theorem ordered_divPosInt {a : FixedIv} {d : Int} (ha : a.lo ≤ a.hi) (hd : 0 < d) :
    (FixedIv.divPosInt a d).lo ≤ (FixedIv.divPosInt a d).hi := by
  unfold FixedIv.divPosInt
  have hf := FixedIv.fdivPos_mul_le a.lo d hd
  have hc := FixedIv.le_cdivPos_mul a.hi d hd
  nlinarith

private theorem ordered_sq_point (r : Int) :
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

private theorem trFIv_sinHornerAux (x2 : NativeKernel.VoronoiK2.FixedIv) (hx2 : x2.lo ≤ x2.hi) :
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

private theorem trFIv_cosHornerAux (x2 : NativeKernel.VoronoiK2.FixedIv) (hx2 : x2.lo ≤ x2.hi) :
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

private theorem trFIv_lo_eq {a : NativeKernel.VoronoiK2.FixedIv} {b : FixedIv}
    (h : trFIv a = b) : a.lo = b.lo := congrArg FixedIv.lo h

private theorem trFIv_hi_eq {a : NativeKernel.VoronoiK2.FixedIv} {b : FixedIv}
    (h : trFIv a = b) : a.hi = b.hi := congrArg FixedIv.hi h

private theorem ite_btrue {α : Sort*} (a b : α) : (if (true = true) then a else b) = a := rfl
private theorem ite_bfalse {α : Sort*} (a b : α) : (if (false = true) then a else b) = b := rfl

private theorem array_map_getElem {α β : Type} (f : α → β) {a : Array α} {b : Array β}
    (h : a.map f = b) {k : Nat} (hk : k < a.size) (hk' : k < b.size) :
    f (a[k]'hk) = b[k]'hk' := by
  subst h; simp

@[simp] private theorem trFIv_sinPtRaw (r : Int) :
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

@[simp] private theorem trFIv_cosPtRaw (r : Int) :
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

private theorem trFIv_buildTrigTabAux :
    ∀ (rem k : Nat) (acc : Array (NativeKernel.VoronoiK2.FixedIv × NativeKernel.VoronoiK2.FixedIv)),
      (NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux rem k acc).map (fun p => (trFIv p.1, trFIv p.2)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.buildTrigTabAux rem k (acc.map (fun p => (trFIv p.1, trFIv p.2)))
  | 0, _, _ => rfl
  | rem + 1, k, acc => by
    unfold NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.buildTrigTabAux
    rw [trFIv_buildTrigTabAux rem (k + 1), Array.map_push, trFIv_sinPtRaw, trFIv_cosPtRaw, nk_trigStep_eq]

private theorem trFIv_buildTrigTabAux_empty (n : Nat) :
    (NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux n 0 (Array.emptyWithCapacity n)).map
      (fun p => (trFIv p.1, trFIv p.2)) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.buildTrigTabAux n 0 (Array.emptyWithCapacity n) := by
  rw [trFIv_buildTrigTabAux, array_map_emptyWithCapacity]

private theorem trFIv_trigTab :
    NativeKernel.VoronoiK2.FixedIv.trigTab.map (fun p => (trFIv p.1, trFIv p.2)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigTab := by
  rw [NativeKernel.VoronoiK2.FixedIv.trigTab.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigTab.eq_def]
  generalize (514 : Nat) = N
  exact trFIv_buildTrigTabAux_empty N

private def nkSinCosPtFastPosT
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

private def fkSinCosPtFastPosT (t2 : Array (FixedIv × FixedIv)) (r : Int) : FixedIv × FixedIv :=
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

private theorem nkSinCosPtFastPos_eq_T (r : Int) :
    NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos r =
      nkSinCosPtFastPosT NativeKernel.VoronoiK2.FixedIv.trigTab r := by
  rw [NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos.eq_def, nkSinCosPtFastPosT.eq_def]

private theorem fkSinCosPtFastPos_eq_T (r : Int) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFastPos r = fkSinCosPtFastPosT DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.trigTab r := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFastPos.eq_def, fkSinCosPtFastPosT.eq_def]

private theorem trFIv_sinCosPtFastPosT (r : Int)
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

private theorem trFIv_sinCosPtFastPos (r : Int) :
    (trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos r).1,
     trFIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos r).2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFastPos r := by
  rw [nkSinCosPtFastPos_eq_T, fkSinCosPtFastPos_eq_T]
  exact trFIv_sinCosPtFastPosT r _ _ trFIv_trigTab

private theorem pair_eq_fst {α β : Type*} {a : α} {b : β} {p : α × β} (h : (a, b) = p) : a = p.1 := by
  cases p; exact (Prod.mk.inj h).1

private theorem pair_eq_snd {α β : Type*} {a : α} {b : β} {p : α × β} (h : (a, b) = p) : b = p.2 := by
  cases p; exact (Prod.mk.inj h).2

@[simp] private theorem trFIv_sinCosPtFast (r : Int) :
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

private theorem trFIv_lo (a : NativeKernel.VoronoiK2.FixedIv) : (trFIv a).lo = a.lo := rfl
private theorem trFIv_hi (a : NativeKernel.VoronoiK2.FixedIv) : (trFIv a).hi = a.hi := rfl

@[simp] private theorem trFIv_sinCosIvFast (a : NativeKernel.VoronoiK2.FixedIv) :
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

@[simp] private theorem trFIv_sin (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sin a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast (trFIv a) := by
  rw [NativeKernel.VoronoiK2.FixedIv.sin.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast.eq_def]
  exact pair_eq_fst (trFIv_sinCosIvFast a)

@[simp] private theorem trFIv_cos (a : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.cos a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cosFast (trFIv a) := by
  rw [NativeKernel.VoronoiK2.FixedIv.cos.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.cosFast.eq_def]
  exact pair_eq_snd (trFIv_sinCosIvFast a)

/-! ### 1.3 Direct Soundness of `NativeKernel.VoronoiK2.checkEq8Interval` -/

private theorem nk_autoCheck1_eq (f1 : NativeKernel.VoronoiK2.Box1 → Bool) (f2 : Box1 → Bool)
    (hf : ∀ b : NativeKernel.VoronoiK2.Box1, f1 b = f2 (trBox1 b)) :
    ∀ (depth : Nat) (b : NativeKernel.VoronoiK2.Box1),
      NativeKernel.VoronoiK2.autoCheck1 f1 depth b =
        DiskCovering.N30.Lower.Exact.CoordinateMVT.autoCheck1 f2 depth (trBox1 b)
  | 0, b => by
    unfold NativeKernel.VoronoiK2.autoCheck1 DiskCovering.N30.Lower.Exact.CoordinateMVT.autoCheck1
    exact hf b
  | depth + 1, b => by
    unfold NativeKernel.VoronoiK2.autoCheck1 DiskCovering.N30.Lower.Exact.CoordinateMVT.autoCheck1
    rw [hf b]
    cases f2 (trBox1 b)
    · dsimp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := nk_autoCheck1_eq f1 f2 hf depth (NativeKernel.VoronoiK2.Box1.split b).1
      have h2 := nk_autoCheck1_eq f1 f2 hf depth (NativeKernel.VoronoiK2.Box1.split b).2
      change (NativeKernel.VoronoiK2.autoCheck1 f1 depth (NativeKernel.VoronoiK2.Box1.split b).1 &&
              NativeKernel.VoronoiK2.autoCheck1 f1 depth (NativeKernel.VoronoiK2.Box1.split b).2) =
             (DiskCovering.N30.Lower.Exact.CoordinateMVT.autoCheck1 f2 depth (DiskCovering.N30.Lower.Exact.CoordinateMVT.Box1.split (trBox1 b)).1 &&
              DiskCovering.N30.Lower.Exact.CoordinateMVT.autoCheck1 f2 depth (DiskCovering.N30.Lower.Exact.CoordinateMVT.Box1.split (trBox1 b)).2)
      rw [h1, h2]; rfl
    · rfl

private theorem nk_checkEq8Slice_eq (aIv b0Iv cIv : NativeKernel.VoronoiK2.FixedIv)
    (seg : NativeKernel.VoronoiK2.Box1) :
    NativeKernel.VoronoiK2.checkEq8Slice aIv b0Iv cIv seg =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.checkEq8SliceFast (trFIv aIv) (trFIv b0Iv) (trFIv cIv) (trBox1 seg) := by
  rw [NativeKernel.VoronoiK2.checkEq8Slice.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.checkEq8SliceFast.eq_def]
  have hbx : (trBox1 seg).x = trFIv seg.x := rfl
  have hlo : (trFIv seg.x).lo = seg.x.lo := rfl
  have hhi : (trFIv seg.x).hi = seg.x.hi := rfl
  have hchi : (trFIv cIv).hi = cIv.hi := rfl
  have hmid : FixedIv.midpoint (trFIv seg.x) = NativeKernel.VoronoiK2.FixedIv.midpoint seg.x := rfl
  have hhw : FixedIv.halfWidth (trFIv seg.x) = NativeKernel.VoronoiK2.FixedIv.halfWidth seg.x := rfl
  rw [hbx, hlo, hhi, hchi, hmid, hhw]
  by_cases h1 : seg.x.hi < seg.x.lo
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have hs2 : (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin
        (NativeKernel.VoronoiK2.FixedIv.divPosInt seg.x 2))).lo =
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast (FixedIv.divPosInt (trFIv seg.x) 2))).lo := by
      have h := trFIv_sq (NativeKernel.VoronoiK2.FixedIv.sin
        (NativeKernel.VoronoiK2.FixedIv.divPosInt seg.x 2))
      rw [trFIv_sin, trFIv_divPosInt] at h
      exact congrArg FixedIv.lo h
    rw [hs2]
    by_cases h2 : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast (FixedIv.divPosInt (trFIv seg.x) 2))).lo < cIv.hi
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      set xm : Int := NativeKernel.VoronoiK2.FixedIv.midpoint seg.x
      set hw : Int := NativeKernel.VoronoiK2.FixedIv.halfWidth seg.x
      have hsc := trFIv_sinCosPtFast xm
      rcases hpm1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast xm with ⟨sm1, cm1⟩
      rcases hpm2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast xm with ⟨sm2, cm2⟩
      rw [hpm1, hpm2] at hsc
      dsimp only at hsc ⊢
      have hsm : trFIv sm1 = sm2 := (Prod.mk.inj hsc).1
      have hcm : trFIv cm1 = cm2 := (Prod.mk.inj hsc).2
      have hl0 : trFIv (NativeKernel.VoronoiK2.FixedIv.add
          (NativeKernel.VoronoiK2.FixedIv.mul aIv (NativeKernel.VoronoiK2.FixedIv.point seg.x.lo)) b0Iv) =
          FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv aIv) (FixedIv.point seg.x.lo)) (trFIv b0Iv) := by
        simp only [trFIv_add, trFIv_mul, trFIv_point]
      have hl1 : trFIv (NativeKernel.VoronoiK2.FixedIv.add
          (NativeKernel.VoronoiK2.FixedIv.mul aIv (NativeKernel.VoronoiK2.FixedIv.point seg.x.hi)) b0Iv) =
          FixedIv.add (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv aIv) (FixedIv.point seg.x.hi)) (trFIv b0Iv) := by
        simp only [trFIv_add, trFIv_mul, trFIv_point]
      have hr0 : trFIv (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.add
            (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.sub
              NativeKernel.VoronoiK2.FixedIv.one cm1) 2)
            (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.divPosInt sm1 2)
              (NativeKernel.VoronoiK2.FixedIv.point (seg.x.lo - xm))))
            (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.sq
              (NativeKernel.VoronoiK2.FixedIv.point hw)) 4)) =
          FixedIv.sub (FixedIv.add
            (FixedIv.divPosInt (FixedIv.sub FixedIv.one cm2) 2)
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.divPosInt sm2 2)
              (FixedIv.point (seg.x.lo - xm))))
            (FixedIv.divPosInt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.point hw)) 4) := by
        simp only [trFIv_sub, trFIv_add, trFIv_divPosInt, trFIv_one, trFIv_mul, trFIv_sq, trFIv_point,
          hsm, hcm]
      have hr1 : trFIv (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.add
            (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.sub
              NativeKernel.VoronoiK2.FixedIv.one cm1) 2)
            (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.divPosInt sm1 2)
              (NativeKernel.VoronoiK2.FixedIv.point (seg.x.hi - xm))))
            (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.sq
              (NativeKernel.VoronoiK2.FixedIv.point hw)) 4)) =
          FixedIv.sub (FixedIv.add
            (FixedIv.divPosInt (FixedIv.sub FixedIv.one cm2) 2)
            (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.divPosInt sm2 2)
              (FixedIv.point (seg.x.hi - xm))))
            (FixedIv.divPosInt (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.point hw)) 4) := by
        simp only [trFIv_sub, trFIv_add, trFIv_divPosInt, trFIv_one, trFIv_mul, trFIv_sq, trFIv_point,
          hsm, hcm]
      rw [trFIv_hi_eq hl0, trFIv_hi_eq hl1, trFIv_lo_eq hr0, trFIv_lo_eq hr1]

/-- **Top-level Export**: Direct kernel soundness of `NativeKernel.VoronoiK2.checkEq8Interval`. -/
theorem native_checkEq8_sound {aIv b0Iv cIv : NativeKernel.VoronoiK2.FixedIv} {A B0 c : ℝ}
    (hA : (trFIv aIv).Contains A) (hB0 : (trFIv b0Iv).Contains B0) (hc : (trFIv cIv).Contains c)
    {depth : Nat} {seg : NativeKernel.VoronoiK2.Box1}
    (h : NativeKernel.VoronoiK2.checkEq8Interval aIv b0Iv cIv depth seg = true)
    {d : ℝ} (hd : (trBox1 seg).Contains d) :
    A * d + B0 ≤ sinHalfSq d ∧ c ≤ sinHalfSq d := by
  have hEq : NativeKernel.VoronoiK2.checkEq8Interval aIv b0Iv cIv depth seg =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.checkEq8IntervalFast (trFIv aIv) (trFIv b0Iv) (trFIv cIv) depth (trBox1 seg) :=
    nk_autoCheck1_eq _ _ (nk_checkEq8Slice_eq aIv b0Iv cIv) depth seg
  rw [hEq] at h
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.fastCheckEq8_sound hA hB0 hc h hd

/-! ### 1.4 Exact `Iv48Core` Primitive Equivalence Lemmas & `sum4Le48` / `checkedSum4` -/

private theorem nk48_S48_eq : NativeKernel.VoronoiK2.Iv48Core.S48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48 := rfl
private theorem nk48_S48U_eq : NativeKernel.VoronoiK2.Iv48Core.S48U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48U := rfl
private theorem nk48_LIM48_eq : NativeKernel.VoronoiK2.Iv48Core.LIM48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48 := rfl
private theorem nk48_LIM48U_eq : NativeKernel.VoronoiK2.Iv48Core.LIM48U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U := rfl
private theorem nk48_NEG_LIM48_eq :
    NativeKernel.VoronoiK2.Iv48Core.NEG_LIM48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48 := rfl
private theorem nk48_piLo48_eq :
    NativeKernel.VoronoiK2.Iv48Core.piLo48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piLo48 := rfl
private theorem nk48_piHi48_eq :
    NativeKernel.VoronoiK2.Iv48Core.piHi48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.piHi48 := rfl
private theorem nk48_halfPiLo48_eq :
    NativeKernel.VoronoiK2.Iv48Core.halfPiLo48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiLo48 := rfl
private theorem nk48_halfPiHi48_eq :
    NativeKernel.VoronoiK2.Iv48Core.halfPiHi48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.halfPiHi48 := rfl
private theorem nk48_OVERFLOW48_eq :
    NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 := rfl
private theorem nk48_mul128U_eq :
    NativeKernel.VoronoiK2.Iv48Core.mul128U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U := rfl
private theorem nk48_le128U_eq :
    NativeKernel.VoronoiK2.Iv48Core.le128U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.le128U := rfl
private theorem nk48_lt128U_eq :
    NativeKernel.VoronoiK2.Iv48Core.lt128U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.lt128U := rfl
private theorem nk48_sub128U_eq :
    NativeKernel.VoronoiK2.Iv48Core.sub128U = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.sub128U := rfl
private theorem nk48_shr128ToU64_eq :
    NativeKernel.VoronoiK2.Iv48Core.shr128ToU64 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.shr128ToU64 := rfl
private theorem nk48_bitLen64_eq :
    NativeKernel.VoronoiK2.Iv48Core.bitLen64 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.bitLen64 := rfl
private theorem nk48_fdivPos64_eq :
    NativeKernel.VoronoiK2.Iv48Core.fdivPos64 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.fdivPos64 := rfl
private theorem nk48_cdivPos64_eq :
    NativeKernel.VoronoiK2.Iv48Core.cdivPos64 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.cdivPos64 := rfl
private theorem nk48_absU64_eq :
    NativeKernel.VoronoiK2.Iv48Core.absU64 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 := rfl
private theorem nk48_mul48Floor_eq :
    NativeKernel.VoronoiK2.Iv48Core.mul48Floor = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor := rfl
private theorem nk48_mul48Ceil_eq :
    NativeKernel.VoronoiK2.Iv48Core.mul48Ceil = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil := rfl
private theorem nk48_trigStep48_eq :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.trigStep48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigStep48 := rfl
private theorem nk48_leProd128_eq :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.leProd128 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.leProd128 := rfl

private theorem trIv48_lo_eq {a : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {b : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48} (h : trIv48 a = b) : a.lo = b.lo :=
  congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.lo h

private theorem trIv48_hi_eq {a : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    {b : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48} (h : trIv48 a = b) : a.hi = b.hi :=
  congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hi h

@[simp] private theorem trIv48_bad :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.bad = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.bad := rfl
@[simp] private theorem trIv48_zero :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.zero = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.zero := rfl
@[simp] private theorem trIv48_one :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.one = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.one := rfl
@[simp] private theorem trIv48_pi :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.pi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.pi := rfl
@[simp] private theorem trIv48_halfPi :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.halfPi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.halfPi := rfl
@[simp] private theorem trIv48_unit01 :
    trIv48 NativeKernel.VoronoiK2.Iv48Core.Iv48.unit01 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.unit01 := rfl
@[simp] private theorem trIv48_isValid (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.isValid a = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid (trIv48 a) := rfl
@[simp] private theorem trIv48_mkChecked (lo hi : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked lo hi) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked lo hi := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mkChecked DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked
  simp only [apply_ite trIv48]; rfl
@[simp] private theorem trIv48_point (r : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.point r) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.point r := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.point DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.point
  simp only [apply_ite trIv48]; rfl
@[simp] private theorem trIv48_ofFixedIv (a : NativeKernel.VoronoiK2.FixedIv) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv (trFIv a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv
  simp only [apply_ite trIv48]; rfl
@[simp] private theorem trIv48_add (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.add a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add (trIv48 a) (trIv48 b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.add DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] private theorem trIv48_neg (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.neg (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.neg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.neg
  simp only [apply_ite trIv48]; rfl
@[simp] private theorem trIv48_sub (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sub (trIv48 a) (trIv48 b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sub DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sub
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] private theorem trIv48_scale2 (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2 (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] private theorem trIv48_scaleNeg2 (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleNeg2 a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scaleNeg2 (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleNeg2 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scaleNeg2
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] private theorem trIv48_scale4 (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale4 (trIv48 a) := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale4
  simp only [trIv48_scale2]
@[simp] private theorem trIv48_divPosU64 (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) (d : UInt64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.divPosU64 a d) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.divPosU64 (trIv48 a) d := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.divPosU64 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.divPosU64
  simp only [apply_ite trIv48]; rfl
@[simp] private theorem trIv48_half (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.half a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.half (trIv48 a) := trIv48_divPosU64 a 2
@[simp] private theorem trIv48_quarter (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.quarter a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quarter (trIv48 a) := trIv48_divPosU64 a 4
@[simp] private theorem trIv48_scaleInt (k : Int64) (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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
@[simp] private theorem trIv48_mul (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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
@[simp] private theorem trIv48_sq (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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
@[simp] private theorem trIv48_absMaxU (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.absMaxU a =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.absMaxU (trIv48 a) := rfl
@[simp] private theorem trIv48_hull (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.hull a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hull (trIv48 a) (trIv48 b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.hull DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hull
  simp only [apply_ite trIv48]; rfl
@[simp] private theorem trIv48_inter (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter a b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inter (trIv48 a) (trIv48 b) := by
  rcases a with ⟨alo, ahi⟩; rcases b with ⟨blo, bhi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inter DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inter
  simp only [apply_ite trIv48]; rfl
@[simp] private theorem trIv48_clamp (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) (lo hi : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp a lo hi) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clamp (trIv48 a) lo hi := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clamp
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] private theorem trIv48_clampNonneg (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clampNonneg (trIv48 a) := by
  rcases a with ⟨alo, ahi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clampNonneg
  simp only [apply_ite trIv48, trIv48_mkChecked]; rfl
@[simp] private theorem trIv48_clampUnit (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampUnit a) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clampUnit (trIv48 a) :=
  trIv48_clamp a (-NativeKernel.VoronoiK2.Iv48Core.S48) NativeKernel.VoronoiK2.Iv48Core.S48
@[simp] private theorem trIv48_midpoint (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.midpoint a =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.midpoint (trIv48 a) := rfl
@[simp] private theorem trIv48_split (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    let p := NativeKernel.VoronoiK2.Iv48Core.Iv48.split a
    let q := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.split (trIv48 a)
    trIv48 p.1 = q.1 ∧ trIv48 p.2 = q.2 := ⟨rfl, rfl⟩

private theorem nk48_isqrt64Loop_eq (n : UInt64) :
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

private theorem nk48_inv48Newton_eq (a s denom : UInt64) :
    ∀ (k : Nat) (q : UInt64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton a s denom k q =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv48Newton a s denom k q
  | 0, _ => rfl
  | k + 1, q => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Newton DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv48Newton
    rw [nk48_mul128U_eq, nk48_lt128U_eq, nk48_sub128U_eq, nk48_shr128ToU64_eq]
    dsimp only
    simp only [nk48_inv48Newton_eq]

private theorem nk48_inv48Adjust_eq (a : UInt64) :
    ∀ (k : Nat) (q : UInt64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Adjust a k q =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv48Adjust a k q
  | 0, _ => rfl
  | k + 1, q => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv48Adjust DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv48Adjust
    rw [nk48_mul128U_eq, nk48_lt128U_eq, nk48_le128U_eq]
    dsimp only
    simp only [nk48_inv48Adjust_eq]

private theorem nk48_invPos48_eq (a : UInt64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.invPos48 a = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 a := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.invPos48 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48
  rw [nk48_bitLen64_eq, nk48_mul128U_eq, nk48_le128U_eq, nk48_LIM48U_eq]
  simp only [nk48_inv48Newton_eq, nk48_inv48Adjust_eq]

@[simp] private theorem trIv48_inv (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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

private theorem trIv48_div_body {x y : NativeKernel.VoronoiK2.Iv48Core.Iv48}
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

private def nkScaleUp48 (x y : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 :=
  if y.absMaxU < ((1 : UInt64) <<< (37 : UInt64)) && x.absMaxU < ((1 : UInt64) <<< (44 : UInt64)) then
    let c : Int64 := 65536
    (⟨x.lo * c, x.hi * c⟩, ⟨y.lo * c, y.hi * c⟩)
  else (x, y)

private def fkScaleUp48 (x y : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 :=
  if y.absMaxU < ((1 : UInt64) <<< (37 : UInt64)) && x.absMaxU < ((1 : UInt64) <<< (44 : UInt64)) then
    let c : Int64 := 65536
    (⟨x.lo * c, x.hi * c⟩, ⟨y.lo * c, y.hi * c⟩)
  else (x, y)

private theorem trIv48_scaleUp_pair (x y : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (nkScaleUp48 x y).1 = (fkScaleUp48 (trIv48 x) (trIv48 y)).1 ∧
    trIv48 (nkScaleUp48 x y).2 = (fkScaleUp48 (trIv48 x) (trIv48 y)).2 := by
  unfold nkScaleUp48 fkScaleUp48
  rw [trIv48_absMaxU y, trIv48_absMaxU x]
  cases hc : ((trIv48 y).absMaxU < ((1 : UInt64) <<< (37 : UInt64)) &&
      (trIv48 x).absMaxU < ((1 : UInt64) <<< (44 : UInt64)))
  · rw [ite_bfalse, ite_bfalse]; exact ⟨rfl, rfl⟩
  · rw [ite_btrue, ite_btrue]; exact ⟨rfl, rfl⟩

private theorem nkDiv_eq_scaleUp (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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

private theorem fkDiv_eq_scaleUp (a b : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48) :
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

@[simp] private theorem trIv48_div (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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

private theorem nk48_sqrt48Newton_eq (x : UInt64 × UInt64) :
    ∀ (k : Nat) (r : UInt64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton x k r =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt48Newton x k r
  | 0, _ => rfl
  | k + 1, r => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Newton DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt48Newton
    rw [nk48_mul128U_eq, nk48_lt128U_eq, nk48_sub128U_eq, nk48_shr128ToU64_eq, nk48_bitLen64_eq]
    dsimp only
    simp only [nk48_sqrt48Newton_eq]

private theorem nk48_sqrt48Adjust_eq (x : UInt64 × UInt64) :
    ∀ (k : Nat) (r : UInt64),
      NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Adjust x k r =
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt48Adjust x k r
  | 0, _ => rfl
  | k + 1, r => by
    unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt48Adjust DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt48Adjust
    rw [nk48_mul128U_eq, nk48_lt128U_eq, nk48_le128U_eq]
    simp only [nk48_sqrt48Adjust_eq]

private theorem nk48_sqrtPos48_eq (a : UInt64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrtPos48 a = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48 a := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrtPos48 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrtPos48
    NativeKernel.VoronoiK2.Iv48Core.Iv48.isqrt64 DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isqrt64
  rw [nk48_bitLen64_eq, nk48_mul128U_eq, nk48_le128U_eq, nk48_LIM48U_eq, nk48_fdivPos64_eq]
  simp only [nk48_isqrt64Loop_eq, nk48_sqrt48Newton_eq, nk48_sqrt48Adjust_eq]

@[simp] private theorem trIv48_sqrt (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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

@[simp] private theorem trIv48_quadRange (aIv bIv xIv : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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

private theorem trIv48_buildTrigTab48Aux :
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

private theorem trIv48_buildTrigTab48Aux_empty (n : Nat) :
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.buildTrigTab48Aux n 0 (Array.emptyWithCapacity n)).map
      (fun p => (trIv48 p.1, trIv48 p.2)) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.buildTrigTab48Aux n 0 (Array.emptyWithCapacity n) := by
  rw [trIv48_buildTrigTab48Aux, array_map_emptyWithCapacity]

private theorem trIv48_trigTab48 :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48.map (fun p => (trIv48 p.1, trIv48 p.2)) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigTab48 := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigTab48.eq_def]
  generalize (514 : Nat) = N
  exact trIv48_buildTrigTab48Aux_empty N

private def nkSinCosPtPos48Step (r : Int64) (k : Nat)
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

private def nkSinCosPtPos48T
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

private def fkSinCosPtPos48T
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

private theorem nkSinCosPtPos48_eq_T (r : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos r =
      nkSinCosPtPos48T NativeKernel.VoronoiK2.Iv48Core.Iv48.trigTab48 r := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos.eq_def, nkSinCosPtPos48T.eq_def]

private theorem fkSinCosPtPos48_eq_T (r : Int64) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPos r =
      fkSinCosPtPos48T DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.trigTab48 r := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPos.eq_def, fkSinCosPtPos48T.eq_def]

private def trIv48Pair (p : NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 :=
  (trIv48 p.1, trIv48 p.2)

private theorem trIv48_sinCosPtPos_combine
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

private theorem trIv48_sinCosPtPos_body (r h : Int64)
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

private theorem trIv48_sinCosPtPosStep (r : Int64) (k : Nat)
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

private theorem trIv48_sinCosPtPosT_inner (r : Int64) (k : Nat)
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

private theorem trIv48_sinCosPtPosT (r : Int64)
    (t1 : Array (NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48))
    (t2 : Array (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48))
    (htab : t1.map (fun p => (trIv48 p.1, trIv48 p.2)) = t2) :
    (trIv48 (nkSinCosPtPos48T t1 r).1, trIv48 (nkSinCosPtPos48T t1 r).2) =
      fkSinCosPtPos48T t2 r := by
  change trIv48Pair (nkSinCosPtPos48T t1 r) = fkSinCosPtPos48T t2 r
  rw [nkSinCosPtPos48T.eq_def, fkSinCosPtPos48T.eq_def, nk48_trigStep48_eq, nk48_fdivPos64_eq]
  exact trIv48_sinCosPtPosT_inner r _ t1 t2 htab

private theorem trIv48_sinCosPtPos (r : Int64) :
    (trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos r).1,
     trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPtPos r).2) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPtPos r := by
  rw [nkSinCosPtPos48_eq_T, fkSinCosPtPos48_eq_T]
  exact trIv48_sinCosPtPosT r _ _ trIv48_trigTab48

@[simp] private theorem trIv48_sinCosPt (r : Int64) :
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

private theorem trIv48_sinCosPt_fst (r : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).1 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt r).1 :=
  pair_eq_fst (trIv48_sinCosPt r)

private theorem trIv48_sinCosPt_snd (r : Int64) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).2 =
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt r).2 :=
  pair_eq_snd (trIv48_sinCosPt r)

private theorem trIv48_lo (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) : (trIv48 a).lo = a.lo := rfl
private theorem trIv48_hi (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) : (trIv48 a).hi = a.hi := rfl

private theorem trIv48_sinCosIv_tiny (alo ahi m : Int64) :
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

@[simp] private theorem trIv48_sinCosIv (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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

@[simp] private theorem trIv48_sin (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sin a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sin (trIv48 a) := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.sin.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sin.eq_def]
  exact pair_eq_fst (trIv48_sinCosIv a)

@[simp] private theorem trIv48_cos (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.cos a) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.cos (trIv48 a) := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.cos.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.cos.eq_def]
  exact pair_eq_snd (trIv48_sinCosIv a)

private def trIv48Quad
    (p : NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48 ×
         NativeKernel.VoronoiK2.Iv48Core.Iv48 × NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 ×
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 × DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48 :=
  (trIv48 p.1, trIv48 p.2.1, trIv48 p.2.2.1, trIv48 p.2.2.2)

private theorem trIv48_sinCosWithDoubleIv_of_bound (a : NativeKernel.VoronoiK2.Iv48Core.Iv48)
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

private theorem nk48_certAtanLo_eq (y lo : Int64) :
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

private theorem nk48_certAtanHi_eq (y hi : Int64) :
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

private theorem nk48_certAcosLo_eq (y lo : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.certAcosLo y lo =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo y lo := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.certAcosLo.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosLo.eq_def]
  have h := trIv48_sinCosPt lo
  rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt lo with ⟨s1, c1⟩
  rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt lo with ⟨s2, c2⟩
  rw [hp1, hp2] at h; dsimp only at h ⊢
  rw [nk48_piLo48_eq, trIv48_lo_eq (Prod.mk.inj h).2]

private theorem nk48_certAcosHi_eq (y hi : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.certAcosHi y hi =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi y hi := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.certAcosHi.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.certAcosHi.eq_def]
  have h := trIv48_sinCosPt hi
  rcases hp1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt hi with ⟨s1, c1⟩
  rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt hi with ⟨s2, c2⟩
  rw [hp1, hp2] at h; dsimp only at h ⊢
  rw [nk48_piHi48_eq, nk48_piLo48_eq, trIv48_hi_eq (Prod.mk.inj h).2]

private theorem nk48_bisect48_eq (cL1 cL2 cH1 cH2 : Int64 → Bool)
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

private theorem nk48_tryMargins48_eq (cL1 cL2 cH1 cH2 : Int64 → Bool)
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

private theorem nk48_newtonAtanPos48_eq (u : Int64) :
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

private theorem nk48_guessAtanNonneg48Raw_eq (y : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.guessAtanNonneg48Raw y =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.guessAtanNonneg48Raw y := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.guessAtanNonneg48Raw.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.guessAtanNonneg48Raw.eq_def]
  rw [nk48_S48_eq, nk48_halfPiLo48_eq, nk48_mul48Floor_eq, nk48_fdivPos64_eq]
  simp only [nk48_invPos48_eq, nk48_newtonAtanPos48_eq]
  split_ifs <;> rfl

private theorem nk48_buildAtanTab48Aux_eq :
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

private theorem nk48_buildAtanTab48Aux_empty (n : Nat) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.buildAtanTab48Aux n 0 (Array.emptyWithCapacity n) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.buildAtanTab48Aux n 0 (Array.emptyWithCapacity n) :=
  nk48_buildAtanTab48Aux_eq n 0 (Array.emptyWithCapacity n)

private theorem nk48_atanTab48_eq :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.atanTab48 = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanTab48 := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.atanTab48.eq_def,
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanTab48.eq_def]
  generalize (257 : Nat) = N
  exact nk48_buildAtanTab48Aux_empty N

private theorem array_eq_getElem {α : Type*} {a b : Array α} (h : a = b)
    {i : Nat} (hi : i < a.size) (hi' : i < b.size) : a[i]'hi = b[i]'hi' := by
  subst h; rfl

private def nkAtanGuessUnit48T (t1 : Array Int64) (u : Int64) : Int64 :=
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

private def fkAtanGuessUnit48T (t2 : Array Int64) (u : Int64) : Int64 :=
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

private theorem nkAtanGuessUnit48_eq_T (u : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.atanGuessUnit48 u =
      nkAtanGuessUnit48T NativeKernel.VoronoiK2.Iv48Core.Iv48.atanTab48 u := by
  rw [NativeKernel.VoronoiK2.Iv48Core.Iv48.atanGuessUnit48.eq_def, nkAtanGuessUnit48T.eq_def]

private theorem fkAtanGuessUnit48_eq_T (u : Int64) :
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanGuessUnit48 u =
      fkAtanGuessUnit48T DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanTab48 u := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanGuessUnit48.eq_def, fkAtanGuessUnit48T.eq_def]

private theorem nk48_atanGuessUnit48T_eq (u : Int64) (t1 t2 : Array Int64) (htab : t1 = t2) :
    nkAtanGuessUnit48T t1 u = fkAtanGuessUnit48T t2 u := by
  subst htab
  unfold nkAtanGuessUnit48T fkAtanGuessUnit48T
  rw [nk48_halfPiLo48_eq]
  simp only [nk48_newtonAtanPos48_eq]

private theorem nk48_atanGuessUnit48_eq (u : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.atanGuessUnit48 u =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanGuessUnit48 u := by
  rw [nkAtanGuessUnit48_eq_T, fkAtanGuessUnit48_eq_T]
  exact nk48_atanGuessUnit48T_eq u _ _ nk48_atanTab48_eq

private theorem nk48_guessAtanNonneg48_eq (y : Int64) :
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

private theorem trIv48_cert_pair (cL cH : Int64 → Bool) (loDom hiDom : Int64) (p : Int64 × Int64) :
    trIv48 (let (lo, hi) := p; if cL lo && cH hi then ⟨lo, hi⟩ else ⟨loDom, hiDom⟩) =
      (let (lo, hi) := p; if cL lo && cH hi then ⟨lo, hi⟩ else ⟨loDom, hiDom⟩) := by
  rcases p with ⟨lo, hi⟩; dsimp only; cases (cL lo && cH hi) <;> rfl

@[simp] private theorem trIv48_atanPt (y : Int64) :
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

@[simp] private theorem trIv48_atan (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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

private theorem nk48_newtonAcos48_eq (y : Int64) :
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

@[simp] private theorem trIv48_acosPt (y : Int64) :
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

@[simp] private theorem trIv48_acos (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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

@[simp] private theorem nk48_sincLo_eq (hi : Int64) :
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

@[simp] private theorem nk48_sincHi_eq (lo : Int64) :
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

@[simp] private theorem trIv48_sincIv (dIv : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (NativeKernel.VoronoiK2.Iv48Core.Iv48.sincIv dIv) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincIv (trIv48 dIv) := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sincIv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincIv
  simp [nk48_sincLo_eq, nk48_sincHi_eq, trIv48]

@[simp] private theorem nk48_quadMax01Upper_eq (aIv bIv : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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

@[simp] private theorem nk48_mvtAnchor_eq (iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor iv g =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtAnchor (trIv48 iv) (trIv48 g) := by
  rcases iv with ⟨ilo, ihi⟩; rcases g with ⟨glo, ghi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtAnchor
  rw [nk48_bitLen64_eq]; rfl

@[simp] private theorem nk48_mvtRem_eq (iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48) (a : Int64) :
    NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem (trIv48 iv) (trIv48 g) a := by
  rcases iv with ⟨ilo, ihi⟩; rcases g with ⟨glo, ghi⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem
  rw [nk48_mul48Ceil_eq, nk48_OVERFLOW48_eq]; rfl

@[simp] private theorem trQC48_mkQuadCoeff48 (a b : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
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

@[simp] private theorem trIv48_qcEval (q : NativeKernel.VoronoiK2.Iv48Core.QuadCoeff48)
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

@[simp] private theorem trIv48_qcEvalPt (q : NativeKernel.VoronoiK2.Iv48Core.QuadCoeff48)
    (x : NativeKernel.VoronoiK2.Iv48Core.Iv48) :
    trIv48 (q.evalPt x) = (trQC48 q).evalPt (trIv48 x) := by
  unfold NativeKernel.VoronoiK2.Iv48Core.QuadCoeff48.evalPt DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.QuadCoeff48.evalPt
  simp [trQC48]

/-- Soundness of `sum4Le48`: no `Int64` wraparound and exact real sum bound. -/
private theorem sum4Le48_sound {a b c d bound : Int64}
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
private theorem checkedSum4_sound {a b c d s : Int64}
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

private theorem nk48_worklist2_48_sound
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

private theorem nk48_worklist3_48_sound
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

/-! ### 2.1 S64 Ordering Preservation, Inverse Trig, `sinc`, `quadRange`, `worklist`, & `evalEtaBranchFast` -/

private theorem nk_ratLe_eq : NativeKernel.VoronoiK2.ratLe = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratLe := rfl
private theorem nk_ratNeg_eq : NativeKernel.VoronoiK2.ratNeg = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratNeg := rfl
private theorem nk_ratMin_eq : NativeKernel.VoronoiK2.ratMin = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratMin := rfl
private theorem nk_ratAdd_eq : NativeKernel.VoronoiK2.ratAdd = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratAdd := rfl
private theorem nk_ratSub_eq : NativeKernel.VoronoiK2.ratSub = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratSub := rfl
private theorem nk_ratMul_eq : NativeKernel.VoronoiK2.ratMul = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratMul := rfl
private theorem nk_ratDiv_eq : NativeKernel.VoronoiK2.ratDiv = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.ratDiv := rfl

private theorem ratNeg_eq_neg (q : Rat) : NativeKernel.VoronoiK2.ratNeg q = -q := by
  unfold NativeKernel.VoronoiK2.ratNeg
  rw [Rat.mkRat_eq_div, Int.cast_neg, neg_div, Rat.num_div_den]

private theorem trFIv_ordered_iff {a : NativeKernel.VoronoiK2.FixedIv} :
    a.lo ≤ a.hi ↔ (trFIv a).lo ≤ (trFIv a).hi := Iff.rfl

private theorem nk_ordered_add {a b : NativeKernel.VoronoiK2.FixedIv}
    (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    (NativeKernel.VoronoiK2.FixedIv.add a b).lo ≤ (NativeKernel.VoronoiK2.FixedIv.add a b).hi := by
  dsimp [NativeKernel.VoronoiK2.FixedIv.add]; omega

private theorem nk_ordered_neg {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.neg a).lo ≤ (NativeKernel.VoronoiK2.FixedIv.neg a).hi := by
  dsimp [NativeKernel.VoronoiK2.FixedIv.neg]; omega

private theorem nk_ordered_sub {a b : NativeKernel.VoronoiK2.FixedIv}
    (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    (NativeKernel.VoronoiK2.FixedIv.sub a b).lo ≤ (NativeKernel.VoronoiK2.FixedIv.sub a b).hi := by
  dsimp [NativeKernel.VoronoiK2.FixedIv.sub]; omega

private theorem nk_ordered_scaleInt (k : Int) {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.scaleInt k a).lo ≤ (NativeKernel.VoronoiK2.FixedIv.scaleInt k a).hi := by
  unfold NativeKernel.VoronoiK2.FixedIv.scaleInt
  split_ifs with hk
  · dsimp only; exact mul_le_mul_of_nonneg_left ha hk
  · dsimp only; exact mul_le_mul_of_nonpos_left ha (by omega)

private theorem nk_ordered_mul {a b : NativeKernel.VoronoiK2.FixedIv}
    (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    (NativeKernel.VoronoiK2.FixedIv.mul a b).lo ≤ (NativeKernel.VoronoiK2.FixedIv.mul a b).hi := by
  rw [trFIv_ordered_iff, trFIv_mul, mulFast_eq_mul_of_ordered ha hb]
  exact ordered_mul ha hb

private theorem nk_ordered_sq {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
    (NativeKernel.VoronoiK2.FixedIv.sq a).lo ≤ (NativeKernel.VoronoiK2.FixedIv.sq a).hi := by
  rw [trFIv_ordered_iff, trFIv_sq, sqFast_eq_sq_of_ordered ha]
  have haC : (trFIv a).Contains ((a.lo : ℝ) / (S : ℝ)) :=
    ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast ha) FixedIv.S_pos_real.le⟩
  have h := FixedIv.sq_contains haC
  exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h.1.trans h.2)

private theorem nk_ordered_ofRat (q : Rat) :
    (NativeKernel.VoronoiK2.FixedIv.ofRat q).lo ≤ (NativeKernel.VoronoiK2.FixedIv.ofRat q).hi := by
  rw [trFIv_ordered_iff, trFIv_ofRat]
  have h := FixedIv.ofRat_contains q
  exact_mod_cast (div_le_div_iff_of_pos_right FixedIv.S_pos_real).mp (h.1.trans h.2)

private theorem nk_ordered_sinCosPtFast (r : Int) :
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

private theorem nk_ordered_sinCosIvFast {a : NativeKernel.VoronoiK2.FixedIv} (ha : a.lo ≤ a.hi) :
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

private theorem trFIv_quadRange_of_ordered {aIv bIv xIv : NativeKernel.VoronoiK2.FixedIv}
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

private theorem nk_certAsinLo_eq (y lo : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAsinLo y lo = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y lo := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAsinLo.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast.eq_def,
      nk_halfPiLo_eq, nk_halfPiHi_eq, trFIv_hi_eq (pair_eq_fst (trFIv_sinCosPtFast lo))]

private theorem nk_certAsinHi_eq (y hi : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAsinHi y hi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y hi := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAsinHi.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast.eq_def,
      nk_halfPiLo_eq, nk_halfPiHi_eq, trFIv_lo_eq (pair_eq_fst (trFIv_sinCosPtFast hi))]

private theorem nk_certAcosLo_eq (y lo : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAcosLo y lo = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y lo := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAcosLo.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast.eq_def,
      nk_piLo_eq, trFIv_lo_eq (pair_eq_snd (trFIv_sinCosPtFast lo))]

private theorem nk_certAcosHi_eq (y hi : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAcosHi y hi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y hi := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAcosHi.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast.eq_def,
      nk_piLo_eq, nk_piHi_eq, trFIv_hi_eq (pair_eq_snd (trFIv_sinCosPtFast hi))]

private theorem nk_certAtanLo_eq (y lo : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAtanLo y lo = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y lo := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAtanLo.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast.eq_def]
  have h := trFIv_sinCosPtFast lo
  rcases hp1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast lo with ⟨s1, c1⟩
  rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast lo with ⟨s2, c2⟩
  rw [hp1, hp2] at h; dsimp only at h ⊢
  rw [nk_halfPiLo_eq, nk_halfPiHi_eq, nk_S_eq,
      trFIv_hi_eq (Prod.mk.inj h).1, trFIv_lo_eq (Prod.mk.inj h).2, trFIv_hi_eq (Prod.mk.inj h).2]

private theorem nk_certAtanHi_eq (y hi : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAtanHi y hi = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y hi := by
  rw [NativeKernel.VoronoiK2.FixedIv.certAtanHi.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast.eq_def]
  have h := trFIv_sinCosPtFast hi
  rcases hp1 : NativeKernel.VoronoiK2.FixedIv.sinCosPtFast hi with ⟨s1, c1⟩
  rcases hp2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosPtFast hi with ⟨s2, c2⟩
  rw [hp1, hp2] at h; dsimp only at h ⊢
  rw [nk_halfPiLo_eq, nk_halfPiHi_eq, nk_S_eq,
      trFIv_lo_eq (Prod.mk.inj h).1, trFIv_lo_eq (Prod.mk.inj h).2, trFIv_hi_eq (Prod.mk.inj h).2]

private theorem nk_bisectBracket_eq (cL1 cL2 cH1 cH2 : Int → Bool)
    (hL : ∀ x, cL1 x = cL2 x) (hH : ∀ x, cH1 x = cH2 x) :
    ∀ (k : Nat) (lo hi : Int),
      NativeKernel.VoronoiK2.FixedIv.bisectBracket cL1 cH1 k lo hi =
        FixedIv.bisectBracket cL2 cH2 k lo hi
  | 0, _, _ => rfl
  | k + 1, lo, hi => by
    unfold NativeKernel.VoronoiK2.FixedIv.bisectBracket FixedIv.bisectBracket
    dsimp only; rw [nk_fdivPos_eq, hL, hH]
    simp only [nk_bisectBracket_eq cL1 cL2 cH1 cH2 hL hH k]

private theorem nk_tryMargins_eq (cL1 cL2 cH1 cH2 : Int → Bool)
    (hL : ∀ x, cL1 x = cL2 x) (hH : ∀ x, cH1 x = cH2 x)
    (est loDom hiDom : Int) (ms : List Int) :
    NativeKernel.VoronoiK2.FixedIv.tryMargins cL1 cH1 est loDom hiDom ms =
      FixedIv.tryMargins cL2 cH2 est loDom hiDom ms := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    unfold NativeKernel.VoronoiK2.FixedIv.tryMargins FixedIv.tryMargins
    dsimp only; rw [hL, hH, ih]

private theorem nk_newtonAsin_eq (y : Int) :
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

private theorem nk_newtonAcos_eq (y : Int) :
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

private theorem nk_newtonAtanPos_eq (u : Int) :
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

private theorem nk_guessAtanNonneg_eq (y : Int) :
    NativeKernel.VoronoiK2.FixedIv.guessAtanNonneg y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.guessAtanNonnegFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.guessAtanNonneg.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.guessAtanNonnegFast.eq_def,
      nk_S_eq, nk_S2_eq, nk_halfPiLo_eq, nk_fdivPos_eq, nk_fdivS_eq]
  by_cases hy : y ≤ S
  · simp only [hy, ↓reduceIte, nk_newtonAtanPos_eq]
  · simp only [hy, ↓reduceIte, nk_newtonAtanPos_eq]

private theorem nk_findAsinBracket_eq (y : Int) :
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

private theorem nk_findAcosBracket_eq (y : Int) :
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

private theorem nk_findAtanBracket_eq (y : Int) :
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

private theorem trFIv_cert_pair (cL cH : Int → Bool) (loDom hiDom : Int) (p : Int × Int) :
    trFIv (let (lo, hi) := p; if cL lo && cH hi then ⟨lo, hi⟩ else ⟨loDom, hiDom⟩) =
      (let (lo, hi) := p; if cL lo && cH hi then ⟨lo, hi⟩ else ⟨loDom, hiDom⟩) := by
  rcases p with ⟨lo, hi⟩; dsimp only; cases (cL lo && cH hi) <;> rfl

@[simp] private theorem trFIv_asinPtRaw (y : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.asinPtRaw y) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.asinPtRawFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.asinPtRaw.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.asinPtRawFast.eq_def,
      nk_findAsinBracket_eq, nk_halfPiHi_eq,
      show NativeKernel.VoronoiK2.FixedIv.certAsinLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinLoFast y from funext (nk_certAsinLo_eq y),
      show NativeKernel.VoronoiK2.FixedIv.certAsinHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAsinHiFast y from funext (nk_certAsinHi_eq y)]
  exact trFIv_cert_pair _ _ _ _ _

@[simp] private theorem trFIv_acosPtRaw (y : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.acosPtRaw y) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosPtRawFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.acosPtRaw.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.acosPtRawFast.eq_def,
      nk_findAcosBracket_eq, nk_piHi_eq,
      show NativeKernel.VoronoiK2.FixedIv.certAcosLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosLoFast y from funext (nk_certAcosLo_eq y),
      show NativeKernel.VoronoiK2.FixedIv.certAcosHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAcosHiFast y from funext (nk_certAcosHi_eq y)]
  exact trFIv_cert_pair _ _ _ _ _

@[simp] private theorem trFIv_atanPtRaw (y : Int) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.atanPtRaw y) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.atanPtRawFast y := by
  rw [NativeKernel.VoronoiK2.FixedIv.atanPtRaw.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.atanPtRawFast.eq_def,
      nk_findAtanBracket_eq, nk_halfPiHi_eq,
      show NativeKernel.VoronoiK2.FixedIv.certAtanLo y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanLoFast y from funext (nk_certAtanLo_eq y),
      show NativeKernel.VoronoiK2.FixedIv.certAtanHi y = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.certAtanHiFast y from funext (nk_certAtanHi_eq y)]
  exact trFIv_cert_pair _ _ _ _ _

@[simp] private theorem trFIv_asin (a : NativeKernel.VoronoiK2.FixedIv) :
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

@[simp] private theorem trFIv_acos (a : NativeKernel.VoronoiK2.FixedIv) :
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

@[simp] private theorem trFIv_atan (a : NativeKernel.VoronoiK2.FixedIv) :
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

@[simp] private theorem nk_sincLo_eq (hi : Int) :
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

@[simp] private theorem nk_sincHi_eq (lo : Int) :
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

@[simp] private theorem trFIv_sincIv (dIv : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.FixedIv.sincIv dIv) = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincIv (trFIv dIv) := by
  unfold NativeKernel.VoronoiK2.FixedIv.sincIv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincIv
  simp only [nk_sincLo_eq, nk_sincHi_eq, trFIv]

@[simp] private theorem nk_mvtAnchor_eq (iv g : NativeKernel.VoronoiK2.FixedIv) :
    NativeKernel.VoronoiK2.mvtAnchor iv g = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtAnchor (trFIv iv) (trFIv g) := rfl

@[simp] private theorem nk_mvtRem_eq (iv g : NativeKernel.VoronoiK2.FixedIv) (a : Int) :
    NativeKernel.VoronoiK2.mvtRem iv g a = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mvtRem (trFIv iv) (trFIv g) a := rfl

private theorem nk_quadMax01UpperIv_eq {aIv bIv : NativeKernel.VoronoiK2.FixedIv} (hb : bIv.lo ≤ bIv.hi) :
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

private def trStepRes {α β : Type} (f : α → β) :
    NativeKernel.VoronoiK2.StepRes α → DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes β
  | .ok => .ok
  | .refute => .refute
  | .split ax b => .split ax (f b)

private theorem nk_worklist1Aux_eq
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

private theorem nk_worklist2Aux_eq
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

private theorem nk_worklist3Aux_eq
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

private theorem trFIv_evalEtaBranchFast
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

/-! ### 2.2 Direct `Iv48` Enclosure Layer & Shared `evalEtaBranch48_sound` -/

private noncomputable abbrev S48R : ℝ := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R

private def nk48Contains (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) (x : ℝ) : Prop :=
  (trIv48 a).Contains x

private def nk48Encloses (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) (x : ℝ) : Prop :=
  (trIv48 a).Encloses x

private def nk48Mem (x : ℝ) (a : NativeKernel.VoronoiK2.Iv48Core.Iv48) : Prop :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mem x (trIv48 a)

private def nk48Box2Contains (b : NativeKernel.VoronoiK2.Iv48Core.Box2_48) (x y : ℝ) : Prop :=
  nk48Contains b.x x ∧ nk48Contains b.y y

private def nk48Box3Contains (b : NativeKernel.VoronoiK2.Iv48Core.Box3_48) (x y z : ℝ) : Prop :=
  nk48Contains b.x x ∧ nk48Contains b.y y ∧ nk48Contains b.z z

private theorem nk48_encloses_of_contains {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (h : nk48Contains a x) : nk48Encloses a x := fun _ => h

private theorem nk48_encloses_of_mem {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (h : nk48Mem x a) : nk48Encloses a x :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.Encloses.of_mem h

private theorem nk48_encloses_of_eq {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (h : nk48Encloses a x) (heq : x = y) : nk48Encloses a y := heq ▸ h

private theorem nk48_contains_of_valid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (hv : a.isValid = true) :
    nk48Contains a x :=
  hx (by rw [← trIv48_isValid]; exact hv)

private theorem nk48_le_of_valid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (hv : a.isValid = true) :
    (a.lo.toInt : ℝ) / S48R ≤ x ∧ x ≤ (a.hi.toInt : ℝ) / S48R :=
  nk48_contains_of_valid hx hv

private theorem nk48_zero : nk48Encloses NativeKernel.VoronoiK2.Iv48Core.Iv48.zero 0 :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.zero_encloses

private theorem nk48_one : nk48Encloses NativeKernel.VoronoiK2.Iv48Core.Iv48.one 1 :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.one_encloses

private theorem nk48_pi : nk48Encloses NativeKernel.VoronoiK2.Iv48Core.Iv48.pi Real.pi :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.pi_encloses

private theorem nk48_halfPi : nk48Encloses NativeKernel.VoronoiK2.Iv48Core.Iv48.halfPi (Real.pi / 2) :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.halfPi_encloses

private theorem nk48_unit01 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    nk48Encloses NativeKernel.VoronoiK2.Iv48Core.Iv48.unit01 x :=
  DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.unit01_encloses h0 h1

private theorem nk48_point (r : Int64) : nk48Contains ⟨r, r⟩ ((r.toInt : ℝ) / S48R) :=
  ⟨le_rfl, le_rfl⟩

private theorem nk48_ofFixedIv {a : NativeKernel.VoronoiK2.FixedIv} {x : ℝ}
    (hx : (trFIv a).Contains x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv a) x := by
  unfold nk48Encloses; rw [trIv48_ofFixedIv]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.ofFixedIv_encloses hx

private theorem nk48_add {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (hx : nk48Encloses a x) (hy : nk48Encloses b y) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.add a b) (x + y) := by
  unfold nk48Encloses; rw [trIv48_add]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.add_encloses hx hy

private theorem nk48_neg {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg a) (-x) := by
  unfold nk48Encloses; rw [trIv48_neg]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.neg_encloses hx

private theorem nk48_sub {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (hx : nk48Encloses a x) (hy : nk48Encloses b y) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub a b) (x - y) := by
  unfold nk48Encloses; rw [trIv48_sub]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sub_encloses hx hy

private theorem nk48_scale2 {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 a) (2 * x) := by
  unfold nk48Encloses; rw [trIv48_scale2]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale2_encloses hx

private theorem nk48_scale4 {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4 a) (4 * x) := by
  unfold nk48Encloses; rw [trIv48_scale4]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scale4_encloses hx

private theorem nk48_half {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.half a) (x / 2) := by
  unfold nk48Encloses; rw [trIv48_half]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.half_encloses hx

private theorem nk48_quarter {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.quarter a) (x / 4) := by
  unfold nk48Encloses; rw [trIv48_quarter]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quarter_encloses hx

private theorem nk48_scaleInt {k : Int64} {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hk : -(2 ^ 63 : Int) < k.toInt) (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.scaleInt k a) ((k.toInt : ℝ) * x) := by
  unfold nk48Encloses; rw [trIv48_scaleInt]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.scaleInt_encloses hk hx

private theorem nk48_divPosU64 {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {d : UInt64} {x : ℝ}
    (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.divPosU64 a d) (x / (d.toNat : ℝ)) := by
  unfold nk48Encloses; rw [trIv48_divPosU64]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.divPosU64_encloses hx

private theorem nk48_mul {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (hx : nk48Encloses a x) (hy : nk48Encloses b y) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a b) (x * y) := by
  unfold nk48Encloses; rw [trIv48_mul]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul_encloses hx hy

private theorem nk48_sq {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq a) (x ^ 2) := by
  unfold nk48Encloses; rw [trIv48_sq]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sq_encloses hx

private theorem nk48_hull_left {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.hull a b) x := by
  unfold nk48Encloses; rw [trIv48_hull]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hull_encloses_left hx

private theorem nk48_hull_right {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses b x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.hull a b) x := by
  unfold nk48Encloses; rw [trIv48_hull]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hull_encloses_right hx

private theorem nk48_inter {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (ha : nk48Encloses a x) (hb : nk48Encloses b x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter a b) x := by
  unfold nk48Encloses; rw [trIv48_inter]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inter_encloses ha hb

private theorem nk48_clamp {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {lo hi : Int64} {x : ℝ}
    (ha : nk48Encloses a x)
    (hlo : (lo.toInt : ℝ) / S48R ≤ x) (hhi : x ≤ (hi.toInt : ℝ) / S48R) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.clamp a lo hi) x := by
  unfold nk48Encloses; rw [trIv48_clamp]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clamp_encloses ha hlo hhi

private theorem nk48_clampNonneg {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (ha : nk48Encloses a x) (hx0 : 0 ≤ x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg a) x := by
  unfold nk48Encloses; rw [trIv48_clampNonneg]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clampNonneg_encloses ha hx0

private theorem nk48_clampUnit {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (ha : nk48Encloses a x) (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.clampUnit a) x := by
  unfold nk48Encloses; rw [trIv48_clampUnit]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.clampUnit_encloses ha hlo hhi

private theorem nk48_inv {a r : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.inv a = some r) :
    nk48Encloses r x⁻¹ ∧ x ≠ 0 := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv (trIv48 a) = some (trIv48 r) := by
    rw [← trIv48_inv, h]; rfl
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv_sound hx h'
  exact ⟨hs.2, hs.1⟩

private theorem nk48_inv_arg_isValid {a r : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.inv a = some r) : a.isValid = true := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.inv at h
  cases hv : a.isValid
  · simp only [hv, Bool.not_false, ↓reduceIte] at h; cases h
  · rfl

private theorem nk48_bad_isValid : NativeKernel.VoronoiK2.Iv48Core.Iv48.bad.isValid = false := by decide

private theorem nk48_add_isValid {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : (NativeKernel.VoronoiK2.Iv48Core.Iv48.add a b).isValid = true) :
    a.isValid = true ∧ b.isValid = true := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.add at h
  cases ha : a.isValid <;> cases hb : b.isValid
  · simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · simp only [ha, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · exact ⟨rfl, rfl⟩

private theorem nk48_sub_isValid {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub a b).isValid = true) :
    a.isValid = true ∧ b.isValid = true := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.sub at h
  cases ha : a.isValid <;> cases hb : b.isValid
  · simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · simp only [ha, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, nk48_bad_isValid] at h
  · exact ⟨rfl, rfl⟩

private theorem nk48_mul_isValid {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (h : (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a b).isValid = true) :
    a.isValid = true ∧ b.isValid = true := by
  unfold NativeKernel.VoronoiK2.Iv48Core.Iv48.mul at h
  cases ha : a.isValid <;> cases hb : b.isValid
  · simp only [ha, hb, Bool.false_and, Bool.not_false, ↓reduceIte, nk48_bad_isValid, Bool.false_eq_true] at h
  · simp only [ha, hb, Bool.false_and, Bool.not_false, ↓reduceIte, nk48_bad_isValid, Bool.false_eq_true] at h
  · simp only [ha, hb, Bool.and_false, Bool.not_false, ↓reduceIte, nk48_bad_isValid, Bool.false_eq_true] at h
  · exact ⟨rfl, rfl⟩

private theorem nk48_invPos48_hi_lt_lim48 {a q qHi : UInt64}
    (h : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 a = some (q, qHi)) :
    qHi.toNat < DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U.toNat := by
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 at h
  by_cases hbad : (a ≤ ((1 : UInt64) <<< (35 : UInt64)) || DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U < a) = true
  · simp only [hbad, ↓reduceIte] at h; cases h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, not_le, not_lt] at hbad
    have hsh35 : (((1 : UInt64) <<< (35 : UInt64))).toNat = 2 ^ 35 := by decide
    have ha_gt : 2 ^ 35 < a.toNat := by omega
    generalize hq0 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv48Adjust a 8 _ = q0 at h
    generalize hqHi0 : (if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U q0 a == (((1 : UInt64) <<< (32 : UInt64)), (0 : UInt64))
        then q0 else q0 + (1 : UInt64)) = qHi0 at h
    by_cases hok : (qHi0 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U &&
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.le128U (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U q0 a) (((1 : UInt64) <<< (32 : UInt64)), (0 : UInt64)) &&
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.le128U (((1 : UInt64) <<< (32 : UInt64)), (0 : UInt64)) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U qHi0 a)) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true] at hok
      have hle : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U q0 a) ≤
          DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U (((1 : UInt64) <<< (32 : UInt64)), (0 : UInt64)) := by
        have h128 := hok.1.2
        unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.le128U at h128
        unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h128
        rcases h128 with hlt | ⟨heq, hle2⟩
        · have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
          have hlo : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U q0 a).2.toNat < 2 ^ 64 := (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U q0 a).2.toBitVec.isLt
          dsimp only at hlt' ⊢; omega
        · have hle2' := UInt64.le_iff_toNat_le.mp hle2
          dsimp only at heq hle2' ⊢; rw [heq]; omega
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U_spec] at hle
      have htgt : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U (((1 : UInt64) <<< (32 : UInt64)), (0 : UInt64)) = 2 ^ 96 := by decide
      rw [htgt] at hle
      have hlimU : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U.toNat = 2 ^ 61 := by decide
      have hq_lt : q0.toNat + 1 < 2 ^ 61 := by
        by_contra hge
        have h1 : (2 ^ 61 - 1) * (2 ^ 35 + 1) ≤ q0.toNat * a.toNat :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : 2 ^ 96 < (2 ^ 61 - 1) * (2 ^ 35 + 1) := by norm_num
        omega
      rw [← hqHi0]
      split_ifs
      · omega
      · rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem nk48_inv_pos_bounds {a r : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (hxpos : 0 < x)
    (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.inv a = some r)
    (hrV : r.isValid = true) :
    0 ≤ r.lo.toInt ∧ r.hi.toInt < 2305843009213693952 := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv (trIv48 a) = some (trIv48 r) := by
    rw [← trIv48_inv, h]; rfl
  have hrV' : (trIv48 r).isValid = true := by rw [← trIv48_isValid]; exact hrV
  have hrb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds hrV'
  dsimp only [trIv48] at hrb
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.inv at h'
  by_cases hv : (trIv48 a).isValid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h'
    have hcx := hx hv
    by_cases hpos : (0 : Int64) < (trIv48 a).lo
    · simp only [hpos, ↓reduceIte] at h'
      generalize ho1 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (trIv48 a).hi.toUInt64 = o1 at h'
      generalize ho2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48 (trIv48 a).lo.toUInt64 = o2 at h'
      cases o1 with
      | none => dsimp only at h'; cases h'
      | some p1 =>
        cases o2 with
        | none => dsimp only at h'; cases h'
        | some p2 =>
          dsimp only at h'
          simp only [Option.some.injEq] at h'
          have hp1 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.invPos48_sound ho1
          have hp2 := nk48_invPos48_hi_lt_lim48 ho2
          have hlimU : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U.toNat = 2305843009213693952 := by decide
          rw [← h'] at hrV'
          unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked at hrV' h'
          split_ifs at hrV' h'
          · have hloI : p1.1.toInt64.toInt = (p1.1.toNat : Int) :=
              DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (by omega)
            have hhiI : p2.2.toInt64.toInt = (p2.2.toNat : Int) :=
              DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (by omega)
            have hlo_eq : r.lo = p1.1.toInt64 := (congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.lo h').symm
            have hhi_eq : r.hi = p2.2.toInt64 := (congrArg DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.hi h').symm
            rw [hlo_eq, hhi_eq, hloI, hhiI]; omega
          · exact absurd hrV' (by decide)
    · simp only [hpos, ↓reduceIte] at h'
      by_cases hneg : (trIv48 a).hi < (0 : Int64)
      · have hhi_neg : (trIv48 a).hi.toInt < 0 := Int64.lt_iff_toInt_lt.mp hneg
        have : x < 0 := lt_of_le_of_lt hcx.2
          (div_neg_of_neg_of_pos (by exact_mod_cast hhi_neg) DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos)
        linarith
      · simp only [hneg, ↓reduceIte] at h'; cases h'
  · simp only [hv, Bool.not_false, ↓reduceIte] at h'; cases h'

private theorem nk48_mul_isValid_unit_nonneg {a b : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ha : a.isValid = true) (hb : b.isValid = true)
    (ha0 : 0 ≤ a.lo.toInt) (ha1 : a.hi.toInt ≤ 281474976710656)
    (hb0 : 0 ≤ b.lo.toInt) (hb1 : b.hi.toInt < 2305843009213693952) :
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul a b).isValid = true := by
  rw [trIv48_isValid, trIv48_mul]
  have ha' : (trIv48 a).isValid = true := (trIv48_isValid a).symm.trans ha
  have hb' : (trIv48 b).isValid = true := (trIv48_isValid b).symm.trans hb
  have hab := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds ha'
  have hbb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds hb'
  dsimp only [trIv48] at hab hbb
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mul
  have hal0 : (0 : Int64) ≤ a.lo := Int64.le_iff_toInt_le.mpr (by simpa using ha0)
  have hbl0 : (0 : Int64) ≤ b.lo := Int64.le_iff_toInt_le.mpr (by simpa using hb0)
  have hbh0 : (0 : Int64) ≤ b.hi := Int64.le_iff_toInt_le.mpr (by
    have h0 : (0 : Int64).toInt = 0 := rfl; omega)
  rw [ha', hb']
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, trIv48, hal0, hbl0, hbh0]
  have hlor_shift : ∀ {u v : Nat}, v < 2 ^ 16 → (u <<< 16) ||| v = u * 2 ^ 16 + v := by
    intro u v hv
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_comm u (2 ^ 16), Nat.testBit_two_pow_mul_add u hv i]
    by_cases hi : i < 16
    · simp [show ¬(i ≥ 16) by omega, hi]
    · have hv0 : v.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [show i ≥ 16 by omega, hi, hv0]
  have hq_lt_of_hi : ∀ (hi lo : UInt64), hi.toNat < 2 ^ 45 →
      ((hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))).toNat < 2 ^ 61 := by
    intro hi lo hhi
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]
    have h16 : (16 : UInt64).toNat % 64 = 16 := by decide
    have h48 : (48 : UInt64).toNat % 64 = 48 := by decide
    rw [h16, h48, Nat.shiftRight_eq_div_pow]
    have hlo_lt : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
    have hmod : (hi.toNat <<< 16) % 2 ^ 64 = hi.toNat <<< 16 := by
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hlor_shift (by omega)]
    omega
  have hno_fl : ∀ (x y : Int64), 0 ≤ x.toInt → x.toInt ≤ 2 ^ 48 → 0 ≤ y.toInt → y.toInt < 2 ^ 61 →
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor x y ≠ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 := by
    intro x y hx0 hx1 hy0 hy1
    have hdef : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor x y =
        let neg := (x < (0 : Int64)) != (y < (0 : Int64))
        let (hi, lo) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 x) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 y)
        if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MAX_HI_MUL ≤ hi then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48
        else
          let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
          let hasRem := (lo &&& DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MASK48) != (0 : UInt64)
          if neg then
            let qHi := if hasRem then q + (1 : UInt64) else q
            if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U < qHi then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 else 0 - qHi.toInt64
          else
            if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U < q then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 else q.toInt64 := rfl
    rw [hdef]
    have hspec := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U_spec (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 x) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 y)
    rcases hmul : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 x) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 y) with ⟨hi, lo⟩
    rw [hmul] at hspec; dsimp only [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U] at hspec ⊢
    have hux : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 x).toNat ≤ 2 ^ 48 := by
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (by omega)]; omega
    have huy : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 y).toNat ≤ 2 ^ 61 - 1 := by
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (by omega)]; omega
    have hprod_lt : hi.toNat * 2 ^ 64 + lo.toNat < 2 ^ 45 * 2 ^ 64 := by
      have h1 : hi.toNat * 2 ^ 64 + lo.toNat ≤ 2 ^ 48 * (2 ^ 61 - 1) :=
        hspec.le.trans (Nat.mul_le_mul hux huy)
      have h2 : 2 ^ 48 * (2 ^ 61 - 1) < 2 ^ 45 * 2 ^ 64 := by norm_num
      omega
    have hmax : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MAX_HI_MUL.toNat = 2 ^ 45 := by decide
    have hhi_lt : hi.toNat < 2 ^ 45 := by omega
    have hhi_not : ¬(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MAX_HI_MUL ≤ hi) := fun h => by
      have := UInt64.le_iff_toNat_le.mp h; omega
    simp only [hhi_not, ↓reduceIte]
    set q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
    have hq_lt : q.toNat < 2 ^ 61 := hq_lt_of_hi hi lo hhi_lt
    have hlimU : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U.toNat = 2 ^ 61 := by decide
    have hnot_lim : ¬(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U < q) := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h; omega
    have h0I : (0 : Int64).toInt = 0 := rfl
    have hxnl : ¬(x < (0 : Int64)) := fun h => by have := Int64.lt_iff_toInt_lt.mp h; omega
    have hynl : ¬(y < (0 : Int64)) := fun h => by have := Int64.lt_iff_toInt_lt.mp h; omega
    simp only [hxnl, hynl, decide_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnot_lim]
    intro heq; have hI := congrArg Int64.toInt heq
    rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (by omega), DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48_toInt_eq] at hI
    omega
  have hno_cl : ∀ (x y : Int64), 0 ≤ x.toInt → x.toInt ≤ 2 ^ 48 → 0 ≤ y.toInt → y.toInt < 2 ^ 61 →
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil x y ≠ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 := by
    intro x y hx0 hx1 hy0 hy1
    have hdef : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil x y =
        let neg := (x < (0 : Int64)) != (y < (0 : Int64))
        let (hi, lo) := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 x) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 y)
        if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MAX_HI_MUL ≤ hi then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48
        else
          let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
          let hasRem := (lo &&& DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MASK48) != (0 : UInt64)
          if neg then
            if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U < q then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 else 0 - q.toInt64
          else
            let qHi := if hasRem then q + (1 : UInt64) else q
            if DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U < qHi then DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48 else qHi.toInt64 := rfl
    rw [hdef]
    have hspec := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U_spec (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 x) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 y)
    rcases hmul : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul128U (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 x) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 y) with ⟨hi, lo⟩
    rw [hmul] at hspec; dsimp only [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.val128U] at hspec ⊢
    have hux : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 x).toNat ≤ 2 ^ 48 := by
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (by omega)]; omega
    have huy : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64 y).toNat ≤ 2 ^ 61 - 1 := by
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.absU64_spec (by omega)]; omega
    have hprod_lt : hi.toNat * 2 ^ 64 + lo.toNat < 2 ^ 45 * 2 ^ 64 := by
      have h1 : hi.toNat * 2 ^ 64 + lo.toNat ≤ 2 ^ 48 * (2 ^ 61 - 1) :=
        hspec.le.trans (Nat.mul_le_mul hux huy)
      have h2 : 2 ^ 48 * (2 ^ 61 - 1) < 2 ^ 45 * 2 ^ 64 := by norm_num
      omega
    have hmax : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MAX_HI_MUL.toNat = 2 ^ 45 := by decide
    have hhi_lt : hi.toNat < 2 ^ 45 := by omega
    have hhi_not : ¬(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MAX_HI_MUL ≤ hi) := fun h => by
      have := UInt64.le_iff_toNat_le.mp h; omega
    simp only [hhi_not, ↓reduceIte]
    set q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
    have hq_lt : q.toNat < 2 ^ 61 := hq_lt_of_hi hi lo hhi_lt
    have hlimU : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U.toNat = 2 ^ 61 := by decide
    have hq1_nat : (q + (1 : UInt64)).toNat = q.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
    have hnot_lim : ¬(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U < q) := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h; omega
    have hnot_lim1 : ¬(DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48U < q + (1 : UInt64)) := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h; omega
    have h0I : (0 : Int64).toInt = 0 := rfl
    have hxnl : ¬(x < (0 : Int64)) := fun h => by have := Int64.lt_iff_toInt_lt.mp h; omega
    have hynl : ¬(y < (0 : Int64)) := fun h => by have := Int64.lt_iff_toInt_lt.mp h; omega
    simp only [hxnl, hynl, decide_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hrem : ((lo &&& DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.MASK48) != (0 : UInt64)) = true
    · simp only [hrem, ↓reduceIte, hnot_lim1]
      intro heq; have hI := congrArg Int64.toInt heq
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (by omega), hq1_nat,
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48_toInt_eq] at hI; omega
    · simp only [hrem, Bool.false_eq_true, ↓reduceIte, hnot_lim]
      intro heq; have hI := congrArg Int64.toInt heq
      rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.uint64_toInt64_toInt (by omega),
        DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48_toInt_eq] at hI; omega
  have hnf := hno_fl a.lo b.lo ha0 (by omega) hb0 (by omega)
  have hnc := hno_cl a.hi b.hi (by omega) (by omega) (by omega) (by omega)
  have hnf_b : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor a.lo b.lo == DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48) = false :=
    beq_false_of_ne hnf
  have hnc_b : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil a.hi b.hi == DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.OVERFLOW48) = false :=
    beq_false_of_ne hnc
  simp only [hnf_b, hnc_b, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hfs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor_spec (a := a.lo) (b := b.lo) (by omega) (by omega) hnf
  have hcs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil_spec (a := a.hi) (b := b.hi) (by omega) (by omega) hnc
  have hprod_le : a.lo.toInt * b.lo.toInt ≤ a.hi.toInt * b.hi.toInt := by nlinarith
  have hf_le_c : (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor a.lo b.lo).toInt ≤
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil a.hi b.hi).toInt := by nlinarith [hfs.2.2.1, hcs.2.2.1]
  have hlim := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq
  have hnlim := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48_toInt_eq
  have hlo_ge : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.NEG_LIM48 ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor a.lo b.lo :=
    Int64.le_iff_toInt_le.mpr (by omega)
  have hlo_le_hi : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Floor a.lo b.lo ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil a.hi b.hi :=
    Int64.le_iff_toInt_le.mpr hf_le_c
  have hhi_le : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mul48Ceil a.hi b.hi ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48 :=
    Int64.le_iff_toInt_le.mpr (by omega)
  unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mkChecked
  simp only [hlo_ge, hlo_le_hi, hhi_le, decide_true, Bool.and_self, ↓reduceIte]
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_iff]
  exact ⟨Int64.le_iff_toInt_le.mp hlo_ge, Int64.le_iff_toInt_le.mp hlo_le_hi, Int64.le_iff_toInt_le.mp hhi_le⟩

private theorem nk48_sym_box_encloses_valid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {y x : ℝ}
    (ha : nk48Encloses a y) (haV : a.isValid = true) (hlo : -y ≤ x) (hhi : x ≤ y) :
    nk48Encloses ⟨-a.hi, a.hi⟩ x := by
  have haB := nk48_le_of_valid ha haV
  have hb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact haV)
  dsimp only [trIv48] at hb
  have hneg : (-a.hi).toInt = -a.hi.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_neg (by omega)
  exact nk48_encloses_of_contains ⟨by dsimp [trIv48]; rw [hneg, Int.cast_neg, neg_div]; linarith [haB.2],
    by dsimp [trIv48]; exact hhi.trans haB.2⟩

private theorem nk48_neg_hi_zero_encloses_valid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {y x : ℝ}
    (ha : nk48Encloses a y) (haV : a.isValid = true) (hlo : -y ≤ x) (hhi : x ≤ 0) :
    nk48Encloses ⟨-a.hi, 0⟩ x := by
  have haB := nk48_le_of_valid ha haV
  have hb := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact haV)
  dsimp only [trIv48] at hb
  have hneg : (-a.hi).toInt = -a.hi.toInt :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.int64_toInt_neg (by omega)
  exact nk48_encloses_of_contains ⟨by dsimp [trIv48]; rw [hneg, Int.cast_neg, neg_div]; linarith [haB.2],
    by dsimp [trIv48]; simpa using hhi⟩

private theorem nk48_zero_hi_encloses_valid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {y x : ℝ}
    (ha : nk48Encloses a y) (haV : a.isValid = true) (hlo : 0 ≤ x) (hhi : x ≤ y) :
    nk48Encloses ⟨0, a.hi⟩ x := by
  have haB := nk48_le_of_valid ha haV
  exact nk48_encloses_of_contains ⟨by dsimp [trIv48]; simpa using hlo, by dsimp [trIv48]; exact hhi.trans haB.2⟩

private theorem nk48_div {a b r : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x y : ℝ}
    (hx : nk48Encloses a x) (hy : nk48Encloses b y)
    (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.div a b = some r) :
    nk48Mem (x / y) r ∧ y ≠ 0 := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.div (trIv48 a) (trIv48 b) = some (trIv48 r) := by
    rw [← trIv48_div, h]; rfl
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.div_sound hx hy h'
  exact ⟨⟨hs.2.1, hs.2.2⟩, hs.1⟩

private theorem nk48_sqrt {a r : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt a = some r) :
    nk48Encloses r (Real.sqrt x) ∧ 0 ≤ x := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt (trIv48 a) = some (trIv48 r) := by
    rw [← trIv48_sqrt, h]; rfl
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sqrt_sound hx h'
  exact ⟨hs.2, hs.1⟩

private theorem nk48_quadRange {aIv bIv xIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a b x : ℝ}
    (ha : nk48Encloses aIv a) (hb : nk48Encloses bIv b) (hx : nk48Encloses xIv x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.quadRange aIv bIv xIv) (a * x ^ 2 + b * x) := by
  unfold nk48Encloses; rw [trIv48_quadRange]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quadRange_encloses ha hb hx

private theorem nk48_qcEval {aIv bIv xIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a b x : ℝ}
    (ha : nk48Encloses aIv a) (hb : nk48Encloses bIv b) (hx : nk48Encloses xIv x) :
    nk48Encloses ((NativeKernel.VoronoiK2.Iv48Core.mkQuadCoeff48 aIv bIv).eval xIv) (a * x ^ 2 + b * x) := by
  unfold nk48Encloses; rw [trIv48_qcEval, trQC48_mkQuadCoeff48]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.QuadCoeff48.eval_encloses
    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mkQuadCoeff48_valid ha hb) hx

private theorem nk48_qcEvalPt {aIv bIv xIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a b x : ℝ}
    (ha : nk48Encloses aIv a) (hb : nk48Encloses bIv b) (hx : nk48Encloses xIv x) :
    nk48Encloses ((NativeKernel.VoronoiK2.Iv48Core.mkQuadCoeff48 aIv bIv).evalPt xIv) (a * x ^ 2 + b * x) := by
  unfold nk48Encloses; rw [trIv48_qcEvalPt, trQC48_mkQuadCoeff48]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.QuadCoeff48.evalPt_encloses
    (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.mkQuadCoeff48_valid ha hb) hx

private theorem nk48_sinCosPt (r : Int64) :
    nk48Mem (Real.sin ((r.toInt : ℝ) / S48R)) (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).1 ∧
    nk48Mem (Real.cos ((r.toInt : ℝ) / S48R)) (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt r).2 := by
  unfold nk48Mem
  rw [trIv48_sinCosPt_fst, trIv48_sinCosPt_snd]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosPt_mem r

private theorem nk48_sinCosIv {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Mem (Real.sin x) (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv a).1 ∧
    nk48Mem (Real.cos x) (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv a).2 := by
  unfold nk48Mem
  rw [pair_eq_fst (trIv48_sinCosIv a), pair_eq_snd (trIv48_sinCosIv a)]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sinCosIv_mem hx

private theorem nk48_sin {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.sin a) (Real.sin x) := by
  unfold nk48Encloses; rw [trIv48_sin]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sin_encloses hx

private theorem nk48_cos {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.cos a) (Real.cos x) := by
  unfold nk48Encloses; rw [trIv48_cos]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.cos_encloses hx

private theorem nk48_sinCosWithDouble {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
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

private theorem nk48_atan {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ} (hx : nk48Encloses a x) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.atan a) (Real.arctan x) := by
  unfold nk48Encloses; rw [trIv48_atan]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atan_encloses hx

private theorem nk48_atanPt {y : Int64} (hy : -(2 ^ 63 : Int) < y.toInt) :
    nk48Mem (Real.arctan ((y.toInt : ℝ) / S48R)) (NativeKernel.VoronoiK2.Iv48Core.Iv48.atanPt y) := by
  unfold nk48Mem; rw [trIv48_atanPt]; exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.atanPt_mem hy

private theorem nk48_acos {a r : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hx : nk48Encloses a x) (h : NativeKernel.VoronoiK2.Iv48Core.Iv48.acos a = some r) :
    nk48Mem (Real.arccos x) r ∧ -1 ≤ x ∧ x ≤ 1 := by
  have h' : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.acos (trIv48 a) = some (trIv48 r) := by
    rw [← trIv48_acos, h]; rfl
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.acos_sound hx h'
  exact ⟨hs.2.2, hs.1, hs.2.1⟩

private theorem nk48_sincIv {dIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hd : nk48Contains dIv d) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.sincIv dIv) (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d) := by
  unfold nk48Encloses; rw [trIv48_sincIv]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincIv_encloses hd0 hd1 hd

private theorem nk48_sincLo {hi : Int64} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hhi : d ≤ (hi.toInt : ℝ) / S48R) :
    ((NativeKernel.VoronoiK2.Iv48Core.Iv48.sincLo hi).toInt : ℝ) / S48R ≤ DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal d := by
  rw [nk48_sincLo_eq]
  exact (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.sincLo_sound hd0 hd1 hhi).2.2

private theorem nk48_quadMax01Upper {aIv bIv : NativeKernel.VoronoiK2.Iv48Core.Iv48} {qMax : Int64}
    {a b ρ : ℝ}
    (ha : nk48Encloses aIv a) (hb : nk48Encloses bIv b)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq : NativeKernel.VoronoiK2.Iv48Core.Iv48.quadMax01Upper aIv bIv = some qMax) :
    a * ρ ^ 2 + b * ρ ≤ (qMax.toInt : ℝ) / S48R ∧ qMax.toInt ≤ 2305843009213693952 := by
  rw [nk48_quadMax01Upper_eq] at hq
  have hs := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.quadMax01Upper_sound ha hb hρ0 hρ1 hq
  exact ⟨hs.2.2, by rw [← DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.LIM48_toInt_eq]; exact hs.2.1⟩

private theorem nk48_split_cover {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (h : nk48Contains a x) : nk48Contains a.split.1 x ∨ nk48Contains a.split.2 x := by
  have hs := trIv48_split a
  have hc := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.split_cover48 h
  unfold nk48Contains
  rwa [hs.1, hs.2]

private theorem nk48_mvtAnchor_mem {iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48} (hord : iv.lo ≤ iv.hi) :
    iv.lo ≤ NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor iv g ∧
    NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor iv g ≤ iv.hi := by
  rw [nk48_mvtAnchor_eq]
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtAnchor_mem hord

private theorem nk48_mvtRem_bound {iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a : Int64}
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

private theorem nk48_mvtRem_sound {iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a : Int64}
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

private theorem nk48_mvtRem_zero_hi_le_zero {iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a : Int64}
    (ha : iv.lo ≤ a ∧ a ≤ iv.hi) (hv : iv.isValid = true) (hg : g.isValid = true)
    (hrem : NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a = 0)
    (hlo : a.toInt < iv.hi.toInt) : g.hi.toInt ≤ 0 := by
  rw [nk48_mvtRem_eq] at hrem
  have hv' : (trIv48 iv).isValid = true := by rw [← trIv48_isValid]; exact hv
  have hg' : (trIv48 g).isValid = true := by rw [← trIv48_isValid]; exact hg
  have hlt : (trIv48 iv).lo ≤ a ∧ a < (trIv48 iv).hi := ⟨ha.1, Int64.lt_iff_toInt_lt.mpr hlo⟩
  exact Int64.le_iff_toInt_le.mp (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem_zero_hi_le_zero hv' hg' hlt hrem)

private theorem nk48_mvtRem_zero_lo_ge_zero {iv g : NativeKernel.VoronoiK2.Iv48Core.Iv48} {a : Int64}
    (ha : iv.lo ≤ a ∧ a ≤ iv.hi) (hv : iv.isValid = true) (hg : g.isValid = true)
    (hrem : NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem iv g a = 0)
    (hlo : iv.lo.toInt < a.toInt) : 0 ≤ g.lo.toInt := by
  rw [nk48_mvtRem_eq] at hrem
  have hv' : (trIv48 iv).isValid = true := by rw [← trIv48_isValid]; exact hv
  have hg' : (trIv48 g).isValid = true := by rw [← trIv48_isValid]; exact hg
  have hlt : (trIv48 iv).lo < a ∧ a ≤ (trIv48 iv).hi := ⟨Int64.lt_iff_toInt_lt.mpr hlo, ha.2⟩
  exact Int64.le_iff_toInt_le.mp (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.mvtRem_zero_lo_ge_zero hv' hg' hlt hrem)

private theorem nk48_contains_of_le {a : NativeKernel.VoronoiK2.Iv48Core.Iv48} {x : ℝ}
    (hlo : (a.lo.toInt : ℝ) / S48R ≤ x) (hhi : x ≤ (a.hi.toInt : ℝ) / S48R) :
    nk48Contains a x := ⟨hlo, hhi⟩

private theorem nk48_int64_toReal_le {a b : Int64} (h : a ≤ b) :
    (a.toInt : ℝ) / S48R ≤ (b.toInt : ℝ) / S48R :=
  div_le_div_of_nonneg_right (by exact_mod_cast Int64.le_iff_toInt_le.mp h)
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.le

private theorem nk48_bound_le_S {b48I boundRaw : Int}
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

private theorem nk48_val_eq_mul65536_S (b48 : Int64) :
    (b48.toInt : ℝ) / S48R = ((b48.toInt * 65536 : Int) : ℝ) / (S : ℝ) := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S_eq_S48R_mul, Int.cast_mul, Int.cast_ofNat]
  have hpos := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos.ne'
  field_simp

/-- Direct soundness of `evalEtaBranch48` (shared by `PadIv48` and `BoundaryIv48`). -/
private theorem evalEtaBranch48_sound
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

/-! ## Section 3: Direct Soundness of `autoCheckPadBudget` (`PadIv48` + S64 Fallback) -/

private def trPadIv (p : NativeKernel.VoronoiK2.PadIv) : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.FastPadIv :=
  { cConst := trFIv p.cConst, cConst2 := trFIv p.cConst2
    cTheta := trFIv p.cTheta, cTheta2 := trFIv p.cTheta2
    cThetaA := trFIv p.cThetaA, cThetaD := trFIv p.cThetaD
    lxAD := trFIv p.lxAD, leAD := trFIv p.leAD
    lxD := trFIv p.lxD, leD := trFIv p.leD
    lxA := trFIv p.lxA, leA := trFIv p.leA
    areaSgn := p.areaSgn }

private theorem trPadIv_toIv (sp : PadSpec) :
    trPadIv (toNKPadSpec sp).toIv = DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv sp := by
  unfold NativeKernel.VoronoiK2.PadSpec.toIv DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv toNKPadSpec trPadIv
  dsimp only
  simp only [trFIv_mulRatPi, trFIv_ofRat, ratNeg_eq_neg]
  cases sp.ccw <;> rfl

private theorem trFIv_evalPadObjFast (sp : PadSpec)
    (uIv vIv thIv wIv : NativeKernel.VoronoiK2.FixedIv) (branch : Nat)
    (thAng : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.evalPadObjFast (toNKPadSpec sp).toIv uIv vIv thIv wIv branch thAng) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalPadObjFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv sp)
        (trFIv uIv) (trFIv vIv) (trFIv thIv) (trFIv wIv) branch (trFIv thAng) := by
  have hto := trPadIv_toIv sp
  have hleAD : (toNKPadSpec sp).toIv.leAD.lo ≤ (toNKPadSpec sp).toIv.leAD.hi := nk_ordered_ofRat sp.leAD
  have hleD : (toNKPadSpec sp).toIv.leD.lo ≤ (toNKPadSpec sp).toIv.leD.hi := nk_ordered_ofRat sp.leD
  have hleA : (toNKPadSpec sp).toIv.leA.lo ≤ (toNKPadSpec sp).toIv.leA.hi := nk_ordered_ofRat sp.leA
  rw [NativeKernel.VoronoiK2.evalPadObjFast.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalPadObjFast.eq_def, ← hto]
  dsimp only [trPadIv]
  cases (branch == 2)
  · rw [ite_bfalse, ite_bfalse]
    simp only [trFIv_add, trFIv_mul, trFIv_scaleInt, trFIv_sincIv,
      trFIv_quadRange_of_ordered hleAD, trFIv_quadRange_of_ordered hleD, trFIv_quadRange_of_ordered hleA]
  · rw [ite_btrue, ite_btrue]
    simp only [trFIv_add, trFIv_mul, trFIv_scaleInt, trFIv_sincIv,
      trFIv_quadRange_of_ordered hleAD, trFIv_quadRange_of_ordered hleD, trFIv_quadRange_of_ordered hleA]

private theorem trFIv_evalPadObjPoint (sp : PadSpec)
    (uIv vIv thIv st wIv : NativeKernel.VoronoiK2.FixedIv) (branch : Nat)
    (thAng : NativeKernel.VoronoiK2.FixedIv) :
    trFIv (NativeKernel.VoronoiK2.evalPadObjPoint (toNKPadSpec sp).toIv uIv vIv thIv st wIv branch thAng) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalPadObjPoint (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv sp)
        (trFIv uIv) (trFIv vIv) (trFIv thIv) (trFIv st) (trFIv wIv) branch (trFIv thAng) := by
  have hto := trPadIv_toIv sp
  have hleAD : (toNKPadSpec sp).toIv.leAD.lo ≤ (toNKPadSpec sp).toIv.leAD.hi := nk_ordered_ofRat sp.leAD
  have hleD : (toNKPadSpec sp).toIv.leD.lo ≤ (toNKPadSpec sp).toIv.leD.hi := nk_ordered_ofRat sp.leD
  have hleA : (toNKPadSpec sp).toIv.leA.lo ≤ (toNKPadSpec sp).toIv.leA.hi := nk_ordered_ofRat sp.leA
  rw [NativeKernel.VoronoiK2.evalPadObjPoint.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalPadObjPoint.eq_def, ← hto]
  dsimp only [trPadIv]
  cases (branch == 2)
  · rw [ite_bfalse, ite_bfalse]
    simp only [trFIv_add, trFIv_mul, trFIv_scaleInt,
      trFIv_quadRange_of_ordered hleAD, trFIv_quadRange_of_ordered hleD, trFIv_quadRange_of_ordered hleA]
  · rw [ite_btrue, ite_btrue]
    simp only [trFIv_add, trFIv_mul, trFIv_scaleInt,
      trFIv_quadRange_of_ordered hleAD, trFIv_quadRange_of_ordered hleD, trFIv_quadRange_of_ordered hleA]

private theorem trFIv_evalPadGrad3 (sp : PadSpec)
    (uIv vIv st ct dxA dxD dyA dyD w2Iv wIv : NativeKernel.VoronoiK2.FixedIv) :
    Option.map (fun g => (trFIv g.1, trFIv g.2.1, trFIv g.2.2))
      (NativeKernel.VoronoiK2.evalPadGrad3Iv (toNKPadSpec sp).toIv uIv vIv st ct dxA dxD dyA dyD w2Iv wIv) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalPadGrad3Fast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv sp)
      (trFIv uIv) (trFIv vIv) (trFIv st) (trFIv ct) (trFIv dxA) (trFIv dxD)
      (trFIv dyA) (trFIv dyD) (trFIv w2Iv) (trFIv wIv) := by
  have hto := trPadIv_toIv sp
  rw [NativeKernel.VoronoiK2.evalPadGrad3Iv.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalPadGrad3Fast.eq_def, ← hto]
  dsimp only [trPadIv]
  have hi1 := trFIv_inv w2Iv
  have hi2 := trFIv_inv wIv
  cases h1 : NativeKernel.VoronoiK2.FixedIv.inv w2Iv <;>
  cases h2 : NativeKernel.VoronoiK2.FixedIv.inv wIv
  all_goals
    rw [h1] at hi1; rw [h2] at hi2
    dsimp only [Option.map] at hi1 hi2
    rw [← hi1, ← hi2]
  · rfl
  · rfl
  · rfl
  · dsimp only [Option.map]
    simp only [trFIv_add, trFIv_mul, trFIv_scaleInt, trFIv_inter, trFIv_neg, trFIv_hi, nk_S_eq]
    rw [trFIv_hi_eq (trFIv_mul vIv _)]
    rfl

private theorem trFIv_evalPadAnchor (sp : PadSpec) (branch : Nat) (au av at_ : Int) :
    Option.map trFIv (NativeKernel.VoronoiK2.evalPadAnchorIv (toNKPadSpec sp).toIv branch au av at_) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalPadAnchorIv (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv sp) branch au av at_ := by
  rw [NativeKernel.VoronoiK2.evalPadAnchorIv.eq_def, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalPadAnchorIv.eq_def]
  have hpt := trFIv_sinCosPtFast at_
  have hstOrd := (nk_ordered_sinCosPtFast at_).1
  have hst2Ord : (NativeKernel.VoronoiK2.FixedIv.sin
      (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.point at_) 2)).lo ≤
      (NativeKernel.VoronoiK2.FixedIv.sin
      (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.point at_) 2)).hi :=
    (nk_ordered_sinCosIvFast (ordered_divPosInt (a := FixedIv.point at_) le_rfl (by norm_num))).1
  have hduOrd : (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.point au)
      (NativeKernel.VoronoiK2.FixedIv.point av)).lo ≤ _ := nk_ordered_sub le_rfl le_rfl
  have hdxAOrd : (NativeKernel.VoronoiK2.FixedIv.add _ (NativeKernel.VoronoiK2.FixedIv.scaleInt 2
      (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.point av)
        (NativeKernel.VoronoiK2.FixedIv.sq _)))).lo ≤ _ :=
    nk_ordered_add hduOrd (nk_ordered_scaleInt 2 (nk_ordered_mul le_rfl (nk_ordered_sq hst2Ord)))
  have hdyAOrd : (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.point av)
      (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast at_).1).lo ≤ _ := nk_ordered_mul le_rfl hstOrd
  have hdyDOrd : (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.point au)
      (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast at_).1).lo ≤ _ := nk_ordered_mul le_rfl hstOrd
  set w2NK := NativeKernel.VoronoiK2.FixedIv.clampNonneg (NativeKernel.VoronoiK2.FixedIv.add
    (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.point au) (NativeKernel.VoronoiK2.FixedIv.point av)))
    (NativeKernel.VoronoiK2.FixedIv.scaleInt 4 (NativeKernel.VoronoiK2.FixedIv.mul
      (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.point au) (NativeKernel.VoronoiK2.FixedIv.point av))
      (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.point at_) 2))))))
  have hsq := trFIv_sqrt w2NK
  have hw2Eq : trFIv w2NK = FixedIv.clampNonneg (FixedIv.add
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.sub (FixedIv.point au) (FixedIv.point av)))
      (FixedIv.scaleInt 4 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (FixedIv.point au) (FixedIv.point av))
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast (FixedIv.divPosInt (FixedIv.point at_) 2)))))) := by
    simp only [w2NK, trFIv_clampNonneg, trFIv_add, trFIv_sq, trFIv_sub, trFIv_point,
      trFIv_scaleInt, trFIv_mul, trFIv_sin, trFIv_divPosInt]
  rw [hw2Eq] at hsq
  dsimp (config := { iota := false, proj := false }) only
  cases hsw : NativeKernel.VoronoiK2.FixedIv.sqrt w2NK with
  | none => rw [hsw] at hsq; dsimp only [Option.map] at hsq; rw [← hsq]; rfl
  | some wIv =>
    rw [hsw] at hsq; dsimp only [Option.map] at hsq; rw [← hsq]
    have hd1 := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.add
      (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.point au) (NativeKernel.VoronoiK2.FixedIv.point av))
      (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.point av)
        (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.point at_) 2)))))) hdyAOrd
    have hd2 := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.add
      (NativeKernel.VoronoiK2.FixedIv.neg (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.point au) (NativeKernel.VoronoiK2.FixedIv.point av)))
      (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.point au)
        (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.point at_) 2)))))) hdyDOrd
    have hd3 := trFIv_div_of_ordered (b := NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.point av)
      (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast at_).1) hdxAOrd
    simp only [trFIv_add, trFIv_sub, trFIv_neg, trFIv_point, trFIv_scaleInt, trFIv_mul, trFIv_sq,
      trFIv_sin, trFIv_divPosInt, pair_eq_fst hpt] at hd1 hd2 hd3
    dsimp only
    cases hb1 : (branch == 1)
    · rw [ite_bfalse, ite_bfalse]
      cases hb2 : (branch == 2)
      · rw [ite_bfalse, ite_bfalse]
        cases hb3 : (branch == 3)
        · rw [ite_bfalse, ite_bfalse]; rfl
        · rw [ite_btrue, ite_btrue]
          cases hm3 : NativeKernel.VoronoiK2.FixedIv.div _ _ with
          | none => rw [hm3] at hd3; dsimp only [Option.map] at hd3; rw [← hd3]; rfl
          | some q =>
            rw [hm3] at hd3; dsimp only [Option.map] at hd3; rw [← hd3]
            dsimp only [Option.map]
            rw [trFIv_evalPadObjPoint, trFIv_point, trFIv_point, trFIv_point, pair_eq_fst hpt,
                trFIv_clamp, trFIv_sub, trFIv_halfPi, trFIv_atan, nk_piHi_eq]
      · rw [ite_btrue, ite_btrue]
        cases hm2 : NativeKernel.VoronoiK2.FixedIv.div _ _ with
        | none => rw [hm2] at hd2; dsimp only [Option.map] at hd2; rw [← hd2]; rfl
        | some q =>
          rw [hm2] at hd2; dsimp only [Option.map] at hd2; rw [← hd2]
          dsimp only [Option.map]
          rw [trFIv_evalPadObjPoint, trFIv_point, trFIv_point, trFIv_point, pair_eq_fst hpt,
              trFIv_clamp, trFIv_atan, nk_piHi_eq]
    · rw [ite_btrue, ite_btrue]
      cases hm1 : NativeKernel.VoronoiK2.FixedIv.div _ _ with
      | none => rw [hm1] at hd1; dsimp only [Option.map] at hd1; rw [← hd1]; rfl
      | some q =>
    rw [hm1] at hd1; dsimp only [Option.map] at hd1; rw [← hd1]
    dsimp only [Option.map]
    rw [trFIv_evalPadObjPoint, trFIv_point, trFIv_point, trFIv_point, pair_eq_fst hpt,
        trFIv_clamp, trFIv_atan, nk_piHi_eq]

private theorem trStepRes_ite {α β : Type} (f : α → β) {p q : Prop} [Decidable p] [Decidable q]
    {a1 a2 : NativeKernel.VoronoiK2.StepRes α} {b1 b2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes β}
    (hpq : p ↔ q) (ht : p → trStepRes f a1 = b1) (hf : ¬p → trStepRes f a2 = b2) :
    trStepRes f (if p then a1 else a2) = (if q then b1 else b2) := by
  by_cases hp : p
  · have hq : q := hpq.mp hp
    simp only [hp, hq, ↓reduceIte]; exact ht hp
  · have hq : ¬q := fun h => hp (hpq.mpr h)
    simp only [hp, hq, ↓reduceIte]; exact hf hp

private theorem ite_nat_congr {p q : Prop} [Decidable p] [Decidable q] {a1 a2 b1 b2 : Nat}
    (hpq : p ↔ q) (h1 : a1 = b1) (h2 : a2 = b2) :
    (if p then a1 else a2) = (if q then b1 else b2) := by
  by_cases hp : p
  · have hq := hpq.mp hp; simp only [hp, hq, ↓reduceIte, h1]
  · have hq : ¬q := fun h => hp (hpq.mpr h); simp only [hp, hq, ↓reduceIte, h2]

private theorem trStepRes_padStepBox (sp : PadSpec) (boundRaw : Int) (b : NativeKernel.VoronoiK2.Box3) :
    trStepRes trBox3 (NativeKernel.VoronoiK2.padStepBox (toNKPadSpec sp).toIv boundRaw b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.padStepBox (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv sp) boundRaw (trBox3 b) := by
  change trStepRes trBox3 (NativeKernel.VoronoiK2.padStepBox (toNKPadSpec sp).toIv boundRaw b) =
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.padStepBox (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv sp) boundRaw ⟨trFIv b.x, trFIv b.y, trFIv b.z⟩
  unfold NativeKernel.VoronoiK2.padStepBox DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.padStepBox
  refine trStepRes_ite trBox3
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; rfl) (fun _ => rfl) fun hc1 => ?_
  have hbx : b.x.lo ≤ b.x.hi := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hc1; exact hc1.1.1
  have hby : b.y.lo ≤ b.y.hi := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hc1; exact hc1.1.2
  have hbz : b.z.lo ≤ b.z.hi := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hc1; exact hc1.2
  refine trStepRes_ite trBox3
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; simp only [trFIv, nk_S_eq]) (fun _ => rfl) fun _ => ?_
  have hsc := trFIv_sinCosIvFast b.z
  have hscOrd := nk_ordered_sinCosIvFast hbz
  rcases hsc1 : NativeKernel.VoronoiK2.FixedIv.sinCosIvFast b.z with ⟨st1, ct1⟩
  rcases hsc2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (trFIv b.z) with ⟨st2, ct2⟩
  rw [hsc1, hsc2] at hsc; rw [hsc1] at hscOrd
  have hstEq : trFIv st1 = st2 := (Prod.mk.inj hsc).1
  have hctEq : trFIv ct1 = ct2 := (Prod.mk.inj hsc).2
  change trStepRes trBox3 (match NativeKernel.VoronoiK2.FixedIv.sinCosIvFast b.z with | (st, ct) => _) =
    (match DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinCosIvFast (trFIv b.z) with | (st, ct) => _)
  rw [hsc1, hsc2]; dsimp only
  have hst2Ord : (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt b.z 2)).lo ≤ _ :=
    (nk_ordered_sinCosIvFast (ordered_divPosInt (a := trFIv b.z) hbz (by norm_num))).1
  set w2NK := NativeKernel.VoronoiK2.FixedIv.clampNonneg (NativeKernel.VoronoiK2.FixedIv.add
    (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sub b.x b.y))
    (NativeKernel.VoronoiK2.FixedIv.scaleInt 4 (NativeKernel.VoronoiK2.FixedIv.mul
      (NativeKernel.VoronoiK2.FixedIv.mul b.x b.y)
      (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt b.z 2))))))
  have hsq := trFIv_sqrt w2NK
  have hw2Eq : trFIv w2NK = FixedIv.clampNonneg (FixedIv.add
      (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (FixedIv.sub (trFIv b.x) (trFIv b.y)))
      (FixedIv.scaleInt 4 (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulFast (trFIv b.x) (trFIv b.y))
        (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sqFast (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sinFast (FixedIv.divPosInt (trFIv b.z) 2)))))) := by
    simp only [w2NK, trFIv_clampNonneg, trFIv_add, trFIv_sq, trFIv_sub, trFIv_scaleInt,
      trFIv_mul, trFIv_sin, trFIv_divPosInt]
  rw [hw2Eq] at hsq
  have hsplitW : trStepRes trBox3 (NativeKernel.VoronoiK2.StepRes.split
      (if (decide (b.x.hi - b.x.lo ≥ b.y.hi - b.y.lo) && decide (b.x.hi - b.x.lo ≥ b.z.hi - b.z.lo)) = true then 0
       else if b.y.hi - b.y.lo ≥ b.z.hi - b.z.lo then 1 else 2) b) =
      DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.StepRes.split
      (if (decide ((trFIv b.x).hi - (trFIv b.x).lo ≥ (trFIv b.y).hi - (trFIv b.y).lo) &&
           decide ((trFIv b.x).hi - (trFIv b.x).lo ≥ (trFIv b.z).hi - (trFIv b.z).lo)) = true then 0
       else if (trFIv b.y).hi - (trFIv b.y).lo ≥ (trFIv b.z).hi - (trFIv b.z).lo then 1 else 2)
      ⟨trFIv b.x, trFIv b.y, trFIv b.z⟩ := rfl
  cases hsw : NativeKernel.VoronoiK2.FixedIv.sqrt w2NK with
  | none => rw [hsw] at hsq; dsimp only [Option.map] at hsq; rw [← hsq]; rfl
  | some wIv =>
    rw [hsw] at hsq; dsimp only [Option.map] at hsq; rw [← hsq]
    dsimp only
    have hduOrd := nk_ordered_sub hbx hby
    have hdxAOrd := nk_ordered_add hduOrd (nk_ordered_scaleInt 2 (nk_ordered_mul hby (nk_ordered_sq hst2Ord)))
    have hdyAOrd := nk_ordered_mul hby hscOrd.1
    have hdyDOrd := nk_ordered_mul hbx hscOrd.1
    have heta := trFIv_evalEtaBranchFast (dxj := NativeKernel.VoronoiK2.FixedIv.add
      (NativeKernel.VoronoiK2.FixedIv.neg (NativeKernel.VoronoiK2.FixedIv.sub b.x b.y))
      (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul b.x
        (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt b.z 2))))))
      (r2 := w2NK) hdxAOrd hdyAOrd hdyDOrd
    simp only [trFIv_add, trFIv_sub, trFIv_neg, trFIv_scaleInt, trFIv_mul, trFIv_sq,
      trFIv_sin, trFIv_divPosInt, hstEq, hw2Eq] at heta
    rcases he1 : NativeKernel.VoronoiK2.evalEtaBranchFast _ _ _ _ w2NK with ⟨br1, th1⟩
    rcases he2 : DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.evalEtaBranchFast _ _ _ _ _ with ⟨br2, th2⟩
    rw [he1, he2] at heta; dsimp only at heta
    rcases Prod.mk.inj heta with ⟨rfl, hthEq⟩
    dsimp only
    have hnat := trFIv_evalPadObjFast sp b.x b.y b.z wIv br1 th1
    rw [hthEq] at hnat
    refine trStepRes_ite trBox3 (by rw [trFIv_hi_eq hnat]) (fun _ => rfl) fun _ => ?_
    refine trStepRes_ite trBox3
      (by simp only [Bool.and_eq_true, decide_eq_true_eq]; simp only [trFIv, nk_piLo_eq]) ?_ (fun _ => hsplitW)
    intro _
    have hgr := trFIv_evalPadGrad3 sp b.x b.y st1 ct1
      (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sub b.x b.y)
        (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul b.y
          (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt b.z 2))))))
      (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.neg (NativeKernel.VoronoiK2.FixedIv.sub b.x b.y))
        (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul b.x
          (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt b.z 2))))))
      (NativeKernel.VoronoiK2.FixedIv.mul b.y st1)
      (NativeKernel.VoronoiK2.FixedIv.mul b.x st1)
      w2NK wIv
    simp only [trFIv_add, trFIv_sub, trFIv_neg, trFIv_scaleInt, trFIv_mul, trFIv_sq,
      trFIv_sin, trFIv_divPosInt, hstEq, hctEq, hw2Eq] at hgr
    cases hg : NativeKernel.VoronoiK2.evalPadGrad3Iv (toNKPadSpec sp).toIv b.x b.y st1 ct1
      (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.sub b.x b.y)
        (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul b.y
          (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt b.z 2))))))
      (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.neg (NativeKernel.VoronoiK2.FixedIv.sub b.x b.y))
        (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 (NativeKernel.VoronoiK2.FixedIv.mul b.x
          (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.divPosInt b.z 2))))))
      (NativeKernel.VoronoiK2.FixedIv.mul b.y st1)
      (NativeKernel.VoronoiK2.FixedIv.mul b.x st1)
      w2NK wIv with
    | none => rw [hg] at hgr; dsimp only [Option.map] at hgr; rw [← hgr]; rfl
    | some g3 =>
      rcases g3 with ⟨gu, gv, gt⟩
      rw [hg] at hgr; dsimp only [Option.map] at hgr; rw [← hgr]
      dsimp only
      have hanc := trFIv_evalPadAnchor sp br1
        (NativeKernel.VoronoiK2.mvtAnchor b.x gu)
        (NativeKernel.VoronoiK2.mvtAnchor b.y gv)
        (NativeKernel.VoronoiK2.mvtAnchor b.z gt)
      cases ha : NativeKernel.VoronoiK2.evalPadAnchorIv (toNKPadSpec sp).toIv br1
        (NativeKernel.VoronoiK2.mvtAnchor b.x gu)
        (NativeKernel.VoronoiK2.mvtAnchor b.y gv)
        (NativeKernel.VoronoiK2.mvtAnchor b.z gt) with
      | none =>
        rw [ha] at hanc; dsimp only [Option.map] at hanc
        rw [nk_mvtAnchor_eq, nk_mvtAnchor_eq, nk_mvtAnchor_eq] at hanc
        rw [← hanc]; exact hsplitW
      | some va =>
        rw [ha] at hanc; dsimp only [Option.map] at hanc
        rw [nk_mvtAnchor_eq, nk_mvtAnchor_eq, nk_mvtAnchor_eq] at hanc
        rw [← hanc]
        dsimp only
        refine trStepRes_ite trBox3 (by simp only [trFIv, nk_mvtAnchor_eq, nk_mvtRem_eq]) (fun _ => rfl) fun _ => ?_
        refine trStepRes_ite trBox3
          (by simp only [Bool.and_eq_true, decide_eq_true_eq]; simp only [trFIv, nk_mvtAnchor_eq, nk_S_eq, nk_piLo_eq]) (fun _ => rfl) fun _ => ?_
        dsimp only [trStepRes, trBox3]
        congr 1

private theorem nk_autoCheckPadBudget64_sound (sp : PadSpec) {boundRaw : Int} {maxDepth maxBoxes : Nat}
    (h : NativeKernel.VoronoiK2.autoCheckPadBudget64 (toNKPadSpec sp).toIv boundRaw maxDepth maxBoxes = true)
    {u v th thA : ℝ} (hdom : PadDomain u v th thA) :
    padObj sp u v th thA ≤ (boundRaw : ℝ) / (S : ℝ) := by
  unfold NativeKernel.VoronoiK2.autoCheckPadBudget64 at h
  rw [nk_worklist3Aux_eq _ _ (trStepRes_padStepBox sp boundRaw)] at h
  exact DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.autoCheckPadBudget64_sound sp h hdom

/-! ### 3.2 Direct Soundness of `PadIv48` (`padStepBox48` & `autoCheckPadBudget`) -/

private theorem padIv48_coeffs (sp : PadSpec) (p48 : NativeKernel.VoronoiK2.Iv48Core.PadIv48)
    (hp48 : p48 = NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv) :
    nk48Encloses p48.cConst ((if sp.ccw then (sp.pD : ℝ) else 2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi) ∧
    nk48Encloses p48.cConst2
      (((if sp.ccw then (sp.pD : ℝ) else 2 * (sp.pP : ℝ) - (sp.pD : ℝ)) +
        (if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ))) * Real.pi) ∧
    nk48Encloses p48.cTheta (if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)) ∧
    nk48Encloses p48.cTheta2
      ((if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)) -
       (if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ))) ∧
    nk48Encloses p48.cThetaA (if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)) ∧
    nk48Encloses p48.cThetaD (-(if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ))) ∧
    nk48Encloses p48.lxAD (sp.lxAD : ℝ) ∧ nk48Encloses p48.leAD (sp.leAD : ℝ) ∧
    nk48Encloses p48.lxD (sp.lxD : ℝ) ∧ nk48Encloses p48.leD (sp.leD : ℝ) ∧
    nk48Encloses p48.lxA (sp.lxA : ℝ) ∧ nk48Encloses p48.leA (sp.leA : ℝ) ∧
    (p48.areaSgn.toInt : ℝ) = (if sp.ccw then (2 : ℝ) else -2) ∧
    (-(2 ^ 63 : Int) < p48.areaSgn.toInt) := by
  subst hp48
  have hto := trPadIv_toIv sp
  dsimp only [NativeKernel.VoronoiK2.Iv48Core.toPadIv48]
  have hmul : ∀ q : Rat, (DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi q).Contains ((q : ℝ) * Real.pi) :=
    DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.mulRatPi_contains
  have hc1 : (trFIv (toNKPadSpec sp).toIv.cConst).Contains
      ((if sp.ccw then (sp.pD : ℝ) else 2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi) := by
    change (trPadIv (toNKPadSpec sp).toIv).cConst.Contains _; rw [hto]
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv; dsimp only
    cases sp.ccw
    · simpa [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] using hmul ((2 : Rat) * sp.pP - sp.pD)
    · exact hmul sp.pD
  have hc2 : (trFIv (toNKPadSpec sp).toIv.cConst2).Contains
      (((if sp.ccw then (sp.pD : ℝ) else 2 * (sp.pP : ℝ) - (sp.pD : ℝ)) +
        (if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ))) * Real.pi) := by
    change (trPadIv (toNKPadSpec sp).toIv).cConst2.Contains _; rw [hto]
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv; dsimp only
    cases sp.ccw
    · simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] using
        hmul (((2 : Rat) * sp.pP - sp.pD) + (sp.pD - sp.pA))
    · simpa [Rat.cast_add, Rat.cast_sub] using hmul (sp.pD + (sp.pA - sp.pD))
  have hct : (trFIv (toNKPadSpec sp).toIv.cTheta).Contains
      (if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)) := by
    change (trPadIv (toNKPadSpec sp).toIv).cTheta.Contains _; rw [hto]
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv; dsimp only
    cases sp.ccw
    · simpa [Rat.cast_sub] using FixedIv.ofRat_contains (sp.pD - sp.pP)
    · simpa [Rat.cast_sub] using FixedIv.ofRat_contains (sp.pP - sp.pD)
  have hct2 : (trFIv (toNKPadSpec sp).toIv.cTheta2).Contains
      ((if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)) -
       (if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ))) := by
    change (trPadIv (toNKPadSpec sp).toIv).cTheta2.Contains _; rw [hto]
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv; dsimp only
    cases sp.ccw
    · simpa [Rat.cast_sub] using FixedIv.ofRat_contains ((sp.pD - sp.pP) - (sp.pD - sp.pA))
    · simpa [Rat.cast_sub] using FixedIv.ofRat_contains ((sp.pP - sp.pD) - (sp.pA - sp.pD))
  have hctA : (trFIv (toNKPadSpec sp).toIv.cThetaA).Contains
      (if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)) := by
    change (trPadIv (toNKPadSpec sp).toIv).cThetaA.Contains _; rw [hto]
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv; dsimp only
    cases sp.ccw
    · simpa [Rat.cast_sub] using FixedIv.ofRat_contains (sp.pD - sp.pA)
    · simpa [Rat.cast_sub] using FixedIv.ofRat_contains (sp.pA - sp.pD)
  have hctD : (trFIv (toNKPadSpec sp).toIv.cThetaD).Contains
      (-(if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ))) := by
    change (trPadIv (toNKPadSpec sp).toIv).cThetaD.Contains _; rw [hto]
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.toFastPadIv; dsimp only
    cases sp.ccw
    · simpa [Rat.cast_neg, Rat.cast_sub] using FixedIv.ofRat_contains (-(sp.pD - sp.pA))
    · simpa [Rat.cast_neg, Rat.cast_sub] using FixedIv.ofRat_contains (-(sp.pA - sp.pD))
  have hsgn : ((Int64.ofInt (toNKPadSpec sp).toIv.areaSgn).toInt : ℝ) = (if sp.ccw then (2 : ℝ) else -2) ∧
      (-(2 ^ 63 : Int) < (Int64.ofInt (toNKPadSpec sp).toIv.areaSgn).toInt) := by
    unfold NativeKernel.VoronoiK2.PadSpec.toIv toNKPadSpec; dsimp only
    cases sp.ccw
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h : (Int64.ofInt (-2)).toInt = -2 := by decide
      rw [h]; norm_num
    · simp only [↓reduceIte]
      have h : (Int64.ofInt 2).toInt = 2 := by decide
      rw [h]; norm_num
  have hOfR : ∀ q : Rat, (trFIv (NativeKernel.VoronoiK2.FixedIv.ofRat q)).Contains (q : ℝ) := fun q => by
    rw [trFIv_ofRat]; exact FixedIv.ofRat_contains q
  refine ⟨nk48_ofFixedIv hc1, nk48_ofFixedIv hc2, nk48_ofFixedIv hct, nk48_ofFixedIv hct2,
    nk48_ofFixedIv hctA, nk48_ofFixedIv hctD,
    nk48_ofFixedIv (hOfR sp.lxAD), nk48_ofFixedIv (hOfR sp.leAD),
    nk48_ofFixedIv (hOfR sp.lxD), nk48_ofFixedIv (hOfR sp.leD),
    nk48_ofFixedIv (hOfR sp.lxA), nk48_ofFixedIv (hOfR sp.leA),
    hsgn.1, hsgn.2⟩

private theorem chordSq_nonneg_aux {u v th : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ chordSq u v th := by
  unfold chordSq
  have h1 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 4 * u * v * Real.sin (th / 2) ^ 2 := by positivity
  linarith

private theorem evalPadObj48_sound (sp : PadSpec)
    {uIv vIv thIv wIv thAng : NativeKernel.VoronoiK2.Iv48Core.Iv48} {branch : Nat} {u v th thA : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hth0 : 0 ≤ th) (hth1 : th ≤ Real.pi)
    (hu : nk48Encloses uIv u) (hv : nk48Encloses vIv v) (hth : nk48Contains thIv th)
    (hw : nk48Encloses wIv (Real.sqrt (chordSq u v th)))
    (hang : if branch = 2 then nk48Encloses thAng (Real.pi - th - thA) else nk48Encloses thAng thA) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.evalPadObj48
      (NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv) uIv vIv thIv wIv branch thAng)
      (padObj sp u v th thA) := by
  have hc := padIv48_coeffs sp _ rfl
  have hw2_nn : 0 ≤ chordSq u v th := chordSq_nonneg_aux hu0 hv0
  have hsq_w : Real.sqrt (chordSq u v th) ^ 2 = chordSq u v th := Real.sq_sqrt hw2_nn
  have heAD : nk48Encloses ((NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv).qAD.eval wIv)
      ((sp.lxAD : ℝ) * chordSq u v th + (sp.leAD : ℝ) * Real.sqrt (chordSq u v th)) := by
    have h := nk48_qcEval hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hw
    rwa [hsq_w] at h
  have heD := nk48_qcEval hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.1 hv
  have heA := nk48_qcEval hc.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.1 hu
  have hsc := nk48_sincIv hth0 hth1 hth
  have hsinc_mul : th * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal th = Real.sin th := by
    unfold DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal
    by_cases h0 : th = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; exact mul_div_cancel₀ _ h0
  have hs_eq : u * v * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal th * th = u * v * Real.sin th := by
    calc u * v * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal th * th = u * v * (th * DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.sincReal th) := by ring
      _ = u * v * Real.sin th := by rw [hsinc_mul]
  have hareaCoeff := nk48_scaleInt hc.2.2.2.2.2.2.2.2.2.2.2.2.2 (nk48_mul (nk48_mul hu hv) hsc)
  rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.1] at hareaCoeff
  unfold NativeKernel.VoronoiK2.Iv48Core.evalPadObj48
  by_cases hbr : branch = 2
  · simp only [hbr, beq_self_eq_true, ↓reduceIte] at hang ⊢
    have h1 := nk48_add (nk48_add hc.2.1 (nk48_mul (nk48_add hc.2.2.2.1 hareaCoeff) (nk48_encloses_of_contains hth)))
      (nk48_mul hc.2.2.2.2.2.1 hang)
    exact nk48_encloses_of_eq (nk48_add h1 (nk48_add (nk48_add heAD heD) heA)) (by
      unfold padObj; cases sp.ccw <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · linear_combination -2 * hs_eq
      · linear_combination 2 * hs_eq)
  · have hbr_f : (branch == 2) = false := beq_false_of_ne hbr
    simp only [hbr, ↓reduceIte] at hang
    simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
    have h1 := nk48_add (nk48_add hc.1 (nk48_mul (nk48_add hc.2.2.1 hareaCoeff) (nk48_encloses_of_contains hth)))
      (nk48_mul hc.2.2.2.2.1 hang)
    exact nk48_encloses_of_eq (nk48_add h1 (nk48_add (nk48_add heAD heD) heA)) (by
      unfold padObj; cases sp.ccw <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · linear_combination -2 * hs_eq
      · linear_combination 2 * hs_eq)

private theorem evalPadObjPt48_sound (sp : PadSpec)
    {uIv vIv thIv stIv wIv thAng : NativeKernel.VoronoiK2.Iv48Core.Iv48} {branch : Nat} {u v th thA : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hu : nk48Encloses uIv u) (hv : nk48Encloses vIv v) (hth : nk48Encloses thIv th)
    (hst : nk48Encloses stIv (Real.sin th)) (hw : nk48Encloses wIv (Real.sqrt (chordSq u v th)))
    (hang : if branch = 2 then nk48Encloses thAng (Real.pi - th - thA) else nk48Encloses thAng thA) :
    nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.evalPadObjPt48
      (NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv) uIv vIv thIv stIv wIv branch thAng)
      (padObj sp u v th thA) := by
  have hc := padIv48_coeffs sp _ rfl
  have hw2_nn : 0 ≤ chordSq u v th := chordSq_nonneg_aux hu0 hv0
  have hsq_w : Real.sqrt (chordSq u v th) ^ 2 = chordSq u v th := Real.sq_sqrt hw2_nn
  have heAD : nk48Encloses ((NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv).qAD.evalPt wIv)
      ((sp.lxAD : ℝ) * chordSq u v th + (sp.leAD : ℝ) * Real.sqrt (chordSq u v th)) := by
    have h := nk48_qcEvalPt hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hw
    rwa [hsq_w] at h
  have heD := nk48_qcEvalPt hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.1 hv
  have heA := nk48_qcEvalPt hc.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.1 hu
  have harea := nk48_scaleInt hc.2.2.2.2.2.2.2.2.2.2.2.2.2 (nk48_mul (nk48_mul hu hv) hst)
  rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.1] at harea
  unfold NativeKernel.VoronoiK2.Iv48Core.evalPadObjPt48
  by_cases hbr : branch = 2
  · simp only [hbr, beq_self_eq_true, ↓reduceIte] at hang ⊢
    have hangC := nk48_add (nk48_add hc.2.1 (nk48_mul hc.2.2.2.1 hth)) (nk48_mul hc.2.2.2.2.2.1 hang)
    exact nk48_encloses_of_eq (nk48_add (nk48_add harea hangC) (nk48_add (nk48_add heAD heD) heA))
      (by unfold padObj; cases sp.ccw <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring)
  · have hbr_f : (branch == 2) = false := beq_false_of_ne hbr
    simp only [hbr, ↓reduceIte] at hang
    simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
    have hangC := nk48_add (nk48_add hc.1 (nk48_mul hc.2.2.1 hth)) (nk48_mul hc.2.2.2.2.1 hang)
    exact nk48_encloses_of_eq (nk48_add (nk48_add harea hangC) (nk48_add (nk48_add heAD heD) heA))
      (by unfold padObj; cases sp.ccw <;> simp only [Bool.false_eq_true, ↓reduceIte])

private theorem evalPadGrad3_48_sound_gen (sp : PadSpec) (p48 : NativeKernel.VoronoiK2.Iv48Core.PadIv48)
    (hp48 : p48 = NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv)
    {uIv vIv st ct dxA dxD dyA dyD w2Iv wIv gu gv gt : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (he : NativeKernel.VoronoiK2.Iv48Core.evalPadGrad3_48 p48
      uIv vIv st ct dxA dxD dyA dyD w2Iv wIv = some (gu, gv, gt))
    {u v th : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hth0 : 0 ≤ th) (hth1 : th ≤ Real.pi)
    (hvUnit : (0 : Int64) ≤ vIv.lo ∧ vIv.hi ≤ NativeKernel.VoronoiK2.Iv48Core.S48)
    (hu : nk48Encloses uIv u) (hv : nk48Encloses vIv v)
    (hst : nk48Encloses st (Real.sin th)) (hct : nk48Encloses ct (Real.cos th))
    (hdxA : nk48Encloses dxA (dxI u v th)) (hdxD : nk48Encloses dxD (dxJ u v th))
    (hdyA : nk48Encloses dyA (dyI v th)) (hdyD : nk48Encloses dyD (dyJ u th))
    (hw2 : nk48Encloses w2Iv (chordSq u v th)) (hw : nk48Encloses wIv (Real.sqrt (chordSq u v th))) :
    gu.isValid = true ∧ gv.isValid = true ∧ gt.isValid = true ∧
    nk48Contains gu (dPadDu sp u v th) ∧
    nk48Contains gv (dPadDv sp u v th) ∧
    nk48Contains gt (dPadDth sp u v th) := by
  have hc := padIv48_coeffs sp p48 hp48
  unfold NativeKernel.VoronoiK2.Iv48Core.evalPadGrad3_48 at he
  cases hi1 : NativeKernel.VoronoiK2.Iv48Core.Iv48.inv w2Iv with
  | none => simp [hi1] at he
  | some invW2 =>
    cases hi2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.inv wIv with
    | none => simp [hi1, hi2] at he
    | some invW =>
      simp only [hi1, hi2] at he
      split_ifs at he with hval_and
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true] at hval_and
        rcases hval_and with ⟨⟨hguV, hgvV⟩, hgtV⟩
        have hwV : wIv.isValid = true := nk48_inv_arg_isValid hi2
        have hgt_r : (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 p48.lxAD)
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul p48.leAD invW))
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul uIv vIv) st)).isValid = true :=
          (nk48_add_isValid hgtV).2
        have hinvWV : invW.isValid = true :=
          (nk48_mul_isValid (nk48_add_isValid (nk48_mul_isValid hgt_r).1).2).2
        have hvV : vIv.isValid = true :=
          (nk48_mul_isValid (nk48_mul_isValid (nk48_mul_isValid hgt_r).2).1).2
        have hinvW2_p := nk48_inv hw2 hi1
        have hinvW_p := nk48_inv hw hi2
        have hinvW2 := hinvW2_p.1
        have hinvW := hinvW_p.1
        have hw2_nn : 0 ≤ chordSq u v th := chordSq_nonneg_aux hu0 hv0
        have hw2_pos : 0 < chordSq u v th := lt_of_le_of_ne hw2_nn (Ne.symm hinvW2_p.2)
        have hvOverWV : (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul vIv invW).isValid = true := by
          have hvLo : 0 ≤ vIv.lo.toInt := Int64.le_iff_toInt_le.mp hvUnit.1
          have hvHi : vIv.hi.toInt ≤ 281474976710656 := by
            have := Int64.le_iff_toInt_le.mp hvUnit.2
            rwa [nk48_S48_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48_toInt_eq] at this
          have hinvB := nk48_inv_pos_bounds hw (Real.sqrt_pos.mpr hw2_pos) hi2 hinvWV
          exact nk48_mul_isValid_unit_nonneg hvV hinvWV hvLo hvHi hinvB.1 hinvB.2
        rcases DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.chord_geom_clamps hu0 hv0 hth0 hth1 hw2_pos with
          ⟨hdxIl, hdxIh, hdxJl, hdxJh, _, _, _, _, hduL, hduH, hdvL, hdvH, hdtL, hdtH, hxIL, hxIH, hxJL, hxJH⟩
        have hdthU : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg dyA) invW2)
            ⟨-invW.hi, 0⟩) (-(dyI v th) * (chordSq u v th)⁻¹) :=
          nk48_inter (nk48_mul (nk48_neg hdyA) hinvW2)
            (nk48_neg_hi_zero_encloses_valid hinvW hinvWV hduL hduH)
        have hdthV : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul dyD invW2) ⟨0, invW.hi⟩)
            (dyJ u th * (chordSq u v th)⁻¹) :=
          nk48_inter (nk48_mul hdyD hinvW2)
            (nk48_zero_hi_encloses_valid hinvW hinvWV hdvL hdvH)
        have hvOverW := nk48_mul hv hinvW
        have hdthT : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul vIv dxD)) invW2)
            ⟨-(NativeKernel.VoronoiK2.Iv48Core.Iv48.mul vIv invW).hi,
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul vIv invW).hi⟩)
            (-(v * dxJ u v th) * (chordSq u v th)⁻¹) :=
          nk48_inter (nk48_mul (nk48_neg (nk48_mul hv hdxD)) hinvW2)
            (nk48_sym_box_encloses_valid hvOverW hvOverWV hdtL hdtH)
        have hdxACl : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter dxA ⟨-wIv.hi, wIv.hi⟩) (dxI u v th) :=
          nk48_inter hdxA (nk48_sym_box_encloses_valid hw hwV hdxIl hdxIh)
        have hdxDCl : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter dxD ⟨-wIv.hi, wIv.hi⟩) (dxJ u v th) :=
          nk48_inter hdxD (nk48_sym_box_encloses_valid hw hwV hdxJl hdxJh)
        have hS48_one : (NativeKernel.VoronoiK2.Iv48Core.S48.toInt : ℝ) / S48R = 1 := by
          rw [nk48_S48_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48_toInt_eq]; unfold S48R DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R; norm_num
        have hneg_S48 : ((-NativeKernel.VoronoiK2.Iv48Core.S48).toInt : ℝ) / S48R = -1 := by
          have h : (-NativeKernel.VoronoiK2.Iv48Core.S48).toInt = -281474976710656 := by decide
          rw [h]; unfold S48R DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R; norm_num
        have hxAW : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul dxA invW)
            ⟨-NativeKernel.VoronoiK2.Iv48Core.S48, NativeKernel.VoronoiK2.Iv48Core.S48⟩)
            (dxI u v th * (Real.sqrt (chordSq u v th))⁻¹) :=
          nk48_inter (nk48_mul hdxA hinvW) (nk48_encloses_of_contains ⟨by dsimp [trIv48]; rw [hneg_S48]; exact hxIL,
            by dsimp [trIv48]; rw [hS48_one]; exact hxIH⟩)
        have hxDW : nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.inter
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul dxD invW)
            ⟨-NativeKernel.VoronoiK2.Iv48Core.S48, NativeKernel.VoronoiK2.Iv48Core.S48⟩)
            (dxJ u v th * (Real.sqrt (chordSq u v th))⁻¹) :=
          nk48_inter (nk48_mul hdxD hinvW) (nk48_encloses_of_contains ⟨by dsimp [trIv48]; rw [hneg_S48]; exact hxJL,
            by dsimp [trIv48]; rw [hS48_one]; exact hxJH⟩)
        refine ⟨hguV, hgvV, hgtV, ?_, ?_, ?_⟩
        · have h1 := nk48_scaleInt hc.2.2.2.2.2.2.2.2.2.2.2.2.2 (nk48_mul hv hst)
          rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1
          have htot := nk48_add
            (nk48_add (nk48_add h1 (nk48_mul hc.2.2.2.2.1 hdthU))
              (nk48_add (nk48_mul (nk48_scale2 hc.2.2.2.2.2.2.1) hdxACl)
                (nk48_mul hc.2.2.2.2.2.2.2.1 hxAW)))
            (nk48_add (nk48_mul (nk48_scale2 hc.2.2.2.2.2.2.2.2.2.2.1) hu) hc.2.2.2.2.2.2.2.2.2.2.2.1)
          exact nk48_contains_of_valid (nk48_encloses_of_eq htot (by
            unfold dPadDu; cases sp.ccw <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring)) hguV
        · have h1 := nk48_scaleInt hc.2.2.2.2.2.2.2.2.2.2.2.2.2 (nk48_mul hu hst)
          rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1
          have htot := nk48_add
            (nk48_add (nk48_add h1 (nk48_mul hc.2.2.2.2.1 hdthV))
              (nk48_add (nk48_mul (nk48_scale2 hc.2.2.2.2.2.2.1) hdxDCl)
                (nk48_mul hc.2.2.2.2.2.2.2.1 hxDW)))
            (nk48_add (nk48_mul (nk48_scale2 hc.2.2.2.2.2.2.2.2.1) hv) hc.2.2.2.2.2.2.2.2.2.1)
          exact nk48_contains_of_valid (nk48_encloses_of_eq htot (by
            unfold dPadDv; cases sp.ccw <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring)) hgvV
        · have huv := nk48_mul hu hv
          have h1 := nk48_scaleInt hc.2.2.2.2.2.2.2.2.2.2.2.2.2 (nk48_mul huv hct)
          rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1
          have hcoeffW := nk48_add (nk48_scale2 hc.2.2.2.2.2.2.1) (nk48_mul hc.2.2.2.2.2.2.2.1 hinvW)
          have htot := nk48_add
            (nk48_add (nk48_add h1 hc.2.2.1) (nk48_mul hc.2.2.2.2.1 hdthT))
            (nk48_mul hcoeffW (nk48_mul huv hst))
          exact nk48_contains_of_valid (nk48_encloses_of_eq htot (by
            unfold dPadDth; cases sp.ccw <;> simp only [Bool.false_eq_true, ↓reduceIte])) hgtV

private theorem evalPadGrad3_48_sound (sp : PadSpec)
    {uIv vIv st ct dxA dxD dyA dyD w2Iv wIv gu gv gt : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (he : NativeKernel.VoronoiK2.Iv48Core.evalPadGrad3_48
      (NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv)
      uIv vIv st ct dxA dxD dyA dyD w2Iv wIv = some (gu, gv, gt))
    {u v th : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hth0 : 0 ≤ th) (hth1 : th ≤ Real.pi)
    (hvUnit : (0 : Int64) ≤ vIv.lo ∧ vIv.hi ≤ NativeKernel.VoronoiK2.Iv48Core.S48)
    (hu : nk48Encloses uIv u) (hv : nk48Encloses vIv v)
    (hst : nk48Encloses st (Real.sin th)) (hct : nk48Encloses ct (Real.cos th))
    (hdxA : nk48Encloses dxA (dxI u v th)) (hdxD : nk48Encloses dxD (dxJ u v th))
    (hdyA : nk48Encloses dyA (dyI v th)) (hdyD : nk48Encloses dyD (dyJ u th))
    (hw2 : nk48Encloses w2Iv (chordSq u v th)) (hw : nk48Encloses wIv (Real.sqrt (chordSq u v th))) :
    gu.isValid = true ∧ gv.isValid = true ∧ gt.isValid = true ∧
    nk48Contains gu (dPadDu sp u v th) ∧
    nk48Contains gv (dPadDv sp u v th) ∧
    nk48Contains gt (dPadDth sp u v th) :=
  evalPadGrad3_48_sound_gen sp _ rfl he hu0 hv0 hth0 hth1 hvUnit hu hv hst hct hdxA hdxD hdyA hdyD hw2 hw

private theorem evalPadAnchor48_sound (sp : PadSpec) {branch : Nat} {au av at_ : Int64}
    {va : NativeKernel.VoronoiK2.Iv48Core.Iv48}
    (ha : NativeKernel.VoronoiK2.Iv48Core.evalPadAnchor48
      (NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv) branch au av at_ = some va)
    (hu0 : 0 ≤ (au.toInt : ℝ) / S48R) (hv0 : 0 ≤ (av.toInt : ℝ) / S48R)
    (hth0 : 0 ≤ (at_.toInt : ℝ) / S48R) (hth1 : (at_.toInt : ℝ) / S48R ≤ Real.pi)
    (hcond : SmoothBranchCond branch ((au.toInt : ℝ) / S48R) ((av.toInt : ℝ) / S48R) ((at_.toInt : ℝ) / S48R)) :
    va.isValid = true ∧
    nk48Contains va (smoothPadObj sp branch ((au.toInt : ℝ) / S48R) ((av.toInt : ℝ) / S48R) ((at_.toInt : ℝ) / S48R)) := by
  set u := (au.toInt : ℝ) / S48R
  set v := (av.toInt : ℝ) / S48R
  set th := (at_.toInt : ℝ) / S48R
  have hpi := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds
  have h0S : ((0 : Int64).toInt : ℝ) / S48R = 0 := by simp
  have hu := nk48_encloses_of_contains (nk48_point au)
  have hv := nk48_encloses_of_contains (nk48_point av)
  have hth := nk48_encloses_of_contains (nk48_point at_)
  have hst := nk48_encloses_of_mem (nk48_sinCosPt at_).1
  have hst2 := nk48_sin (nk48_half hth)
  have hst2sq := nk48_sq hst2
  have hdu := nk48_sub hu hv
  set w2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub ⟨au, au⟩ ⟨av, av⟩))
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ⟨au, au⟩ ⟨av, av⟩)
            (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq (NativeKernel.VoronoiK2.Iv48Core.Iv48.sin
              (NativeKernel.VoronoiK2.Iv48Core.Iv48.half ⟨at_, at_⟩))))))
  have hw2C : nk48Encloses w2 (chordSq u v th) := by
    refine nk48_clampNonneg ?_ (chordSq_nonneg_aux hu0 hv0)
    have h := nk48_add (nk48_sq hdu) (nk48_scale4 (nk48_mul (nk48_mul hu hv) hst2sq))
    unfold chordSq; simpa only [mul_assoc] using h
  unfold NativeKernel.VoronoiK2.Iv48Core.evalPadAnchor48 at ha
  dsimp only at ha
  cases hsq : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt w2 with
  | none => rw [hsq] at ha; cases ha
  | some wIv =>
    rw [hsq] at ha; dsimp only at ha
    have hwC := (nk48_sqrt hw2C hsq).1
    set dxA_iv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub ⟨au, au⟩ ⟨av, av⟩)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ⟨av, av⟩
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq (NativeKernel.VoronoiK2.Iv48Core.Iv48.sin
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.half ⟨at_, at_⟩)))))
    set dxD_iv := NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.sub ⟨au, au⟩ ⟨av, av⟩))
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ⟨au, au⟩
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq (NativeKernel.VoronoiK2.Iv48Core.Iv48.sin
          (NativeKernel.VoronoiK2.Iv48Core.Iv48.half ⟨at_, at_⟩)))))
    set dyA_iv := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ⟨av, av⟩ (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt at_).1
    set dyD_iv := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul ⟨au, au⟩ (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt at_).1
    have hdxA : nk48Encloses dxA_iv (dxI u v th) := by
      unfold dxI; simpa only [mul_assoc] using nk48_add hdu (nk48_scale2 (nk48_mul hv hst2sq))
    have hdxD : nk48Encloses dxD_iv (dxJ u v th) := by
      unfold dxJ; exact nk48_encloses_of_eq (nk48_add (nk48_neg hdu) (nk48_scale2 (nk48_mul hu hst2sq))) (by ring)
    have hdyA : nk48Encloses dyA_iv (dyI v th) := nk48_mul hv hst
    have hdyD : nk48Encloses dyD_iv (dyJ u th) := nk48_mul hu hst
    have heta_eq := smoothEtaI_eq_geom hu0 hv0 hth0 hth1 hcond
    have finish : ∀ (br : Nat) (thAng : NativeKernel.VoronoiK2.Iv48Core.Iv48),
        (if br = 2 then nk48Encloses thAng (Real.pi - th - smoothEtaI branch u v th)
         else nk48Encloses thAng (smoothEtaI branch u v th)) →
        (let vObj := NativeKernel.VoronoiK2.Iv48Core.evalPadObjPt48
           (NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv)
           ⟨au, au⟩ ⟨av, av⟩ ⟨at_, at_⟩ (NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosPt at_).1 wIv br thAng
         if vObj.isValid then some vObj else none) = some va →
        va.isValid = true ∧ nk48Contains va (smoothPadObj sp branch u v th) := by
      intro br thAng hang hres
      dsimp only at hres
      split_ifs at hres with hvObj
      · simp only [Option.some.injEq] at hres
        rw [← hres]
        refine ⟨hvObj, ?_⟩
        unfold smoothPadObj
        exact nk48_contains_of_valid (evalPadObjPt48_sound sp (thA := smoothEtaI branch u v th) hu0 hv0 hu hv hth hst hwC hang) hvObj
    split_ifs at ha with h1 h2 h3
    · have hbr : branch = 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
      cases hq : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dyA_iv dxA_iv with
      | none => simp [hq] at ha
      | some q =>
        simp only [hq, Option.map] at ha
        subst hbr
        have hdiv := nk48_div hdyA hdxA hq
        refine finish 1 _ ?_ ha
        simp only [OfNat.one_ne_ofNat, ↓reduceIte]
        have he1 : smoothEtaI 1 u v th = Real.arctan (dyI v th / dxI u v th) := by simp [smoothEtaI]
        rw [he1]
        exact nk48_clamp (nk48_atan (nk48_encloses_of_mem hdiv.1))
          (by rw [← he1, heta_eq, h0S]; exact Real.arccos_nonneg _)
          (by rw [← he1, heta_eq]; exact (Real.arccos_le_pi _).trans hpi.2)
    · have hbr : branch = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).1
      cases hq : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dyD_iv dxD_iv with
      | none => simp [hq] at ha
      | some q =>
        simp only [hq, Option.map] at ha
        subst hbr
        have hdiv := nk48_div hdyD hdxD hq
        refine finish 2 _ ?_ ha
        have he2 : Real.pi - th - smoothEtaI 2 u v th = Real.arctan (dyJ u th / dxJ u v th) := by
          simp [smoothEtaI]
        have hdxJ_pos : 0 < dxJ u v th := by
          rcases hcond with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact h
          · omega
        have hnn : 0 ≤ dyJ u th / dxJ u v th :=
          div_nonneg (mul_nonneg hu0 (Real.sin_nonneg_of_nonneg_of_le_pi hth0 hth1)) hdxJ_pos.le
        simp only [↓reduceIte]
        rw [he2]
        exact nk48_clamp (nk48_atan (nk48_encloses_of_mem hdiv.1))
          (by rw [h0S]; exact Real.arctan_nonneg.mpr hnn)
          ((le_of_lt (Real.arctan_lt_pi_div_two _)).trans (by
            have hpi2 : Real.pi ≤ (NativeKernel.VoronoiK2.Iv48Core.piHi48.toInt : ℝ) / S48R := hpi.2
            linarith [Real.pi_pos]))
    · have hbr : branch = 3 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h3).1
      cases hq : NativeKernel.VoronoiK2.Iv48Core.Iv48.div dxA_iv dyA_iv with
      | none => simp [hq] at ha
      | some q =>
        simp only [hq, Option.map] at ha
        subst hbr
        have hdiv := nk48_div hdxA hdyA hq
        refine finish 3 _ ?_ ha
        simp only [show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        have he3 : smoothEtaI 3 u v th = Real.pi / 2 - Real.arctan (dxI u v th / dyI v th) := by
          simp [smoothEtaI]
        rw [he3]
        exact nk48_clamp (nk48_sub nk48_halfPi (nk48_atan (nk48_encloses_of_mem hdiv.1)))
          (by rw [← he3, heta_eq, h0S]; exact Real.arccos_nonneg _)
          (by rw [← he3, heta_eq]; exact (Real.arccos_le_pi _).trans hpi.2)

private theorem padStepBox48_split_box (p : NativeKernel.VoronoiK2.Iv48Core.PadIv48)
    (bound48 : Int64) (b : NativeKernel.VoronoiK2.Iv48Core.Box3_48)
    {ax : Nat} {b' : NativeKernel.VoronoiK2.Iv48Core.Box3_48}
    (h : NativeKernel.VoronoiK2.Iv48Core.padStepBox48 p bound48 b = .split ax b') : b' = b := by
  rw [NativeKernel.VoronoiK2.Iv48Core.padStepBox48.eq_def] at h
  dsimp (config := { iota := false, proj := false }) only at h
  cases hc1 : (b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo)
  · rw [hc1, ite_bfalse] at h
    cases hc2 : (b.x.hi < (0 : Int64) || NativeKernel.VoronoiK2.Iv48Core.S48 < b.x.lo ||
        b.y.hi < (0 : Int64) || NativeKernel.VoronoiK2.Iv48Core.S48 < b.y.lo || b.z.hi < (0 : Int64))
    · rw [hc2, ite_bfalse] at h
      rcases hsc : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv b.z with ⟨st, ct⟩
      rw [hsc] at h; dsimp only at h
      generalize hw2 : NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg _ = w2 at h
      cases hsq : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt w2 with
      | none => rw [hsq] at h; cases h; rfl
      | some wIv =>
        rw [hsq] at h; dsimp only at h
        rcases heta : NativeKernel.VoronoiK2.Iv48Core.evalEtaBranch48 _ _ _ _ w2 with ⟨branch, thAng⟩
        rw [heta] at h; dsimp only at h
        generalize hnat : NativeKernel.VoronoiK2.Iv48Core.evalPadObj48 _ _ _ _ _ _ _ = nat at h
        cases hnok : (nat.isValid && decide (nat.hi ≤ bound48))
        · rw [hnok, ite_bfalse] at h
          cases hmvt : (branch != 0 && (0 : Int64) ≤ b.x.lo && (0 : Int64) ≤ b.y.lo &&
              (0 : Int64) ≤ b.z.lo && b.z.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48)
          · rw [hmvt, ite_bfalse] at h; cases h; rfl
          · rw [hmvt, ite_btrue] at h
            cases hg : NativeKernel.VoronoiK2.Iv48Core.evalPadGrad3_48 p b.x b.y st ct _ _ _ _ w2 wIv with
            | none => rw [hg] at h; cases h; rfl
            | some g3 =>
              rcases g3 with ⟨gu, gv, gt⟩
              rw [hg] at h; dsimp only at h
              cases ha : NativeKernel.VoronoiK2.Iv48Core.evalPadAnchor48 p branch _ _ _ with
              | none => rw [ha] at h; cases h; rfl
              | some va =>
                rw [ha] at h; dsimp only at h
                generalize hok : (_ && _ && _ && NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 _ _ _ _ _) = okB at h
                cases okB
                · rw [ite_bfalse] at h
                  generalize href : (_ && _) = refB at h
                  cases refB
                  · rw [ite_bfalse] at h; cases h; rfl
                  · rw [ite_btrue] at h; cases h
                · rw [ite_btrue] at h; cases h
        · rw [hnok, ite_btrue] at h; cases h
    · rw [hc2, ite_btrue] at h; cases h
  · rw [hc1, ite_btrue] at h; cases h

private theorem nk48_split_isValid {a : NativeKernel.VoronoiK2.Iv48Core.Iv48}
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

private theorem padStepBox48_sound (sp : PadSpec) {bound48 : Int64}
    {b : NativeKernel.VoronoiK2.Iv48Core.Box3_48}
    (hbxV : b.x.isValid = true) (hbyV : b.y.isValid = true) (hbzV : b.z.isValid = true)
    (hbyHi : b.y.hi ≤ NativeKernel.VoronoiK2.Iv48Core.S48)
    (hok : NativeKernel.VoronoiK2.Iv48Core.padStepBox48
      (NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv) bound48 b = .ok)
    {u v th thA : ℝ} (hdom : PadDomain u v th thA) (hb : nk48Box3Contains b u v th) :
    padObj sp u v th thA ≤ (bound48.toInt : ℝ) / S48R := by
  rcases hdom with ⟨hu0, hu1, hv0, hv1, ht0, ht1, hthA0, hthA1, hthAEq⟩
  have hb' : ((b.x.lo.toInt : ℝ) / S48R ≤ u ∧ u ≤ (b.x.hi.toInt : ℝ) / S48R) ∧
      ((b.y.lo.toInt : ℝ) / S48R ≤ v ∧ v ≤ (b.y.hi.toInt : ℝ) / S48R) ∧
      ((b.z.lo.toInt : ℝ) / S48R ≤ th ∧ th ≤ (b.z.hi.toInt : ℝ) / S48R) := hb
  have hS48Pos := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R_pos
  have hS48Eq : (NativeKernel.VoronoiK2.Iv48Core.S48.toInt : ℝ) / S48R = 1 := by
    rw [nk48_S48_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48_toInt_eq]; unfold S48R DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R; norm_num
  have h0S : ((0 : Int64).toInt : ℝ) / S48R = 0 := by simp
  have hordX : b.x.lo ≤ b.x.hi := Int64.le_iff_toInt_le.mpr (by
    have h := (div_le_div_iff_of_pos_right hS48Pos).mp (hb'.1.1.trans hb'.1.2); exact_mod_cast h)
  have hordY : b.y.lo ≤ b.y.hi := Int64.le_iff_toInt_le.mpr (by
    have h := (div_le_div_iff_of_pos_right hS48Pos).mp (hb'.2.1.1.trans hb'.2.1.2); exact_mod_cast h)
  have hordZ : b.z.lo ≤ b.z.hi := Int64.le_iff_toInt_le.mpr (by
    have h := (div_le_div_iff_of_pos_right hS48Pos).mp (hb'.2.2.1.trans hb'.2.2.2); exact_mod_cast h)
  have hb1 : (b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int64.lt_iff_toInt_lt, not_lt]
    exact ⟨⟨Int64.le_iff_toInt_le.mp hordX, Int64.le_iff_toInt_le.mp hordY⟩, Int64.le_iff_toInt_le.mp hordZ⟩
  have hxhi_nn : (0 : Int64) ≤ b.x.hi := Int64.le_iff_toInt_le.mpr (by
    have h : (0 : ℝ) ≤ (b.x.hi.toInt : ℝ) := by
      have h1 := (le_div_iff₀ hS48Pos).mp (hu0.trans hb'.1.2); simpa using h1
    exact_mod_cast h)
  have hxlo_le : b.x.lo ≤ NativeKernel.VoronoiK2.Iv48Core.S48 := Int64.le_iff_toInt_le.mpr (by
    have h : (b.x.lo.toInt : ℝ) / S48R ≤ (NativeKernel.VoronoiK2.Iv48Core.S48.toInt : ℝ) / S48R := by
      rw [hS48Eq]; exact hb'.1.1.trans hu1
    exact_mod_cast (div_le_div_iff_of_pos_right hS48Pos).mp h)
  have hyhi_nn : (0 : Int64) ≤ b.y.hi := Int64.le_iff_toInt_le.mpr (by
    have h : (0 : ℝ) ≤ (b.y.hi.toInt : ℝ) := by
      have h1 := (le_div_iff₀ hS48Pos).mp (hv0.trans hb'.2.1.2); simpa using h1
    exact_mod_cast h)
  have hylo_le : b.y.lo ≤ NativeKernel.VoronoiK2.Iv48Core.S48 := Int64.le_iff_toInt_le.mpr (by
    have h : (b.y.lo.toInt : ℝ) / S48R ≤ (NativeKernel.VoronoiK2.Iv48Core.S48.toInt : ℝ) / S48R := by
      rw [hS48Eq]; exact hb'.2.1.1.trans hv1
    exact_mod_cast (div_le_div_iff_of_pos_right hS48Pos).mp h)
  have hzhi_nn : (0 : Int64) ≤ b.z.hi := Int64.le_iff_toInt_le.mpr (by
    have h : (0 : ℝ) ≤ (b.z.hi.toInt : ℝ) := by
      have h1 := (le_div_iff₀ hS48Pos).mp (ht0.trans hb'.2.2.2); simpa using h1
    exact_mod_cast h)
  have hb2 : (b.x.hi < (0 : Int64) || NativeKernel.VoronoiK2.Iv48Core.S48 < b.x.lo ||
      b.y.hi < (0 : Int64) || NativeKernel.VoronoiK2.Iv48Core.S48 < b.y.lo || b.z.hi < (0 : Int64)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int64.lt_iff_toInt_lt, not_lt]
    exact ⟨⟨⟨⟨Int64.le_iff_toInt_le.mp hxhi_nn, Int64.le_iff_toInt_le.mp hxlo_le⟩,
      Int64.le_iff_toInt_le.mp hyhi_nn⟩, Int64.le_iff_toInt_le.mp hylo_le⟩, Int64.le_iff_toInt_le.mp hzhi_nn⟩
  unfold NativeKernel.VoronoiK2.Iv48Core.padStepBox48 at hok
  dsimp only at hok
  simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hok
  have hscC := nk48_sinCosIv (nk48_encloses_of_contains hb.2.2)
  rcases hsc : NativeKernel.VoronoiK2.Iv48Core.Iv48.sinCosIv b.z with ⟨st, ct⟩
  rw [hsc] at hok hscC; dsimp only at hok hscC
  set st2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.sin (NativeKernel.VoronoiK2.Iv48Core.Iv48.half b.z)
  set st2sq := NativeKernel.VoronoiK2.Iv48Core.Iv48.sq st2
  set du := NativeKernel.VoronoiK2.Iv48Core.Iv48.sub b.x b.y
  set w2 := NativeKernel.VoronoiK2.Iv48Core.Iv48.clampNonneg
    (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.sq du)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale4
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul b.x b.y) st2sq)))
  have hgeom : ∀ u' v' t', nk48Box3Contains b u' v' t' → 0 ≤ u' → 0 ≤ v' →
      nk48Encloses w2 (chordSq u' v' t') ∧
      nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.add du
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul b.y st2sq))) (dxI u' v' t') ∧
      nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg du)
        (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul b.x st2sq))) (dxJ u' v' t') ∧
      nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul b.y st) (dyI v' t') ∧
      nk48Encloses (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul b.x st) (dyJ u' t') := by
    intro u' v' t' h' hu' hv'
    have hsc' := nk48_sinCosIv (nk48_encloses_of_contains h'.2.2); rw [hsc] at hsc'
    have hst2' := nk48_sin (nk48_half (nk48_encloses_of_contains h'.2.2))
    have hst2sq' := nk48_sq hst2'
    have hdu' := nk48_sub (nk48_encloses_of_contains h'.1) (nk48_encloses_of_contains h'.2.1)
    refine ⟨nk48_clampNonneg ?_ (chordSq_nonneg_aux hu' hv'), ?_, ?_,
      nk48_mul (nk48_encloses_of_contains h'.2.1) (nk48_encloses_of_mem hsc'.1),
      nk48_mul (nk48_encloses_of_contains h'.1) (nk48_encloses_of_mem hsc'.1)⟩
    · have h := nk48_add (nk48_sq hdu')
        (nk48_scale4 (nk48_mul (nk48_mul (nk48_encloses_of_contains h'.1) (nk48_encloses_of_contains h'.2.1)) hst2sq'))
      unfold chordSq; simpa only [mul_assoc] using h
    · unfold dxI; simpa only [mul_assoc] using nk48_add hdu' (nk48_scale2 (nk48_mul (nk48_encloses_of_contains h'.2.1) hst2sq'))
    · unfold dxJ; exact nk48_encloses_of_eq
        (nk48_add (nk48_neg hdu') (nk48_scale2 (nk48_mul (nk48_encloses_of_contains h'.1) hst2sq'))) (by ring)
  cases hsq : NativeKernel.VoronoiK2.Iv48Core.Iv48.sqrt w2 with
  | none => simp [hsq] at hok
  | some wIv =>
    simp only [hsq] at hok
    set dxA := NativeKernel.VoronoiK2.Iv48Core.Iv48.add du
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul b.y st2sq))
    set dxD := NativeKernel.VoronoiK2.Iv48Core.Iv48.add (NativeKernel.VoronoiK2.Iv48Core.Iv48.neg du)
      (NativeKernel.VoronoiK2.Iv48Core.Iv48.scale2 (NativeKernel.VoronoiK2.Iv48Core.Iv48.mul b.x st2sq))
    set dyA := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul b.y st
    set dyD := NativeKernel.VoronoiK2.Iv48Core.Iv48.mul b.x st
    rcases heta : NativeKernel.VoronoiK2.Iv48Core.evalEtaBranch48 dxA dxD dyA dyD w2 with ⟨branch, thAng⟩
    rw [heta] at hok; dsimp only at hok
    have hg0 := hgeom u v th hb hu0 hv0
    have hwC := (nk48_sqrt hg0.1 hsq).1
    have hbr := evalEtaBranch48_sound hu0 hv0 ht0 ht1 hg0.2.1 hg0.2.2.1 hg0.2.2.2.1 hg0.2.2.2.2 hg0.1
    rw [heta] at hbr; dsimp only at hbr
    set nat := NativeKernel.VoronoiK2.Iv48Core.evalPadObj48
      (NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv) b.x b.y b.z wIv branch thAng
    by_cases hnat : (nat.isValid && decide (nat.hi ≤ bound48)) = true
    · rcases Bool.and_eq_true_iff.mp hnat with ⟨hnatV, hnatLe⟩
      have hangC : if branch = 2 then nk48Encloses thAng (Real.pi - th - thA) else nk48Encloses thAng thA := by
        by_cases h2 : branch = 2
        · simp only [h2, ↓reduceIte]
          have hpos := (hbr.1 (by omega)).1
          rw [hthAEq hpos]; exact hbr.2.1 h2
        · simp only [h2, ↓reduceIte]
          by_cases h0 : branch = 0
          · exact (hbr.2.2 h2).2 thA hthA0 hthA1 h0
          · have hpos := (hbr.1 h0).1
            rw [hthAEq hpos]; exact (hbr.2.2 h2).1 hpos
      have hobj := evalPadObj48_sound sp hu0 hv0 ht0 ht1 (nk48_encloses_of_contains hb.1)
        (nk48_encloses_of_contains hb.2.1) hb.2.2 hwC hangC
      exact (nk48_le_of_valid hobj hnatV).2.trans (nk48_int64_toReal_le (of_decide_eq_true hnatLe))
    · simp only [Bool.eq_false_iff.mpr hnat, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hmvt_cond : (branch != 0 && (0 : Int64) ≤ b.x.lo && (0 : Int64) ≤ b.y.lo &&
          (0 : Int64) ≤ b.z.lo && b.z.hi ≤ NativeKernel.VoronoiK2.Iv48Core.piLo48) = true
      · simp only [hmvt_cond, ↓reduceIte] at hok
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc] at hmvt_cond
        rcases hmvt_cond with ⟨hbr0, hx0, hy0, hz0, hzpi⟩
        have hbox_dom : ∀ u' v' t', nk48Box3Contains b u' v' t' →
            0 ≤ u' ∧ 0 ≤ v' ∧ 0 ≤ t' ∧ t' ≤ Real.pi := fun u' v' t' h' =>
          ⟨le_trans (by have := nk48_int64_toReal_le hx0; rwa [h0S] at this) h'.1.1,
           le_trans (by have := nk48_int64_toReal_le hy0; rwa [h0S] at this) h'.2.1.1,
           le_trans (by have := nk48_int64_toReal_le hz0; rwa [h0S] at this) h'.2.2.1,
           h'.2.2.2.trans ((nk48_int64_toReal_le hzpi).trans DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.1)⟩
        cases hg : NativeKernel.VoronoiK2.Iv48Core.evalPadGrad3_48
            (NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv)
            b.x b.y st ct dxA dxD dyA dyD w2 wIv with
        | none => simp [hg] at hok
        | some g3 =>
          rcases g3 with ⟨gu, gv, gt⟩
          simp only [hg] at hok
          set au := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.x gu
          set av := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.y gv
          set at_ := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtAnchor b.z gt
          set ru := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.x gu au
          set rv := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.y gv av
          set rt := NativeKernel.VoronoiK2.Iv48Core.Iv48.mvtRem b.z gt at_
          cases ha : NativeKernel.VoronoiK2.Iv48Core.evalPadAnchor48
              (NativeKernel.VoronoiK2.Iv48Core.toPadIv48 (toNKPadSpec sp).toIv) branch au av at_ with
          | none => simp [ha] at hok
          | some va =>
            simp only [ha] at hok
            have hok_cond : (ru != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 &&
                rv != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 &&
                rt != NativeKernel.VoronoiK2.Iv48Core.OVERFLOW48 &&
                NativeKernel.VoronoiK2.Iv48Core.Iv48.sum4Le48 va.hi ru rv rt bound48) = true := by
              by_contra hnot
              simp only [Bool.eq_false_iff.mpr hnot, Bool.false_eq_true, ↓reduceIte] at hok
              split_ifs at hok
            simp only [Bool.and_eq_true, bne_iff_ne, and_assoc] at hok_cond
            rcases hok_cond with ⟨hru_ok, hrv_ok, hrt_ok, hsum4⟩
            have hsumI := sum4Le48_sound hsum4
            have hau := nk48_mvtAnchor_mem (g := gu) hordX
            have hav := nk48_mvtAnchor_mem (g := gv) hordY
            have hat := nk48_mvtAnchor_mem (g := gt) hordZ
            have ha_in : nk48Box3Contains b ((au.toInt : ℝ) / S48R) ((av.toInt : ℝ) / S48R) ((at_.toInt : ℝ) / S48R) :=
              ⟨⟨nk48_int64_toReal_le hau.1, nk48_int64_toReal_le hau.2⟩,
               ⟨nk48_int64_toReal_le hav.1, nk48_int64_toReal_le hav.2⟩,
               ⟨nk48_int64_toReal_le hat.1, nk48_int64_toReal_le hat.2⟩⟩
            have hcond_all : ∀ u' v' t', nk48Box3Contains b u' v' t' → SmoothBranchCond branch u' v' t' := by
              intro u' v' t' h'
              rcases hbox_dom u' v' t' h' with ⟨hu', hv', ht0', ht1'⟩
              have hg' := hgeom u' v' t' h' hu' hv'
              have hbr' := evalEtaBranch48_sound hu' hv' ht0' ht1' hg'.2.1 hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2 hg'.1
              rw [heta] at hbr'; exact (hbr'.1 hbr0).2
            have hgrad_all : ∀ u' v' t', nk48Box3Contains b u' v' t' →
                gu.isValid = true ∧ gv.isValid = true ∧ gt.isValid = true ∧
                nk48Contains gu (dPadDu sp u' v' t') ∧ nk48Contains gv (dPadDv sp u' v' t') ∧
                nk48Contains gt (dPadDth sp u' v' t') := by
              intro u' v' t' h'
              rcases hbox_dom u' v' t' h' with ⟨hu', hv', ht0', ht1'⟩
              have hg' := hgeom u' v' t' h' hu' hv'
              have hsc' := nk48_sinCosIv (nk48_encloses_of_contains h'.2.2); rw [hsc] at hsc'
              exact evalPadGrad3_48_sound sp hg hu' hv' ht0' ht1' ⟨hy0, hbyHi⟩
                (nk48_encloses_of_contains h'.1) (nk48_encloses_of_contains h'.2.1)
                (nk48_encloses_of_mem hsc'.1) (nk48_encloses_of_mem hsc'.2)
                hg'.2.1 hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2 hg'.1 (nk48_sqrt hg'.1 hsq).1
            have hgV := hgrad_all u v th hb
            have ha_dom := hbox_dom _ _ _ ha_in
            have hva := (evalPadAnchor48_sound sp ha ha_dom.1 ha_dom.2.1 ha_dom.2.2.1 ha_dom.2.2.2
              (hcond_all _ _ _ ha_in)).2
            have hmvt := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.directed_mvt_3d
              (f := fun u' v' t' => smoothPadObj sp branch u' v' t')
              (xLo := (b.x.lo.toInt : ℝ) / S48R) (xHi := (b.x.hi.toInt : ℝ) / S48R)
              (yLo := (b.y.lo.toInt : ℝ) / S48R) (yHi := (b.y.hi.toInt : ℝ) / S48R)
              (zLo := (b.z.lo.toInt : ℝ) / S48R) (zHi := (b.z.hi.toInt : ℝ) / S48R)
              (ax := (au.toInt : ℝ) / S48R) (ay := (av.toInt : ℝ) / S48R) (az := (at_.toInt : ℝ) / S48R)
              (gxLo := (gu.lo.toInt : ℝ) / S48R) (gxHi := (gu.hi.toInt : ℝ) / S48R)
              (gyLo := (gv.lo.toInt : ℝ) / S48R) (gyHi := (gv.hi.toInt : ℝ) / S48R)
              (gzLo := (gt.lo.toInt : ℝ) / S48R) (gzHi := (gt.hi.toInt : ℝ) / S48R)
              (x := u) (y := v) (z := th)
              ha_in.1.1 ha_in.1.2 ha_in.2.1.1 ha_in.2.1.2 ha_in.2.2.1 ha_in.2.2.2
              hb.1.1 hb.1.2 hb.2.1.1 hb.2.1.2 hb.2.2.1 hb.2.2.2
              (fun u' hu' v' hv' t' ht' => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_smoothPadObj_u sp (hcond_all u' v' t' ⟨hu', hv', ht'⟩))
              (fun u' hu' v' hv' t' ht' => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_smoothPadObj_v sp (hcond_all u' v' t' ⟨hu', hv', ht'⟩))
              (fun u' hu' v' hv' t' ht' => DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.hasDerivAt_smoothPadObj_th sp (hcond_all u' v' t' ⟨hu', hv', ht'⟩))
              (fun u' hu' v' hv' t' ht' => (hgrad_all u' v' t' ⟨hu', hv', ht'⟩).2.2.2.1)
              (fun u' hu' v' hv' t' ht' => (hgrad_all u' v' t' ⟨hu', hv', ht'⟩).2.2.2.2.1)
              (fun u' hu' v' hv' t' ht' => (hgrad_all u' v' t' ⟨hu', hv', ht'⟩).2.2.2.2.2)
            have hremU : max (max 0 ((gu.hi.toInt : ℝ) / S48R) * ((b.x.hi.toInt : ℝ) / S48R - (au.toInt : ℝ) / S48R))
                (max 0 (-((gu.lo.toInt : ℝ) / S48R)) * ((au.toInt : ℝ) / S48R - (b.x.lo.toInt : ℝ) / S48R)) ≤
                (ru.toInt : ℝ) / S48R := nk48_mvtRem_bound hau hbxV hgV.1 hru_ok
            have hremV : max (max 0 ((gv.hi.toInt : ℝ) / S48R) * ((b.y.hi.toInt : ℝ) / S48R - (av.toInt : ℝ) / S48R))
                (max 0 (-((gv.lo.toInt : ℝ) / S48R)) * ((av.toInt : ℝ) / S48R - (b.y.lo.toInt : ℝ) / S48R)) ≤
                (rv.toInt : ℝ) / S48R := nk48_mvtRem_bound hav hbyV hgV.2.1 hrv_ok
            have hremT : max (max 0 ((gt.hi.toInt : ℝ) / S48R) * ((b.z.hi.toInt : ℝ) / S48R - (at_.toInt : ℝ) / S48R))
                (max 0 (-((gt.lo.toInt : ℝ) / S48R)) * ((at_.toInt : ℝ) / S48R - (b.z.lo.toInt : ℝ) / S48R)) ≤
                (rt.toInt : ℝ) / S48R := nk48_mvtRem_bound hat hbzV hgV.2.2.1 hrt_ok
            have hcond_self := hcond_all u v th hb
            have hobj_eq : padObj sp u v th thA = smoothPadObj sp branch u v th := by
              unfold smoothPadObj
              rw [hthAEq (smoothBranchCond_chordSq_pos hcond_self),
                  smoothEtaI_eq_geom hu0 hv0 ht0 ht1 hcond_self]
            have hsumR : (va.hi.toInt : ℝ) / S48R + (ru.toInt : ℝ) / S48R + (rv.toInt : ℝ) / S48R +
                (rt.toInt : ℝ) / S48R ≤ (bound48.toInt : ℝ) / S48R := by
              have h1 : (((va.hi.toInt + ru.toInt + rv.toInt + rt.toInt : Int) : ℝ)) / S48R ≤
                  (bound48.toInt : ℝ) / S48R :=
                div_le_div_of_nonneg_right (by exact_mod_cast hsumI) hS48Pos.le
              push_cast at h1
              linarith [add_div (va.hi.toInt : ℝ) (ru.toInt : ℝ) S48R,
                add_div ((va.hi.toInt : ℝ) + (ru.toInt : ℝ)) (rv.toInt : ℝ) S48R,
                add_div ((va.hi.toInt : ℝ) + (ru.toInt : ℝ) + (rv.toInt : ℝ)) (rt.toInt : ℝ) S48R]
            have hva2 : smoothPadObj sp branch ((au.toInt : ℝ) / S48R) ((av.toInt : ℝ) / S48R) ((at_.toInt : ℝ) / S48R) ≤
                (va.hi.toInt : ℝ) / S48R := hva.2
            rw [hobj_eq]; linarith [hva2, hremU, hremV, hremT]
      · rw [Bool.eq_false_iff.mpr hmvt_cond] at hok; simp at hok

/-- Direct kernel-checked soundness of `NativeKernel.VoronoiK2.autoCheckPadBudget`
(both the fast `Iv48` path and the exact `S = 2^64` fallback). -/
theorem native_autoCheckPadBudget_sound (sp : PadSpec) {boundRaw : Int} {maxDepth maxBoxes : Nat}
    (h : NativeKernel.VoronoiK2.autoCheckPadBudget (toNKPadSpec sp) boundRaw maxDepth maxBoxes = true) :
    ∀ {u v th thA : ℝ}, PadDomain u v th thA →
      padObj sp u v th thA ≤ (boundRaw : ℝ) / (S : ℝ) := by
  intro u v th thA hdom
  unfold NativeKernel.VoronoiK2.autoCheckPadBudget at h
  dsimp only at h
  set p := (toNKPadSpec sp).toIv
  set b48I := NativeKernel.VoronoiK2.fdivPos boundRaw 65536
  generalize hp48 : NativeKernel.VoronoiK2.Iv48Core.toPadIv48 p = p48 at h
  by_cases hfast : (p48.valid && decide (-2305843009213693952 ≤ b48I) && decide (b48I ≤ 2305843009213693952)) = true
  · simp only [hfast, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hfast
    rcases hfast with ⟨_, hbLo, hbHi⟩
    set root48 : NativeKernel.VoronoiK2.Iv48Core.Box3_48 :=
      ⟨⟨0, NativeKernel.VoronoiK2.Iv48Core.S48⟩, ⟨0, NativeKernel.VoronoiK2.Iv48Core.S48⟩,
       ⟨0, NativeKernel.VoronoiK2.Iv48Core.piHi48⟩⟩
    set res := NativeKernel.VoronoiK2.Iv48Core.worklist3_48
      (NativeKernel.VoronoiK2.Iv48Core.padStepBox48 p48 (Int64.ofInt b48I)) maxBoxes [(maxDepth, root48)]
    by_cases hr0 : (res == 0) = true
    · have hres0 : res = 0 := beq_iff_eq.mp hr0
      have hwl := nk48_worklist3_48_sound
        (step := NativeKernel.VoronoiK2.Iv48Core.padStepBox48 p48 (Int64.ofInt b48I))
        (BoxOk := fun b =>
          b.x.isValid = true ∧ b.y.isValid = true ∧ b.z.isValid = true ∧
          b.y.hi ≤ NativeKernel.VoronoiK2.Iv48Core.S48 →
          nk48Box3Contains b u v th → padObj sp u v th thA ≤ ((Int64.ofInt b48I).toInt : ℝ) / S48R)
        (fun b hst hv hb => padStepBox48_sound sp hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 (hp48 ▸ hst) hdom hb)
        (fun b ax b' hst hok hv hb => by
          have heq := padStepBox48_split_box p48 (Int64.ofInt b48I) b hst
          subst heq; exact hok hv hb)
        (fun b h1 h2 hv hb => by
          have hsp := nk48_split_isValid hv.1
          rcases nk48_split_cover hb.1 with hx1 | hx2
          · exact h1 ⟨hsp.1, hv.2.1, hv.2.2.1, hv.2.2.2⟩ ⟨hx1, hb.2.1, hb.2.2⟩
          · exact h2 ⟨hsp.2, hv.2.1, hv.2.2.1, hv.2.2.2⟩ ⟨hx2, hb.2.1, hb.2.2⟩)
        (fun b h1 h2 hv hb => by
          have hsp := nk48_split_isValid hv.2.1
          have hmid_le : b.y.split.1.hi ≤ NativeKernel.VoronoiK2.Iv48Core.S48 := by
            have hb2 := DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.Iv48.isValid_bounds (by rw [← trIv48_isValid]; exact hsp.2)
            have h1 : b.y.split.1.hi.toInt = (trIv48 b.y.split.2).lo.toInt := rfl
            have h2 : (trIv48 b.y.split.2).hi.toInt = b.y.hi.toInt := rfl
            have h3 := Int64.le_iff_toInt_le.mp hv.2.2.2
            exact Int64.le_iff_toInt_le.mpr (by omega)
          rcases nk48_split_cover hb.2.1 with hy1 | hy2
          · exact h1 ⟨hv.1, hsp.1, hv.2.2.1, hmid_le⟩ ⟨hb.1, hy1, hb.2.2⟩
          · exact h2 ⟨hv.1, hsp.2, hv.2.2.1, hv.2.2.2⟩ ⟨hb.1, hy2, hb.2.2⟩)
        (fun b h1 h2 hv hb => by
          have hsp := nk48_split_isValid hv.2.2.1
          rcases nk48_split_cover hb.2.2 with hz1 | hz2
          · exact h1 ⟨hv.1, hv.2.1, hsp.1, hv.2.2.2⟩ ⟨hb.1, hb.2.1, hz1⟩
          · exact h2 ⟨hv.1, hv.2.1, hsp.2, hv.2.2.2⟩ ⟨hb.1, hb.2.1, hz2⟩)
        maxBoxes [(maxDepth, root48)] hres0 (maxDepth, root48) (by simp)
      have h0S48V : (⟨0, NativeKernel.VoronoiK2.Iv48Core.S48⟩ : NativeKernel.VoronoiK2.Iv48Core.Iv48).isValid = true := by decide
      have h0PiV : (⟨0, NativeKernel.VoronoiK2.Iv48Core.piHi48⟩ : NativeKernel.VoronoiK2.Iv48Core.Iv48).isValid = true := by decide
      have hrootV : root48.x.isValid = true ∧ root48.y.isValid = true ∧ root48.z.isValid = true ∧
          root48.y.hi ≤ NativeKernel.VoronoiK2.Iv48Core.S48 :=
        ⟨h0S48V, h0S48V, h0PiV, Int64.le_iff_toInt_le.mpr le_rfl⟩
      have hrootC : nk48Box3Contains root48 u v th := by
        rcases hdom with ⟨hu0, hu1, hv0, hv1, ht0, ht1, _, _, _⟩
        have hS48Eq : (NativeKernel.VoronoiK2.Iv48Core.S48.toInt : ℝ) / S48R = 1 := by
          rw [nk48_S48_eq, DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48_toInt_eq]; unfold S48R DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.S48R; norm_num
        exact ⟨⟨by dsimp [root48, trIv48]; simpa using hu0,
                by dsimp [root48, trIv48]; rw [hS48Eq]; exact hu1⟩,
               ⟨by dsimp [root48, trIv48]; simpa using hv0,
                by dsimp [root48, trIv48]; rw [hS48Eq]; exact hv1⟩,
               ⟨by dsimp [root48, trIv48]; simpa using ht0,
                by dsimp [root48, trIv48]; exact ht1.trans DiskCovering.N30.Lower.Residual.Oracles.FastSoundness.Iv48Core.pi48_bounds.2⟩⟩
      exact (hwl hrootV hrootC).trans (nk48_bound_le_S hbLo hbHi rfl)
    · simp only [Bool.eq_false_iff.mpr hr0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hr1 : (res == 1) = true
      · simp [hr1] at h
      · simp only [Bool.eq_false_iff.mpr hr1, Bool.false_eq_true, ↓reduceIte] at h
        exact nk_autoCheckPadBudget64_sound sp h hdom
  · simp only [Bool.eq_false_iff.mpr hfast, Bool.false_eq_true, ↓reduceIte] at h
    exact nk_autoCheckPadBudget64_sound sp h hdom

end DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
