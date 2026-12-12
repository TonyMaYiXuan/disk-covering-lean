module

public import DiskCovering.N16.Root.Interface
meta import DiskCovering.N16.Root.Interface
public import DiskCovering.N16.Root.Balance
meta import DiskCovering.N16.Root.Balance
public import DiskCovering.N16.Root.GeometryFacts
meta import DiskCovering.N16.Root.GeometryFacts
public import DiskCovering.Exact.Interval.ArithmeticDeriv
meta import DiskCovering.Exact.Interval.ArithmeticDeriv
public import DiskCovering.Exact.Interval.LinearResidual
meta import DiskCovering.Exact.Interval.LinearResidual
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-!
  The fixed-root stress closure for the N = 16 candidate.

  The finite input is deliberately split into two layers.  `JBox` is a
  value/first-derivative interval evaluator for the 22 moving constraints;
  the small rational matrix gate below is then only a consumer of the
  resulting interval bounds.  Thus the finite gate never replaces the
  semantic derivative of `Root.StressModel.stationarityMatrix` by a rounded
  matrix.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace DiskCovering.N16.Root
open Exact.Interval (deriv_inv_form deriv_sqrt_form)
open Geometry.Basic (cross sqNorm vsmul vsub)

open DiskCovering
open Exact.Interval
open Lower.Classification
open DiskCovering.N16.Root
open scoped BigOperators

noncomputable section

namespace Stress

private def movingOrbitsFast := compiledBody% Lower.Candidate.Input.movingOrbits
@[local csimp] private theorem movingOrbits_eq_fast :
    Lower.Candidate.Input.movingOrbits = movingOrbitsFast := rfl

private def movingTriplesFast := compiledBody% Lower.Candidate.Input.movingTriples
@[local csimp] private theorem movingTriples_eq_fast :
    Lower.Candidate.Input.movingTriples = movingTriplesFast := rfl

private def movingPairsFast := compiledBody% Lower.Candidate.Input.movingPairs
@[local csimp] private theorem movingPairs_eq_fast :
    Lower.Candidate.Input.movingPairs = movingPairsFast := rfl

private def centerOrderFast := compiledBody% Lower.Candidate.Input.centerOrder
@[local csimp] private theorem centerOrder_eq_fast :
    Lower.Candidate.Input.centerOrder = centerOrderFast := rfl

private def activeFacesFast := compiledBody% Lower.Candidate.Input.activeFaces
@[local csimp] private theorem activeFaces_eq_fast :
    Lower.Candidate.Input.activeFaces = activeFacesFast := rfl

private def boundaryOrbitsFast := compiledBody% Lower.Candidate.Input.boundaryOrbits
@[local csimp] private theorem boundaryOrbits_eq_fast :
    Lower.Candidate.Input.boundaryOrbits = boundaryOrbitsFast := rfl

private def faceOrbitsFast := compiledBody% Lower.Candidate.Input.faceOrbits
@[local csimp] private theorem faceOrbits_eq_fast :
    Lower.Candidate.Input.faceOrbits = faceOrbitsFast := rfl

private def proposedWeightsFast := compiledBody% Lower.Candidate.Input.proposedWeights
@[local csimp] private theorem proposedWeights_eq_fast :
    Lower.Candidate.Input.proposedWeights = proposedWeightsFast := rfl

private def stressAnchorPairFast := compiledBody% Root.Balance.stressAnchorPair
@[local csimp] private theorem stressAnchorPair_eq_fast :
    Root.Balance.stressAnchorPair = stressAnchorPairFast := rfl

private def stressFaceForWitnessFast := compiledBody% Root.Balance.stressFaceForWitness
@[local csimp] private theorem stressFaceForWitness_eq_fast :
    Root.Balance.stressFaceForWitness = stressFaceForWitnessFast := rfl

abbrev B := Bounds

def bconst (q : ℚ) : B := ⟨q, q⟩

def broundScale : ℕ := 2^192

private theorem broundScale_pos : 0 < broundScale :=
  Nat.pow_pos (by decide)

def qFloor (q : ℚ) : ℚ :=
  if q.den == 1 then q
  else (((q.num * (broundScale : ℤ)) / (q.den : ℤ) : ℤ) : ℚ) / (broundScale : ℚ)

def qCeil (q : ℚ) : ℚ :=
  if q.den == 1 then q
  else ((((q.num * (broundScale : ℤ)) / (q.den : ℤ) : ℤ) : ℚ) + 1) / (broundScale : ℚ)

def bround (a : B) : B := ⟨qFloor a.lo, qCeil a.hi⟩

private theorem qFloor_zero : qFloor 0 = 0 := by
  simp [qFloor]

private theorem qCeil_zero : qCeil 0 = 0 := by
  simp [qCeil]

private theorem qFloor_le (q : ℚ) : qFloor q ≤ q := by
  unfold qFloor
  split_ifs with h
  · exact le_rfl
  · have hS : (0 : ℚ) < (broundScale : ℚ) := Nat.cast_pos.mpr broundScale_pos
    have hd_pos : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
    have hd_q : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
    set m : ℤ := (q.num * (broundScale : ℤ)) / (q.den : ℤ)
    have hrem : 0 ≤ (q.num * (broundScale : ℤ)) % (q.den : ℤ) :=
      Int.emod_nonneg _ (ne_of_gt hd_pos)
    have hdiv : (q.den : ℤ) * m + (q.num * (broundScale : ℤ)) % (q.den : ℤ) =
        q.num * (broundScale : ℤ) :=
      Int.mul_ediv_add_emod (q.num * (broundScale : ℤ)) (q.den : ℤ)
    have hmul : (q.den : ℤ) * m ≤ q.num * (broundScale : ℤ) := by
      linarith
    have hmulQ : (q.den : ℚ) * (m : ℚ) ≤ (q.num : ℚ) * (broundScale : ℚ) := by
      exact_mod_cast hmul
    calc
      (m : ℚ) / (broundScale : ℚ)
          ≤ (q.num : ℚ) / (q.den : ℚ) := by
            rw [div_le_div_iff₀ hS hd_q, mul_comm]
            exact hmulQ
      _ = q := Rat.num_div_den q

private theorem le_qCeil (q : ℚ) : q ≤ qCeil q := by
  unfold qCeil
  split_ifs with h
  · exact le_rfl
  · have hS : (0 : ℚ) < (broundScale : ℚ) := Nat.cast_pos.mpr broundScale_pos
    have hd_pos : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
    have hd_q : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
    set m : ℤ := (q.num * (broundScale : ℤ)) / (q.den : ℤ)
    have hlt : (q.num * (broundScale : ℤ)) % (q.den : ℤ) < (q.den : ℤ) :=
      Int.emod_lt_of_pos _ hd_pos
    have hdiv : (q.den : ℤ) * m + (q.num * (broundScale : ℤ)) % (q.den : ℤ) =
        q.num * (broundScale : ℤ) :=
      Int.mul_ediv_add_emod (q.num * (broundScale : ℤ)) (q.den : ℤ)
    have hmul : q.num * (broundScale : ℤ) ≤ (q.den : ℤ) * (m + 1) := by
      linarith
    have hmulQ : (q.num : ℚ) * (broundScale : ℚ) ≤ (q.den : ℚ) * ((m : ℚ) + 1) := by
      exact_mod_cast hmul
    calc
      q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ ≤ ((m : ℚ) + 1) / (broundScale : ℚ) := by
            rw [div_le_div_iff₀ hd_q hS, mul_comm ((m : ℚ) + 1)]
            exact hmulQ

def badd (a b : B) : B := bround ⟨a.lo + b.lo, a.hi + b.hi⟩

private def baddFast (a b : B) : B :=
  if a.lo == 0 && a.hi == 0 then bround b
  else if b.lo == 0 && b.hi == 0 then bround a
  else bround ⟨a.lo + b.lo, a.hi + b.hi⟩

@[local csimp] private theorem badd_eq_fast : badd = baddFast := by
  funext a b
  unfold badd baddFast
  split_ifs with ha hb
  · have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ha
    have h1' : a.lo = 0 := beq_iff_eq.mp h1
    have h2' : a.hi = 0 := beq_iff_eq.mp h2
    cases a; simp at h1' h2'; subst h1'; subst h2'; simp
  · have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
    have h1' : b.lo = 0 := beq_iff_eq.mp h1
    have h2' : b.hi = 0 := beq_iff_eq.mp h2
    cases b; simp at h1' h2'; subst h1'; subst h2'; simp
  · rfl

def bneg (a : B) : B := ⟨-a.hi, -a.lo⟩

def bsub (a b : B) : B := badd a (bneg b)

def bmin4 (a b c d : ℚ) : ℚ := min a (min b (min c d))

def bmax4 (a b c d : ℚ) : ℚ := max a (max b (max c d))

def bmul (a b : B) : B :=
  bround ⟨bmin4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi),
    bmax4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)⟩

private def bmulFast (a b : B) : B :=
  if (a.lo == 0 && a.hi == 0) || (b.lo == 0 && b.hi == 0) then ⟨0, 0⟩
  else
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    bround ⟨bmin4 p1 p2 p3 p4, bmax4 p1 p2 p3 p4⟩

@[local csimp] private theorem bmul_eq_fast : bmul = bmulFast := by
  funext a b
  unfold bmul bmulFast
  split_ifs with h
  · rcases Bool.or_eq_true_iff.mp h with ha | hb
    · have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ha
      have h1' : a.lo = 0 := beq_iff_eq.mp h1
      have h2' : a.hi = 0 := beq_iff_eq.mp h2
      simp [h1', h2', bmin4, bmax4, bround, qFloor_zero, qCeil_zero]
    · have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
      have h1' : b.lo = 0 := beq_iff_eq.mp h1
      have h2' : b.hi = 0 := beq_iff_eq.mp h2
      simp [h1', h2', bmin4, bmax4, bround, qFloor_zero, qCeil_zero]
  · rfl

def binv (a : B) : B := bround ⟨a.hi⁻¹, a.lo⁻¹⟩

def bdiv (a b : B) : B := bmul a (binv b)

def bsqrt (_a : B) (c : B) : B := c

theorem badd_check (a b : B) : CheckAdd a b (badd a b) :=
  ⟨qFloor_le _, le_qCeil _⟩

theorem bneg_check (a : B) : CheckNeg a (bneg a) := by
  simp [CheckNeg, bneg]

theorem bmul_check (a b : B) : CheckMul a b (bmul a b) := by
  have hlo := qFloor_le (bmin4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi))
  have hhi := le_qCeil (bmax4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi))
  dsimp [CheckMul, bmul, bround, bmin4, bmax4] at hlo hhi ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hlo.trans (min_le_left _ _)
  · exact hlo.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact hlo.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact hlo.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  · exact (le_max_left _ _).trans hhi
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hhi
  · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hhi
  · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hhi

theorem binv_check {a : B} (ha : 0 < a.lo ∨ a.hi < 0) :
    CheckInv a (binv a) :=
  ⟨ha, qFloor_le _, le_qCeil _⟩

theorem bdiv_check {a b : B} (_hb : 0 < b.lo ∨ b.hi < 0) :
    CheckMul a (binv b) (bdiv a b) := bmul_check a (binv b)

theorem bsqrt_check {a c : B} (h : CheckSqrt a c) : CheckSqrt a (bsqrt a c) := h

theorem badd_contains {a b : B} {x y : ℝ}
    (ha : Contains a x) (hb : Contains b y) : Contains (badd a b) (x+y) :=
  Exact.Interval.add (badd_check a b) ha hb

theorem bneg_contains {a : B} {x : ℝ}
    (ha : Contains a x) : Contains (bneg a) (-x) :=
  Exact.Interval.neg (bneg_check a) ha

theorem bsub_contains {a b : B} {x y : ℝ}
    (ha : Contains a x) (hb : Contains b y) : Contains (bsub a b) (x-y) := by
  simpa [bsub, sub_eq_add_neg] using badd_contains ha (bneg_contains hb)

theorem bmul_contains {a b : B} {x y : ℝ}
    (ha : Contains a x) (hb : Contains b y) : Contains (bmul a b) (x*y) :=
  Exact.Interval.mul (bmul_check a b) ha hb

theorem binv_contains {a : B} {x : ℝ}
    (ha0 : 0 < a.lo ∨ a.hi < 0) (ha : Contains a x) :
    Contains (binv a) x⁻¹ :=
  Exact.Interval.inv (binv_check ha0) ha

theorem bdiv_contains {a b : B} {x y : ℝ}
    (hb0 : 0 < b.lo ∨ b.hi < 0) (ha : Contains a x) (hb : Contains b y) :
    Contains (bdiv a b) (x/y) := by
  simpa [bdiv, div_eq_mul_inv] using bmul_contains ha (binv_contains hb0 hb)

theorem bsqrt_contains {a c : B} {x : ℝ}
    (hc : CheckSqrt a c) (ha : Contains a x) : Contains (bsqrt a c) (Real.sqrt x) :=
  Exact.Interval.sqrt (bsqrt_check hc) ha

structure JBox where
  val : B
  der : B

structure PBox where
  x : JBox
  y : JBox

def jzero : JBox := ⟨bconst 0, bconst 0⟩

def jconst (q : ℚ) : JBox := ⟨bconst q, bconst 0⟩

def jadd (a b : JBox) : JBox :=
  ⟨badd a.val b.val, badd a.der b.der⟩

def jneg (a : JBox) : JBox := ⟨bneg a.val, bneg a.der⟩

def jsub (a b : JBox) : JBox := jadd a (jneg b)

def jmul (a b : JBox) : JBox :=
  ⟨bmul a.val b.val,
   badd (bmul a.der b.val) (bmul a.val b.der)⟩

def jinv (a : JBox) : JBox :=
  let q := binv a.val
  ⟨q, bneg (bmul (bmul a.der q) q)⟩

def jsqrt (a : JBox) (root : B) : JBox :=
  ⟨root, bmul a.der (binv ⟨2 * root.lo, 2 * root.hi⟩)⟩

def padd (a b : PBox) : PBox := ⟨jadd a.x b.x, jadd a.y b.y⟩

def pneg (a : PBox) : PBox := ⟨jneg a.x, jneg a.y⟩

def psub (a b : PBox) : PBox := padd a (pneg b)

def pscale (a : JBox) (p : PBox) : PBox := ⟨jmul a p.x, jmul a p.y⟩

def psqNorm (p : PBox) : JBox := jadd (jmul p.x p.x) (jmul p.y p.y)

def pcross (p q : PBox) : JBox := jsub (jmul p.x q.y) (jmul p.y q.x)

def psqDist (p q : PBox) : JBox := psqNorm (psub p q)

def pconst (x y : ℚ) : PBox := ⟨jconst x, jconst y⟩

def pzero : PBox := pconst 0 0

def jCircumDen (a b c : PBox) : JBox :=
  let u := psub b a
  let v := psub c a
  jmul (jconst 2) (pcross u v)

def jdiv (a b : JBox) : JBox :=
  jmul a (jinv b)

def jCircum (a b c : PBox) : PBox :=
  let u := psub b a
  let v := psub c a
  let d := jCircumDen a b c
  let su := psqNorm u
  let sv := psqNorm v
  ⟨jadd a.x (jdiv (jsub (jmul su v.y) (jmul u.y sv)) d),
   jadd a.y (jdiv (jsub (jmul u.x sv) (jmul su v.x)) d)⟩

private def jCircumFast (a b c : PBox) : PBox :=
  let u := psub b a
  let v := psub c a
  let dInv := jinv (jmul (jconst 2) (pcross u v))
  let su := psqNorm u
  let sv := psqNorm v
  ⟨jadd a.x (jmul (jsub (jmul su v.y) (jmul u.y sv)) dInv),
   jadd a.y (jmul (jsub (jmul u.x sv) (jmul su v.x)) dInv)⟩

@[local csimp] private theorem jCircum_eq_fast : jCircum = jCircumFast := rfl

def jBoundaryN (a b : PBox) : PBox := psub b a

def jBoundaryNN (a b : PBox) : JBox := psqNorm (jBoundaryN a b)

def jBoundaryK (a b : PBox) : JBox :=
  jdiv (jsub (psqNorm b) (psqNorm a)) (jconst 2)

def jBoundaryFoot (a b : PBox) : PBox :=
  pscale (jdiv (jBoundaryK a b) (jBoundaryNN a b)) (jBoundaryN a b)

def jBoundaryRad (a b : PBox) (r : JBox) : JBox :=
  jdiv (jsub (jmul r r) (psqNorm (jBoundaryFoot a b))) (jBoundaryNN a b)

def jBoundary (a b : PBox) (r : JBox) (height : B) : PBox :=
  let n := jBoundaryN a b
  let foot := jBoundaryFoot a b
  let heightJ := jsqrt (jBoundaryRad a b r) height
  ⟨jadd foot.x (jmul heightJ n.y), jsub foot.y (jmul heightJ n.x)⟩

private def jBoundaryFast (a b : PBox) (r : JBox) (height : B) : PBox :=
  let n := jBoundaryN a b
  let nn := psqNorm n
  let k := jdiv (jsub (psqNorm b) (psqNorm a)) (jconst 2)
  let foot := pscale (jdiv k nn) n
  let rad := jdiv (jsub (jmul r r) (psqNorm foot)) nn
  let heightJ := jsqrt rad height
  ⟨jadd foot.x (jmul heightJ n.y), jsub foot.y (jmul heightJ n.x)⟩

@[local csimp] private theorem jBoundary_eq_fast : jBoundary = jBoundaryFast := rfl

instance : Zero JBox := ⟨jzero⟩
instance : Add JBox := ⟨jadd⟩

def parameterBounds : Fin 9 → B := ![
  Root.Circuit.b8,
  badd (bconst 1) Root.Circuit.b11,
  Root.Circuit.b15,
  Root.Circuit.b26,
  Root.Circuit.b83,
  Root.Circuit.b87,
  Root.Circuit.b38,
  Root.Circuit.b29,
  ⟨RCenter-boxRadius, RCenter+boxRadius⟩]

def parameterJBox (k : Fin 9) : Fin 9 → JBox :=
  fun i => if i = k then ⟨parameterBounds i, bconst 1⟩
    else ⟨parameterBounds i, bconst 0⟩

def heightBounds : Fin 12 → B := ![
  ⟨2492082687863668808741041906352441259461255108/10^45,
    2492082687863668808741041906352441259461255109/10^45⟩,
  ⟨2348904954289489281513503841931838607532779709/10^45,
    2348904954289489281513503841931838607532779710/10^45⟩,
  ⟨1954217300875752407837770257851754948412280908/10^45,
    1954217300875752407837770257851754948412280909/10^45⟩,
  ⟨2348904954289489281513503841931838607532779709/10^45,
    2348904954289489281513503841931838607532779710/10^45⟩,
  ⟨2492082687863668808741041906352441259461255108/10^45,
    2492082687863668808741041906352441259461255109/10^45⟩,
  ⟨2081124018273276214416321606871671693573169984/10^45,
    2081124018273276214416321606871671693573169985/10^45⟩,
  ⟨2492082687863668808741041906352441259461255108/10^45,
    2492082687863668808741041906352441259461255109/10^45⟩,
  ⟨2348904954289489281513503841931838607532779709/10^45,
    2348904954289489281513503841931838607532779710/10^45⟩,
  ⟨1954217300875752407837770257851754948412280908/10^45,
    1954217300875752407837770257851754948412280909/10^45⟩,
  ⟨2348904954289489281513503841931838607532779709/10^45,
    2348904954289489281513503841931838607532779710/10^45⟩,
  ⟨2492082687863668808741041906352441259461255108/10^45,
    2492082687863668808741041906352441259461255109/10^45⟩,
  ⟨2081124018273276214416321606871671693573169984/10^45,
    2081124018273276214416321606871671693573169985/10^45⟩]

def jCenters (z : Fin 9 → JBox) : Fin 16 → PBox :=
  fun i => (#v[
    ⟨z 0, jzero⟩, ⟨jneg (z 0), jzero⟩, ⟨jzero, z 1⟩, ⟨jzero, jneg (z 1)⟩,
    ⟨z 2, z 3⟩, ⟨jneg (z 2), z 3⟩, ⟨jneg (z 2), jneg (z 3)⟩, ⟨z 2, jneg (z 3)⟩,
    ⟨z 4, z 5⟩, ⟨jneg (z 4), z 5⟩, ⟨jneg (z 4), jneg (z 5)⟩, ⟨z 4, jneg (z 5)⟩,
    ⟨z 6, z 7⟩, ⟨jneg (z 6), z 7⟩, ⟨jneg (z 6), jneg (z 7)⟩, ⟨z 6, jneg (z 7)⟩] : Vector PBox 16)[i]

def tripleFirstIdx (i : Fin 10) : Fin 16 :=
  ⟨(Lower.Candidate.Input.movingTriples i).1, by fin_cases i <;> decide⟩

def tripleSecondIdx (i : Fin 10) : Fin 16 :=
  ⟨(Lower.Candidate.Input.movingTriples i).2.1, by fin_cases i <;> decide⟩

def tripleThirdIdx (i : Fin 10) : Fin 16 :=
  ⟨(Lower.Candidate.Input.movingTriples i).2.2, by fin_cases i <;> decide⟩

def pairFirstIdx (i : Fin 12) : Fin 16 :=
  ⟨(Lower.Candidate.Input.movingPairs i).1, by fin_cases i <;> decide⟩

def pairSecondIdx (i : Fin 12) : Fin 16 :=
  ⟨(Lower.Candidate.Input.movingPairs i).2, by fin_cases i <;> decide⟩

def jFaceConstraint (z : Fin 9 → JBox) (i : Fin 10) : JBox :=
  jsub (psqDist (jCircum (jCenters z (tripleFirstIdx i))
    (jCenters z (tripleSecondIdx i)) (jCenters z (tripleThirdIdx i)))
    (jCenters z (tripleFirstIdx i))) (jconst 1)

def jPairConstraint (z : Fin 9 → JBox) (i : Fin 12) : JBox :=
  jsub (psqDist (jBoundary (jCenters z (pairFirstIdx i))
    (jCenters z (pairSecondIdx i)) (z 8) (heightBounds i))
    (jCenters z (pairFirstIdx i))) (jconst 1)

def jConstraint (z : Fin 9 → JBox) (i : Fin 22) : JBox :=
  if hi : i.val < 10 then jFaceConstraint z ⟨i.val, hi⟩
  else jPairConstraint z ⟨i.val-10, by omega⟩

def JRealizes (j : JBox) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Contains j.val (f x) ∧
    ∃ d, HasDerivAt f d x ∧ Contains j.der d

def PRealizes (p : PBox) (f : ℝ → Point) (x : ℝ) : Prop :=
  JRealizes p.x (fun t => (f t).1) x ∧
  JRealizes p.y (fun t => (f t).2) x

theorem jconst_realizes (q : ℚ) (f : ℝ → ℝ) (x : ℝ)
    (hf : ∀ t, f t = (q : ℝ)) :
    JRealizes (jconst q) f x := by
  have hfun : f = (fun _ => (q : ℝ)) := funext hf
  rw [hfun]
  refine ⟨?_, 0, hasDerivAt_const x (q : ℝ), ?_⟩
  · simpa [jconst, bconst] using (Exact.Interval.constant q)
  · simpa [jconst, bconst] using (Exact.Interval.constant 0)

theorem jzero_realizes (f : ℝ → ℝ) (x : ℝ)
    (hf : ∀ t, f t = 0) : JRealizes jzero f x := by
  have hfun : f = (fun _ => (0 : ℝ)) := funext hf
  rw [hfun]
  refine ⟨?_, 0, hasDerivAt_const x (0 : ℝ), ?_⟩
  · simpa [jzero, bconst] using (Exact.Interval.constant 0)
  · simpa [jzero, bconst] using (Exact.Interval.constant 0)

theorem jadd_realizes {a b : JBox} {f g : ℝ → ℝ} {x : ℝ}
    (ha : JRealizes a f x) (hb : JRealizes b g x) :
    JRealizes (jadd a b) (fun t => f t + g t) x := by
  rcases ha with ⟨hfa, da, hda, hdaBox⟩
  rcases hb with ⟨hgb, db, hdb, hdbBox⟩
  refine ⟨badd_contains hfa hgb, da+db, hda.add hdb, ?_⟩
  exact badd_contains hdaBox hdbBox

theorem jneg_realizes {a : JBox} {f : ℝ → ℝ} {x : ℝ}
    (ha : JRealizes a f x) :
    JRealizes (jneg a) (fun t => -f t) x := by
  rcases ha with ⟨hfa, da, hda, hdaBox⟩
  refine ⟨bneg_contains hfa, -da, hda.neg, ?_⟩
  exact bneg_contains hdaBox

theorem jsub_realizes {a b : JBox} {f g : ℝ → ℝ} {x : ℝ}
    (ha : JRealizes a f x) (hb : JRealizes b g x) :
    JRealizes (jsub a b) (fun t => f t - g t) x := by
  simpa [jsub, sub_eq_add_neg] using jadd_realizes ha (jneg_realizes hb)

theorem jmul_realizes {a b : JBox} {f g : ℝ → ℝ} {x : ℝ}
    (ha : JRealizes a f x) (hb : JRealizes b g x) :
    JRealizes (jmul a b) (fun t => f t * g t) x := by
  rcases ha with ⟨hfa, da, hda, hdaBox⟩
  rcases hb with ⟨hgb, db, hdb, hdbBox⟩
  refine ⟨bmul_contains hfa hgb, da*g x + f x*db, hda.mul hdb, ?_⟩
  exact badd_contains (bmul_contains hdaBox hgb) (bmul_contains hfa hdbBox)

theorem jinv_realizes {a : JBox} {f : ℝ → ℝ} {x : ℝ}
    (ha0 : 0 < a.val.lo ∨ a.val.hi < 0) (ha : JRealizes a f x) :
    JRealizes (jinv a) (fun t => (f t)⁻¹) x := by
  rcases ha with ⟨hfa, d, hd, hdBox⟩
  have hne : f x ≠ 0 := Exact.Interval.ne_zero ha0 hfa
  have hi := binv_contains ha0 hfa
  have hdi := binv_contains ha0 hfa
  have hder : HasDerivAt (fun t => (f t)⁻¹)
      (-(d*(f x)⁻¹*(f x)⁻¹)) x := deriv_inv_form hd hne
  refine ⟨hi, _, hder, ?_⟩
  exact bneg_contains (bmul_contains (bmul_contains hdBox hi) hi)

theorem jsqrt_realizes {a : JBox} {root : B} {f : ℝ → ℝ} {x : ℝ}
    (ha0 : 0 < a.val.lo) (hroot : 0 < root.lo) (_hroot_hi : 0 < root.hi)
    (hc : CheckSqrt a.val root)
    (ha : JRealizes a f x) :
    JRealizes (jsqrt a root) (fun t => Real.sqrt (f t)) x := by
  rcases ha with ⟨hfa, d, hd, hdBox⟩
  have hne : f x ≠ 0 := by
    exact ne_of_gt ((show (0 : ℝ) < (a.val.lo : ℝ) by exact_mod_cast ha0).trans_le hfa.1)
  have hs : Contains root (Real.sqrt (f x)) := Exact.Interval.sqrt hc hfa
  have htwo : Contains ⟨2 * root.lo, 2 * root.hi⟩ (2 * Real.sqrt (f x)) := by
    constructor
    · change ((2 * root.lo : ℚ) : ℝ) ≤ 2 * Real.sqrt (f x)
      push_cast
      linarith [hs.1]
    · change 2 * Real.sqrt (f x) ≤ ((2 * root.hi : ℚ) : ℝ)
      push_cast
      linarith [hs.2]
  have htwo0 : (0 : ℚ) < 2 * root.lo := by linarith [hroot]
  have hinv := binv_contains (Or.inl htwo0) htwo
  have hder := deriv_sqrt_form hd hne
  refine ⟨hs, _, hder, ?_⟩
  exact bmul_contains hdBox hinv

theorem jdiv_realizes {a b : JBox} {f g : ℝ → ℝ} {x : ℝ}
    (hb0 : 0 < b.val.lo ∨ b.val.hi < 0)
    (ha : JRealizes a f x) (hb : JRealizes b g x) :
    JRealizes (jdiv a b) (fun t => f t / g t) x := by
  simpa [jdiv, div_eq_mul_inv] using
    jmul_realizes ha (jinv_realizes hb0 hb)

theorem padd_realizes {a b : PBox} {f g : ℝ → Point} {x : ℝ}
    (ha : PRealizes a f x) (hb : PRealizes b g x) :
    PRealizes (padd a b)
      (fun t => ((f t).1 + (g t).1, (f t).2 + (g t).2)) x := by
  simpa [PRealizes, padd] using And.intro
    (jadd_realizes ha.1 hb.1) (jadd_realizes ha.2 hb.2)

theorem pneg_realizes {a : PBox} {f : ℝ → Point} {x : ℝ}
    (ha : PRealizes a f x) :
    PRealizes (pneg a) (fun t => (-(f t).1, -(f t).2)) x := by
  simpa [PRealizes, pneg] using And.intro
    (jneg_realizes ha.1) (jneg_realizes ha.2)

theorem psub_realizes {a b : PBox} {f g : ℝ → Point} {x : ℝ}
    (ha : PRealizes a f x) (hb : PRealizes b g x) :
    PRealizes (psub a b)
      (fun t => ((f t).1 - (g t).1, (f t).2 - (g t).2)) x := by
  simpa [PRealizes, psub, padd, sub_eq_add_neg] using
    padd_realizes ha (pneg_realizes hb)

theorem pscale_realizes {a : JBox} {p : PBox} {f : ℝ → ℝ}
    {g : ℝ → Point} {x : ℝ}
    (ha : JRealizes a f x) (hp : PRealizes p g x) :
    PRealizes (pscale a p)
      (fun t => (f t * (g t).1, f t * (g t).2)) x := by
  simpa [PRealizes, pscale] using And.intro
    (jmul_realizes ha hp.1) (jmul_realizes ha hp.2)

theorem psqNorm_realizes {p : PBox} {f : ℝ → Point} {x : ℝ}
    (hp : PRealizes p f x) :
    JRealizes (psqNorm p) (fun t => sqNorm (f t)) x := by
  simpa [psqNorm, sqNorm, pow_two] using jadd_realizes
    (jmul_realizes hp.1 hp.1) (jmul_realizes hp.2 hp.2)

theorem pcross_realizes {p q : PBox} {f g : ℝ → Point} {x : ℝ}
    (hp : PRealizes p f x) (hq : PRealizes q g x) :
    JRealizes (pcross p q) (fun t => cross (f t) (g t)) x := by
  simpa [pcross, cross] using jsub_realizes
    (jmul_realizes hp.1 hq.2) (jmul_realizes hp.2 hq.1)

theorem psqDist_realizes {p q : PBox} {f g : ℝ → Point} {x : ℝ}
    (hp : PRealizes p f x) (hq : PRealizes q g x) :
    JRealizes (psqDist p q) (fun t => sqDist (f t) (g t)) x := by
  simpa [psqDist, sqDist, sqNorm, vsub, pow_two] using
    psqNorm_realizes (psub_realizes hp hq)

theorem circuit_h (p : Point) : Root.Circuit.n11 p = h p.1 := by
  simp [Root.Circuit.n11, Root.Circuit.n10, Root.Circuit.n9,
    Root.Circuit.n0, Root.Circuit.n7, Root.Circuit.n6, Root.Circuit.n2,
    Root.Circuit.n3, h]
  field_simp [ne_of_gt (show (0 : ℝ) < 1+p.1^2 by positivity)]

def parameterPath (k l : Fin 9) : ℝ → ℝ :=
  fun x => Function.update Root.StressModel.parameters k x l

theorem parameter_bounds_contains (i : Fin 9) :
    Contains (parameterBounds i) (Root.StressModel.parameters i) := by
  let p : Point := (exactRoot.t, exactRoot.R)
  fin_cases i
  · have h0 := Ranges.Circuit.range8 p exactRoot.inBox
    rw [Root.Balance.circuit_s p] at h0
    simpa [parameterBounds, Root.StressModel.parameters, p] using h0
  · have h1 := Ranges.Circuit.range11 p exactRoot.inBox
    rw [circuit_h p] at h1
    have h1' := badd_contains (Exact.Interval.constant 1) h1
    simpa [bconst, parameterBounds, Root.StressModel.parameters, p] using h1'
  · have h2 := Ranges.Circuit.range15 p exactRoot.inBox
    rw [Root.Balance.circuit_b p] at h2
    simpa [parameterBounds, Root.StressModel.parameters, p] using h2
  · have h3 := Ranges.Circuit.range26 p exactRoot.inBox
    rw [Root.Balance.circuit_c p] at h3
    simpa [parameterBounds, Root.StressModel.parameters, p] using h3
  · have h4 := Ranges.Circuit.range83 p exactRoot.inBox
    rw [Root.Balance.circuit_qx p] at h4
    simpa [parameterBounds, Root.StressModel.parameters, p] using h4
  · have h5 := Ranges.Circuit.range87 p exactRoot.inBox
    rw [Root.Balance.circuit_qy p] at h5
    simpa [parameterBounds, Root.StressModel.parameters, p] using h5
  · have h6 := Ranges.Circuit.range38 p exactRoot.inBox
    rw [Root.Balance.circuit_f p] at h6
    simpa [parameterBounds, Root.StressModel.parameters, p] using h6
  · have h7 := Ranges.Circuit.range29 p exactRoot.inBox
    rw [Root.Balance.circuit_g p] at h7
    simpa [parameterBounds, Root.StressModel.parameters, p] using h7
  · change Contains ⟨RCenter-boxRadius, RCenter+boxRadius⟩ exactRoot.R
    exact exactRoot.inBox.2.2

theorem parameterJ_realizes (k l : Fin 9) :
    JRealizes (parameterJBox k l)
      (fun x => Function.update Root.StressModel.parameters k x l)
      (Root.StressModel.parameters k) := by
  by_cases hkl : l = k
  · subst l
    refine ⟨?_, 1, ?_, ?_⟩
    · simpa [parameterJBox, bconst] using parameter_bounds_contains k
    · simpa using (hasDerivAt_id' (Root.StressModel.parameters k))
    · simpa [parameterJBox, bconst] using (Exact.Interval.constant 1)
  · refine ⟨?_, 0, ?_, ?_⟩
    · simpa [parameterJBox, bconst, hkl] using parameter_bounds_contains l
    · have hc := hasDerivAt_const (Root.StressModel.parameters k)
        (Root.StressModel.parameters l)
      simpa [hkl] using hc
    · simpa [parameterJBox, bconst, hkl] using (Exact.Interval.constant 0)

theorem jCenters_realizes (k : Fin 9) (i : Fin 16) :
    PRealizes (jCenters (parameterJBox k) i)
      (fun x => Root.StressModel.centers (Function.update Root.StressModel.parameters k x) i)
      (Root.StressModel.parameters k) := by
  have hz : JRealizes jzero (fun _ : ℝ => 0) (Root.StressModel.parameters k) :=
    jzero_realizes (fun _ : ℝ => 0) _ (fun _ => rfl)
  fin_cases i
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (parameterJ_realizes k 0) hz
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (jneg_realizes (parameterJ_realizes k 0)) hz
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro hz (parameterJ_realizes k 1)
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro hz (jneg_realizes (parameterJ_realizes k 1))
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (parameterJ_realizes k 2) (parameterJ_realizes k 3)
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (jneg_realizes (parameterJ_realizes k 2)) (parameterJ_realizes k 3)
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (jneg_realizes (parameterJ_realizes k 2))
        (jneg_realizes (parameterJ_realizes k 3))
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (parameterJ_realizes k 2) (jneg_realizes (parameterJ_realizes k 3))
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (parameterJ_realizes k 4) (parameterJ_realizes k 5)
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (jneg_realizes (parameterJ_realizes k 4)) (parameterJ_realizes k 5)
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (jneg_realizes (parameterJ_realizes k 4))
        (jneg_realizes (parameterJ_realizes k 5))
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (parameterJ_realizes k 4) (jneg_realizes (parameterJ_realizes k 5))
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (parameterJ_realizes k 6) (parameterJ_realizes k 7)
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (jneg_realizes (parameterJ_realizes k 6)) (parameterJ_realizes k 7)
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (jneg_realizes (parameterJ_realizes k 6))
        (jneg_realizes (parameterJ_realizes k 7))
  · simpa [jCenters, Root.StressModel.centers, PRealizes, parameterPath] using
      And.intro (parameterJ_realizes k 6) (jneg_realizes (parameterJ_realizes k 7))

theorem jCircum_realizes {a b c : PBox} {f g hfun : ℝ → Point} {x : ℝ}
    (ha : PRealizes a f x) (hb : PRealizes b g x) (hc : PRealizes c hfun x)
    (hden : 0 < (jCircumDen a b c).val.lo ∨
      (jCircumDen a b c).val.hi < 0) :
    PRealizes (jCircum a b c)
      (fun t => Root.StressModel.circum (f t) (g t) (hfun t)) x := by
  let u := psub b a
  let v := psub c a
  have hu := psub_realizes hb ha
  have hv := psub_realizes hc ha
  have htwo : JRealizes (jconst 2) (fun _ : ℝ => (2 : ℝ)) x :=
    jconst_realizes 2 _ _ (fun _ => rfl)
  have hd := jmul_realizes htwo (pcross_realizes hu hv)
  have hsu := psqNorm_realizes hu
  have hsv := psqNorm_realizes hv
  have hnx := jsub_realizes (jmul_realizes hsu hv.2)
    (jmul_realizes hu.2 hsv)
  have hny := jsub_realizes (jmul_realizes hu.1 hsv)
    (jmul_realizes hsu hv.1)
  have hqx := jdiv_realizes hden hnx hd
  have hqy := jdiv_realizes hden hny hd
  have hx := jadd_realizes ha.1 hqx
  have hy := jadd_realizes ha.2 hqy
  refine ⟨?_, ?_⟩
  · simpa [PRealizes, jCircum, jCircumDen, u, v,
      Root.StressModel.circum, sqNorm, vsub, cross, div_eq_mul_inv, pow_two] using hx
  · simpa [PRealizes, jCircum, jCircumDen, u, v,
      Root.StressModel.circum, sqNorm, vsub, cross, div_eq_mul_inv, pow_two] using hy

theorem jBoundary_realizes {a b : PBox} {r : JBox}
    {f g : ℝ → Point} {R : ℝ → ℝ} {x : ℝ} {height : B}
    (ha : PRealizes a f x) (hb : PRealizes b g x)
    (hr : JRealizes r R x)
    (hn : 0 < (jBoundaryNN a b).val.lo)
    (hrad : CheckSqrt (jBoundaryRad a b r).val height)
    (hheight : 0 < height.lo) (hheight_hi : 0 < height.hi) :
    PRealizes (jBoundary a b r height)
      (fun t => Root.StressModel.boundary (f t) (g t) (R t)) x := by
  let n := jBoundaryN a b
  let nn := jBoundaryNN a b
  let k := jBoundaryK a b
  let foot := jBoundaryFoot a b
  let rad := jBoundaryRad a b r
  have hnR := psub_realizes hb ha
  have hnnR := psqNorm_realizes hnR
  have hknum := jsub_realizes (psqNorm_realizes hb) (psqNorm_realizes ha)
  have htwo : JRealizes (jconst 2) (fun _ : ℝ => (2 : ℝ)) x :=
    jconst_realizes 2 _ _ (fun _ => rfl)
  have hkR := jdiv_realizes (Or.inl (by norm_num : (0 : ℚ) < 2)) hknum htwo
  have hfootR := pscale_realizes (jdiv_realizes (Or.inl hn) hkR hnnR) hnR
  have hradnum := jsub_realizes (jmul_realizes hr hr) (psqNorm_realizes hfootR)
  have hradR := jdiv_realizes (Or.inl hn) hradnum hnnR
  have hradlo : 0 < rad.val.lo := by
    have hsq : (height.lo : ℝ)^2 ≤ (rad.val.lo : ℝ) := by
      exact_mod_cast hrad.2.2.2.1
    have hh : (0 : ℝ) < height.lo := by exact_mod_cast hheight
    have hsqpos : (0 : ℝ) < (height.lo : ℝ)^2 := sq_pos_of_pos hh
    have hrpos : (0 : ℝ) < (rad.val.lo : ℝ) := lt_of_lt_of_le hsqpos hsq
    exact_mod_cast hrpos
  have hheightR := jsqrt_realizes hradlo hheight hheight_hi hrad hradR
  have hx := jadd_realizes hfootR.1 (jmul_realizes hheightR hnR.2)
  have hy := jsub_realizes hfootR.2 (jmul_realizes hheightR hnR.1)
  refine ⟨?_, ?_⟩
  · simpa [PRealizes, jBoundary, jBoundaryN, jBoundaryNN, jBoundaryK,
      jBoundaryFoot, jBoundaryRad, n, nn, k, foot, rad,
      Root.StressModel.boundary, sqNorm, vsub, vsmul, div_eq_mul_inv, pow_two] using hx
  · simpa [PRealizes, jBoundary, jBoundaryN, jBoundaryNN, jBoundaryK,
      jBoundaryFoot, jBoundaryRad, n, nn, k, foot, rad,
      Root.StressModel.boundary, sqNorm, vsub, vsmul, div_eq_mul_inv, pow_two] using hy

def actualJParameters : Fin 9 → JBox := parameterJBox 0

def tripleDenBox (i : Fin 10) : B :=
  (jCircumDen (jCenters actualJParameters (tripleFirstIdx i))
    (jCenters actualJParameters (tripleSecondIdx i))
    (jCenters actualJParameters (tripleThirdIdx i))).val

def pairNNBox (i : Fin 12) : B :=
  (jBoundaryNN (jCenters actualJParameters (pairFirstIdx i))
    (jCenters actualJParameters (pairSecondIdx i))).val

def pairRadBox (i : Fin 12) : B :=
  (jBoundaryRad (jCenters actualJParameters (pairFirstIdx i))
    (jCenters actualJParameters (pairSecondIdx i)) (actualJParameters 8)).val

theorem triple_den_sign : ∀ i : Fin 10,
    0 < (tripleDenBox i).lo ∨ (tripleDenBox i).hi < 0 := by
  native_decide

theorem pair_nn_positive : ∀ i : Fin 12, 0 < (pairNNBox i).lo := by
  native_decide

theorem pair_rad_check : ∀ i : Fin 12,
    CheckSqrt (pairRadBox i) (heightBounds i) := by
  native_decide

theorem height_positive : ∀ i : Fin 12,
    0 < (heightBounds i).lo ∧ 0 < (heightBounds i).hi := by
  native_decide

private theorem jadd_val (a b : JBox) : (jadd a b).val = badd a.val b.val := rfl
private theorem jneg_val (a : JBox) : (jneg a).val = bneg a.val := rfl
private theorem jsub_val (a b : JBox) : (jsub a b).val = bsub a.val b.val := rfl
private theorem jmul_val (a b : JBox) : (jmul a b).val = bmul a.val b.val := rfl
private theorem jinv_val (a : JBox) : (jinv a).val = binv a.val := rfl
private theorem jdiv_val (a b : JBox) : (jdiv a b).val = bdiv a.val b.val := rfl

private theorem parameterJBox_val (k i : Fin 9) :
    (parameterJBox k i).val = (actualJParameters i).val := by
  unfold actualJParameters parameterJBox
  split_ifs <;> rfl

private theorem jCenters_val (k : Fin 9) (i : Fin 16) :
    (jCenters (parameterJBox k) i).x.val = (jCenters actualJParameters i).x.val ∧
    (jCenters (parameterJBox k) i).y.val = (jCenters actualJParameters i).y.val := by
  fin_cases i <;>
    simp [jCenters, jneg_val, parameterJBox_val]

private theorem jadd_val_congr {a1 b1 a2 b2 : JBox}
    (ha : a1.val = a2.val) (hb : b1.val = b2.val) :
    (jadd a1 b1).val = (jadd a2 b2).val := by
  rw [jadd_val, jadd_val, ha, hb]

private theorem jsub_val_congr {a1 b1 a2 b2 : JBox}
    (ha : a1.val = a2.val) (hb : b1.val = b2.val) :
    (jsub a1 b1).val = (jsub a2 b2).val := by
  rw [jsub_val, jsub_val, ha, hb]

private theorem jmul_val_congr {a1 b1 a2 b2 : JBox}
    (ha : a1.val = a2.val) (hb : b1.val = b2.val) :
    (jmul a1 b1).val = (jmul a2 b2).val := by
  rw [jmul_val, jmul_val, ha, hb]

private theorem jdiv_val_congr {a1 b1 a2 b2 : JBox}
    (ha : a1.val = a2.val) (hb : b1.val = b2.val) :
    (jdiv a1 b1).val = (jdiv a2 b2).val := by
  rw [jdiv_val, jdiv_val, ha, hb]

private theorem psub_val {a1 b1 a2 b2 : PBox}
    (ha : a1.x.val = a2.x.val ∧ a1.y.val = a2.y.val)
    (hb : b1.x.val = b2.x.val ∧ b1.y.val = b2.y.val) :
    (psub a1 b1).x.val = (psub a2 b2).x.val ∧
    (psub a1 b1).y.val = (psub a2 b2).y.val := by
  refine ⟨?_, ?_⟩
  · change (jadd a1.x (jneg b1.x)).val = (jadd a2.x (jneg b2.x)).val
    exact jadd_val_congr ha.1 (by rw [jneg_val, jneg_val, hb.1])
  · change (jadd a1.y (jneg b1.y)).val = (jadd a2.y (jneg b2.y)).val
    exact jadd_val_congr ha.2 (by rw [jneg_val, jneg_val, hb.2])

private theorem psqNorm_val {a1 a2 : PBox}
    (ha : a1.x.val = a2.x.val ∧ a1.y.val = a2.y.val) :
    (psqNorm a1).val = (psqNorm a2).val :=
  jadd_val_congr (jmul_val_congr ha.1 ha.1) (jmul_val_congr ha.2 ha.2)

private theorem pcross_val {a1 b1 a2 b2 : PBox}
    (ha : a1.x.val = a2.x.val ∧ a1.y.val = a2.y.val)
    (hb : b1.x.val = b2.x.val ∧ b1.y.val = b2.y.val) :
    (pcross a1 b1).val = (pcross a2 b2).val :=
  jsub_val_congr (jmul_val_congr ha.1 hb.2) (jmul_val_congr ha.2 hb.1)

private theorem pscale_val {s1 s2 : JBox} {a1 a2 : PBox}
    (hs : s1.val = s2.val)
    (ha : a1.x.val = a2.x.val ∧ a1.y.val = a2.y.val) :
    (pscale s1 a1).x.val = (pscale s2 a2).x.val ∧
    (pscale s1 a1).y.val = (pscale s2 a2).y.val :=
  ⟨jmul_val_congr hs ha.1, jmul_val_congr hs ha.2⟩

theorem triple_den_sign_for : ∀ (k : Fin 9) (i : Fin 10),
    0 < (jCircumDen (jCenters (parameterJBox k) (tripleFirstIdx i))
      (jCenters (parameterJBox k) (tripleSecondIdx i))
      (jCenters (parameterJBox k) (tripleThirdIdx i))).val.lo ∨
    (jCircumDen (jCenters (parameterJBox k) (tripleFirstIdx i))
      (jCenters (parameterJBox k) (tripleSecondIdx i))
      (jCenters (parameterJBox k) (tripleThirdIdx i))).val.hi < 0 := by
  intro k i
  have hval :
      (jCircumDen (jCenters (parameterJBox k) (tripleFirstIdx i))
        (jCenters (parameterJBox k) (tripleSecondIdx i))
        (jCenters (parameterJBox k) (tripleThirdIdx i))).val = tripleDenBox i := by
    unfold tripleDenBox jCircumDen
    exact jmul_val_congr rfl
      (pcross_val
        (psub_val (jCenters_val k _) (jCenters_val k _))
        (psub_val (jCenters_val k _) (jCenters_val k _)))
  rw [hval]
  exact triple_den_sign i

theorem pair_nn_positive_for : ∀ (k : Fin 9) (i : Fin 12),
    0 < (jBoundaryNN (jCenters (parameterJBox k) (pairFirstIdx i))
      (jCenters (parameterJBox k) (pairSecondIdx i))).val.lo := by
  intro k i
  have hval :
      (jBoundaryNN (jCenters (parameterJBox k) (pairFirstIdx i))
        (jCenters (parameterJBox k) (pairSecondIdx i))).val = pairNNBox i := by
    unfold pairNNBox jBoundaryNN jBoundaryN
    exact psqNorm_val (psub_val (jCenters_val k _) (jCenters_val k _))
  rw [hval]
  exact pair_nn_positive i

theorem pair_rad_check_for : ∀ (k : Fin 9) (i : Fin 12),
    CheckSqrt
      (jBoundaryRad (jCenters (parameterJBox k) (pairFirstIdx i))
        (jCenters (parameterJBox k) (pairSecondIdx i)) (parameterJBox k 8)).val
      (heightBounds i) := by
  intro k i
  have hval :
      (jBoundaryRad (jCenters (parameterJBox k) (pairFirstIdx i))
        (jCenters (parameterJBox k) (pairSecondIdx i)) (parameterJBox k 8)).val = pairRadBox i := by
    unfold pairRadBox jBoundaryRad jBoundaryFoot jBoundaryK jBoundaryNN jBoundaryN
    have ha := jCenters_val k (pairFirstIdx i)
    have hb := jCenters_val k (pairSecondIdx i)
    have hn := psub_val hb ha
    have hnn := psqNorm_val hn
    have hk := jdiv_val_congr (b1 := jconst 2) (b2 := jconst 2)
      (jsub_val_congr (psqNorm_val hb) (psqNorm_val ha)) rfl
    have hq := jdiv_val_congr hk hnn
    have hfoot := pscale_val hq hn
    have hr := parameterJBox_val k 8
    exact jdiv_val_congr (jsub_val_congr (jmul_val_congr hr hr) (psqNorm_val hfoot)) hnn
  rw [hval]
  exact pair_rad_check i

theorem jFace_realizes (k : Fin 9) (j : Fin 10) :
    JRealizes (jFaceConstraint (parameterJBox k) j)
      (fun x => sqDist
        (Root.StressModel.circum
          (Root.StressModel.centers (Function.update Root.StressModel.parameters k x)
            (tripleFirstIdx j))
          (Root.StressModel.centers (Function.update Root.StressModel.parameters k x)
            (tripleSecondIdx j))
          (Root.StressModel.centers (Function.update Root.StressModel.parameters k x)
            (tripleThirdIdx j)))
        (Root.StressModel.centers (Function.update Root.StressModel.parameters k x)
          (tripleFirstIdx j)) - 1)
      (Root.StressModel.parameters k) := by
  have h0 := jCenters_realizes k (tripleFirstIdx j)
  have h1 := jCenters_realizes k (tripleSecondIdx j)
  have h2 := jCenters_realizes k (tripleThirdIdx j)
  have hc := jCircum_realizes h0 h1 h2 (triple_den_sign_for k j)
  have hd := psqDist_realizes hc h0
  have hone : JRealizes (jconst 1) (fun _ : ℝ => (1 : ℝ))
      (Root.StressModel.parameters k) := jconst_realizes 1 _ _ (fun _ => by norm_num)
  have hz := jsub_realizes hd hone
  exact hz

theorem jPair_realizes (k : Fin 9) (j : Fin 12) :
    JRealizes (jPairConstraint (parameterJBox k) j)
      (fun x => sqDist
        (Root.StressModel.boundary
          (Root.StressModel.centers (Function.update Root.StressModel.parameters k x)
            (pairFirstIdx j))
          (Root.StressModel.centers (Function.update Root.StressModel.parameters k x)
            (pairSecondIdx j))
          (Function.update Root.StressModel.parameters k x 8))
        (Root.StressModel.centers (Function.update Root.StressModel.parameters k x)
          (pairFirstIdx j)) - 1)
      (Root.StressModel.parameters k) := by
  have h0 := jCenters_realizes k (pairFirstIdx j)
  have h1 := jCenters_realizes k (pairSecondIdx j)
  have hr := parameterJ_realizes k 8
  have hheight := height_positive j
  have hb := jBoundary_realizes h0 h1 hr
    (pair_nn_positive_for k j) (pair_rad_check_for k j)
    hheight.1 hheight.2
  have hd := psqDist_realizes hb h0
  have hone : JRealizes (jconst 1) (fun _ : ℝ => (1 : ℝ))
      (Root.StressModel.parameters k) := jconst_realizes 1 _ _ (fun _ => by norm_num)
  have hz := jsub_realizes hd hone
  exact hz

def jFinSum : {n : ℕ} → (Fin n → JBox) → JBox
  | 0, _ => jzero
  | _n+1, j => jadd (j 0) (jFinSum (fun i => j i.succ))

theorem jFinSum_realizes {n : ℕ} {x : ℝ} (j : Fin n → JBox) (f : Fin n → ℝ → ℝ)
    (h : ∀ i, JRealizes (j i) (f i) x) :
    JRealizes (jFinSum j) (fun t => ∑ i : Fin n, f i t) x := by
  induction n with
  | zero =>
      simpa [jFinSum] using (jzero_realizes (fun _ : ℝ => 0) x (fun _ => rfl))
  | succ n ih =>
      have h0 := h 0
      have hs : ∀ i : Fin n, JRealizes (j i.succ) (f i.succ) x := by
        intro i
        exact h i.succ
      have ht := ih (j := fun i => j i.succ) (f := fun i => f i.succ) hs
      simpa [jFinSum, Fin.sum_univ_succ] using jadd_realizes h0 ht

def jTerm (z : Fin 9 → JBox) (k : Fin 8) (i : Fin 22) : JBox :=
  if hi : i.val < 10 then
    if Lower.Candidate.Input.movingOrbits i = k then
      jFaceConstraint z ⟨i.val, hi⟩ else jzero
  else
    if Lower.Candidate.Input.movingOrbits i = k then
      jPairConstraint z ⟨i.val-10, by omega⟩ else jzero

def orbitTerm (kp : Fin 9) (k : Fin 8) (i : Fin 22) : ℝ → ℝ :=
  fun x => if Lower.Candidate.Input.movingOrbits i = k then
    Root.StressModel.constraint (Function.update Root.StressModel.parameters kp x) i else 0

def jOrbitBox (z : Fin 9 → JBox) (k : Fin 8) : JBox :=
  jFinSum (fun i => jTerm z k i)

theorem jTerm_realizes (kp : Fin 9) (k : Fin 8) (i : Fin 22) :
    JRealizes (jTerm (parameterJBox kp) k i) (orbitTerm kp k i)
      (Root.StressModel.parameters kp) := by
  by_cases hi : i.val < 10
  · let j : Fin 10 := ⟨i.val, hi⟩
    by_cases heq : Lower.Candidate.Input.movingOrbits i = k
    · have hEq :
          (fun x => Root.StressModel.constraint (Function.update Root.StressModel.parameters kp x)
            ⟨j.val, by omega⟩) =
          (fun x => sqDist
            (Root.StressModel.circum
              (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
                (tripleFirstIdx j))
              (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
                (tripleSecondIdx j))
              (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
                (tripleThirdIdx j)))
            (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
              (tripleFirstIdx j)) - 1) := by
        funext x
        simpa [tripleFirstIdx, tripleSecondIdx, tripleThirdIdx,
          Root.Balance.tripleFirst, Root.Balance.tripleSecond,
          Root.Balance.tripleThird] using
          Root.Balance.face_constraint_eq (Function.update Root.StressModel.parameters kp x) j
      have hterm : jTerm (parameterJBox kp) k i = jFaceConstraint (parameterJBox kp) j := by
        simp [jTerm, hi, heq, j]
      have hOrbit : orbitTerm kp k i =
          (fun x => Root.StressModel.constraint (Function.update Root.StressModel.parameters kp x) i) := by
        funext x
        simp [orbitTerm, heq]
      have hiEq : (⟨j.val, by omega⟩ : Fin 22) = i := by
        apply Fin.ext
        rfl
      have hEqI :
          (fun x => Root.StressModel.constraint (Function.update Root.StressModel.parameters kp x) i) =
          (fun x => sqDist
            (Root.StressModel.circum
              (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
                (tripleFirstIdx j))
              (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
                (tripleSecondIdx j))
              (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
                (tripleThirdIdx j)))
            (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
              (tripleFirstIdx j)) - 1) := by
        rw [← hiEq]
        exact hEq
      rw [hterm, hOrbit, hEqI]
      exact jFace_realizes kp j
    · have hterm : jTerm (parameterJBox kp) k i = jzero := by
        simp [jTerm, hi, heq]
      have hOrbit : orbitTerm kp k i = (fun _ : ℝ => 0) := by
        funext x
        simp [orbitTerm, heq]
      rw [hterm, hOrbit]
      exact jzero_realizes (fun _ : ℝ => 0) _ (fun _ => rfl)
  · let j : Fin 12 := ⟨i.val-10, by omega⟩
    by_cases heq : Lower.Candidate.Input.movingOrbits i = k
    · have hEq :
          (fun x => Root.StressModel.constraint (Function.update Root.StressModel.parameters kp x)
            ⟨10 + j.val, by omega⟩) =
          (fun x => sqDist
            (Root.StressModel.boundary
              (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
                (pairFirstIdx j))
              (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
                (pairSecondIdx j))
              (Function.update Root.StressModel.parameters kp x 8))
            (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
              (pairFirstIdx j)) - 1) := by
        funext x
        simpa [pairFirstIdx, pairSecondIdx, Root.Balance.pairFirst,
          Root.Balance.pairSecond] using
          Root.Balance.pair_constraint_eq (Function.update Root.StressModel.parameters kp x) j
      have hterm : jTerm (parameterJBox kp) k i = jPairConstraint (parameterJBox kp) j := by
        simp [jTerm, hi, heq, j]
      have hOrbit : orbitTerm kp k i =
          (fun x => Root.StressModel.constraint (Function.update Root.StressModel.parameters kp x) i) := by
        funext x
        simp [orbitTerm, heq]
      have hiEq : (⟨10 + j.val, by omega⟩ : Fin 22) = i := by
        apply Fin.ext
        simp [j]
        omega
      have hEqI :
          (fun x => Root.StressModel.constraint (Function.update Root.StressModel.parameters kp x) i) =
          (fun x => sqDist
            (Root.StressModel.boundary
              (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
                (pairFirstIdx j))
              (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
                (pairSecondIdx j))
              (Function.update Root.StressModel.parameters kp x 8))
            (Root.StressModel.centers (Function.update Root.StressModel.parameters kp x)
              (pairFirstIdx j)) - 1) := by
        rw [← hiEq]
        exact hEq
      rw [hterm, hOrbit, hEqI]
      exact jPair_realizes kp j
    · have hterm : jTerm (parameterJBox kp) k i = jzero := by
        simp [jTerm, hi, heq]
      have hOrbit : orbitTerm kp k i = (fun _ : ℝ => 0) := by
        funext x
        simp [orbitTerm, heq]
      rw [hterm, hOrbit]
      exact jzero_realizes (fun _ : ℝ => 0) _ (fun _ => rfl)

theorem jOrbit_realizes (kp : Fin 9) (k : Fin 8) :
    JRealizes (jOrbitBox (parameterJBox kp) k)
      (fun x => Root.StressModel.orbitSum k
        (Function.update Root.StressModel.parameters kp x))
      (Root.StressModel.parameters kp) := by
  have hs := jFinSum_realizes
    (j := fun i => jTerm (parameterJBox kp) k i)
    (f := fun i => orbitTerm kp k i)
    (fun i => jTerm_realizes kp k i)
  simpa [jOrbitBox, orbitTerm, Root.StressModel.orbitSum] using hs

def stressMatrixBox : Matrix (Fin 8) (Fin 8) B :=
  fun i k =>
    (jOrbitBox (parameterJBox ⟨i.val+1, by omega⟩) k).der

theorem stressMatrix_contains (i k : Fin 8) :
    Contains (stressMatrixBox i k) (Root.StressModel.stationarityMatrix i k) := by
  let p : Fin 9 := ⟨i.val+1, by omega⟩
  have hs := jOrbit_realizes p k
  rcases hs.2 with ⟨d, hd, hbox⟩
  have htarget : Root.StressModel.stationarityMatrix i k = d := by
    simpa [Root.StressModel.stationarityMatrix, Root.StressModel.orbitPartial, p] using hd.deriv
  rw [htarget]
  simpa [stressMatrixBox, p] using hbox

/-! The next gate is the small, exact rational preconditioner for the
    eight orbit equations.  Its entries are rounded rational data; all
    contact derivatives still enter through `stressMatrixBox`. -/

def bFinSum : {n : Nat} → (Fin n → B) → B
  | 0, _ => bconst 0
  | _n+1, f => badd (f 0) (bFinSum (fun i => f i.succ))

theorem bFinSum_contains {n : Nat} {f : Fin n → B} {g : Fin n → ℝ}
    (h : ∀ i, Contains (f i) (g i)) :
    Contains (bFinSum f) (∑ i : Fin n, g i) := by
  induction n with
  | zero =>
      simpa [bFinSum, bconst] using (Exact.Interval.constant 0)
  | succ n ih =>
      have h0 := h 0
      have hs : ∀ i : Fin n, Contains (f i.succ) (g i.succ) := by
        intro i
        exact h i.succ
      have ht := ih (f := fun i => f i.succ) (g := fun i => g i.succ) hs
      simpa [bFinSum, Fin.sum_univ_succ] using badd_contains h0 ht

namespace High
def preconditioner : Matrix (Fin 8) (Fin 8) ℚ := ![
  ![21843249700374037054840216224814280992145,137801211760072244394453278455427180434,-110739349468369887971037755580708347141,751389378255305333127686677305534217851,-3826103568974336802350265332240817790615,7243634411681073363021469645654968236929,11059426061947090771814561390862567676506,275602423520144488788906556910854360867],
  ![0,849697996819916714922908057253814337082,-682831465780176330132890240341396420661,2320479826250662630962969167069451397461,2120809781675342539682319372480271313670,-570753181401161098003122561105251832065,849697996819916714922908057253814337082,1699395993639833429845816114507628674165],
  ![0,3559669436449249726181087481861273340238,2355650150509715236473075685230206009807,-922895943007144585979604583704155910521,981302054930113136779372710095245576711,-211038346772475664121331345441214721661,314179344676701813932959734083123874114,628358689353403627865919468166247748228],
  ![0,223290721771571875761219748740117639576,-179440143925289405779396198028564089385,729706330783849706443990329137334253069,-775886303672006936980256602944401866051,2195475131723468358741359088289912829178,3715053494655882116571836696680662175086,446581443543143751522439497480235279152],
  ![0,358421965438755150476439083155850815986,-288033862553905684908068433038865429660,-1052857813197303409895755928583778836661,1119488652505367816614735783294038109627,-240756689816679381468382591025995980170,358421965438755150476439083155850815986,716843930877510300952878166311701631971],
  ![0,333156952432642004258252901098889708731,-267730477199949437970465104682854299176,1088745360335450072709858240247315053645,-1157647368035437053021301457073745239048,-223785852406976796092284719950540632573,333156952432642004258252901098889708731,666313904865284008516505802197779417461],
  ![0,146731057342813451182879563078162834787,-117915522145338220111938902764619204987,479512003974769176390628999174365962763,-509858254800514216768547135680946701639,1407260016213814448025274886298675830842,-2095031715541496789627737384862381700723,293462114685626902365759126156325669575],
  ![0,-1844498909326103723576925573283417964932,1482270051946482367252255245576220086904,-443533771620373674819614708774093982823,471603114977185216572377786508623983923,-101422738511052075946747586479955093909,150991182446444188671202174494731501192,301982364892888377342404348989463002384]]

def p (i k : Fin 8) : ℚ := preconditioner i k / (10^40 : ℚ)

def residualBox (i j : Fin 8) : B :=
  bsub (bconst (if i = j then 1 else 0))
    (bFinSum (fun k => bmul (bconst (p i k)) (stressMatrixBox k j)))

def rowUpper (i : Fin 8) : ℚ :=
  ∑ j : Fin 8, max |(residualBox i j).lo| |(residualBox i j).hi|

def rowCheck : Prop := ∀ i : Fin 8, rowUpper i < (1/10^38 : ℚ)

instance : Decidable rowCheck := by
  unfold rowCheck
  infer_instance

local instance : Inhabited B := ⟨bconst 0⟩

private def stressMatrixArray : Array (Array B) :=
  Array.ofFn (n := 8) fun i =>
    Array.ofFn (n := 8) fun k =>
      stressMatrixBox i k

private theorem array_ofFn_getElem! {α : Type} [Inhabited α] {n : Nat}
    (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  have hi : i.val < (Array.ofFn f).size := by
    rw [Array.size_ofFn]
    exact i.isLt
  rw [getElem!_pos (Array.ofFn f) i.val hi]
  exact Array.getElem_ofFn hi

private theorem stressMatrixArray_get (i k : Fin 8) :
    (stressMatrixArray[i.val]!)[k.val]! = stressMatrixBox i k := by
  have h1 := array_ofFn_getElem!
    (fun r : Fin 8 => Array.ofFn (n := 8) (fun c => stressMatrixBox r c)) i
  have h2 := array_ofFn_getElem! (fun c : Fin 8 => stressMatrixBox i c) k
  change ((Array.ofFn (n := 8) fun r =>
    Array.ofFn (n := 8) fun c => stressMatrixBox r c)[i.val]!)[k.val]! = _
  rw [h1, h2]

private def residualBoxFrom (mat : Array (Array B)) (i j : Fin 8) : B :=
  bsub (bconst (if i = j then 1 else 0))
    (bFinSum (fun k => bmul (bconst (p i k)) ((mat[k.val]!)[j.val]!)))

private theorem residualBoxFrom_eq (i j : Fin 8) :
    residualBoxFrom stressMatrixArray i j = residualBox i j := by
  unfold residualBoxFrom residualBox
  have h : (fun k : Fin 8 => bmul (bconst (p i k)) ((stressMatrixArray[k.val]!)[j.val]!)) =
      (fun k : Fin 8 => bmul (bconst (p i k)) (stressMatrixBox k j)) := by
    funext k
    rw [stressMatrixArray_get k j]
  rw [h]

private def rowUpperFrom (mat : Array (Array B)) (i : Fin 8) : ℚ :=
  ∑ j : Fin 8,
    let r := residualBoxFrom mat i j
    max |r.lo| |r.hi|

private theorem rowUpperFrom_eq (i : Fin 8) :
    rowUpperFrom stressMatrixArray i = rowUpper i := by
  unfold rowUpperFrom rowUpper
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [residualBoxFrom_eq i j]

private def checkRowCheckFrom (mat : Array (Array B)) : Bool :=
  decide (∀ i : Fin 8, rowUpperFrom mat i < (1/10^38 : ℚ))

private theorem checkRowCheckFrom_sound (mat : Array (Array B))
    (h : checkRowCheckFrom mat = true) :
    ∀ i : Fin 8, rowUpperFrom mat i < (1/10^38 : ℚ) :=
  of_decide_eq_true h

private theorem rowCheckCached_true :
    (let mat := stressMatrixArray; checkRowCheckFrom mat) = true := by
  native_decide

theorem rowCheck_true : rowCheck := by
  have h : ∀ i : Fin 8, rowUpperFrom stressMatrixArray i < (1/10^38 : ℚ) :=
    checkRowCheckFrom_sound stressMatrixArray rowCheckCached_true
  intro i
  rw [← rowUpperFrom_eq i]
  exact h i

theorem rowCheck_0 : rowUpper (0 : Fin 8) < (1/10^38 : ℚ) := rowCheck_true 0
theorem rowCheck_1 : rowUpper (1 : Fin 8) < (1/10^38 : ℚ) := rowCheck_true 1
theorem rowCheck_2 : rowUpper (2 : Fin 8) < (1/10^38 : ℚ) := rowCheck_true 2
theorem rowCheck_3 : rowUpper (3 : Fin 8) < (1/10^38 : ℚ) := rowCheck_true 3
theorem rowCheck_4 : rowUpper (4 : Fin 8) < (1/10^38 : ℚ) := rowCheck_true 4
theorem rowCheck_5 : rowUpper (5 : Fin 8) < (1/10^38 : ℚ) := rowCheck_true 5
theorem rowCheck_6 : rowUpper (6 : Fin 8) < (1/10^38 : ℚ) := rowCheck_true 6
theorem rowCheck_7 : rowUpper (7 : Fin 8) < (1/10^38 : ℚ) := rowCheck_true 7

theorem residual_contains (i j : Fin 8) :
    Contains (residualBox i j)
      ((if i = j then (1 : ℝ) else 0) -
        ∑ k : Fin 8, (p i k : ℝ) * Root.StressModel.stationarityMatrix k j) := by
  have hs : Contains
      (bFinSum (fun k => bmul (bconst (p i k)) (stressMatrixBox k j)))
      (∑ k : Fin 8, (p i k : ℝ) * Root.StressModel.stationarityMatrix k j) := by
    apply bFinSum_contains
    intro k
    exact bmul_contains (Exact.Interval.constant _) (stressMatrix_contains k j)
  have hc : Contains (bconst (if i = j then 1 else 0))
      (if i = j then (1 : ℝ) else 0) := by
    by_cases h : i = j
    · subst j; simpa [bconst] using (Exact.Interval.constant 1)
    · simpa [h, bconst] using (Exact.Interval.constant 0)
  simpa [residualBox] using bsub_contains hc hs

theorem residual_abs_le (i j : Fin 8) :
    |((if i = j then (1 : ℝ) else 0) -
        ∑ k : Fin 8, (p i k : ℝ) * Root.StressModel.stationarityMatrix k j)| ≤
      (max |(residualBox i j).lo| |(residualBox i j).hi| : ℝ) := by
  have h := residual_contains i j
  apply Exact.Interval.abs_le h
  · exact_mod_cast (show -max |(residualBox i j).lo| |(residualBox i j).hi| ≤
      (residualBox i j).lo by
      calc
        -max |(residualBox i j).lo| |(residualBox i j).hi| ≤
            -|(residualBox i j).lo| := neg_le_neg (le_max_left _ _)
        _ ≤ (residualBox i j).lo := neg_abs_le _)
  · exact_mod_cast (le_trans (le_abs_self _) (le_max_right _ _))

def preconditionerRhs (i : Fin 8) : ℝ := (p i 7 : ℝ)

def preconditionerRhsAbsQ : ℚ := ∑ i : Fin 8, |p i 7|

theorem preconditionerRhsAbsQ_check : preconditionerRhsAbsQ < (2 : ℚ) := by
  native_decide

theorem preconditionerRhs_l1 : ∑ i : Fin 8, |preconditionerRhs i| < (2 : ℝ) := by
  change ∑ i : Fin 8, |(p i 7 : ℝ)| < (2 : ℝ)
  exact_mod_cast preconditionerRhsAbsQ_check

def preconditionerRhsLowerCheck : Prop :=
  ∀ i : Fin 8, (1/100 : ℚ) < p i 7

instance : Decidable preconditionerRhsLowerCheck := by
  unfold preconditionerRhsLowerCheck
  infer_instance

theorem preconditionerRhsLowerCheck_true : preconditionerRhsLowerCheck := by
  native_decide

theorem preconditionerRhs_lower (i : Fin 8) :
    (1/100 : ℝ) < preconditionerRhs i := by
  change (1/100 : ℝ) < (p i 7 : ℝ)
  have hqR : ((1/100 : ℚ) : ℝ) < ((p i 7 : ℚ) : ℝ) := by
    exact_mod_cast (preconditionerRhsLowerCheck_true i)
  norm_num at hqR ⊢
  exact hqR
end High
abbrev stressL1_8 (x : Fin 8 → ℝ) : ℝ := Exact.Interval.LinearResidual.l1 x

def jRotateBox (p : PBox) : PBox := ⟨p.y, jneg p.x⟩

def jNormalizeRotateBox (p : PBox) : PBox :=
  jRotateBox (pscale (jinv (actualJParameters 8)) p)

def PContains (p : PBox) (q : Point) : Prop :=
  Contains p.x.val q.1 ∧ Contains p.y.val q.2

theorem actual_R_box_positive : 0 < (actualJParameters 8).val.lo := by
  native_decide

theorem jRotate_realizes {p : PBox} {f : ℝ → Point} {x : ℝ}
    (hp : PRealizes p f x) :
    PRealizes (jRotateBox p)
      (fun t => ((f t).2, -(f t).1)) x := by
  simpa [jRotateBox, PRealizes] using And.intro hp.2 (jneg_realizes hp.1)

theorem jNormalizeRotate_realizes {p : PBox} {f : ℝ → Point}
    (hp : PRealizes p f (Root.StressModel.parameters 0)) :
    PRealizes (jNormalizeRotateBox p)
      (fun t =>
        (((Function.update Root.StressModel.parameters 0 t) 8)⁻¹ * (f t).2,
        -(((Function.update Root.StressModel.parameters 0 t) 8)⁻¹ * (f t).1)))
      (Root.StressModel.parameters 0) := by
  have hr := jinv_realizes (a := actualJParameters 8)
    (Or.inl actual_R_box_positive)
    (parameterJ_realizes 0 8)
  have hs := pscale_realizes hr hp
  have ht := jRotate_realizes hs
  simpa [jNormalizeRotateBox, jRotateBox, actualJParameters] using ht

def jAnchorRaw (i : Fin 12) : PBox :=
  let j := Root.Balance.stressAnchorPair i
  jBoundary (jCenters actualJParameters (pairFirstIdx j))
    (jCenters actualJParameters (pairSecondIdx j))
    (actualJParameters 8) (heightBounds j)

def jAnchorBox (i : Fin 12) : PBox := jNormalizeRotateBox (jAnchorRaw i)

theorem jAnchorRaw_realizes (i : Fin 12) :
    PRealizes (jAnchorRaw i)
      (fun t => Root.StressModel.boundary
        (Root.StressModel.centers (Function.update Root.StressModel.parameters 0 t)
          (pairFirstIdx (Root.Balance.stressAnchorPair i)))
        (Root.StressModel.centers (Function.update Root.StressModel.parameters 0 t)
          (pairSecondIdx (Root.Balance.stressAnchorPair i)))
        ((Function.update Root.StressModel.parameters 0 t) 8))
      (Root.StressModel.parameters 0) := by
  let j := Root.Balance.stressAnchorPair i
  have ha := jCenters_realizes 0 (pairFirstIdx j)
  have hb := jCenters_realizes 0 (pairSecondIdx j)
  have hr := parameterJ_realizes 0 8
  have hnn := pair_nn_positive_for 0 j
  have hrad := pair_rad_check_for 0 j
  have hh := height_positive j
  have h := jBoundary_realizes ha hb hr hnn hrad hh.1 hh.2
  simpa [jAnchorRaw, actualJParameters, j] using h

theorem jAnchor_value_binding (i : Fin 12) :
    let b := Root.StressModel.boundary
      (Root.StressModel.centers Root.StressModel.parameters
        (pairFirstIdx (Root.Balance.stressAnchorPair i)))
      (Root.StressModel.centers Root.StressModel.parameters
        (pairSecondIdx (Root.Balance.stressAnchorPair i)))
      (Root.StressModel.parameters 8)
    (exactRoot.R⁻¹ * b.2, -(exactRoot.R⁻¹ * b.1)) = Lower.Candidate.starAnchor i := by
  dsimp
  have hs := Root.Balance.stressGraphPoint_anchor Root.StressModel.parameters i
  have hr := Root.Balance.stressGraphAnchor_root i
  have hscaled :
      vsmul radius (Lower.Candidate.rotateRight
        (Root.StressModel.boundary
          (Root.StressModel.centers Root.StressModel.parameters
            (pairFirstIdx (Root.Balance.stressAnchorPair i)))
          (Root.StressModel.centers Root.StressModel.parameters
            (pairSecondIdx (Root.Balance.stressAnchorPair i)))
          (Root.StressModel.parameters 8))) = Lower.Candidate.starAnchor i := by
    calc
      _ = Root.Balance.stressGraphPoint Root.StressModel.parameters
          ⟨i.val, by omega⟩ := by
        simpa [Root.Balance.pairFirst, Root.Balance.pairSecond,
          pairFirstIdx, pairSecondIdx, Lower.Candidate.anchorNode] using hs.symm
      _ = _ := hr
  have hR : exactRoot.R⁻¹ = radius := by
    simp [radius, DiskCovering.N16.Root.radius, ExactRoot.radius]
  rw [hR]
  simpa [vsmul, Lower.Candidate.rotateRight] using hscaled

theorem jAnchor_contains (i : Fin 12) :
    PContains (jAnchorBox i) (Lower.Candidate.starAnchor i) := by
  have h := jNormalizeRotate_realizes (jAnchorRaw_realizes i)
  have hfun0 : Function.update Root.StressModel.parameters 0
      (Root.StressModel.parameters 0) = Root.StressModel.parameters := by
    funext k
    fin_cases k <;> simp [Function.update, Root.StressModel.parameters]
  have hx := h.1.1
  have hy := h.2.1
  dsimp [PRealizes] at hx hy
  rw [hfun0] at hx hy
  have hR : (Root.StressModel.parameters 8)⁻¹ = exactRoot.R⁻¹ := by
    simp [Root.StressModel.parameters]
  rw [hR] at hx hy
  have hpoint := jAnchor_value_binding i
  have hpx := congrArg Prod.fst hpoint
  have hpy := congrArg Prod.snd hpoint
  have hpx' : exactRoot.R⁻¹ *
      (Root.StressModel.boundary
        (Root.StressModel.centers Root.StressModel.parameters
          (pairFirstIdx (Root.Balance.stressAnchorPair i)))
        (Root.StressModel.centers Root.StressModel.parameters
          (pairSecondIdx (Root.Balance.stressAnchorPair i)))
        (Root.StressModel.parameters 8)).2 = (Lower.Candidate.starAnchor i).1 := by
    simpa using hpx
  have hpy' : -(exactRoot.R⁻¹ *
      (Root.StressModel.boundary
        (Root.StressModel.centers Root.StressModel.parameters
          (pairFirstIdx (Root.Balance.stressAnchorPair i)))
        (Root.StressModel.centers Root.StressModel.parameters
          (pairSecondIdx (Root.Balance.stressAnchorPair i)))
        (Root.StressModel.parameters 8)).1) = (Lower.Candidate.starAnchor i).2 := by
    simpa using hpy
  rw [hpx'] at hx
  rw [hpy'] at hy
  simpa [PContains, jAnchorBox, jNormalizeRotateBox, jRotateBox] using
    And.intro hx hy

def jCenterBox (i : Fin 16) : PBox :=
  jNormalizeRotateBox (jCenters actualJParameters (Lower.Candidate.Input.centerOrder i))

theorem jCenter_realizes (i : Fin 16) :
    PRealizes (jCenterBox i)
      (fun t =>
        (((Function.update Root.StressModel.parameters 0 t) 8)⁻¹ *
          (Root.StressModel.centers (Function.update Root.StressModel.parameters 0 t)
            (Lower.Candidate.Input.centerOrder i)).2,
          -(((Function.update Root.StressModel.parameters 0 t) 8)⁻¹ *
            (Root.StressModel.centers (Function.update Root.StressModel.parameters 0 t)
              (Lower.Candidate.Input.centerOrder i)).1)))
      (Root.StressModel.parameters 0) := by
  simpa [jCenterBox, actualJParameters] using
    jNormalizeRotate_realizes (jCenters_realizes 0
      (Lower.Candidate.Input.centerOrder i))

theorem jCenter_value_binding (i : Fin 16) :
    let c := Root.StressModel.centers Root.StressModel.parameters
      (Lower.Candidate.Input.centerOrder i)
    (exactRoot.R⁻¹ * c.2, -(exactRoot.R⁻¹ * c.1)) =
      Lower.Candidate.starCenter i := by
  dsimp
  have hs := Root.Balance.stressGraphPoint_center Root.StressModel.parameters i
  have hr := Root.Balance.stressGraphCenter_root i
  have hscaled :
      vsmul radius (Lower.Candidate.rotateRight
        (Root.StressModel.centers Root.StressModel.parameters
          (Lower.Candidate.Input.centerOrder i))) = Lower.Candidate.starCenter i := by
    calc
      _ = Root.Balance.stressGraphPoint Root.StressModel.parameters
          ⟨12+i.val, by omega⟩ := by
        simpa [Lower.Candidate.starCenter, Lower.Candidate.Input.centerOrder] using hs.symm
      _ = _ := hr
  have hR : exactRoot.R⁻¹ = radius := by
    simp [radius, DiskCovering.N16.Root.radius, ExactRoot.radius]
  rw [hR]
  simpa [vsmul, Lower.Candidate.rotateRight] using hscaled

theorem jCenter_contains (i : Fin 16) :
    PContains (jCenterBox i) (Lower.Candidate.starCenter i) := by
  have h := jCenter_realizes i
  have hfun0 : Function.update Root.StressModel.parameters 0
      (Root.StressModel.parameters 0) = Root.StressModel.parameters := by
    funext k
    fin_cases k <;> simp [Function.update, Root.StressModel.parameters]
  have hx := h.1.1
  have hy := h.2.1
  dsimp [PRealizes] at hx hy
  rw [hfun0] at hx hy
  have hR : (Root.StressModel.parameters 8)⁻¹ = exactRoot.R⁻¹ := by
    simp [Root.StressModel.parameters]
  rw [hR] at hx hy
  have hp := jCenter_value_binding i
  have hpx := congrArg Prod.fst hp
  have hpy := congrArg Prod.snd hp
  have hpx' : exactRoot.R⁻¹ *
      (Root.StressModel.centers Root.StressModel.parameters
        (Lower.Candidate.Input.centerOrder i)).2 =
      (Lower.Candidate.starCenter i).1 := by simpa using hpx
  have hpy' : -(exactRoot.R⁻¹ *
      (Root.StressModel.centers Root.StressModel.parameters
        (Lower.Candidate.Input.centerOrder i)).1) =
      (Lower.Candidate.starCenter i).2 := by simpa using hpy
  rw [hpx'] at hx
  rw [hpy'] at hy
  simpa [PContains, jCenterBox, jNormalizeRotateBox, jRotateBox] using
    And.intro hx hy

def jWitnessRaw (i : Fin 10) : PBox :=
  let j := Root.Balance.stressFaceForWitness i
  jCircum (jCenters actualJParameters (tripleFirstIdx j))
    (jCenters actualJParameters (tripleSecondIdx j))
    (jCenters actualJParameters (tripleThirdIdx j))

def jWitnessBox (i : Fin 10) : PBox :=
  jNormalizeRotateBox (jWitnessRaw i)

theorem jWitness_realizes (i : Fin 10) :
    PRealizes (jWitnessBox i)
      (fun t =>
        (((Function.update Root.StressModel.parameters 0 t) 8)⁻¹ *
          (Root.StressModel.circum
            (Root.StressModel.centers (Function.update Root.StressModel.parameters 0 t)
              (tripleFirstIdx (Root.Balance.stressFaceForWitness i)))
            (Root.StressModel.centers (Function.update Root.StressModel.parameters 0 t)
              (tripleSecondIdx (Root.Balance.stressFaceForWitness i)))
            (Root.StressModel.centers (Function.update Root.StressModel.parameters 0 t)
              (tripleThirdIdx (Root.Balance.stressFaceForWitness i)))).2,
          -(((Function.update Root.StressModel.parameters 0 t) 8)⁻¹ *
            (Root.StressModel.circum
              (Root.StressModel.centers (Function.update Root.StressModel.parameters 0 t)
                (tripleFirstIdx (Root.Balance.stressFaceForWitness i)))
              (Root.StressModel.centers (Function.update Root.StressModel.parameters 0 t)
                (tripleSecondIdx (Root.Balance.stressFaceForWitness i)))
              (Root.StressModel.centers (Function.update Root.StressModel.parameters 0 t)
                (tripleThirdIdx (Root.Balance.stressFaceForWitness i)))).1)))
      (Root.StressModel.parameters 0) := by
  let j := Root.Balance.stressFaceForWitness i
  have ha := jCenters_realizes 0 (tripleFirstIdx j)
  have hb := jCenters_realizes 0 (tripleSecondIdx j)
  have hc := jCenters_realizes 0 (tripleThirdIdx j)
  have hd := jCircum_realizes ha hb hc (triple_den_sign_for 0 j)
  simpa [jWitnessBox, jWitnessRaw, actualJParameters, j] using
    jNormalizeRotate_realizes hd

theorem jWitness_value_binding (i : Fin 10) :
    let q := Root.StressModel.circum
      (Root.StressModel.centers Root.StressModel.parameters
        (tripleFirstIdx (Root.Balance.stressFaceForWitness i)))
      (Root.StressModel.centers Root.StressModel.parameters
        (tripleSecondIdx (Root.Balance.stressFaceForWitness i)))
      (Root.StressModel.centers Root.StressModel.parameters
        (tripleThirdIdx (Root.Balance.stressFaceForWitness i)))
    (exactRoot.R⁻¹ * q.2, -(exactRoot.R⁻¹ * q.1)) =
      Lower.Candidate.starWitness i := by
  dsimp
  have hs := Root.Balance.stressGraphPoint_witness Root.StressModel.parameters i
  have hr := Root.Balance.stressGraphWitness_root i
  have hscaled :
      vsmul radius (Lower.Candidate.rotateRight
        (Root.StressModel.circum
          (Root.StressModel.centers Root.StressModel.parameters
            (tripleFirstIdx (Root.Balance.stressFaceForWitness i)))
          (Root.StressModel.centers Root.StressModel.parameters
            (tripleSecondIdx (Root.Balance.stressFaceForWitness i)))
          (Root.StressModel.centers Root.StressModel.parameters
            (tripleThirdIdx (Root.Balance.stressFaceForWitness i))))) =
        Lower.Candidate.starWitness i := by
    calc
      _ = Root.Balance.stressGraphPoint Root.StressModel.parameters
          ⟨28+i.val, by omega⟩ := by
        simpa [Root.Balance.tripleFirst, Root.Balance.tripleSecond,
          Root.Balance.tripleThird, tripleFirstIdx, tripleSecondIdx,
          tripleThirdIdx] using hs.symm
      _ = _ := hr
  have hR : exactRoot.R⁻¹ = radius := by
    simp [radius, DiskCovering.N16.Root.radius, ExactRoot.radius]
  rw [hR]
  simpa [vsmul, Lower.Candidate.rotateRight] using hscaled

theorem jWitness_contains (i : Fin 10) :
    PContains (jWitnessBox i) (Lower.Candidate.starWitness i) := by
  have h := jWitness_realizes i
  have hfun0 : Function.update Root.StressModel.parameters 0
      (Root.StressModel.parameters 0) = Root.StressModel.parameters := by
    funext k
    fin_cases k <;> simp [Function.update, Root.StressModel.parameters]
  have hx := h.1.1
  have hy := h.2.1
  dsimp [PRealizes] at hx hy
  rw [hfun0] at hx hy
  have hR : (Root.StressModel.parameters 8)⁻¹ = exactRoot.R⁻¹ := by
    simp [Root.StressModel.parameters]
  rw [hR] at hx hy
  have hp := jWitness_value_binding i
  have hpx := congrArg Prod.fst hp
  have hpy := congrArg Prod.snd hp
  have hpx' : exactRoot.R⁻¹ *
      (Root.StressModel.circum
        (Root.StressModel.centers Root.StressModel.parameters
          (tripleFirstIdx (Root.Balance.stressFaceForWitness i)))
        (Root.StressModel.centers Root.StressModel.parameters
          (tripleSecondIdx (Root.Balance.stressFaceForWitness i)))
        (Root.StressModel.centers Root.StressModel.parameters
          (tripleThirdIdx (Root.Balance.stressFaceForWitness i)))).2 =
      (Lower.Candidate.starWitness i).1 := by simpa using hpx
  have hpy' : -(exactRoot.R⁻¹ *
      (Root.StressModel.circum
        (Root.StressModel.centers Root.StressModel.parameters
          (tripleFirstIdx (Root.Balance.stressFaceForWitness i)))
        (Root.StressModel.centers Root.StressModel.parameters
          (tripleSecondIdx (Root.Balance.stressFaceForWitness i)))
        (Root.StressModel.centers Root.StressModel.parameters
          (tripleThirdIdx (Root.Balance.stressFaceForWitness i)))).1) =
      (Lower.Candidate.starWitness i).2 := by simpa using hpy
  rw [hpx'] at hx
  rw [hpy'] at hy
  simpa [PContains, jWitnessBox, jNormalizeRotateBox, jRotateBox] using
    And.intro hx hy

def pSubVal (p q : PBox) : PBox :=
  ⟨⟨bsub p.x.val q.x.val, bconst 0⟩,
    ⟨bsub p.y.val q.y.val, bconst 0⟩⟩

def pCrossVal (p q : PBox) : B :=
  bsub (bmul p.x.val q.y.val) (bmul p.y.val q.x.val)

theorem pSubVal_contains {p q : PBox} {a b : Point}
    (hp : PContains p a) (hq : PContains q b) :
    PContains (pSubVal p q) (vsub a b) := by
  constructor
  · exact bsub_contains hp.1 hq.1
  · exact bsub_contains hp.2 hq.2

theorem pCrossVal_contains {p q : PBox} {a b : Point}
    (hp : PContains p a) (hq : PContains q b) :
    Contains (pCrossVal p q) (cross a b) := by
  simpa [pCrossVal, cross] using bsub_contains
    (bmul_contains hp.1 hq.2) (bmul_contains hp.2 hq.1)

def boundaryNext (i : Fin 12) : Fin 16 :=
  ⟨(i.val+1)%12, by omega⟩

def boundaryCurrent (i : Fin 12) : Fin 16 :=
  ⟨i.val, by omega⟩

def boundaryDenBox (i : Fin 12) : B :=
  pCrossVal (jAnchorBox i)
    (pSubVal (jCenterBox (boundaryNext i))
      (jCenterBox (boundaryCurrent i)))

def boundaryAlphaBox (i : Fin 12) : B :=
  bdiv (pCrossVal (jAnchorBox i) (jCenterBox (boundaryNext i)))
    (boundaryDenBox i)

def boundaryDenGate : Prop :=
  ∀ i : Fin 12, 0 < (boundaryDenBox i).lo ∨ (boundaryDenBox i).hi < 0

def boundaryAlphaGate : Prop :=
  ∀ i : Fin 12, 0 < (boundaryAlphaBox i).lo ∧
    (boundaryAlphaBox i).hi < 1

instance : Decidable boundaryDenGate := by
  unfold boundaryDenGate
  infer_instance

instance : Decidable boundaryAlphaGate := by
  unfold boundaryAlphaGate
  infer_instance

theorem boundaryDenGate_true : boundaryDenGate := by
  native_decide

theorem boundaryAlphaGate_true : boundaryAlphaGate := by
  native_decide

def faceAIdx (i : Fin 10) : Fin 16 :=
  ⟨(Lower.Candidate.Input.activeFaces i).1 % 16, by omega⟩

def faceBIdx (i : Fin 10) : Fin 16 :=
  ⟨(Lower.Candidate.Input.activeFaces i).2.1 % 16, by omega⟩

def faceCIdx (i : Fin 10) : Fin 16 :=
  ⟨(Lower.Candidate.Input.activeFaces i).2.2 % 16, by omega⟩

def faceDenBox (i : Fin 10) : B :=
  pCrossVal
    (pSubVal (jCenterBox (faceBIdx i)) (jCenterBox (faceAIdx i)))
    (pSubVal (jCenterBox (faceCIdx i)) (jCenterBox (faceAIdx i)))

def faceAlpha0Box (i : Fin 10) : B :=
  bdiv
    (pCrossVal
      (pSubVal (jCenterBox (faceBIdx i)) (jWitnessBox i))
      (pSubVal (jCenterBox (faceCIdx i)) (jWitnessBox i)))
    (faceDenBox i)

def faceAlpha1Box (i : Fin 10) : B :=
  bdiv
    (pCrossVal
      (pSubVal (jCenterBox (faceCIdx i)) (jWitnessBox i))
      (pSubVal (jCenterBox (faceAIdx i)) (jWitnessBox i)))
    (faceDenBox i)

def faceAlphaBox (i : Fin 10) (j : Fin 3) : B :=
  if j.val = 0 then faceAlpha0Box i else
  if j.val = 1 then faceAlpha1Box i else
    bsub (bconst 1) (badd (faceAlpha0Box i) (faceAlpha1Box i))

def faceDenGate : Prop :=
  ∀ i : Fin 10, 0 < (faceDenBox i).lo ∨ (faceDenBox i).hi < 0

def faceAlphaGate : Prop :=
  ∀ i : Fin 10, ∀ j : Fin 3, 0 < (faceAlphaBox i j).lo

instance : Decidable faceDenGate := by
  unfold faceDenGate
  infer_instance

instance : Decidable faceAlphaGate := by
  unfold faceAlphaGate
  infer_instance

theorem faceDenGate_true : faceDenGate := by
  native_decide

theorem faceAlphaGate_true : faceAlphaGate := by
  native_decide

theorem boundary_alpha_contains (i : Fin 12) :
    Contains (boundaryAlphaBox i) (Root.StressModel.boundaryAlpha i) := by
  have ha := jAnchor_contains i
  have hn := jCenter_contains (boundaryNext i)
  have hc := jCenter_contains (boundaryCurrent i)
  have hs := pSubVal_contains hn hc
  have hnum := pCrossVal_contains ha hn
  have hden := pCrossVal_contains ha hs
  have hd := bdiv_contains (boundaryDenGate_true i) hnum hden
  simpa [boundaryAlphaBox, boundaryDenBox, pCrossVal, pSubVal,
    boundaryNext, boundaryCurrent, Root.StressModel.boundaryAlpha] using hd

theorem face_alpha_contains (i : Fin 10) (j : Fin 3) :
    Contains (faceAlphaBox i j) (Root.StressModel.faceAlpha i j) := by
  have ha := jCenter_contains (faceAIdx i)
  have hb := jCenter_contains (faceBIdx i)
  have hc := jCenter_contains (faceCIdx i)
  have hp := jWitness_contains i
  have hba := pSubVal_contains hb ha
  have hca := pSubVal_contains hc ha
  have hbp := pSubVal_contains hb hp
  have hcp := pSubVal_contains hc hp
  have hap := pSubVal_contains ha hp
  have hden := pCrossVal_contains hba hca
  have h0num := pCrossVal_contains hbp hcp
  have h1num := pCrossVal_contains hcp hap
  have h0 := bdiv_contains (faceDenGate_true i) h0num hden
  have h1 := bdiv_contains (faceDenGate_true i) h1num hden
  have h2 := bsub_contains (Exact.Interval.constant 1) (badd_contains h0 h1)
  fin_cases j
  · simpa [faceAlphaBox, faceAlpha0Box, faceAlpha1Box, faceDenBox,
      faceAIdx, faceBIdx, faceCIdx, pCrossVal, pSubVal,
      Root.StressModel.faceAlpha, Lower.Candidate.Input.activeFaces] using h0
  · simpa [faceAlphaBox, faceAlpha0Box, faceAlpha1Box, faceDenBox,
      faceAIdx, faceBIdx, faceCIdx, pCrossVal, pSubVal,
      Root.StressModel.faceAlpha, Lower.Candidate.Input.activeFaces] using h1
  · have hface : Root.StressModel.faceAlpha i ⟨2, by decide⟩ =
        1 - Root.StressModel.faceAlpha i ⟨0, by decide⟩ -
          Root.StressModel.faceAlpha i ⟨1, by decide⟩ := by
      simp [Root.StressModel.faceAlpha]
    rw [hface]
    change Contains
      (bsub (bconst 1)
        (badd
          (bdiv
            (pCrossVal
              (pSubVal (jCenterBox (faceBIdx i)) (jWitnessBox i))
              (pSubVal (jCenterBox (faceCIdx i)) (jWitnessBox i)))
            (faceDenBox i))
          (bdiv
            (pCrossVal
              (pSubVal (jCenterBox (faceCIdx i)) (jWitnessBox i))
              (pSubVal (jCenterBox (faceAIdx i)) (jWitnessBox i)))
            (faceDenBox i)))) _
    convert h2 using 1
    · simp [bconst]
    · simp [Root.StressModel.faceAlpha, faceAIdx, faceBIdx, faceCIdx,
        Lower.Candidate.Input.activeFaces]
      ring

def highPReal : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i k => (High.p i k : ℝ)

def highResidualMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  1 - highPReal * Root.StressModel.stationarityMatrix

theorem highPreconditionerRhs_eq (i : Fin 8) :
    (highPReal.mulVec Root.StressModel.radiusCoordinate) i =
      High.preconditionerRhs i := by
  fin_cases i <;>
    simp [highPReal, High.preconditionerRhs, High.p,
      Root.StressModel.radiusCoordinate, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

theorem high_residual_abs_entry (i j : Fin 8) :
    |highResidualMatrix i j| ≤
      (max |(High.residualBox i j).lo| |(High.residualBox i j).hi| : ℝ) := by
  have h := High.residual_abs_le i j
  simpa [highResidualMatrix, highPReal, Matrix.one_apply,
    Matrix.mul_apply, High.p] using h

theorem high_residual_row_sum_le (i : Fin 8) :
    ∑ j : Fin 8, |highResidualMatrix i j| ≤ (1/10^38 : ℝ) := by
  calc
    _ ≤ ∑ j : Fin 8,
        (max |(High.residualBox i j).lo| |(High.residualBox i j).hi| : ℝ) :=
      Finset.sum_le_sum (fun j _ => high_residual_abs_entry i j)
    _ = (High.rowUpper i : ℝ) := by simp [High.rowUpper]
    _ ≤ (1/10^38 : ℝ) := by
      have h := High.rowCheck_true i
      have hqR : ((High.rowUpper i : ℚ) : ℝ) <
          ((1/10^38 : ℚ) : ℝ) := by exact_mod_cast h
      norm_num at hqR ⊢
      exact hqR.le

/-- One checked high-precision residual supplies both root obligations. -/
theorem matrix_nonzero_of_residual :
    Root.StressModel.stationarityMatrix.det ≠ 0 :=
  Exact.Interval.LinearResidual.det_ne_zero_of_row_residual
    Root.StressModel.stationarityMatrix highPReal high_residual_row_sum_le
    (by norm_num) (by norm_num)

theorem high_residual_mulVec_bound (x : Fin 8 → ℝ) (i : Fin 8) :
    |highResidualMatrix.mulVec x i| ≤
      (1/10^38 : ℝ) * stressL1_8 x :=
  Exact.Interval.LinearResidual.mulVec_le highResidualMatrix x high_residual_row_sum_le i

theorem high_multiplier_relation
    (hmat : Root.StressModel.stationarityMatrix.det ≠ 0) (i : Fin 8) :
    Root.StressModel.multipliers i - High.preconditionerRhs i =
      highResidualMatrix.mulVec Root.StressModel.multipliers i := by
  have hm := Root.StressModel.multipliers_spec (isUnit_iff_ne_zero.mpr hmat)
  have hpa : (highPReal * Root.StressModel.stationarityMatrix).mulVec
      Root.StressModel.multipliers =
      highPReal.mulVec Root.StressModel.radiusCoordinate := by
    rw [← Matrix.mulVec_mulVec, hm]
  have hre : highResidualMatrix.mulVec Root.StressModel.multipliers =
      Root.StressModel.multipliers -
        highPReal.mulVec Root.StressModel.radiusCoordinate := by
    rw [highResidualMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, hpa]
  have hi := congrFun hre i
  simp only [Pi.sub_apply] at hi
  rw [highPreconditionerRhs_eq i] at hi
  exact hi.symm

theorem high_multiplier_l1_bound
    (hmat : Root.StressModel.stationarityMatrix.det ≠ 0) :
    stressL1_8 Root.StressModel.multipliers < (3 : ℝ) := by
  have herror : ∀ i : Fin 8,
      |Root.StressModel.multipliers i - High.preconditionerRhs i| ≤
        (1/10^38 : ℝ) * stressL1_8 Root.StressModel.multipliers := by
    intro i
    rw [high_multiplier_relation hmat i]
    exact high_residual_mulVec_bound Root.StressModel.multipliers i
  have hbound := Exact.Interval.LinearResidual.l1_lt_of_error herror
    High.preconditionerRhs_l1 (by norm_num)
  exact hbound.trans (by norm_num)

def highMultiplierBox (i : Fin 8) : B :=
  ⟨High.p i 7 - (1/10^37 : ℚ),
    High.p i 7 + (1/10^37 : ℚ)⟩

theorem high_multiplier_contains
    (hmat : Root.StressModel.stationarityMatrix.det ≠ 0) (i : Fin 8) :
    Contains (highMultiplierBox i) (Root.StressModel.multipliers i) := by
  have he := high_multiplier_l1_bound hmat
  have hd := high_residual_mulVec_bound Root.StressModel.multipliers i
  rw [← high_multiplier_relation hmat i] at hd
  have hlow : -(1/10^37 : ℝ) <
      Root.StressModel.multipliers i - High.preconditionerRhs i := by
    have hn := neg_abs_le (Root.StressModel.multipliers i - High.preconditionerRhs i)
    nlinarith
  have hhigh : Root.StressModel.multipliers i - High.preconditionerRhs i <
      (1/10^37 : ℝ) := by
    have hn := le_abs_self (Root.StressModel.multipliers i - High.preconditionerRhs i)
    nlinarith
  constructor
  · change ((High.p i 7 - (1/10^37 : ℚ) : ℚ) : ℝ) ≤
      Root.StressModel.multipliers i
    have hp : High.preconditionerRhs i = (High.p i 7 : ℝ) := rfl
    norm_num at ⊢
    linarith [hp, hlow]
  · change Root.StressModel.multipliers i ≤
      ((High.p i 7 + (1/10^37 : ℚ) : ℚ) : ℝ)
    have hp : High.preconditionerRhs i = (High.p i 7 : ℝ) := rfl
    norm_num at ⊢
    linarith [hp, hhigh]

theorem high_multiplier_positive
    (hmat : Root.StressModel.stationarityMatrix.det ≠ 0) :
    ∀ i : Fin 8, 0 < Root.StressModel.multipliers i := by
  intro i
  have hb := high_multiplier_contains hmat i
  have hp := High.preconditionerRhs_lower i
  have hp' : (1/100 : ℝ) < (High.p i 7 : ℝ) := by
    simpa [High.preconditionerRhs] using hp
  have hlo : (0 : ℝ) < (highMultiplierBox i).lo := by
    dsimp [highMultiplierBox]
    norm_num
    linarith [hp']
  exact lt_of_lt_of_le hlo hb.1

def radiusBox : B := (jinv (actualJParameters 8)).val

theorem radius_box_contains : Contains radiusBox radius := by
  have h := jinv_realizes (a := actualJParameters 8)
    (Or.inl actual_R_box_positive) (parameterJ_realizes 0 8)
  simpa [radiusBox, radius, DiskCovering.N16.Root.radius, ExactRoot.radius, Root.StressModel.parameters] using h.1

def radiusCertBox : B :=
  ⟨3082198018986178488701032692218148320061/10^40,
    3082198018986178488701032692218148320062/10^40⟩

def boundaryAlphaCertBox : Fin 12 → B := ![
  ⟨4999999999999999999999999999999999999999/10^40,5000000000000000000000000000000000000001/10^40⟩,
  ⟨3614092109768821628754862235545028154371/10^40,3614092109768821628754862235545028154372/10^40⟩,
  ⟨6239468283061436863871215147625439353165/10^40,6239468283061436863871215147625439353166/10^40⟩,
  ⟨4999999999999999999999999999999999999999/10^40,5000000000000000000000000000000000000001/10^40⟩,
  ⟨3760531716938563136128784852374560646834/10^40,3760531716938563136128784852374560646835/10^40⟩,
  ⟨6385907890231178371245137764454971845628/10^40,6385907890231178371245137764454971845629/10^40⟩,
  ⟨4999999999999999999999999999999999999999/10^40,5000000000000000000000000000000000000001/10^40⟩,
  ⟨3614092109768821628754862235545028154371/10^40,3614092109768821628754862235545028154372/10^40⟩,
  ⟨6239468283061436863871215147625439353165/10^40,6239468283061436863871215147625439353166/10^40⟩,
  ⟨4999999999999999999999999999999999999999/10^40,5000000000000000000000000000000000000001/10^40⟩,
  ⟨3760531716938563136128784852374560646834/10^40,3760531716938563136128784852374560646835/10^40⟩,
  ⟨6385907890231178371245137764454971845628/10^40,6385907890231178371245137764454971845629/10^40⟩]

def boundaryComplementCertBox : Fin 12 → B := ![
  boundaryAlphaCertBox 0, boundaryAlphaCertBox 5,
  boundaryAlphaCertBox 4, boundaryAlphaCertBox 0,
  boundaryAlphaCertBox 2, boundaryAlphaCertBox 1,
  boundaryAlphaCertBox 0, boundaryAlphaCertBox 5,
  boundaryAlphaCertBox 4, boundaryAlphaCertBox 0,
  boundaryAlphaCertBox 2, boundaryAlphaCertBox 1]

def faceAlphaCertBox : Fin 10 → Fin 3 → B := ![
  ![⟨3210073133107695169245285484965609922379/10^40,3210073133107695169245285484965609922380/10^40⟩,⟨3210073133107695169245285484965609922379/10^40,3210073133107695169245285484965609922380/10^40⟩,⟨3579853733784609661509429030068780155240/10^40,3579853733784609661509429030068780155241/10^40⟩],
  ![⟨3976689211702842277552942171028705694852/10^40,3976689211702842277552942171028705694853/10^40⟩,⟨2921332085200005954741473916734654390254/10^40,2921332085200005954741473916734654390255/10^40⟩,⟨3101978703097151767705583912236639914892/10^40,3101978703097151767705583912236639914893/10^40⟩],
  ![⟨3074250783928131714757957799438004726520/10^40,3074250783928131714757957799438004726521/10^40⟩,⟨3074250783928131714757957799438004726520/10^40,3074250783928131714757957799438004726521/10^40⟩,⟨3851498432143736570484084401123990546959/10^40,3851498432143736570484084401123990546960/10^40⟩],
  ![⟨3976689211702842277552942171028705694852/10^40,3976689211702842277552942171028705694853/10^40⟩,⟨3101978703097151767705583912236639914892/10^40,3101978703097151767705583912236639914893/10^40⟩,⟨2921332085200005954741473916734654390254/10^40,2921332085200005954741473916734654390255/10^40⟩],
  ![⟨3210073133107695169245285484965609922379/10^40,3210073133107695169245285484965609922380/10^40⟩,⟨3210073133107695169245285484965609922379/10^40,3210073133107695169245285484965609922380/10^40⟩,⟨3579853733784609661509429030068780155240/10^40,3579853733784609661509429030068780155241/10^40⟩],
  ![⟨3976689211702842277552942171028705694852/10^40,3976689211702842277552942171028705694853/10^40⟩,⟨2921332085200005954741473916734654390254/10^40,2921332085200005954741473916734654390255/10^40⟩,⟨3101978703097151767705583912236639914892/10^40,3101978703097151767705583912236639914893/10^40⟩],
  ![⟨3074250783928131714757957799438004726520/10^40,3074250783928131714757957799438004726521/10^40⟩,⟨3074250783928131714757957799438004726520/10^40,3074250783928131714757957799438004726521/10^40⟩,⟨3851498432143736570484084401123990546959/10^40,3851498432143736570484084401123990546960/10^40⟩],
  ![⟨3976689211702842277552942171028705694852/10^40,3976689211702842277552942171028705694853/10^40⟩,⟨2921332085200005954741473916734654390254/10^40,2921332085200005954741473916734654390255/10^40⟩,⟨3101978703097151767705583912236639914892/10^40,3101978703097151767705583912236639914893/10^40⟩],
  ![⟨1144518345160514633908413502502219378762/10^40,1144518345160514633908413502502219378763/10^40⟩,⟨4427740827419742683045793248748890310618/10^40,4427740827419742683045793248748890310619/10^40⟩,⟨4427740827419742683045793248748890310618/10^40,4427740827419742683045793248748890310619/10^40⟩],
  ![⟨4427740827419742683045793248748890310618/10^40,4427740827419742683045793248748890310619/10^40⟩,⟨1144518345160514633908413502502219378762/10^40,1144518345160514633908413502502219378763/10^40⟩,⟨4427740827419742683045793248748890310618/10^40,4427740827419742683045793248748890310619/10^40⟩]]

def radiusCoarseBox : B :=
  ⟨308219801898617848870103269221814832/10^36,308219801898617848870103269221814833/10^36⟩

def boundaryAlphaCoarseBox : Fin 12 → B := ![
  ⟨499999999999999999999999999999999999/10^36,500000000000000000000000000000000001/10^36⟩,
  ⟨361409210976882162875486223554502815/10^36,361409210976882162875486223554502816/10^36⟩,
  ⟨623946828306143686387121514762543935/10^36,623946828306143686387121514762543936/10^36⟩,
  ⟨499999999999999999999999999999999999/10^36,500000000000000000000000000000000001/10^36⟩,
  ⟨376053171693856313612878485237456064/10^36,376053171693856313612878485237456065/10^36⟩,
  ⟨638590789023117837124513776445497184/10^36,638590789023117837124513776445497185/10^36⟩,
  ⟨499999999999999999999999999999999999/10^36,500000000000000000000000000000000001/10^36⟩,
  ⟨361409210976882162875486223554502815/10^36,361409210976882162875486223554502816/10^36⟩,
  ⟨623946828306143686387121514762543935/10^36,623946828306143686387121514762543936/10^36⟩,
  ⟨499999999999999999999999999999999999/10^36,500000000000000000000000000000000001/10^36⟩,
  ⟨376053171693856313612878485237456064/10^36,376053171693856313612878485237456065/10^36⟩,
  ⟨638590789023117837124513776445497184/10^36,638590789023117837124513776445497185/10^36⟩]

def faceAlphaCoarseBox : Fin 10 → Fin 3 → B := ![
  ![⟨321007313310769516924528548496560992/10^36,321007313310769516924528548496560993/10^36⟩, ⟨321007313310769516924528548496560992/10^36,321007313310769516924528548496560993/10^36⟩, ⟨357985373378460966150942903006878015/10^36,357985373378460966150942903006878016/10^36⟩],
  ![⟨397668921170284227755294217102870569/10^36,397668921170284227755294217102870570/10^36⟩, ⟨292133208520000595474147391673465439/10^36,292133208520000595474147391673465440/10^36⟩, ⟨310197870309715176770558391223663991/10^36,310197870309715176770558391223663992/10^36⟩],
  ![⟨307425078392813171475795779943800472/10^36,307425078392813171475795779943800473/10^36⟩, ⟨307425078392813171475795779943800472/10^36,307425078392813171475795779943800473/10^36⟩, ⟨385149843214373657048408440112399054/10^36,385149843214373657048408440112399055/10^36⟩],
  ![⟨397668921170284227755294217102870569/10^36,397668921170284227755294217102870570/10^36⟩, ⟨310197870309715176770558391223663991/10^36,310197870309715176770558391223663992/10^36⟩, ⟨292133208520000595474147391673465439/10^36,292133208520000595474147391673465440/10^36⟩],
  ![⟨321007313310769516924528548496560992/10^36,321007313310769516924528548496560993/10^36⟩, ⟨321007313310769516924528548496560992/10^36,321007313310769516924528548496560993/10^36⟩, ⟨357985373378460966150942903006878015/10^36,357985373378460966150942903006878016/10^36⟩],
  ![⟨397668921170284227755294217102870569/10^36,397668921170284227755294217102870570/10^36⟩, ⟨292133208520000595474147391673465439/10^36,292133208520000595474147391673465440/10^36⟩, ⟨310197870309715176770558391223663991/10^36,310197870309715176770558391223663992/10^36⟩],
  ![⟨307425078392813171475795779943800472/10^36,307425078392813171475795779943800473/10^36⟩, ⟨307425078392813171475795779943800472/10^36,307425078392813171475795779943800473/10^36⟩, ⟨385149843214373657048408440112399054/10^36,385149843214373657048408440112399055/10^36⟩],
  ![⟨397668921170284227755294217102870569/10^36,397668921170284227755294217102870570/10^36⟩, ⟨292133208520000595474147391673465439/10^36,292133208520000595474147391673465440/10^36⟩, ⟨310197870309715176770558391223663991/10^36,310197870309715176770558391223663992/10^36⟩],
  ![⟨114451834516051463390841350250221937/10^36,114451834516051463390841350250221938/10^36⟩, ⟨442774082741974268304579324874889031/10^36,442774082741974268304579324874889032/10^36⟩, ⟨442774082741974268304579324874889031/10^36,442774082741974268304579324874889032/10^36⟩],
  ![⟨442774082741974268304579324874889031/10^36,442774082741974268304579324874889032/10^36⟩, ⟨114451834516051463390841350250221937/10^36,114451834516051463390841350250221938/10^36⟩, ⟨442774082741974268304579324874889031/10^36,442774082741974268304579324874889032/10^36⟩]
]

def highMultiplierCoarseBox : Fin 8 → B := ![
  ⟨27560242352014448878890655691085435/10^36,27560242352014448878890655691085437/10^36⟩,
  ⟨169939599363983342984581611450762867/10^36,169939599363983342984581611450762868/10^36⟩,
  ⟨62835868935340362786591946816624774/10^36,62835868935340362786591946816624775/10^36⟩,
  ⟨44658144354314375152243949748023527/10^36,44658144354314375152243949748023529/10^36⟩,
  ⟨71684393087751030095287816631170163/10^36,71684393087751030095287816631170164/10^36⟩,
  ⟨66631390486528400851650580219777941/10^36,66631390486528400851650580219777942/10^36⟩,
  ⟨29346211468562690236575912615632566/10^36,29346211468562690236575912615632568/10^36⟩,
  ⟨30198236489288837734240434898946300/10^36,30198236489288837734240434898946301/10^36⟩]

def alphaCertificateCheck : Prop :=
  (∀ i : Fin 12, CheckSubset (boundaryAlphaBox i) (boundaryAlphaCertBox i)) ∧
  (∀ i : Fin 10, ∀ j : Fin 3,
    CheckSubset (faceAlphaBox i j) (faceAlphaCertBox i j)) ∧
  CheckSubset radiusBox radiusCertBox

instance : Decidable alphaCertificateCheck := by
  unfold alphaCertificateCheck
  infer_instance

theorem alphaCertificateCheck_true : alphaCertificateCheck := by
  native_decide

theorem boundary_alpha_cert_contains (i : Fin 12) :
    Contains (boundaryAlphaCertBox i) (Root.StressModel.boundaryAlpha i) :=
  Exact.Interval.subset (alphaCertificateCheck_true.1 i) (boundary_alpha_contains i)

theorem face_alpha_cert_contains (i : Fin 10) (j : Fin 3) :
    Contains (faceAlphaCertBox i j) (Root.StressModel.faceAlpha i j) :=
  Exact.Interval.subset (alphaCertificateCheck_true.2.1 i j) (face_alpha_contains i j)

theorem radius_cert_contains : Contains radiusCertBox radius :=
  Exact.Interval.subset alphaCertificateCheck_true.2.2 radius_box_contains

def coarseCertificateCheck : Prop :=
  CheckSubset radiusCertBox radiusCoarseBox ∧
  (∀ i : Fin 12,
    CheckSubset (boundaryAlphaCertBox i) (boundaryAlphaCoarseBox i)) ∧
  (∀ i : Fin 10, ∀ j : Fin 3,
    CheckSubset (faceAlphaCertBox i j) (faceAlphaCoarseBox i j)) ∧
  (∀ i : Fin 8,
    CheckSubset (highMultiplierBox i) (highMultiplierCoarseBox i))

instance : Decidable coarseCertificateCheck := by
  unfold coarseCertificateCheck
  infer_instance

theorem coarseCertificateCheck_true : coarseCertificateCheck := by
  native_decide

theorem radiusCoarse_contains : Contains radiusCoarseBox radius :=
  Exact.Interval.subset coarseCertificateCheck_true.1 radius_cert_contains

theorem boundaryAlphaCoarse_contains (i : Fin 12) :
    Contains (boundaryAlphaCoarseBox i) (Root.StressModel.boundaryAlpha i) :=
  Exact.Interval.subset (coarseCertificateCheck_true.2.1 i)
    (boundary_alpha_cert_contains i)

theorem faceAlphaCoarse_contains (i : Fin 10) (j : Fin 3) :
    Contains (faceAlphaCoarseBox i j) (Root.StressModel.faceAlpha i j) :=
  Exact.Interval.subset (coarseCertificateCheck_true.2.2.1 i j)
    (face_alpha_cert_contains i j)

theorem highMultiplierCoarse_contains (i : Fin 8) :
    Contains (highMultiplierCoarseBox i) (Root.StressModel.multipliers i) :=
  Exact.Interval.subset (coarseCertificateCheck_true.2.2.2 i)
    (high_multiplier_contains matrix_nonzero_of_residual i)

def bmulPos (a b : B) : B := ⟨a.lo * b.lo, a.hi * b.hi⟩

def bcomp (a : B) : B := ⟨1 - a.hi, 1 - a.lo⟩

theorem bmulPos_contains {a b : B} {x y : ℝ}
    (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo)
    (hxa : Contains a x) (hyb : Contains b y) :
    Contains (bmulPos a b) (x * y) := by
  have haR : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb
  have hx : (0 : ℝ) ≤ x := haR.trans hxa.1
  have hy : (0 : ℝ) ≤ y := hbR.trans hyb.1
  have haHi : (0 : ℝ) ≤ (a.hi : ℝ) :=
    haR.trans (hxa.1.trans hxa.2)
  constructor
  · simpa [bmulPos] using (mul_le_mul hxa.1 hyb.1 hbR hx)
  · simpa [bmulPos] using (mul_le_mul hxa.2 hyb.2 hy haHi)

theorem bcomp_contains {a : B} {x : ℝ} (h : Contains a x) :
    Contains (bcomp a) (1 - x) := by
  have hlo : ((a.lo : ℚ) : ℝ) ≤ x := h.1
  have hhi : x ≤ ((a.hi : ℚ) : ℝ) := h.2
  constructor
  · change ((1 - a.hi : ℚ) : ℝ) ≤ 1 - x
    norm_num
    linarith
  · change 1 - x ≤ ((1 - a.lo : ℚ) : ℝ)
    norm_num
    linarith

theorem bmulPos_nonneg {a b : B} (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) :
    0 ≤ (bmulPos a b).lo := by
  dsimp [bmulPos]
  positivity

theorem radiusCert_nonneg : 0 ≤ radiusCertBox.lo := by
  norm_num [radiusCertBox]

theorem highMultiplier_nonneg (i : Fin 8) :
    0 ≤ (highMultiplierBox i).lo := by
  have hp := High.preconditionerRhs_lower i
  have hp' : (1/100 : ℝ) < (High.p i 7 : ℝ) := by
    simpa [High.preconditionerRhs] using hp
  have hpq : (1/100 : ℚ) < High.p i 7 := by
    exact High.preconditionerRhsLowerCheck_true i
  dsimp [highMultiplierBox]
  norm_num
  linarith [hpq]

theorem boundaryAlphaCert_nonneg (i : Fin 12) :
    0 ≤ (boundaryAlphaCertBox i).lo := by
  fin_cases i <;> norm_num [boundaryAlphaCertBox]

theorem boundaryComplement_nonneg (i : Fin 12) :
    0 ≤ (boundaryComplementCertBox i).lo := by
  revert i
  native_decide

theorem boundaryComplement_eq (i : Fin 12) :
    bcomp (boundaryAlphaCertBox i) = boundaryComplementCertBox i := by
  revert i
  native_decide

theorem faceAlphaCert_nonneg (i : Fin 10) (j : Fin 3) :
    0 ≤ (faceAlphaCertBox i j).lo := by
  fin_cases i <;> fin_cases j <;> norm_num [faceAlphaCertBox]

theorem radiusCoarse_nonneg : 0 ≤ radiusCoarseBox.lo := by
  norm_num [radiusCoarseBox]

theorem highMultiplierCoarse_nonneg (i : Fin 8) :
    0 ≤ (highMultiplierCoarseBox i).lo := by
  fin_cases i <;> norm_num [highMultiplierCoarseBox]

theorem boundaryAlphaCoarse_nonneg (i : Fin 12) :
    0 ≤ (boundaryAlphaCoarseBox i).lo := by
  fin_cases i <;> norm_num [boundaryAlphaCoarseBox]

theorem boundaryComplementCoarse_nonneg (i : Fin 12) :
    0 ≤ (bcomp (boundaryAlphaCoarseBox i)).lo := by
  revert i
  native_decide

theorem faceAlphaCoarse_nonneg (i : Fin 10) (j : Fin 3) :
    0 ≤ (faceAlphaCoarseBox i j).lo := by
  revert i
  revert j
  native_decide

theorem weightCore_contains {k : Fin 8} {a : B} {alpha : ℝ}
    (hm : Contains (highMultiplierCoarseBox k) (Root.StressModel.multipliers k))
    (ha : 0 ≤ a.lo) (hα : Contains a alpha) :
    Contains
      (bmulPos (bmulPos (bmulPos (bconst 2) radiusCoarseBox)
        (highMultiplierCoarseBox k)) a)
      (2 * radius * Root.StressModel.multipliers k * alpha) := by
  have h2 := bmulPos_contains (by norm_num [bconst]) radiusCoarse_nonneg
    (Exact.Interval.constant 2) radiusCoarse_contains
  have hp := bmulPos_contains
    (bmulPos_nonneg (by norm_num [bconst]) radiusCoarse_nonneg)
    (highMultiplierCoarse_nonneg k) h2 hm
  have hw := bmulPos_contains
    (bmulPos_nonneg
      (bmulPos_nonneg (by norm_num [bconst]) radiusCoarse_nonneg)
      (highMultiplierCoarse_nonneg k)) ha hp hα
  simpa [mul_assoc, bconst] using hw

def weightComputedBox (e : Lower.Candidate.Edge) : B :=
  if ha : e.val < 12 then
    let i : Fin 12 := ⟨e.val, ha⟩
    bmulPos
      (bmulPos (bmulPos (bconst 2) radiusCoarseBox)
        (highMultiplierCoarseBox (Lower.Candidate.Input.boundaryOrbits i)))
      (boundaryAlphaCoarseBox i)
  else if hb : e.val < 24 then
    let i : Fin 12 := ⟨e.val-12, by omega⟩
    bmulPos
      (bmulPos (bmulPos (bconst 2) radiusCoarseBox)
        (highMultiplierCoarseBox (Lower.Candidate.Input.boundaryOrbits i)))
      (bcomp (boundaryAlphaCoarseBox i))
  else
    let i : Fin 10 := ⟨(e.val-24)/3, by omega⟩
    let j : Fin 3 := ⟨(e.val-24)%3, Nat.mod_lt _ (by decide)⟩
    bmulPos
      (bmulPos (bmulPos (bconst 2) radiusCoarseBox)
        (highMultiplierCoarseBox (Lower.Candidate.Input.faceOrbits i)))
      (faceAlphaCoarseBox i j)

def weightBox (e : Lower.Candidate.Edge) : B :=
  ⟨Lower.Candidate.Input.proposedWeights e - Lower.Candidate.Input.weightDelta,
    Lower.Candidate.Input.proposedWeights e + Lower.Candidate.Input.weightDelta⟩
def weightSubsetCheck : Prop :=
  ∀ e : Lower.Candidate.Edge, CheckSubset (weightComputedBox e) (weightBox e)

instance : Decidable weightSubsetCheck := by
  unfold weightSubsetCheck
  infer_instance

theorem weightSubsetCheck_true : weightSubsetCheck := by
  native_decide

theorem weightBox_contains
    (_hmat : Root.StressModel.stationarityMatrix.det ≠ 0) (e : Lower.Candidate.Edge) :
    Contains (weightBox e) (Root.StressModel.weights e) := by
  have hcomputed : Contains (weightComputedBox e) (Root.StressModel.weights e) := by
    have hr := radiusCoarse_contains
    unfold weightComputedBox Root.StressModel.weights
    split_ifs with ha hb
    · let i : Fin 12 := ⟨e.val, ha⟩
      have hm := highMultiplierCoarse_contains (Lower.Candidate.Input.boundaryOrbits i)
      have hx := boundaryAlphaCoarse_contains i
      simpa [i, mul_assoc] using
        weightCore_contains hm (boundaryAlphaCoarse_nonneg i) hx
    · let i : Fin 12 := ⟨e.val-12, by omega⟩
      have hm := highMultiplierCoarse_contains
        (Lower.Candidate.Input.boundaryOrbits i)
      have hx := boundaryAlphaCoarse_contains i
      have hx' := bcomp_contains hx
      simpa [i, mul_assoc] using
        weightCore_contains hm (boundaryComplementCoarse_nonneg i) hx'
    · let i : Fin 10 := ⟨(e.val-24)/3, by omega⟩
      let j : Fin 3 := ⟨(e.val-24)%3, Nat.mod_lt _ (by decide)⟩
      have hm := highMultiplierCoarse_contains (Lower.Candidate.Input.faceOrbits i)
      have hx := faceAlphaCoarse_contains i j
      simpa [i, j, mul_assoc] using
        weightCore_contains hm (faceAlphaCoarse_nonneg i j) hx
  exact Exact.Interval.subset (weightSubsetCheck_true e) hcomputed

theorem weight_enclosure_actual
    (hmat : Root.StressModel.stationarityMatrix.det ≠ 0) :
    ∀ e : Lower.Candidate.Edge,
      |Root.StressModel.weights e-(Lower.Candidate.Input.proposedWeights e : ℝ)| ≤
        (Lower.Candidate.Input.weightDelta : ℝ) := by
  intro e
  have hb := weightBox_contains hmat e
  have hlo : ((Lower.Candidate.Input.proposedWeights e : ℚ) -
      Lower.Candidate.Input.weightDelta : ℝ) ≤ Root.StressModel.weights e := by
    simpa [weightBox] using hb.1
  have hhi : Root.StressModel.weights e ≤
      ((Lower.Candidate.Input.proposedWeights e : ℚ) +
        Lower.Candidate.Input.weightDelta : ℝ) := by
    simpa [weightBox] using hb.2
  apply abs_le.mpr
  constructor <;> linarith [hlo, hhi]

theorem rootFiniteFacts_actual : RootFiniteFacts := by
  have hmat : Root.StressModel.stationarityMatrix.det ≠ 0 :=
    matrix_nonzero_of_residual
  refine
    { regular := geometryFiniteFacts_actual.regular
      matrix_nonzero := hmat
      multiplier_positive := high_multiplier_positive hmat
      boundary_positive := ?_
      face_positive := ?_
      root_curve_regular := root_curve_regular_actual
      weight_enclosure := weight_enclosure_actual hmat
      target_enclosure := target_enclosure_actual }
  · intro i
    have hi := boundary_alpha_cert_contains i
    have hc : (0 : ℝ) < ((boundaryAlphaCertBox i).lo : ℝ) ∧
        ((boundaryAlphaCertBox i).hi : ℝ) < 1 := by
      fin_cases i <;> norm_num [boundaryAlphaCertBox]
    exact ⟨lt_of_lt_of_le hc.1 hi.1, lt_of_le_of_lt hi.2 hc.2⟩
  · intro i j
    have hi := face_alpha_cert_contains i j
    have hc : (0 : ℝ) < ((faceAlphaCertBox i j).lo : ℝ) := by
      fin_cases i <;> fin_cases j <;> norm_num [faceAlphaCertBox]
    exact lt_of_lt_of_le hc hi.1
end Stress

end
end DiskCovering.N16.Root
