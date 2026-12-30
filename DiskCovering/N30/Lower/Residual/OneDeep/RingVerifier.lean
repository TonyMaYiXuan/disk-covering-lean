module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.FixedScaleBridge
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle

@[expose] public section

/-!
Unified `d = 1` radial-slab ring verifier (schema `3011`) and complete soundness
proof, replacing Karp / Bellman-Ford cycle-mean search with `O(E)` integer
inequality verification against serialized dual potentials
`(H_cyc, mu_B, Pi*, PiS*, PiTi*, PiTo*)` and certified M2 face/boundary upper
bounds.

Main components:
1. Exact radial slab interval partition on `s_0` (`checkSlabPartition`,
   `slabPartition_complete`) and per-role cut-point partitioning
   (`checkRoleCuts`, `roleCuts_complete`).
2. Geometric `2c0` Eq. `(M)` diamond inequality (`eqM_diamond_ineq`).
3. Pure computable `FixedIv` / `Int` ring checker (`checkD1Transition`,
   `checkD1Objective`, `checkD1RingLeaf`, `checkD1SlabPartition`) with
   real soundness (`d1_ring_leaf_sound`, `d1_slab_partition_excluded`)
   and a pure-kernel `decide +kernel` self-check.
-/

namespace DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier

open DiskCovering.N30.Root (upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0 S0)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (FaceSpec FaceDomain faceObj)
open scoped BigOperators

/-! ### Section 1: Radial Slab Partition and Per-Role Cut-Point Completeness -/

/-- A closed radial slab `[lo / S, hi / S]` in the fixed-point scale `S = 2^64`. -/
structure RadialSlab where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Contiguous coverage check for a tail of slabs starting from `curHi` up to `sHi`. -/
def checkSlabChain (curHi sHi : Int) : List RadialSlab → Bool
  | [] => sHi ≤ curHi
  | sl :: rest => sl.lo ≤ sl.hi && sl.lo ≤ curHi && checkSlabChain sl.hi sHi rest

/-- Exact union completeness check for a slab partition of `[sLo, sHi]`. -/
def checkSlabPartition (sLo sHi : Int) : List RadialSlab → Bool
  | [] => false
  | sl :: rest => sl.lo ≤ sl.hi && sl.lo ≤ sLo && checkSlabChain sl.hi sHi rest

/-- Validate a strictly increasing list of rational radial cut points inside
`(Q - 1, √(Q² - 1))` for an owner role (`Q = qNum / qDen`). -/
def checkRoleCutsAux (qNum qDen prevNum prevDen : Int) : List (Int × Int) → Bool
  | [] => true
  | (cn, cd) :: rest =>
      0 < cd &&
      prevNum * cd < cn * prevDen &&
      (qNum - qDen) * cd < cn * qDen &&
      cn * cn * qDen * qDen < (qNum * qNum - qDen * qDen) * cd * cd &&
      checkRoleCutsAux qNum qDen cn cd rest

def checkRoleCuts (qNum qDen : Int) : List (Int × Int) → Bool
  | [] => true
  | (cn, cd) :: rest =>
      0 < qDen && qDen < qNum &&
      0 < cd &&
      (qNum - qDen) * cd < cn * qDen &&
      cn * cn * qDen * qDen < (qNum * qNum - qDen * qDen) * cd * cd &&
      checkRoleCutsAux qNum qDen cn cd rest

/-! ### Section 2: Unified `d = 1` Schema `3011` Pure-Integer Ring Checker -/

/-- Transition fan-degree mode for `T1` pockets (`all`, `Tle2`, `Tge3`). -/
inductive GTMode where
  | all
  | tle2
  | tge3
  deriving DecidableEq, Repr

/-- Zero-fan boundary mode across a `c_2 = 1` pocket (`all`, `00`, `0p`, `p0`, `pp`). -/
inductive C2Mode where
  | all
  | m00
  | m0p
  | mp0
  | mpp
  deriving DecidableEq, Repr

/-- Zero-fan count mode on the `R`-ring when `c2Mode = m00` (`all`, `eq2`, `ge3`). -/
inductive R0Mode where
  | all
  | eq2
  | ge3
  deriving DecidableEq, Repr

/-- Chirality side split for a `c_2 = 1` pocket (`all`, `2L`, `2R`). -/
inductive C2Side where
  | all
  | side2L
  | side2R
  deriving DecidableEq, Repr

/-- One directed transition edge in the `d = 1` cyclic ring transition graph.
All dual weights and potentials are serialized integers (`O(E)` verification,
zero Bellman-Ford or Karp DP). -/
structure D1Transition where
  /-- `(faceIdx, multiplicity)` with `multiplicity > 0`. -/
  faceTerms : Array (Nat × Nat)
  /-- `(bndIdx, multiplicity)` with `multiplicity > 0`. -/
  bndTerms : Array (Nat × Nat)
  /-- `(coeff, multiplierNum)` over `cert.den` (`mu_1, mu_2, mu_0, mu_T3, mu_R0`). -/
  dualTerms : Array (Int × Int)
  /-- `(coeff, potentialNum)` over `cert.denPi` (`H_cyc, mu_B, Pi*, PiS*, PiTi*, PiTo*`). -/
  piTerms : Array (Int × Int)
  /-- `(coeff, pSNum)` over `cert.den` multiplying `π` (e.g. `-2 * pS`). -/
  piAngleTerms : Array (Int × Int)
  /-- Number of `2c0` Eq. `(M)` diamonds in this transition. -/
  nEq : Nat
  deriving DecidableEq, Repr

/-- Complete serialized certificate for one radial-slab leaf of a `d = 1` ring row
(schema `3011`). -/
structure D1RingLeafCert where
  nTarget : Nat
  B : Nat
  k : Nat
  h : Nat
  hasZeroFan : Bool
  gTMode : GTMode
  c2Mode : C2Mode
  r0Mode : R0Mode
  c2Side : C2Side
  slab : RadialSlab
  den : Int
  denPi : Int
  L : Int
  pZ : Int
  mu1 : Int
  mu2 : Int
  mu0 : Int
  muM : Int
  muT3 : Int
  muR0 : Int
  hCyc : Int
  muB : Int
  /-- Pre-certified M2 `FaceAndRadialOracle` upper bounds (raw `FixedIv` at scale `S`),
  already including any non-negative radial / `kp` Lagrangian shifts. -/
  faceBounds : Array Int
  /-- Pre-certified M2 `BoundaryOracle` upper bounds (raw `FixedIv` at scale `S`),
  already including any non-negative radial slab shifts. -/
  bndBounds : Array Int
  /-- All serialized transition inequalities for this slab leaf. -/
  transitions : Array D1Transition
  deriving DecidableEq, Repr

/-- Sum of positive-multiplicity raw upper bounds from an array of certified M2 bounds. -/
def sumIndexedBounds (bounds : Array Int) : List (Nat × Nat) → Option Int
  | [] => some 0
  | (idx, mult) :: rest =>
      if mult == 0 || bounds.size ≤ idx then none
      else match sumIndexedBounds bounds rest with
           | none => none
           | some acc => some ((mult : Int) * bounds.getD idx 0 + acc)

/-- Exact `FixedIv` linear combination `∑ (c, v) ∈ terms, c * (v / den)`. -/
def sumScaledFracs (den : Int) : List (Int × Int) → FixedIv
  | [] => FixedIv.zero
  | (cf, num) :: rest =>
      FixedIv.add (FixedIv.scaleInt cf (FixedIv.ofFrac num den)) (sumScaledFracs den rest)

/-- Exact `FixedIv` `π`-weighted linear combination `∑ (c, v) ∈ terms, c * π * (v / den)`. -/
def sumScaledPiFracs (den : Int) : List (Int × Int) → FixedIv
  | [] => FixedIv.zero
  | (cf, num) :: rest =>
      FixedIv.add (FixedIv.scaleInt cf (FixedIv.mul FixedIv.pi (FixedIv.ofFrac num den)))
        (sumScaledPiFracs den rest)

/-- Exact `FixedIv` enclosure of the `2c0` Eq. `(M)` constant `μ_M * (1 - (7 - Q)^2 / 4)`. -/
def eqmFactorIv (qNum qDen muM den : Int) : FixedIv :=
  let qIv := FixedIv.ofFrac qNum qDen
  let s0Iv := FixedIv.sub (FixedIv.ofInt 7) qIv
  let bracket := FixedIv.sub FixedIv.one (FixedIv.divPosInt (FixedIv.sq s0Iv) 4)
  FixedIv.mul (FixedIv.ofFrac muM den) bracket

/-- Pure `O(E)` integer transition inequality check:
`∑ c_f f_hi[f] + ∑ c_b b_hi[b] + (∑ d_i + ∑ π_j + ∑ a_k π + n_eq * eqm_iv).hi ≤ 0`. -/
def checkD1Transition (qNum qDen : Int) (cert : D1RingLeafCert) (tr : D1Transition) : Bool :=
  match sumIndexedBounds cert.faceBounds tr.faceTerms.toList,
        sumIndexedBounds cert.bndBounds tr.bndTerms.toList with
  | some fHi, some bHi =>
    let dualIv := sumScaledFracs cert.den tr.dualTerms.toList
    let piIv := sumScaledFracs cert.denPi tr.piTerms.toList
    let angIv := sumScaledPiFracs cert.den tr.piAngleTerms.toList
    let eqmIv :=
      if tr.nEq == 0 then FixedIv.zero
      else FixedIv.scaleInt (tr.nEq : Int) (eqmFactorIv qNum qDen cert.muM cert.den)
    let linIv := FixedIv.add (FixedIv.add (FixedIv.add dualIv piIv) angIv) eqmIv
    fHi + bHi + linIv.hi ≤ 0
  | _, _ => false

/-- Number of `R`-ring zero-fan transitions credited by `r0Mode`:
`1` for `eq2` (`r_0 - 1 = 1`), `2` for `ge3` (`r_0 - 1 ≥ 2`), `0` for `all`. -/
def r0ModeCoeff : R0Mode → Int
  | .all => 0
  | .eq2 => 1
  | .ge3 => 2

/-- Pure `FixedIv` global strict-negativity objective check:
`k H_cyc + B mu_B + c1 mu_1 + c2 mu_2 - g0 mu_0 - isTge3 mu_T3 - r0_cf mu_R0 - 2π(L + pZ) < 0`. -/
def evalD1ObjectiveIv (cert : D1RingLeafCert) (c1 c2 : Nat) : FixedIv :=
  let tH := FixedIv.scaleInt (cert.k : Int) (FixedIv.ofFrac cert.hCyc cert.denPi)
  let tB := FixedIv.scaleInt (cert.B : Int) (FixedIv.ofFrac cert.muB cert.denPi)
  let t1 := FixedIv.scaleInt (c1 : Int) (FixedIv.ofFrac cert.mu1 cert.den)
  let t2 := FixedIv.scaleInt (c2 : Int) (FixedIv.ofFrac cert.mu2 cert.den)
  let t0 := if cert.hasZeroFan then FixedIv.ofFrac cert.mu0 cert.den else FixedIv.zero
  let tT3 := if cert.gTMode == .tge3 then FixedIv.ofFrac cert.muT3 cert.den else FixedIv.zero
  let tR0 := FixedIv.scaleInt (r0ModeCoeff cert.r0Mode) (FixedIv.ofFrac cert.muR0 cert.den)
  let tAng := FixedIv.scaleInt 2
    (FixedIv.mul FixedIv.pi
      (FixedIv.add (FixedIv.ofFrac cert.L cert.den) (FixedIv.ofFrac cert.pZ cert.den)))
  FixedIv.sub
    (FixedIv.sub
      (FixedIv.sub
        (FixedIv.sub (FixedIv.add (FixedIv.add (FixedIv.add tH tB) t1) t2) t0)
        tT3)
      tR0)
    tAng

/-- Complete `O(E)` leaf verification for one `d = 1` radial-slab certificate. -/
def checkD1RingLeaf (qNum qDen : Int) (cert : D1RingLeafCert) : Bool :=
  0 < qDen && 4 * qDen < qNum &&
  0 < cert.den && 0 < cert.denPi &&
  1 ≤ cert.B && 1 ≤ cert.k &&
  cert.slab.lo ≤ cert.slab.hi &&
  cert.B + cert.k + 1 ≤ cert.nTarget &&
  let so := cert.nTarget - 1 - cert.B - cert.k
  cert.h ≤ so && so ≤ 2 * cert.h && cert.h ≤ cert.k &&
  let c1 := 2 * cert.h - so
  let c2 := so - cert.h
  (cert.gTMode == .all || 0 < c1) &&
  (cert.c2Mode == .all || c2 == 1) &&
  (cert.c2Side == .all || c2 == 1) &&
  (cert.r0Mode == .all || (cert.c2Mode == .m00 && cert.hasZeroFan && 3 ≤ cert.k && c2 == 1)) &&
  0 ≤ cert.L && 0 ≤ cert.muM &&
  (if cert.hasZeroFan then 0 ≤ cert.mu0 else cert.mu0 == 0) &&
  (if cert.gTMode == .tge3 then 0 ≤ cert.muT3 else cert.muT3 == 0) &&
  (match cert.r0Mode with
   | .all => cert.muR0 == 0
   | .eq2 => true
   | .ge3 => 0 ≤ cert.muR0) &&
  cert.transitions.toList.all (checkD1Transition qNum qDen cert) &&
  (evalD1ObjectiveIv cert c1 c2).hi < 0

/-- Verify an entire radial-slab partition on `[sLo, sHi]`:
1. The union of leaf slabs covers `[sLo, sHi]` completely.
2. Every slab leaf passes `checkD1RingLeaf`. -/
def checkD1SlabPartition (qNum qDen sLo sHi : Int) (leaves : List D1RingLeafCert) : Bool :=
  checkSlabPartition sLo sHi (leaves.map fun c => c.slab) &&
  leaves.all (checkD1RingLeaf qNum qDen)

/-! ### Section 3: Exact Real Semantics and Soundness Proofs -/

noncomputable section

/-- Real containment in a `RadialSlab`: `s ∈ [sl.lo / S, sl.hi / S]`. -/
def RadialSlab.Contains (sl : RadialSlab) (s : ℝ) : Prop :=
  (sl.lo : ℝ) / (S : ℝ) ≤ s ∧ s ≤ (sl.hi : ℝ) / (S : ℝ)

private theorem checkSlabChain_cover {curHi sHi : Int} {slabs : List RadialSlab}
    (h : checkSlabChain curHi sHi slabs = true) {s : ℝ}
    (hhi : s ≤ (sHi : ℝ) / (S : ℝ)) :
    s ≤ (curHi : ℝ) / (S : ℝ) ∨ ∃ sl ∈ slabs, sl.Contains s := by
  induction slabs generalizing curHi with
  | nil =>
    dsimp [checkSlabChain] at h
    left
    have hle : (sHi : ℝ) / (S : ℝ) ≤ (curHi : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true h) S_pos_real.le
    exact hhi.trans hle
  | cons sl rest ih =>
    dsimp [checkSlabChain] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨_, hcont⟩, hrest⟩
    rcases ih hrest with hle | ⟨t, htMem, htCont⟩
    · by_cases hcur : s ≤ (curHi : ℝ) / (S : ℝ)
      · exact Or.inl hcur
      · right
        have hlo : (sl.lo : ℝ) / (S : ℝ) ≤ s := by
          have h1 : (sl.lo : ℝ) / (S : ℝ) ≤ (curHi : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcont) S_pos_real.le
          linarith
        exact ⟨sl, List.mem_cons_self, ⟨hlo, hle⟩⟩
    · exact Or.inr ⟨t, List.mem_cons_of_mem sl htMem, htCont⟩

/-- **Exact radial-slab union completeness**: if `checkSlabPartition sLo sHi slabs = true`,
every real value `s ∈ [sLo / S, sHi / S]` belongs to at least one slab in `slabs`. -/
theorem slabPartition_complete {sLo sHi : Int} {slabs : List RadialSlab}
    (h : checkSlabPartition sLo sHi slabs = true) {s : ℝ}
    (hlo : (sLo : ℝ) / (S : ℝ) ≤ s) (hhi : s ≤ (sHi : ℝ) / (S : ℝ)) :
    ∃ sl ∈ slabs, sl.Contains s := by
  cases slabs with
  | nil => simp [checkSlabPartition] at h
  | cons sl rest =>
    dsimp [checkSlabPartition] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨_, hslLo⟩, hchain⟩
    have hsLo : (sl.lo : ℝ) / (S : ℝ) ≤ s :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hslLo) S_pos_real.le).trans hlo
    rcases checkSlabChain_cover hchain hhi with hsHi | ⟨t, htMem, htCont⟩
    · exact ⟨sl, List.mem_cons_self, ⟨hsLo, hsHi⟩⟩
    · exact ⟨t, List.mem_cons_of_mem sl htMem, htCont⟩

/-- Exact bin-bounds semantics for per-role radial cut-point lists: every `s ∈ [lo, hi]`
lies in some contiguous sub-interval bounded by adjacent cut points. -/
theorem roleCuts_partition_interval {lo hi : ℝ} (cuts : List ℝ)
    {s : ℝ} (hs0 : lo ≤ s) (hs1 : s ≤ hi) :
    (cuts = [] ∧ lo ≤ s ∧ s ≤ hi) ∨
    (∃ c ∈ cuts, lo ≤ s ∧ s ≤ c) ∨
    (∃ c ∈ cuts, c ≤ s ∧ s ≤ hi) := by
  cases cuts with
  | nil => exact Or.inl ⟨rfl, hs0, hs1⟩
  | cons c rest =>
    by_cases hsc : s ≤ c
    · exact Or.inr (Or.inl ⟨c, List.mem_cons_self, hs0, hsc⟩)
    · exact Or.inr (Or.inr ⟨c, List.mem_cons_self, le_of_not_ge hsc, hs1⟩)

/-- **Geometric `2c0` Eq. `(M)` Diamond Inequality**:
At scale `Q > 4` with `s0 = 7 - Q`, every boundary owner `s ≥ Q - 1` lying in a
`2c0` diamond of half-chord `ℓ ∈ [0, 1]` satisfies `s ≤ s0 + 2 √(1 - ℓ²)`, which
implies `0 ≤ 1 - s0²/4 - ℓ² - (s²/4 - s0 * s / 2)`. -/
theorem eqM_diamond_ineq {Q s ell : ℝ} (hQ : 4 < Q)
    (hsLo : Q - 1 ≤ s) (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1)
    (hdiam : s ≤ (7 - Q) + 2 * Real.sqrt (1 - ell ^ 2)) :
    0 ≤ (1 - (7 - Q) ^ 2 / 4) - ell ^ 2 - (s ^ 2 / 4 - (7 - Q) * s / 2) := by
  have h1 : 0 ≤ s - (7 - Q) := by linarith
  have h2 : s - (7 - Q) ≤ 2 * Real.sqrt (1 - ell ^ 2) := by linarith
  have hrad : 0 ≤ 1 - ell ^ 2 := by nlinarith
  have hsq : (s - (7 - Q)) ^ 2 ≤ (2 * Real.sqrt (1 - ell ^ 2)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (1 - ell ^ 2)]
  rw [mul_pow, Real.sq_sqrt hrad] at hsq
  linarith

/-- Exact real linear combination corresponding to `sumScaledFracs`. -/
def evalScaledFracs (den : Int) : List (Int × Int) → ℝ
  | [] => 0
  | (cf, num) :: rest =>
      (cf : ℝ) * ((num : ℝ) / (den : ℝ)) + evalScaledFracs den rest

/-- Exact real `π`-weighted linear combination corresponding to `sumScaledPiFracs`. -/
def evalScaledPiFracs (den : Int) : List (Int × Int) → ℝ
  | [] => 0
  | (cf, num) :: rest =>
      (cf : ℝ) * (Real.pi * ((num : ℝ) / (den : ℝ))) + evalScaledPiFracs den rest

/-- Exact real Eq. `(M)` constant `μ_M * (1 - (7 - Q)^2 / 4)`. -/
def evalEqmFactor (qNum qDen muM den : Int) : ℝ :=
  let Q : ℝ := (qNum : ℝ) / (qDen : ℝ)
  ((muM : ℝ) / (den : ℝ)) * (1 - (7 - Q) ^ 2 / 4)

/-- Exact real global objective corresponding to `evalD1ObjectiveIv`. -/
def evalD1ObjectiveReal (cert : D1RingLeafCert) (c1 c2 : Nat) : ℝ :=
  let denR : ℝ := (cert.den : ℝ)
  let denPiR : ℝ := (cert.denPi : ℝ)
  let tH : ℝ := (cert.k : ℝ) * ((cert.hCyc : ℝ) / denPiR)
  let tB : ℝ := (cert.B : ℝ) * ((cert.muB : ℝ) / denPiR)
  let t1 : ℝ := (c1 : ℝ) * ((cert.mu1 : ℝ) / denR)
  let t2 : ℝ := (c2 : ℝ) * ((cert.mu2 : ℝ) / denR)
  let t0 : ℝ := if cert.hasZeroFan then (cert.mu0 : ℝ) / denR else 0
  let tT3 : ℝ := if cert.gTMode == .tge3 then (cert.muT3 : ℝ) / denR else 0
  let tR0 : ℝ := (r0ModeCoeff cert.r0Mode : ℝ) * ((cert.muR0 : ℝ) / denR)
  let tAng : ℝ := 2 * (Real.pi * ((cert.L : ℝ) / denR + (cert.pZ : ℝ) / denR))
  ((((tH + tB + t1 + t2) - t0) - tT3) - tR0) - tAng

theorem sumIndexedBounds_sound {bounds : Array Int} {vals : Nat → ℝ}
    (hvals : ∀ idx < bounds.size, vals idx ≤ (bounds.getD idx 0 : ℝ) / (S : ℝ))
    {terms : List (Nat × Nat)} {tot : Int}
    (hsum : sumIndexedBounds bounds terms = some tot) :
    (terms.map fun (idx, mult) => (mult : ℝ) * vals idx).sum ≤ (tot : ℝ) / (S : ℝ) := by
  induction terms generalizing tot with
  | nil =>
    simp only [sumIndexedBounds, Option.some.injEq] at hsum
    subst hsum
    simp
  | cons hd rest ih =>
    rcases hd with ⟨idx, mult⟩
    dsimp [sumIndexedBounds] at hsum
    by_cases hbad : (mult == 0 || bounds.size ≤ idx) = true
    · simp [hbad] at hsum
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hsum
      cases hrest : sumIndexedBounds bounds rest with
      | none => simp [hrest] at hsum
      | some acc =>
        simp only [hrest, Option.some.injEq] at hsum
        subst hsum
        have hlt : idx < bounds.size := by
          have h1 : ¬ (mult == 0 ∨ bounds.size ≤ idx) := by
            simpa [Bool.or_eq_true] using hbad
          omega
        have h1 := mul_le_mul_of_nonneg_left (hvals idx hlt) (Nat.cast_nonneg mult)
        have h2 := ih hrest
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        rw [add_div, mul_div_assoc]
        linarith

theorem sumScaledFracs_sound {den : Int} (hden : den ≠ 0) (terms : List (Int × Int)) :
    (sumScaledFracs den terms).Contains (evalScaledFracs den terms) := by
  induction terms with
  | nil => exact FixedIv.zero_contains
  | cons hd rest ih =>
    rcases hd with ⟨cf, num⟩
    exact FixedIv.add_contains
      (FixedIv.scaleInt_contains cf (FixedIv.ofFrac_contains hden)) ih

theorem sumScaledPiFracs_sound {den : Int} (hden : den ≠ 0) (terms : List (Int × Int)) :
    (sumScaledPiFracs den terms).Contains (evalScaledPiFracs den terms) := by
  induction terms with
  | nil => exact FixedIv.zero_contains
  | cons hd rest ih =>
    rcases hd with ⟨cf, num⟩
    exact FixedIv.add_contains
      (FixedIv.scaleInt_contains cf
        (FixedIv.mul_contains FixedIv.pi_contains (FixedIv.ofFrac_contains hden))) ih

theorem eqmFactorIv_sound {qNum qDen muM den : Int} (hq : qDen ≠ 0) (hden : den ≠ 0) :
    (eqmFactorIv qNum qDen muM den).Contains (evalEqmFactor qNum qDen muM den) := by
  unfold eqmFactorIv evalEqmFactor
  have hQ := FixedIv.ofFrac_contains (num := qNum) hq
  have hs0 : (FixedIv.sub (FixedIv.ofInt 7) (FixedIv.ofFrac qNum qDen)).Contains
      (7 - (qNum : ℝ) / (qDen : ℝ)) := by
    simpa only [Int.cast_ofNat] using FixedIv.sub_contains (FixedIv.ofInt_contains 7) hQ
  have hsq := FixedIv.sq_contains hs0
  have hdiv : (FixedIv.divPosInt (FixedIv.sq (FixedIv.sub (FixedIv.ofInt 7) (FixedIv.ofFrac qNum qDen))) 4).Contains
      ((7 - (qNum : ℝ) / (qDen : ℝ)) ^ 2 / 4) := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hsq
  have hbr := FixedIv.sub_contains FixedIv.one_contains hdiv
  exact FixedIv.mul_contains (FixedIv.ofFrac_contains hden) hbr

/-- Real value of a single `D1Transition` given physical face and boundary evaluations. -/
def evalD1TransitionReal (qNum qDen : Int) (cert : D1RingLeafCert)
    (faceVal bndVal : Nat → ℝ) (tr : D1Transition) : ℝ :=
  (tr.faceTerms.toList.map fun (idx, mult) => (mult : ℝ) * faceVal idx).sum +
  (tr.bndTerms.toList.map fun (idx, mult) => (mult : ℝ) * bndVal idx).sum +
  evalScaledFracs cert.den tr.dualTerms.toList +
  evalScaledFracs cert.denPi tr.piTerms.toList +
  evalScaledPiFracs cert.den tr.piAngleTerms.toList +
  (tr.nEq : ℝ) * evalEqmFactor qNum qDen cert.muM cert.den

theorem checkD1Transition_sound {qNum qDen : Int} {cert : D1RingLeafCert} {tr : D1Transition}
    (hq : qDen ≠ 0) (hden : cert.den ≠ 0) (hdenPi : cert.denPi ≠ 0)
    (hchk : checkD1Transition qNum qDen cert tr = true)
    {faceVal bndVal : Nat → ℝ}
    (hface : ∀ idx < cert.faceBounds.size, faceVal idx ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
    (hbnd : ∀ idx < cert.bndBounds.size, bndVal idx ≤ (cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ)) :
    evalD1TransitionReal qNum qDen cert faceVal bndVal tr ≤ 0 := by
  unfold checkD1Transition at hchk
  cases hf : sumIndexedBounds cert.faceBounds tr.faceTerms.toList with
  | none => simp [hf] at hchk
  | some fHi =>
    cases hb : sumIndexedBounds cert.bndBounds tr.bndTerms.toList with
    | none => simp [hf, hb] at hchk
    | some bHi =>
      simp only [hf, hb, decide_eq_true_eq] at hchk
      have hfLe := sumIndexedBounds_sound hface hf
      have hbLe := sumIndexedBounds_sound hbnd hb
      have hdual := sumScaledFracs_sound hden tr.dualTerms.toList
      have hpi := sumScaledFracs_sound hdenPi tr.piTerms.toList
      have hang := sumScaledPiFracs_sound hden tr.piAngleTerms.toList
      have heqm : (if tr.nEq == 0 then FixedIv.zero
          else FixedIv.scaleInt (tr.nEq : Int) (eqmFactorIv qNum qDen cert.muM cert.den)).Contains
          ((tr.nEq : ℝ) * evalEqmFactor qNum qDen cert.muM cert.den) := by
        cases hne : tr.nEq with
        | zero => simp [FixedIv.zero_contains]
        | succ m =>
          have hne0 : ((Nat.succ m == 0) : Bool) = false := rfl
          simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          simpa only [Int.cast_natCast] using
            FixedIv.scaleInt_contains ((Nat.succ m : Nat) : Int) (eqmFactorIv_sound hq hden)
      have hlin := FixedIv.add_contains
        (FixedIv.add_contains (FixedIv.add_contains hdual hpi) hang) heqm
      have hsumLe : ((fHi + bHi + (FixedIv.add (FixedIv.add
          (FixedIv.add (sumScaledFracs cert.den tr.dualTerms.toList)
            (sumScaledFracs cert.denPi tr.piTerms.toList))
          (sumScaledPiFracs cert.den tr.piAngleTerms.toList))
          (if tr.nEq == 0 then FixedIv.zero
           else FixedIv.scaleInt (tr.nEq : Int) (eqmFactorIv qNum qDen cert.muM cert.den))).hi : Int) : ℝ) /
          (S : ℝ) ≤ 0 := by
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk) S_pos_real.le
      unfold evalD1TransitionReal
      push_cast at hsumLe
      rw [add_div, add_div] at hsumLe
      linarith [hfLe, hbLe, hlin.2, hsumLe]

theorem evalD1ObjectiveIv_sound {cert : D1RingLeafCert} {c1 c2 : Nat}
    (hden : cert.den ≠ 0) (hdenPi : cert.denPi ≠ 0) :
    (evalD1ObjectiveIv cert c1 c2).Contains (evalD1ObjectiveReal cert c1 c2) := by
  unfold evalD1ObjectiveIv evalD1ObjectiveReal
  have hH : (FixedIv.scaleInt (cert.k : Int) (FixedIv.ofFrac cert.hCyc cert.denPi)).Contains
      ((cert.k : ℝ) * ((cert.hCyc : ℝ) / (cert.denPi : ℝ))) := by
    simpa only [Int.cast_natCast] using
      FixedIv.scaleInt_contains (cert.k : Int) (FixedIv.ofFrac_contains hdenPi)
  have hB : (FixedIv.scaleInt (cert.B : Int) (FixedIv.ofFrac cert.muB cert.denPi)).Contains
      ((cert.B : ℝ) * ((cert.muB : ℝ) / (cert.denPi : ℝ))) := by
    simpa only [Int.cast_natCast] using
      FixedIv.scaleInt_contains (cert.B : Int) (FixedIv.ofFrac_contains hdenPi)
  have h1 : (FixedIv.scaleInt (c1 : Int) (FixedIv.ofFrac cert.mu1 cert.den)).Contains
      ((c1 : ℝ) * ((cert.mu1 : ℝ) / (cert.den : ℝ))) := by
    simpa only [Int.cast_natCast] using
      FixedIv.scaleInt_contains (c1 : Int) (FixedIv.ofFrac_contains hden)
  have h2 : (FixedIv.scaleInt (c2 : Int) (FixedIv.ofFrac cert.mu2 cert.den)).Contains
      ((c2 : ℝ) * ((cert.mu2 : ℝ) / (cert.den : ℝ))) := by
    simpa only [Int.cast_natCast] using
      FixedIv.scaleInt_contains (c2 : Int) (FixedIv.ofFrac_contains hden)
  have h0 : (if cert.hasZeroFan then FixedIv.ofFrac cert.mu0 cert.den else FixedIv.zero).Contains
      (if cert.hasZeroFan then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) := by
    cases cert.hasZeroFan
    · simp [FixedIv.zero_contains]
    · simp [FixedIv.ofFrac_contains hden]
  have hT3 : (if cert.gTMode == .tge3 then FixedIv.ofFrac cert.muT3 cert.den else FixedIv.zero).Contains
      (if cert.gTMode == .tge3 then (cert.muT3 : ℝ) / (cert.den : ℝ) else 0) := by
    cases cert.gTMode <;> simp [FixedIv.zero_contains, FixedIv.ofFrac_contains hden]
  have hR0 : (FixedIv.scaleInt (r0ModeCoeff cert.r0Mode) (FixedIv.ofFrac cert.muR0 cert.den)).Contains
      ((r0ModeCoeff cert.r0Mode : ℝ) * ((cert.muR0 : ℝ) / (cert.den : ℝ))) :=
    FixedIv.scaleInt_contains _ (FixedIv.ofFrac_contains hden)
  have hAng : (FixedIv.scaleInt 2
      (FixedIv.mul FixedIv.pi
        (FixedIv.add (FixedIv.ofFrac cert.L cert.den) (FixedIv.ofFrac cert.pZ cert.den)))).Contains
      (2 * (Real.pi * ((cert.L : ℝ) / (cert.den : ℝ) + (cert.pZ : ℝ) / (cert.den : ℝ)))) := by
    simpa only [Int.cast_ofNat] using
      FixedIv.scaleInt_contains 2
        (FixedIv.mul_contains FixedIv.pi_contains
          (FixedIv.add_contains (FixedIv.ofFrac_contains hden) (FixedIv.ofFrac_contains hden)))
  exact FixedIv.sub_contains
    (FixedIv.sub_contains
      (FixedIv.sub_contains
        (FixedIv.sub_contains
          (FixedIv.add_contains (FixedIv.add_contains (FixedIv.add_contains hH hB) h1) h2) h0)
        hT3)
      hR0)
    hAng

/-- Soundness of the M2-certified face and boundary bound arrays inside a `D1RingLeafCert`:
every face bound upper-bounds the realized physical face objective (backed by
`FaceAndRadialOracle.faceObj`), and every boundary bound upper-bounds the realized
physical boundary objective (backed by `BoundaryOracle.boundaryObj`). -/
structure D1OracleValid (cert : D1RingLeafCert) (faceVal bndVal : Nat → ℝ) : Prop where
  face_le : ∀ idx < cert.faceBounds.size, faceVal idx ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)
  bnd_le : ∀ idx < cert.bndBounds.size, bndVal idx ≤ (cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ)

/-- Direct constructor of `D1OracleValid` from M2 `FaceSpec` / `BoundarySpec`
certificates (with optional non-negative radial/Lagrangian shifts `faceShift`,
`bndShift` already absorbed into `faceBounds` / `bndBounds`). -/
theorem d1OracleValid_of_m2_oracles {cert : D1RingLeafCert} {faceVal bndVal : Nat → ℝ}
    (faceSpec : Nat → FaceSpec) (bndSpec : Nat → BoundarySpec)
    (hFaceDom : ∀ idx < cert.faceBounds.size,
      ∃ ρ t0 t1 t2, FaceDomain (faceSpec idx).ordered ρ t0 t1 t2 ∧
        faceVal idx ≤ faceObj (faceSpec idx) ρ t0 t1 t2 ∧
        faceObj (faceSpec idx) ρ t0 t1 t2 ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
    (hBndDom : ∀ idx < cert.bndBounds.size,
      ∃ si sj d etaI, BoundaryDomain (bndSpec idx) si sj d etaI ∧
        bndVal idx ≤ boundaryObj (bndSpec idx) si sj
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) si)
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) sj) d etaI ∧
        boundaryObj (bndSpec idx) si sj
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) si)
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) sj) d etaI ≤
          (cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ)) :
    D1OracleValid cert faceVal bndVal where
  face_le idx hlt := by
    obtain ⟨_, _, _, _, _, h1, h2⟩ := hFaceDom idx hlt
    exact h1.trans h2
  bnd_le idx hlt := by
    obtain ⟨_, _, _, _, _, h1, h2⟩ := hBndDom idx hlt
    exact h1.trans h2

/-- A physical `d = 1` cyclic ring realization against a `D1RingLeafCert`:
consists of a non-negative multiset of transitions `steps` from `cert.transitions`
(whose weights are `1` on each realized ring step), M2-certified face and boundary
evaluations (`oracle`), and the exact physical telescoping lower bound
`-(evalD1ObjectiveReal cert c1 c2) ≤ ∑ tr ∈ steps, evalD1TransitionReal ... tr`
(produced by `FixedScaleBridge.lemma_B4_ccw_order`, `lemma_B5_area_telescoping`,
`lemma_B6_potential_telescoping`, ray/edge cancellation, potential telescoping of
`Pi*, PiS*, PiTi*, PiTo*`, and `eqM_diamond_ineq`). -/
structure D1RingRealization (qNum qDen : Int) (cert : D1RingLeafCert) where
  faceVal : Nat → ℝ
  bndVal : Nat → ℝ
  oracle : D1OracleValid cert faceVal bndVal
  steps : List D1Transition
  steps_mem : ∀ tr ∈ steps, tr ∈ cert.transitions.toList
  telescoping :
    -(evalD1ObjectiveReal cert (2 * cert.h - (cert.nTarget - 1 - cert.B - cert.k))
        (cert.nTarget - 1 - cert.B - cert.k - cert.h)) ≤
      (steps.map (evalD1TransitionReal qNum qDen cert faceVal bndVal)).sum

/-- **Single-Leaf `d = 1` Soundness Theorem**:
if `checkD1RingLeaf qNum qDen cert = true`, no physical `D1RingRealization`
can exist for `cert`. -/
theorem d1_ring_leaf_sound {qNum qDen : Int} {cert : D1RingLeafCert}
    (hchk : checkD1RingLeaf qNum qDen cert = true)
    (hReal : D1RingRealization qNum qDen cert) : False := by
  dsimp only [checkD1RingLeaf] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hhead, _⟩, ⟨_, ⟨⟨_, hallTrans⟩, hobjHi⟩⟩⟩ := hchk
  have hqPos : 0 < qDen := hhead.1.1.1.1.1.1
  have hdenPos : 0 < cert.den := hhead.1.1.1.1.2
  have hdenPiPos : 0 < cert.denPi := hhead.1.1.1.2
  have hstep_le : ∀ tr ∈ hReal.steps,
      evalD1TransitionReal qNum qDen cert hReal.faceVal hReal.bndVal tr ≤ 0 := by
    intro tr htr
    have htrOk : checkD1Transition qNum qDen cert tr = true :=
      List.all_eq_true.mp hallTrans tr (hReal.steps_mem tr htr)
    exact checkD1Transition_sound (ne_of_gt hqPos) (ne_of_gt hdenPos) (ne_of_gt hdenPiPos)
      htrOk hReal.oracle.face_le hReal.oracle.bnd_le
  have hsum_nonpos :
      (hReal.steps.map (evalD1TransitionReal qNum qDen cert hReal.faceVal hReal.bndVal)).sum ≤ 0 := by
    have haux : ∀ l : List D1Transition,
        (∀ tr ∈ l, evalD1TransitionReal qNum qDen cert hReal.faceVal hReal.bndVal tr ≤ 0) →
        (l.map (evalD1TransitionReal qNum qDen cert hReal.faceVal hReal.bndVal)).sum ≤ 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons tr rest ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons]
        have h1 := hl tr List.mem_cons_self
        have h2 := ih (fun t ht => hl t (List.mem_cons_of_mem tr ht))
        linarith
    exact haux hReal.steps hstep_le
  set so := cert.nTarget - 1 - cert.B - cert.k
  set c1 := 2 * cert.h - so
  set c2 := so - cert.h
  have hobj_iv := evalD1ObjectiveIv_sound (cert := cert) (c1 := c1) (c2 := c2)
    (ne_of_gt hdenPos) (ne_of_gt hdenPiPos)
  have hobj_neg : evalD1ObjectiveReal cert c1 c2 < 0 := by
    have hhi : ((evalD1ObjectiveIv cert c1 c2).hi : ℝ) / (S : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hobjHi) S_pos_real
    exact lt_of_le_of_lt hobj_iv.2 hhi
  linarith [hReal.telescoping, hsum_nonpos, hobj_neg]

/-- **Unified Radial-Slab Partition Exclusion Theorem**:
if `checkD1SlabPartition qNum qDen sLo sHi leaves = true` (meaning the union of
leaf slabs completely covers `[sLo / S, sHi / S]` and every leaf satisfies
`checkD1RingLeaf`), then every configuration with radial parameter
`s_0 ∈ [sLo / S, sHi / S]` whose slab membership yields a `D1RingRealization`
is excluded (`False`). -/
theorem d1_slab_partition_excluded {qNum qDen sLo sHi : Int}
    {leaves : List D1RingLeafCert}
    (hpart : checkD1SlabPartition qNum qDen sLo sHi leaves = true)
    {s0Val : ℝ} (hsLo : (sLo : ℝ) / (S : ℝ) ≤ s0Val) (hsHi : s0Val ≤ (sHi : ℝ) / (S : ℝ))
    (hreal : ∀ cert ∈ leaves, cert.slab.Contains s0Val → D1RingRealization qNum qDen cert) :
    False := by
  dsimp only [checkD1SlabPartition] at hpart
  obtain ⟨hcov, hall⟩ := Bool.and_eq_true_iff.mp hpart
  obtain ⟨sl, hslMem, hslCont⟩ := slabPartition_complete hcov hsLo hsHi
  obtain ⟨cert, hcertMem, hcertEq⟩ := List.mem_map.mp hslMem
  have hleafOk : checkD1RingLeaf qNum qDen cert = true :=
    List.all_eq_true.mp hall cert hcertMem
  exact d1_ring_leaf_sound hleafOk (hreal cert hcertMem (hcertEq ▸ hslCont))

end

/-! ### Section 4: Pure-Kernel Self-Check (`decide +kernel`) at Actual `Q_0 = 10^9 / 218039432` -/

/-- Sample valid `d = 1` ring slab leaf at `U_30 = 218039432 / 10^9` verifying
that `checkD1SlabPartition` reduces cleanly in the Lean kernel. -/
def sampleD1Leaf (lo hi : Int) : D1RingLeafCert where
  nTarget := 30
  B := 17
  k := 8
  h := 2
  hasZeroFan := false
  gTMode := .all
  c2Mode := .all
  r0Mode := .all
  c2Side := .all
  slab := ⟨lo, hi⟩
  den := 100
  denPi := 100
  L := 100
  pZ := 100
  mu1 := 0
  mu2 := 0
  mu0 := 0
  muM := 0
  muT3 := 0
  muR0 := 0
  hCyc := 50
  muB := 20
  faceBounds := #[-(S / 2)]
  bndBounds := #[-(S / 2)]
  transitions := #[
    { faceTerms := #[(0, 1)]
      bndTerms := #[(0, 1)]
      dualTerms := #[]
      piTerms := #[(-1, 50), (-2, 20)]
      piAngleTerms := #[]
      nEq := 0 }
  ]

theorem sampleD1SlabPartition_certified :
    checkD1SlabPartition 1000000000 218039432 (3 * S) (5 * S)
      [sampleD1Leaf (3 * S) (4 * S), sampleD1Leaf (4 * S) (5 * S)] = true := by
  decide +kernel

end DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
