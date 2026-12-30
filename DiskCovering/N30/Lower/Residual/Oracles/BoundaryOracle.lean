module

public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Exact.CoordinateMVT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section

/-!
Unified 3D exact interval + MVT centered-form boundary oracle (`BoundaryBoxOracle`)
covering all four boundary primitives at fixed scale `Q0 = 1 / U`:
- `C_ij`   (`enforceLo = true`,  `cutMult = 0`, `lMaxSq = 4`),
- `D_cut`  (`enforceLo = false`, `cutMult = 2`, `lMaxSq = 4`),
- `C_e2`   (`enforceLo = false`, `cutMult = 4`, `lMaxSq = 4`),
- `C_leaf` (`enforceLo = false`, `cutMult ∈ {2, 4}`, `lMaxSq = 16`).

Uses the singularity-free angle coordinate `x ∈ [0, arccos(1/Q0)]` where
`s(x) = √(Q0² + 1 - 2 Q0 cos x)` and `β(x) = arctan(sin x / (Q0 - cos x))`,
proved equivalent to `s(β) = Q0 cos β - √(1 - Q0² sin² β)` and
`x = arcsin(Q0 sin β) - β` over the full radial band `s ∈ [Q0 - 1, √(Q0² - 1)]`.
-/

namespace DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle

open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Exact.CoordinateMVT

/-! ### Computable Unified Boundary Configuration & Oracle (`FixedIv`) -/

/-- Rational specification of a boundary edge / cut-chord optimization problem. -/
structure BoundarySpec where
  qNum : Int
  qDen : Int
  L : ℚ
  pi : ℚ
  pj : ℚ
  lx : ℚ
  le : ℚ
  p1i : ℚ
  p1j : ℚ
  p2i : ℚ
  p2j : ℚ
  wi : ℚ
  wj : ℚ
  enforceLo : Bool
  cutMult : Nat
  lMaxSq : ℚ
  deriving DecidableEq, Repr

/-- Precomputed `FixedIv` parameter bundle to avoid repeated transcendental setup
inside subdivision loops. -/
structure BoundaryIv where
  Q : FixedIv
  Q2p1 : FixedIv
  twoQ : FixedIv
  alpha : FixedIv
  dMax : FixedIv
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
  deriving DecidableEq, Repr

/-- Compile a `BoundarySpec` into precomputed `FixedIv` constants. -/
def BoundarySpec.toIv (sp : BoundarySpec) : Option BoundaryIv :=
  if sp.qDen ≤ 0 || sp.qNum ≤ sp.qDen then none
  else
    let qIv := FixedIv.ofFrac sp.qNum sp.qDen
    let q2p1 := FixedIv.add (FixedIv.sq qIv) FixedIv.one
    let twoQ := FixedIv.scaleInt 2 qIv
    match FixedIv.inv qIv with
    | none => none
    | some invQ =>
      match FixedIv.asin invQ, FixedIv.acos invQ with
      | some alphaIv, some dMaxIv =>
        if dMaxIv.hi ≤ piLo then
          some
            { Q := qIv
              Q2p1 := q2p1
              twoQ := twoQ
              alpha := alphaIv
              dMax := dMaxIv
              L := FixedIv.ofRat sp.L
              pi := FixedIv.ofRat sp.pi
              pj := FixedIv.ofRat sp.pj
              lx := FixedIv.ofRat sp.lx
              le := FixedIv.ofRat sp.le
              p1i := FixedIv.ofRat sp.p1i
              p1j := FixedIv.ofRat sp.p1j
              p2i := FixedIv.ofRat sp.p2i
              p2j := FixedIv.ofRat sp.p2j
              wi := FixedIv.ofRat sp.wi
              wj := FixedIv.ofRat sp.wj
              enforceLo := sp.enforceLo
              cutMult := sp.cutMult
              lMaxSq := FixedIv.ofRat sp.lMaxSq }
        else none
      | _, _ => none

/-- Interval enclosure of `(s(x), β(x), ds/dx, dβ/dx)` on `xIv ⊆ [0, arccos(1/Q)]`. -/
structure SBetaIv where
  s : FixedIv
  beta : FixedIv
  dsdx : FixedIv
  dbdx : FixedIv
  deriving DecidableEq, Repr

def evalSBetaIv (p : BoundaryIv) (xIv : FixedIv) : Option SBetaIv :=
  let sx := FixedIv.sin xIv
  let cx := FixedIv.cos xIv
  let s2 := FixedIv.clampNonneg (FixedIv.sub p.Q2p1 (FixedIv.mul p.twoQ cx))
  match FixedIv.sqrt s2 with
  | none => none
  | some sIv =>
    let qMinusC := FixedIv.sub p.Q cx
    match FixedIv.div sx qMinusC, FixedIv.div (FixedIv.mul p.Q sx) sIv,
          FixedIv.div (FixedIv.sub (FixedIv.mul p.Q cx) FixedIv.one) s2 with
    | some ratio, some dsdx, some dbdx =>
      let betaIv := FixedIv.clamp (FixedIv.atan ratio) 0 p.alpha.hi
      some ⟨sIv, betaIv, dsdx, dbdx⟩
    | _, _, _ => none

/-- Evaluate the unified boundary objective `F` given intervals for `(s_i, s_j, β_i, β_j, δ, η_i)`.
Uses the dependency-free form `(L + p_j) δ - p_j π + (p_j - p_i) η_i` so `η_i` and `δ`
each appear once (eliminating interval blow-up along the `r² = 0` diagonal). -/
def evalBoundaryObjIv (p : BoundaryIv)
    (si sj bi bj dIv sd r2cl ell etaI : FixedIv) : FixedIv :=
  let area := FixedIv.divPosInt (FixedIv.mul (FixedIv.mul si sj) sd) 2
  let ang := FixedIv.add
    (FixedIv.sub (FixedIv.mul (FixedIv.add p.L p.pj) dIv) (FixedIv.mul p.pj FixedIv.pi))
    (FixedIv.mul (FixedIv.sub p.pj p.pi) etaI)
  let edge := FixedIv.add
    (FixedIv.mul p.lx (FixedIv.divPosInt r2cl 4))
    (FixedIv.mul p.le ell)
  let phiI := FixedIv.add (FixedIv.mul p.p1i si) (FixedIv.mul p.p2i (FixedIv.sq si))
  let phiJ := FixedIv.add (FixedIv.mul p.p1j sj) (FixedIv.mul p.p2j (FixedIv.sq sj))
  let psiI := FixedIv.mul p.wi (FixedIv.sub bi p.alpha)
  let psiJ := FixedIv.mul p.wj (FixedIv.sub bj p.alpha)
  FixedIv.add
    (FixedIv.add (FixedIv.sub (FixedIv.sub ang area) edge) (FixedIv.sub phiI phiJ))
    (FixedIv.add psiI psiJ)

/-- Choose a smooth `η_i` enclosure branch on `(dxi, dxj, dyi, dyj, r2)`.
Returns `(branchCode, etaI_iv)` where `branchCode ∈ {1, 2, 3}` guarantees `C¹` smoothness. -/
def evalEtaBranchIv (dIv dxi dxj dyi dyj r2 : FixedIv) : Nat × FixedIv :=
  if 0 < r2.lo && 0 < dxi.lo then
    match FixedIv.div dyi dxi with
    | some q => (1, FixedIv.clamp (FixedIv.atan q) 0 piHi)
    | none => (0, ⟨0, piHi⟩)
  else if 0 < r2.lo && 0 < dxj.lo then
    match FixedIv.div dyj dxj with
    | some q => (2, FixedIv.clamp (FixedIv.sub (FixedIv.sub FixedIv.pi dIv) (FixedIv.atan q)) 0 piHi)
    | none => (0, ⟨0, piHi⟩)
  else if 0 < r2.lo && 0 < dyi.lo then
    match FixedIv.div dxi dyi with
    | some q => (3, FixedIv.clamp (FixedIv.sub FixedIv.halfPi (FixedIv.atan q)) 0 piHi)
    | none => (0, ⟨0, piHi⟩)
  else
    (0, ⟨0, piHi⟩)

/-- Analytic 3D partial derivative enclosures `(∂F/∂x_i, ∂F/∂x_j, ∂F/∂δ)` on a smooth box
with `r2.lo > 0`. -/
def evalGrad3Iv (p : BoundaryIv) (bi bj : SBetaIv)
    (sd cd dxi dxj dyi dyj r2 rIv : FixedIv) : Option (FixedIv × FixedIv × FixedIv) :=
  match FixedIv.inv r2, FixedIv.inv rIv with
  | some invR2, some invR =>
    let dp := FixedIv.sub p.pj p.pi
    let detaDsi := FixedIv.mul (FixedIv.neg dyi) invR2
    let detaDsj := FixedIv.mul dyj invR2
    let detaDd := FixedIv.mul (FixedIv.neg (FixedIv.mul bj.s dxj)) invR2
    let half := (2 : Int)
    let gSi := FixedIv.sub
      (FixedIv.add
        (FixedIv.add
          (FixedIv.add (FixedIv.neg (FixedIv.divPosInt (FixedIv.mul bj.s sd) half)) p.p1i)
          (FixedIv.mul (FixedIv.scaleInt 2 p.p2i) bi.s))
        (FixedIv.mul dp detaDsi))
      (FixedIv.divPosInt
        (FixedIv.add (FixedIv.mul p.lx dxi) (FixedIv.mul p.le (FixedIv.mul dxi invR))) half)
    let gSj := FixedIv.sub
      (FixedIv.add
        (FixedIv.sub
          (FixedIv.sub (FixedIv.neg (FixedIv.divPosInt (FixedIv.mul bi.s sd) half)) p.p1j)
          (FixedIv.mul (FixedIv.scaleInt 2 p.p2j) bj.s))
        (FixedIv.mul dp detaDsj))
      (FixedIv.divPosInt
        (FixedIv.add (FixedIv.mul p.lx dxj) (FixedIv.mul p.le (FixedIv.mul dxj invR))) half)
    let sisj := FixedIv.mul bi.s bj.s
    let gD := FixedIv.sub
      (FixedIv.add
        (FixedIv.sub (FixedIv.add p.L p.pj)
          (FixedIv.divPosInt (FixedIv.mul sisj cd) half))
        (FixedIv.mul dp detaDd))
      (FixedIv.mul
        (FixedIv.divPosInt (FixedIv.add p.lx (FixedIv.mul p.le invR)) half)
        (FixedIv.mul sisj sd))
    let gXi := FixedIv.add (FixedIv.mul gSi bi.dsdx) (FixedIv.mul p.wi bi.dbdx)
    let gXj := FixedIv.add (FixedIv.mul gSj bj.dsdx) (FixedIv.mul p.wj bj.dbdx)
    some (gXi, gXj, gD)
  | _, _ => none

/-- Evaluate the unified objective at the exact box midpoint `(xm_i, xm_j, dm)` using the
already-certified smooth branch `branch ∈ {1, 2, 3}`. -/
def evalBoundaryMidIv (p : BoundaryIv) (branch : Nat) (b : Box3) : Option FixedIv :=
  let xmi := FixedIv.point b.x.midpoint
  let xmj := FixedIv.point b.y.midpoint
  let dm := FixedIv.point b.z.midpoint
  match evalSBetaIv p xmi, evalSBetaIv p xmj with
  | some bi, some bj =>
    let sd := FixedIv.sin dm
    let sd2 := FixedIv.sin (FixedIv.divPosInt dm 2)
    let sd2sq := FixedIv.sq sd2
    let ds := FixedIv.sub bi.s bj.s
    let r2 := FixedIv.clampNonneg
      (FixedIv.add (FixedIv.sq ds) (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul bi.s bj.s) sd2sq)))
    match FixedIv.sqrt (FixedIv.divPosInt r2 4) with
    | none => none
    | some ell =>
      let dxi := FixedIv.add ds (FixedIv.scaleInt 2 (FixedIv.mul bj.s sd2sq))
      let dxj := FixedIv.add (FixedIv.neg ds) (FixedIv.scaleInt 2 (FixedIv.mul bi.s sd2sq))
      let dyi := FixedIv.mul bj.s sd
      let dyj := FixedIv.mul bi.s sd
      let etaOpt : Option FixedIv :=
        if branch == 1 then
          (FixedIv.div dyi dxi).map (fun q => FixedIv.clamp (FixedIv.atan q) 0 piHi)
        else if branch == 2 then
          (FixedIv.div dyj dxj).map (fun q =>
            FixedIv.clamp (FixedIv.sub (FixedIv.sub FixedIv.pi dm) (FixedIv.atan q)) 0 piHi)
        else if branch == 3 then
          (FixedIv.div dxi dyi).map (fun q =>
            FixedIv.clamp (FixedIv.sub FixedIv.halfPi (FixedIv.atan q)) 0 piHi)
        else none
      match etaOpt with
      | none => none
      | some etaI => some (evalBoundaryObjIv p bi.s bj.s bi.beta bj.beta dm sd r2 ell etaI)
  | _, _ => none

/-- Unified single-box leaf checker (`BoundaryBoxOracle`) covering `C_ij`, `D_cut`, `C_e2`, `C_leaf`:
1. Domain pruning (`δ < 0`, `enforceLo` `|β_i - β_j| > δ`, `δ > β_i + cutMult α + β_j`,
   chord-length clip `r² > lMaxSq` and Law-of-Cosines clip `2 s_i s_j cos δ < s_i² + s_j² - lMaxSq`).
2. Natural interval upper bound.
3. Smooth 3D MVT centered-form upper bound when `r² > 0` and a smooth `η_i` branch holds. -/
def boundaryLeafCheck (p : BoundaryIv) (boundRaw : Int) (b : Box3) : Bool :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo then true
  else if b.z.hi < 0 then true
  else if !(0 ≤ b.x.lo && b.x.hi ≤ piLo && 0 ≤ b.y.lo && b.y.hi ≤ piLo) then false
  else
    match evalSBetaIv p b.x, evalSBetaIv p b.y with
    | none, _ | _, none => false
    | some bi, some bj =>
      let cutTerm := (p.cutMult : Int) * p.alpha.hi
      if p.enforceLo && (b.z.hi < bi.beta.lo - bj.beta.hi || b.z.hi < bj.beta.lo - bi.beta.hi) then
        true
      else if bi.beta.hi + cutTerm + bj.beta.hi < b.z.lo then
        true
      else
        let sd := FixedIv.sin b.z
        let cd := FixedIv.cos b.z
        let sd2 := FixedIv.sin (FixedIv.divPosInt b.z 2)
        let sd2sq := FixedIv.sq sd2
        let ds := FixedIv.sub bi.s bj.s
        let r2 := FixedIv.add (FixedIv.sq ds)
          (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul bi.s bj.s) sd2sq))
        let cosLhs := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul bi.s bj.s) cd)
        let cosRhs := FixedIv.sub (FixedIv.add (FixedIv.sq bi.s) (FixedIv.sq bj.s)) p.lMaxSq
        if p.lMaxSq.hi < r2.lo || cosLhs.hi < cosRhs.lo then
          true
        else
          let r2cl := FixedIv.clamp r2 0 p.lMaxSq.hi
          match FixedIv.sqrt (FixedIv.divPosInt r2cl 4) with
          | none => false
          | some ell =>
            let dxi := FixedIv.add ds (FixedIv.scaleInt 2 (FixedIv.mul bj.s sd2sq))
            let dxj := FixedIv.add (FixedIv.neg ds) (FixedIv.scaleInt 2 (FixedIv.mul bi.s sd2sq))
            let dyi := FixedIv.mul bj.s sd
            let dyj := FixedIv.mul bi.s sd
            let (branch, etaI) := evalEtaBranchIv b.z dxi dxj dyi dyj r2
            let nat := evalBoundaryObjIv p bi.s bj.s bi.beta bj.beta b.z sd r2cl ell etaI
            if nat.hi ≤ boundRaw then true
            else if branch != 0 && 0 ≤ b.z.lo && b.z.hi ≤ piLo then
              match FixedIv.sqrt r2 with
              | none => false
              | some rIv =>
                match evalGrad3Iv p bi bj sd cd dxi dxj dyi dyj r2 rIv,
                      evalBoundaryMidIv p branch b with
                | some (gxi, gxj, gd), some vm =>
                  mvtUpper3 vm gxi gxj gd b ≤ boundRaw
                | _, _ => false
            else false

/-- Canonical root box covering `[0, arccos(1/Q)]² × [0, min(π, (2 + cutMult) α_0)]`. -/
def boundaryRootBox (p : BoundaryIv) : Box3 :=
  let dCap := min piHi ((2 + (p.cutMult : Int)) * p.alpha.hi)
  ⟨⟨0, p.dMax.hi⟩, ⟨0, p.dMax.hi⟩, ⟨0, dCap⟩⟩

/-- Certify a `BoundarySpec` upper bound via an explicit 3D `BoxTree 3` certificate. -/
def checkBoundaryTree (sp : BoundarySpec) (boundRaw : Int) (t : BoxTree 3) : Bool :=
  match sp.toIv with
  | none => false
  | some p => checkTree3 (boundaryLeafCheck p boundRaw) t (boundaryRootBox p)

/-- Self-contained fuel-bounded adaptive 3D certification of a `BoundarySpec`. -/
def autoCheckBoundary (sp : BoundarySpec) (boundRaw : Int) (depth : Nat) : Bool :=
  match sp.toIv with
  | none => false
  | some p => autoCheck3 (boundaryLeafCheck p boundRaw) depth (boundaryRootBox p)

/-! ### Exact Real Geometry, Smooth Parametrization, and Soundness Proofs -/

noncomputable section

/-- Smooth radial coordinate `s(x) = √(Q² + 1 - 2 Q cos x)`. -/
def sOfX (Q x : ℝ) : ℝ := Real.sqrt (Q ^ 2 + 1 - 2 * Q * Real.cos x)

/-- Smooth footprint half-angle `β(x) = arctan(sin x / (Q - cos x))`. -/
def betaOfX (Q x : ℝ) : ℝ := Real.arctan (Real.sin x / (Q - Real.cos x))

/-- Maximum footprint half-angle `α_0(Q) = arcsin(1 / Q)`. -/
def alphaMax (Q : ℝ) : ℝ := Real.arcsin (1 / Q)

/-- Upper endpoint of the smooth `x`-domain `D_max(Q) = arccos(1 / Q)`. -/
def xMax (Q : ℝ) : ℝ := Real.arccos (1 / Q)

/-- Footprint half-angle as a function of normalized radius `s`. -/
def betaOfS (Q s : ℝ) : ℝ := Real.arccos ((s ^ 2 + Q ^ 2 - 1) / (2 * Q * s))

/-- Squared normalized chord length `r² = (s_i - s_j)² + 4 s_i s_j sin²(δ / 2)`. -/
def chordSq (si sj d : ℝ) : ℝ :=
  (si - sj) ^ 2 + 4 * si * sj * (Real.sin (d / 2)) ^ 2

/-- Normalized half-chord length `ℓ = √(r² / 4)`. -/
def halfChord (si sj d : ℝ) : ℝ := Real.sqrt (chordSq si sj d / 4)

def dxI (si sj d : ℝ) : ℝ := (si - sj) + 2 * sj * (Real.sin (d / 2)) ^ 2
def dxJ (si sj d : ℝ) : ℝ := (sj - si) + 2 * si * (Real.sin (d / 2)) ^ 2
def dyI (sj d : ℝ) : ℝ := sj * Real.sin d
def dyJ (si d : ℝ) : ℝ := si * Real.sin d

/-- Canonical geometric base angle `η_i = arccos(dx_i / r)` for `r > 0`. -/
def geomEtaI (si sj d : ℝ) : ℝ :=
  Real.arccos (dxI si sj d / Real.sqrt (chordSq si sj d))

/-- Unified real boundary objective `F(s_i, s_j, δ, η_i)`. -/
def boundaryObj (sp : BoundarySpec) (si sj bi bj d etaI : ℝ) : ℝ :=
  let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  let etaJ := Real.pi - d - etaI
  let area := si * sj * Real.sin d / 2
  let ang := (sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * etaJ
  let edge := (sp.lx : ℝ) * (chordSq si sj d / 4) + (sp.le : ℝ) * halfChord si sj d
  let phiI := (sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2
  let phiJ := (sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2
  let psiI := (sp.wi : ℝ) * (bi - alphaMax Q)
  let psiJ := (sp.wj : ℝ) * (bj - alphaMax Q)
  ((ang - area - edge) + (phiI - phiJ)) + (psiI + psiJ)

/-- Unified feasible domain for all four boundary primitives (`C_ij`, `D_cut`, `C_e2`, `C_leaf`). -/
def BoundaryDomain (sp : BoundarySpec) (si sj d etaI : ℝ) : Prop :=
  let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  Q - 1 ≤ si ∧ si ≤ Real.sqrt (Q ^ 2 - 1) ∧
  Q - 1 ≤ sj ∧ sj ≤ Real.sqrt (Q ^ 2 - 1) ∧
  0 ≤ d ∧ d ≤ Real.pi ∧
  (sp.enforceLo = true → |betaOfS Q si - betaOfS Q sj| ≤ d) ∧
  d ≤ betaOfS Q si + (sp.cutMult : ℝ) * alphaMax Q + betaOfS Q sj ∧
  chordSq si sj d ≤ (sp.lMaxSq : ℝ) ∧
  0 ≤ etaI ∧ etaI ≤ Real.pi ∧
  (0 < chordSq si sj d → etaI = geomEtaI si sj d)

/-! #### Algebraic Identities for `sOfX`, `betaOfX`, and Star-Triangle Angles -/

theorem sOfX_sq_pos {Q x : ℝ} (hQ : 1 < Q) : 0 < Q ^ 2 + 1 - 2 * Q * Real.cos x := by
  have h1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have h2 : (Q - 1) ^ 2 ≤ Q ^ 2 + 1 - 2 * Q * Real.cos x := by nlinarith
  have h3 : 0 < (Q - 1) ^ 2 := sq_pos_of_pos (by linarith)
  linarith

theorem sOfX_sq {Q x : ℝ} (hQ : 1 < Q) :
    sOfX Q x ^ 2 = Q ^ 2 + 1 - 2 * Q * Real.cos x :=
  Real.sq_sqrt (sOfX_sq_pos hQ).le

theorem sOfX_pos {Q x : ℝ} (hQ : 1 < Q) : 0 < sOfX Q x :=
  Real.sqrt_pos.mpr (sOfX_sq_pos hQ)

theorem Q_sub_cos_pos {Q x : ℝ} (hQ : 1 < Q) : 0 < Q - Real.cos x := by
  linarith [Real.cos_le_one x]

theorem betaOfX_mem_Icc_pi {Q x : ℝ} (hQ : 1 < Q)
    (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi) :
    0 ≤ betaOfX Q x ∧ betaOfX Q x ≤ alphaMax Q := by
  have hQ0 : 0 < Q := by linarith
  have h1Q : 1 / Q ≤ 1 := (div_le_one hQ0).mpr hQ.le
  have h1Q0 : 0 < 1 / Q := div_pos one_pos hQ0
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hx1
  have hden_pos : 0 < Q - Real.cos x := Q_sub_cos_pos hQ
  have hlo : 0 ≤ betaOfX Q x := by
    unfold betaOfX
    have := Real.arctan_mono (div_nonneg hsin_nn hden_pos.le)
    simpa [Real.arctan_zero] using this
  have htan_le : Real.sin x / (Q - Real.cos x) ≤ Real.tan (alphaMax Q) := by
    unfold alphaMax
    have hcos_a : Real.cos (Real.arcsin (1 / Q)) = Real.sqrt (1 - (1 / Q) ^ 2) := Real.cos_arcsin _
    have hsin_a : Real.sin (Real.arcsin (1 / Q)) = 1 / Q := Real.sin_arcsin (by linarith) h1Q
    have hrad : 0 < 1 - (1 / Q) ^ 2 := by
      have : (1 / Q) ^ 2 < 1 := by
        rw [div_pow, one_pow, div_lt_one (sq_pos_of_pos hQ0)]; nlinarith
      linarith
    rw [Real.tan_eq_sin_div_cos, hsin_a, hcos_a, div_le_div_iff₀ hden_pos (Real.sqrt_pos.mpr hrad)]
    have hsq_le : (Real.sin x * Real.sqrt (1 - (1 / Q) ^ 2)) ^ 2 ≤ ((1 / Q) * (Q - Real.cos x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad.le, mul_pow]
      have hs2 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
      rw [hs2]
      have hdiff : ((1 / Q) ^ 2 * (Q - Real.cos x) ^ 2) - (1 - Real.cos x ^ 2) * (1 - (1 / Q) ^ 2) =
          (Real.cos x - 1 / Q) ^ 2 := by
        field_simp [hQ0.ne']; ring
      nlinarith [sq_nonneg (Real.cos x - 1 / Q)]
    have hlhs_nn : 0 ≤ Real.sin x * Real.sqrt (1 - (1 / Q) ^ 2) :=
      mul_nonneg hsin_nn (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ (1 / Q) * (Q - Real.cos x) := mul_nonneg h1Q0.le hden_pos.le
    nlinarith
  have halpha_lt : alphaMax Q < Real.pi / 2 := by
    unfold alphaMax
    exact Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hQ0).mpr hQ)
  have halpha_gt : -(Real.pi / 2) < alphaMax Q := by
    have : 0 ≤ alphaMax Q := by
      unfold alphaMax
      simpa [Real.arcsin_zero] using Real.arcsin_le_arcsin h1Q0.le
    linarith [Real.pi_pos]
  have hhi : betaOfX Q x ≤ alphaMax Q := by
    have h := Real.arctan_mono htan_le
    rwa [Real.arctan_tan halpha_gt halpha_lt] at h
  exact ⟨hlo, hhi⟩

theorem betaOfX_mem {Q x : ℝ} (hQ : 1 < Q)
    (hx0 : 0 ≤ x) (hx1 : x ≤ xMax Q) :
    0 ≤ betaOfX Q x ∧ betaOfX Q x ≤ alphaMax Q :=
  betaOfX_mem_Icc_pi hQ hx0 (hx1.trans (Real.arccos_le_pi _))

theorem cos_betaOfX {Q x : ℝ} (hQ : 1 < Q) :
    Real.cos (betaOfX Q x) = (Q - Real.cos x) / sOfX Q x := by
  unfold betaOfX
  rw [Real.cos_arctan]
  have hden : 0 < Q - Real.cos x := Q_sub_cos_pos hQ
  have hs : 0 < sOfX Q x := sOfX_pos hQ
  have hsq : 1 + (Real.sin x / (Q - Real.cos x)) ^ 2 =
      (sOfX Q x / (Q - Real.cos x)) ^ 2 := by
    rw [div_pow, div_pow, sOfX_sq hQ]
    have hsc := Real.sin_sq_add_cos_sq x
    field_simp [hden.ne']
    nlinarith
  rw [hsq, Real.sqrt_sq (div_nonneg hs.le hden.le)]
  field_simp [hs.ne', hden.ne']

theorem sin_betaOfX {Q x : ℝ} (hQ : 1 < Q) :
    Real.sin (betaOfX Q x) = Real.sin x / sOfX Q x := by
  unfold betaOfX
  rw [Real.sin_arctan]
  have hden : 0 < Q - Real.cos x := Q_sub_cos_pos hQ
  have hs : 0 < sOfX Q x := sOfX_pos hQ
  have hsq : 1 + (Real.sin x / (Q - Real.cos x)) ^ 2 =
      (sOfX Q x / (Q - Real.cos x)) ^ 2 := by
    rw [div_pow, div_pow, sOfX_sq hQ]
    have hsc := Real.sin_sq_add_cos_sq x
    field_simp [hden.ne']
    nlinarith
  rw [hsq, Real.sqrt_sq (div_nonneg hs.le hden.le)]
  field_simp [hs.ne', hden.ne']

/-- Exact equivalence between `betaOfX Q x` and the geometric footprint half-angle
`betaOfS Q (sOfX Q x) = arccos((s² + Q² - 1) / (2 Q s))`. -/
theorem betaOfX_eq_betaOfS {Q x : ℝ} (hQ : 1 < Q) (hx0 : 0 ≤ x) (hx1 : x ≤ xMax Q) :
    betaOfX Q x = betaOfS Q (sOfX Q x) := by
  have hQ0 : 0 < Q := by linarith
  have hs : 0 < sOfX Q x := sOfX_pos hQ
  have hb := betaOfX_mem hQ hx0 hx1
  have halpha_le : alphaMax Q ≤ Real.pi :=
    (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])
  have hid : (sOfX Q x ^ 2 + Q ^ 2 - 1) / (2 * Q * sOfX Q x) = (Q - Real.cos x) / sOfX Q x := by
    rw [sOfX_sq hQ]
    field_simp [hQ0.ne', hs.ne']
    ring
  unfold betaOfS
  rw [hid, ← cos_betaOfX hQ, Real.arccos_cos hb.1 (hb.2.trans halpha_le)]

/-- Exact equivalence with the radial-footprint form `s = Q cos β - √(1 - Q² sin² β)`. -/
theorem sOfX_eq_radial_of_beta {Q x : ℝ} (hQ : 1 < Q) (hx0 : 0 ≤ x) (hx1 : x ≤ xMax Q) :
    sOfX Q x = Q * Real.cos (betaOfX Q x) - Real.sqrt (1 - Q ^ 2 * Real.sin (betaOfX Q x) ^ 2) := by
  have hs : 0 < sOfX Q x := sOfX_pos hQ
  have hQ0 : 0 < Q := by linarith
  have h1Q : 1 / Q ≤ 1 := (div_le_one hQ0).mpr hQ.le
  have h1Q_pos : 0 < 1 / Q := div_pos one_pos hQ0
  have hcos_ge : 1 / Q ≤ Real.cos x := by
    have h := Real.antitoneOn_cos ⟨hx0, hx1.trans (Real.arccos_le_pi _)⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hx1
    rwa [Real.cos_arccos (by linarith) h1Q] at h
  have hdiff_nn : 0 ≤ Q * Real.cos x - 1 := by
    have := (div_le_iff₀ hQ0).mp hcos_ge
    linarith
  have hrad_eq : 1 - Q ^ 2 * Real.sin (betaOfX Q x) ^ 2 = ((Q * Real.cos x - 1) / sOfX Q x) ^ 2 := by
    rw [sin_betaOfX hQ, div_pow, div_pow, sOfX_sq hQ]
    have hsc := Real.sin_sq_add_cos_sq x
    have hD : Q ^ 2 + 1 - 2 * Q * Real.cos x ≠ 0 := (sOfX_sq_pos (Q := Q) (x := x) hQ).ne'
    rw [sub_eq_iff_eq_add, ← mul_div_assoc, ← add_div, eq_div_iff hD]
    linear_combination -Q ^ 2 * hsc
  rw [hrad_eq, Real.sqrt_sq (div_nonneg hdiff_nn hs.le), cos_betaOfX hQ]
  have hs2 := sOfX_sq (Q := Q) (x := x) hQ
  field_simp [hs.ne']
  rw [hs2]
  ring

/-- Exact equivalence `x = arcsin(Q sin β(x)) - β(x)` on `[0, arccos(1/Q)]`. -/
theorem x_eq_arcsin_sub_beta {Q x : ℝ} (hQ : 1 < Q) (hx0 : 0 ≤ x) (hx1 : x ≤ xMax Q) :
    x = Real.arcsin (Q * Real.sin (betaOfX Q x)) - betaOfX Q x := by
  have hQ0 : 0 < Q := by linarith
  have hs : 0 < sOfX Q x := sOfX_pos hQ
  have hb := betaOfX_mem hQ hx0 hx1
  have hsum_le : x + betaOfX Q x ≤ Real.pi / 2 := by
    have hx_le : x ≤ Real.arccos (1 / Q) := hx1
    have hca : Real.arccos (1 / Q) + Real.arcsin (1 / Q) = Real.pi / 2 := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]; ring
    unfold alphaMax at hb
    linarith [hb.2]
  have hsin_sum : Real.sin (x + betaOfX Q x) = Q * Real.sin (betaOfX Q x) := by
    rw [Real.sin_add, cos_betaOfX hQ, sin_betaOfX hQ]
    field_simp [hs.ne']
    ring
  rw [← hsin_sum, Real.arcsin_sin (by linarith [Real.pi_pos, hb.1]) hsum_le]
  ring

/-- Surjectivity onto the full normalized radial band `[Q - 1, √(Q² - 1)]`:
every `s ∈ [Q - 1, √(Q² - 1)]` is realized by `x ∈ [0, arccos(1/Q)]`. -/
theorem exists_x_of_s {Q s : ℝ} (hQ : 1 < Q)
    (hs0 : Q - 1 ≤ s) (hs1 : s ≤ Real.sqrt (Q ^ 2 - 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) (xMax Q), sOfX Q x = s ∧ betaOfX Q x = betaOfS Q s := by
  have hQ0 : 0 < Q := by linarith
  have hs_pos : 0 < s := by linarith
  let c : ℝ := (Q ^ 2 + 1 - s ^ 2) / (2 * Q)
  have hs2_lo : (Q - 1) ^ 2 ≤ s ^ 2 := by nlinarith
  have hs2_hi : s ^ 2 ≤ Q ^ 2 - 1 := by
    have hrad : 0 ≤ Q ^ 2 - 1 := by nlinarith
    have h1 := mul_le_mul hs1 hs1 hs_pos.le (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hrad] at h1
    nlinarith
  have hc_ge : 1 / Q ≤ c := by
    dsimp [c]
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    nlinarith
  have hc_le : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one (by positivity)]
    nlinarith
  have hc_m1 : -1 ≤ c := by
    have : 0 < 1 / Q := div_pos one_pos hQ0
    linarith
  let x := Real.arccos c
  have hx0 : 0 ≤ x := Real.arccos_nonneg c
  have hx1 : x ≤ xMax Q := Real.arccos_le_arccos hc_ge
  have hcos_x : Real.cos x = c := Real.cos_arccos hc_m1 hc_le
  have hsx : sOfX Q x = s := by
    unfold sOfX
    rw [hcos_x]
    have hid : Q ^ 2 + 1 - 2 * Q * c = s ^ 2 := by
      dsimp [c]; field_simp [hQ0.ne']; ring
    rw [hid, Real.sqrt_sq hs_pos.le]
  refine ⟨x, ⟨hx0, hx1⟩, hsx, ?_⟩
  rw [betaOfX_eq_betaOfS hQ hx0 hx1, hsx]

theorem hasDerivAt_sOfX {Q x : ℝ} (hQ : 1 < Q) :
    HasDerivAt (sOfX Q) (Q * Real.sin x / sOfX Q x) x := by
  have hpos := sOfX_sq_pos (Q := Q) (x := x) hQ
  have hinner : HasDerivAt (fun t => Q ^ 2 + 1 - 2 * Q * Real.cos t) (2 * Q * Real.sin x) x := by
    have h := (hasDerivAt_const x (Q ^ 2 + 1)).sub ((Real.hasDerivAt_cos x).const_mul (2 * Q))
    convert h using 1
    ring
  have hsqrt : HasDerivAt (sOfX Q) _ x := hinner.sqrt hpos.ne'
  apply hsqrt.congr_deriv
  unfold sOfX
  have hs : Real.sqrt (Q ^ 2 + 1 - 2 * Q * Real.cos x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs]

theorem hasDerivAt_betaOfX {Q x : ℝ} (hQ : 1 < Q) :
    HasDerivAt (betaOfX Q) ((Q * Real.cos x - 1) / sOfX Q x ^ 2) x := by
  have hden : Q - Real.cos x ≠ 0 := (Q_sub_cos_pos hQ).ne'
  have hnum : HasDerivAt (fun t => Real.sin t / (Q - Real.cos t))
      ((Real.cos x * (Q - Real.cos x) - Real.sin x * Real.sin x) / (Q - Real.cos x) ^ 2) x := by
    have hsub : HasDerivAt (fun t => Q - Real.cos t) (Real.sin x) x := by
      have h := (hasDerivAt_const x Q).sub (Real.hasDerivAt_cos x)
      convert h using 1; ring
    exact (Real.hasDerivAt_sin x).div hsub hden
  have hat : HasDerivAt (betaOfX Q) _ x := hnum.arctan
  apply hat.congr_deriv
  rw [sOfX_sq hQ]
  have hsc := Real.sin_sq_add_cos_sq x
  have hsq_pos := sOfX_sq_pos (Q := Q) (x := x) hQ
  have h1 : 1 + (Real.sin x / (Q - Real.cos x)) ^ 2 =
      (Q ^ 2 + 1 - 2 * Q * Real.cos x) / (Q - Real.cos x) ^ 2 := by
    field_simp [hden]
    linear_combination hsc
  rw [h1, one_div_div]
  have hnum_eq : Real.cos x * (Q - Real.cos x) - Real.sin x * Real.sin x = Q * Real.cos x - 1 := by
    linear_combination -hsc
  rw [hnum_eq]
  field_simp [hden, hsq_pos.ne']

/-! #### Star-Triangle Identities and Smooth `η_i` Branch Equivalences -/

theorem chordSq_eq_cos (si sj d : ℝ) :
    chordSq si sj d = si ^ 2 + sj ^ 2 - 2 * si * sj * Real.cos d := by
  unfold chordSq
  have h := Real.cos_two_mul (d / 2)
  rw [show 2 * (d / 2) = d by ring] at h
  have hsc := Real.sin_sq_add_cos_sq (d / 2)
  have hcos : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by linarith
  rw [hcos]; ring

theorem dxI_eq_cos (si sj d : ℝ) : dxI si sj d = si - sj * Real.cos d := by
  unfold dxI
  have h := Real.cos_two_mul (d / 2)
  rw [show 2 * (d / 2) = d by ring] at h
  have hsc := Real.sin_sq_add_cos_sq (d / 2)
  have hcos : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by linarith
  rw [hcos]; ring

theorem dxJ_eq_cos (si sj d : ℝ) : dxJ si sj d = sj - si * Real.cos d := by
  unfold dxJ
  have h := Real.cos_two_mul (d / 2)
  rw [show 2 * (d / 2) = d by ring] at h
  have hsc := Real.sin_sq_add_cos_sq (d / 2)
  have hcos : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by linarith
  rw [hcos]; ring

theorem dxI_sq_add_dyI_sq (si sj d : ℝ) :
    dxI si sj d ^ 2 + dyI sj d ^ 2 = chordSq si sj d := by
  rw [dxI_eq_cos, chordSq_eq_cos, dyI]
  have hsc := Real.sin_sq_add_cos_sq d
  nlinarith

theorem dxJ_sq_add_dyJ_sq (si sj d : ℝ) :
    dxJ si sj d ^ 2 + dyJ si d ^ 2 = chordSq si sj d := by
  rw [dxJ_eq_cos, chordSq_eq_cos, dyJ]
  have hsc := Real.sin_sq_add_cos_sq d
  nlinarith

theorem geomEtaI_eq_atan_branch1 {si sj d : ℝ}
    (hsj : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hdx : 0 < dxI si sj d) :
    geomEtaI si sj d = Real.arctan (dyI sj d / dxI si sj d) := by
  have hdy : 0 ≤ dyI sj d := mul_nonneg hsj (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)
  have hr2 : 0 < chordSq si sj d := by
    rw [← dxI_sq_add_dyI_sq]; positivity
  have hr : 0 < Real.sqrt (chordSq si sj d) := Real.sqrt_pos.mpr hr2
  have hat0 : 0 ≤ Real.arctan (dyI sj d / dxI si sj d) := by
    simpa [Real.arctan_zero] using Real.arctan_mono (div_nonneg hdy hdx.le)
  have hat_pi : Real.arctan (dyI sj d / dxI si sj d) ≤ Real.pi :=
    (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])
  have hcos : Real.cos (Real.arctan (dyI sj d / dxI si sj d)) =
      dxI si sj d / Real.sqrt (chordSq si sj d) := by
    rw [Real.cos_arctan]
    have hsq : 1 + (dyI sj d / dxI si sj d) ^ 2 =
        (Real.sqrt (chordSq si sj d) / dxI si sj d) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hr2.le, ← dxI_sq_add_dyI_sq]
      field_simp [hdx.ne']
    rw [hsq, Real.sqrt_sq (div_nonneg hr.le hdx.le)]
    field_simp [hr.ne', hdx.ne']
  unfold geomEtaI
  rw [← hcos, Real.arccos_cos hat0 hat_pi]

theorem geomEtaI_eq_atan_branch3 {si sj d : ℝ} (hdy : 0 < dyI sj d) :
    geomEtaI si sj d = Real.pi / 2 - Real.arctan (dxI si sj d / dyI sj d) := by
  have hr2 : 0 < chordSq si sj d := by
    rw [← dxI_sq_add_dyI_sq]; positivity
  have hr : 0 < Real.sqrt (chordSq si sj d) := Real.sqrt_pos.mpr hr2
  have ha_lo : 0 ≤ Real.pi / 2 - Real.arctan (dxI si sj d / dyI sj d) := by
    linarith [Real.arctan_lt_pi_div_two (dxI si sj d / dyI sj d)]
  have ha_hi : Real.pi / 2 - Real.arctan (dxI si sj d / dyI sj d) ≤ Real.pi := by
    linarith [Real.neg_pi_div_two_lt_arctan (dxI si sj d / dyI sj d)]
  have hcos : Real.cos (Real.pi / 2 - Real.arctan (dxI si sj d / dyI sj d)) =
      dxI si sj d / Real.sqrt (chordSq si sj d) := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
    have hsq : 1 + (dxI si sj d / dyI sj d) ^ 2 =
        (Real.sqrt (chordSq si sj d) / dyI sj d) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hr2.le, ← dxI_sq_add_dyI_sq]
      field_simp [hdy.ne']
      ring
    rw [hsq, Real.sqrt_sq (div_nonneg hr.le hdy.le)]
    field_simp [hr.ne', hdy.ne']
  unfold geomEtaI
  rw [← hcos, Real.arccos_cos ha_lo ha_hi]

theorem geomEtaI_eq_atan_branch2 {si sj d : ℝ}
    (hsi : 0 ≤ si) (hsj : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hdxj : 0 < dxJ si sj d) :
    geomEtaI si sj d = Real.pi - d - Real.arctan (dyJ si d / dxJ si sj d) := by
  have hdyj : 0 ≤ dyJ si d := mul_nonneg hsi (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)
  have hdyi : 0 ≤ dyI sj d := mul_nonneg hsj (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)
  have hr2 : 0 < chordSq si sj d := by
    rw [← dxJ_sq_add_dyJ_sq]; positivity
  have hr : 0 < Real.sqrt (chordSq si sj d) := Real.sqrt_pos.mpr hr2
  let α := Real.arctan (dyJ si d / dxJ si sj d)
  have hα0 : 0 ≤ α := by
    dsimp [α]; simpa [Real.arctan_zero] using Real.arctan_mono (div_nonneg hdyj hdxj.le)
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hsq : 1 + (dyJ si d / dxJ si sj d) ^ 2 =
      (Real.sqrt (chordSq si sj d) / dxJ si sj d) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hr2.le, ← dxJ_sq_add_dyJ_sq]
    field_simp [hdxj.ne']
  have hcosα : Real.cos α = dxJ si sj d / Real.sqrt (chordSq si sj d) := by
    dsimp [α]; rw [Real.cos_arctan, hsq, Real.sqrt_sq (div_nonneg hr.le hdxj.le)]
    field_simp [hr.ne', hdxj.ne']
  have hsinα : Real.sin α = dyJ si d / Real.sqrt (chordSq si sj d) := by
    dsimp [α]; rw [Real.sin_arctan, hsq, Real.sqrt_sq (div_nonneg hr.le hdxj.le)]
    field_simp [hr.ne', hdxj.ne']
  have hsin_sum : Real.sin (d + α) = dyI sj d / Real.sqrt (chordSq si sj d) := by
    rw [Real.sin_add, hcosα, hsinα, dxJ_eq_cos, dyJ, dyI]
    field_simp [hr.ne']
    ring
  have hda_le : d + α ≤ Real.pi := by
    by_contra hgt
    have hgt' : Real.pi < d + α := lt_of_not_ge hgt
    have hlt2 : d + α < 2 * Real.pi := by linarith
    have hs_neg : Real.sin (d + α) < 0 := by
      have h1 : Real.sin (d + α) = -Real.sin (d + α - Real.pi) := by
        have := Real.sin_add_pi (d + α - Real.pi)
        rw [show d + α - Real.pi + Real.pi = d + α by ring] at this
        linarith
      rw [h1]
      exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hs_nn : 0 ≤ Real.sin (d + α) := by
      rw [hsin_sum]; exact div_nonneg hdyi hr.le
    linarith
  have hcos_eq : Real.cos (Real.pi - d - α) = dxI si sj d / Real.sqrt (chordSq si sj d) := by
    rw [show Real.pi - d - α = Real.pi - (d + α) by ring, Real.cos_pi_sub, Real.cos_add,
      hcosα, hsinα, dxJ_eq_cos, dyJ, dxI_eq_cos]
    have hsc := Real.sin_sq_add_cos_sq d
    field_simp [hr.ne']
    nlinarith
  unfold geomEtaI
  rw [← hcos_eq, Real.arccos_cos (by linarith) (by linarith)]

/-! #### Smooth Branch Functions & Exact Partial Derivatives -/

/-- The `C¹` smooth branch formula for `η_i` corresponding to `branch ∈ {1, 2, 3}`:
equals `geomEtaI` on every point `(si, sj, d)` with `0 ≤ d ≤ π`, AND is `C¹` on
the entire open neighborhood where the denominator is positive (even at `d = 0` or `d = π`). -/
def smoothEtaI (branch : Nat) (si sj d : ℝ) : ℝ :=
  if branch = 1 then Real.arctan (dyI sj d / dxI si sj d)
  else if branch = 2 then Real.pi - d - Real.arctan (dyJ si d / dxJ si sj d)
  else Real.pi / 2 - Real.arctan (dxI si sj d / dyI sj d)

/-- Active smoothness condition for `branch ∈ {1, 2, 3}` at `(si, sj, d)`. -/
def SmoothBranchCond (branch : Nat) (si sj d : ℝ) : Prop :=
  (branch = 1 ∧ 0 < dxI si sj d) ∨
  (branch = 2 ∧ 0 < dxJ si sj d) ∨
  (branch = 3 ∧ 0 < dyI sj d)

theorem smoothBranchCond_chordSq_pos {branch : Nat} {si sj d : ℝ}
    (hcond : SmoothBranchCond branch si sj d) : 0 < chordSq si sj d := by
  rcases hcond with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
  · rw [← dxI_sq_add_dyI_sq]; positivity
  · rw [← dxJ_sq_add_dyJ_sq]; positivity
  · rw [← dxI_sq_add_dyI_sq]; positivity

theorem smoothEtaI_eq_geom {branch : Nat} {si sj d : ℝ}
    (hsi : 0 ≤ si) (hsj : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (hcond : SmoothBranchCond branch si sj d) :
    smoothEtaI branch si sj d = geomEtaI si sj d := by
  rcases hcond with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
  · simp only [smoothEtaI, ↓reduceIte]; exact (geomEtaI_eq_atan_branch1 hsj hd0 hd1 h1).symm
  · simp only [smoothEtaI, OfNat.ofNat_ne_one, ↓reduceIte]
    exact (geomEtaI_eq_atan_branch2 hsi hsj hd0 hd1 h2).symm
  · simp only [smoothEtaI, OfNat.ofNat_ne_one, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    exact (geomEtaI_eq_atan_branch3 h3).symm

theorem hasDerivAt_smoothEtaI_si {branch : Nat} {si sj d : ℝ}
    (hcond : SmoothBranchCond branch si sj d) :
    HasDerivAt (fun t => smoothEtaI branch t sj d) (-dyI sj d / chordSq si sj d) si := by
  have hr2_pos : 0 < chordSq si sj d := smoothBranchCond_chordSq_pos hcond
  rcases hcond with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
  · simp only [smoothEtaI, ↓reduceIte]
    have hdx_d : HasDerivAt (fun t => dxI t sj d) 1 si := by
      unfold dxI
      simpa using ((hasDerivAt_id si).sub_const sj).add_const (2 * sj * Real.sin (d / 2) ^ 2)
    have hq := ((hasDerivAt_const si (dyI sj d)).div hdx_d h1.ne').arctan
    apply hq.congr_deriv
    dsimp only [Pi.div_apply]
    have hr2 := dxI_sq_add_dyI_sq si sj d
    have hden : 1 + (dyI sj d / dxI si sj d) ^ 2 = chordSq si sj d / dxI si sj d ^ 2 := by
      field_simp [h1.ne']; linarith
    rw [hden]
    field_simp [h1.ne', hr2_pos.ne']
    ring
  · simp only [smoothEtaI, OfNat.ofNat_ne_one, ↓reduceIte]
    have hdy_d : HasDerivAt (fun t => dyJ t d) (Real.sin d) si := by
      unfold dyJ; simpa using (hasDerivAt_id si).mul_const (Real.sin d)
    have hdx_d : HasDerivAt (fun t => dxJ t sj d) (-Real.cos d) si := by
      have heq : (fun t => dxJ t sj d) = (fun t => sj - t * Real.cos d) :=
        funext fun t => dxJ_eq_cos t sj d
      rw [heq]
      have h : HasDerivAt (fun t => sj - t * Real.cos d) (0 - 1 * Real.cos d) si :=
        (hasDerivAt_const si sj).sub ((hasDerivAt_id si).mul_const (Real.cos d))
      exact h.congr_deriv (by ring)
    have hq := (hasDerivAt_const si (Real.pi - d)).sub ((hdy_d.div hdx_d h2.ne').arctan)
    apply hq.congr_deriv
    dsimp only [Pi.div_apply]
    have hr2 := dxJ_sq_add_dyJ_sq si sj d
    have hden : 1 + (dyJ si d / dxJ si sj d) ^ 2 = chordSq si sj d / dxJ si sj d ^ 2 := by
      field_simp [h2.ne']; linarith
    rw [hden]
    field_simp [h2.ne', hr2_pos.ne']
    rw [dxJ_eq_cos]
    dsimp only [dyJ, dyI]
    ring
  · simp only [smoothEtaI, OfNat.ofNat_ne_one, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    have hdx_d : HasDerivAt (fun t => dxI t sj d) 1 si := by
      unfold dxI
      simpa using ((hasDerivAt_id si).sub_const sj).add_const (2 * sj * Real.sin (d / 2) ^ 2)
    have hq := (hasDerivAt_const si (Real.pi / 2)).sub ((hdx_d.div_const (dyI sj d)).arctan)
    apply hq.congr_deriv
    have hr2 := dxI_sq_add_dyI_sq si sj d
    have hden : 1 + (dxI si sj d / dyI sj d) ^ 2 = chordSq si sj d / dyI sj d ^ 2 := by
      field_simp [h3.ne']; linarith
    rw [hden]
    field_simp [h3.ne', hr2_pos.ne']
    ring

theorem hasDerivAt_smoothEtaI_sj {branch : Nat} {si sj d : ℝ}
    (hcond : SmoothBranchCond branch si sj d) :
    HasDerivAt (fun t => smoothEtaI branch si t d) (dyJ si d / chordSq si sj d) sj := by
  have hr2_pos : 0 < chordSq si sj d := smoothBranchCond_chordSq_pos hcond
  rcases hcond with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
  · simp only [smoothEtaI, ↓reduceIte]
    have hdy_d : HasDerivAt (fun t => dyI t d) (Real.sin d) sj := by
      unfold dyI; simpa using (hasDerivAt_id sj).mul_const (Real.sin d)
    have hdx_d : HasDerivAt (fun t => dxI si t d) (-Real.cos d) sj := by
      have heq : (fun t => dxI si t d) = (fun t => si - t * Real.cos d) :=
        funext fun t => dxI_eq_cos si t d
      rw [heq]
      have h : HasDerivAt (fun t => si - t * Real.cos d) (0 - 1 * Real.cos d) sj :=
        (hasDerivAt_const sj si).sub ((hasDerivAt_id sj).mul_const (Real.cos d))
      exact h.congr_deriv (by ring)
    have hq := (hdy_d.div hdx_d h1.ne').arctan
    apply hq.congr_deriv
    dsimp only [Pi.div_apply]
    have hr2 := dxI_sq_add_dyI_sq si sj d
    have hden : 1 + (dyI sj d / dxI si sj d) ^ 2 = chordSq si sj d / dxI si sj d ^ 2 := by
      field_simp [h1.ne']; linarith
    rw [hden]
    field_simp [h1.ne', hr2_pos.ne']
    rw [dxI_eq_cos]
    dsimp only [dyI, dyJ]
    ring
  · simp only [smoothEtaI, OfNat.ofNat_ne_one, ↓reduceIte]
    have hdx_d : HasDerivAt (fun t => dxJ si t d) 1 sj := by
      unfold dxJ
      simpa using ((hasDerivAt_id sj).sub_const si).add_const (2 * si * Real.sin (d / 2) ^ 2)
    have hq := (hasDerivAt_const sj (Real.pi - d)).sub
      (((hasDerivAt_const sj (dyJ si d)).div hdx_d h2.ne').arctan)
    apply hq.congr_deriv
    dsimp only [Pi.div_apply]
    have hr2 := dxJ_sq_add_dyJ_sq si sj d
    have hden : 1 + (dyJ si d / dxJ si sj d) ^ 2 = chordSq si sj d / dxJ si sj d ^ 2 := by
      field_simp [h2.ne']; linarith
    rw [hden]
    field_simp [h2.ne', hr2_pos.ne']
    ring
  · simp only [smoothEtaI, OfNat.ofNat_ne_one, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    have hdy_d : HasDerivAt (fun t => dyI t d) (Real.sin d) sj := by
      unfold dyI; simpa using (hasDerivAt_id sj).mul_const (Real.sin d)
    have hdx_d : HasDerivAt (fun t => dxI si t d) (-Real.cos d) sj := by
      have heq : (fun t => dxI si t d) = (fun t => si - t * Real.cos d) :=
        funext fun t => dxI_eq_cos si t d
      rw [heq]
      have h : HasDerivAt (fun t => si - t * Real.cos d) (0 - 1 * Real.cos d) sj :=
        (hasDerivAt_const sj si).sub ((hasDerivAt_id sj).mul_const (Real.cos d))
      exact h.congr_deriv (by ring)
    have hq := (hasDerivAt_const sj (Real.pi / 2)).sub ((hdx_d.div hdy_d h3.ne').arctan)
    apply hq.congr_deriv
    dsimp only [Pi.div_apply]
    have hr2 := dxI_sq_add_dyI_sq si sj d
    have hden : 1 + (dxI si sj d / dyI sj d) ^ 2 = chordSq si sj d / dyI sj d ^ 2 := by
      field_simp [h3.ne']; linarith
    rw [hden]
    field_simp [h3.ne', hr2_pos.ne']
    rw [dxI_eq_cos]
    dsimp only [dyI, dyJ]
    ring

theorem hasDerivAt_smoothEtaI_d {branch : Nat} {si sj d : ℝ}
    (hcond : SmoothBranchCond branch si sj d) :
    HasDerivAt (fun t => smoothEtaI branch si sj t)
      (-(sj * dxJ si sj d) / chordSq si sj d) d := by
  have hr2_pos : 0 < chordSq si sj d := smoothBranchCond_chordSq_pos hcond
  have hdy_d : HasDerivAt (fun t => dyI sj t) (sj * Real.cos d) d := by
    unfold dyI; exact (Real.hasDerivAt_sin d).const_mul sj
  have hdx_d : HasDerivAt (fun t => dxI si sj t) (sj * Real.sin d) d := by
    have heq : (fun t => dxI si sj t) = (fun t => si - sj * Real.cos t) :=
      funext fun t => dxI_eq_cos si sj t
    rw [heq]
    have h : HasDerivAt (fun t => si - sj * Real.cos t) (0 - sj * (-Real.sin d)) d :=
      (hasDerivAt_const d si).sub ((Real.hasDerivAt_cos d).const_mul sj)
    exact h.congr_deriv (by ring)
  have hdyj_d : HasDerivAt (fun t => dyJ si t) (si * Real.cos d) d := by
    unfold dyJ; exact (Real.hasDerivAt_sin d).const_mul si
  have hdxj_d : HasDerivAt (fun t => dxJ si sj t) (si * Real.sin d) d := by
    have heq : (fun t => dxJ si sj t) = (fun t => sj - si * Real.cos t) :=
      funext fun t => dxJ_eq_cos si sj t
    rw [heq]
    have h : HasDerivAt (fun t => sj - si * Real.cos t) (0 - si * (-Real.sin d)) d :=
      (hasDerivAt_const d sj).sub ((Real.hasDerivAt_cos d).const_mul si)
    exact h.congr_deriv (by ring)
  rcases hcond with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
  · simp only [smoothEtaI, ↓reduceIte]
    have hq := (hdy_d.div hdx_d h1.ne').arctan
    apply hq.congr_deriv
    dsimp only [Pi.div_apply]
    have hr2 := dxI_sq_add_dyI_sq si sj d
    have hden : 1 + (dyI sj d / dxI si sj d) ^ 2 = chordSq si sj d / dxI si sj d ^ 2 := by
      field_simp [h1.ne']; linarith
    rw [hden]
    field_simp [h1.ne', hr2_pos.ne']
    rw [dxI_eq_cos, dxJ_eq_cos]
    dsimp only [dyI]
    linear_combination -sj ^ 2 * Real.sin_sq_add_cos_sq d
  · simp only [smoothEtaI, OfNat.ofNat_ne_one, ↓reduceIte]
    have hq := ((hasDerivAt_const d Real.pi).sub (hasDerivAt_id d)).sub
      ((hdyj_d.div hdxj_d h2.ne').arctan)
    apply hq.congr_deriv
    dsimp only [Pi.div_apply]
    have hr2 := dxJ_sq_add_dyJ_sq si sj d
    have hden : 1 + (dyJ si d / dxJ si sj d) ^ 2 = chordSq si sj d / dxJ si sj d ^ 2 := by
      field_simp [h2.ne']; linarith
    rw [hden]
    field_simp [h2.ne', hr2_pos.ne']
    have hcs := chordSq_eq_cos si sj d
    rw [dxJ_eq_cos]
    dsimp only [dyJ]
    linear_combination -hcs + si ^ 2 * Real.sin_sq_add_cos_sq d
  · simp only [smoothEtaI, OfNat.ofNat_ne_one, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    have hq := (hasDerivAt_const d (Real.pi / 2)).sub ((hdx_d.div hdy_d h3.ne').arctan)
    apply hq.congr_deriv
    dsimp only [Pi.div_apply]
    have hr2 := dxI_sq_add_dyI_sq si sj d
    have hden : 1 + (dxI si sj d / dyI sj d) ^ 2 = chordSq si sj d / dyI sj d ^ 2 := by
      field_simp [h3.ne']; linarith
    rw [hden]
    field_simp [h3.ne', hr2_pos.ne']
    rw [dxI_eq_cos, dxJ_eq_cos]
    dsimp only [dyI]
    linear_combination -sj ^ 2 * Real.sin_sq_add_cos_sq d

/-- Smooth 3D objective function on `(x_i, x_j, δ)` using `smoothEtaI branch`. -/
def smoothBoundaryObj (sp : BoundarySpec) (branch : Nat) (xi xj d : ℝ) : ℝ :=
  let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  let si := sOfX Q xi
  let sj := sOfX Q xj
  boundaryObj sp si sj (betaOfX Q xi) (betaOfX Q xj) d (smoothEtaI branch si sj d)

/-- Exact partial derivative formula `∂/∂s_i` of `boundaryObj` at `(si, sj, d)`. -/
def dBoundaryDsi (sp : BoundarySpec) (si sj d : ℝ) : ℝ :=
  let r2 := chordSq si sj d
  let r := Real.sqrt r2
  let dxi := dxI si sj d
  let dyi := dyI sj d
  let dp : ℝ := (sp.pj : ℝ) - (sp.pi : ℝ)
  (((-(sj * Real.sin d / 2) + (sp.p1i : ℝ)) + (2 * (sp.p2i : ℝ)) * si) +
      dp * ((-dyi) * r2⁻¹)) -
    ((sp.lx : ℝ) * dxi + (sp.le : ℝ) * (dxi * r⁻¹)) / 2

/-- Exact partial derivative formula `∂/∂s_j` of `boundaryObj` at `(si, sj, d)`. -/
def dBoundaryDsj (sp : BoundarySpec) (si sj d : ℝ) : ℝ :=
  let r2 := chordSq si sj d
  let r := Real.sqrt r2
  let dxj := dxJ si sj d
  let dyj := dyJ si d
  let dp : ℝ := (sp.pj : ℝ) - (sp.pi : ℝ)
  (((-(si * Real.sin d / 2) - (sp.p1j : ℝ)) - (2 * (sp.p2j : ℝ)) * sj) +
      dp * (dyj * r2⁻¹)) -
    ((sp.lx : ℝ) * dxj + (sp.le : ℝ) * (dxj * r⁻¹)) / 2

/-- Exact partial derivative formula `∂/∂δ` of `boundaryObj` at `(si, sj, d)`. -/
def dBoundaryDd (sp : BoundarySpec) (si sj d : ℝ) : ℝ :=
  let r2 := chordSq si sj d
  let r := Real.sqrt r2
  let dxj := dxJ si sj d
  let dp : ℝ := (sp.pj : ℝ) - (sp.pi : ℝ)
  (((((sp.L : ℝ) + (sp.pj : ℝ)) - si * sj * Real.cos d / 2) +
      dp * (-(sj * dxj) * r2⁻¹)) -
    (((sp.lx : ℝ) + (sp.le : ℝ) * r⁻¹) / 2) * (si * sj * Real.sin d))

/-- Exact partial derivative `∂/∂x_i` of `smoothBoundaryObj`. -/
def dSmoothBoundaryDxi (sp : BoundarySpec) (xi xj d : ℝ) : ℝ :=
  let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  let si := sOfX Q xi
  let sj := sOfX Q xj
  dBoundaryDsi sp si sj d * (Q * Real.sin xi / si) +
    (sp.wi : ℝ) * ((Q * Real.cos xi - 1) / si ^ 2)

/-- Exact partial derivative `∂/∂x_j` of `smoothBoundaryObj`. -/
def dSmoothBoundaryDxj (sp : BoundarySpec) (xi xj d : ℝ) : ℝ :=
  let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  let si := sOfX Q xi
  let sj := sOfX Q xj
  dBoundaryDsj sp si sj d * (Q * Real.sin xj / sj) +
    (sp.wj : ℝ) * ((Q * Real.cos xj - 1) / sj ^ 2)

theorem hasDerivAt_chordSq_si (si sj d : ℝ) :
    HasDerivAt (fun t => chordSq t sj d) (2 * dxI si sj d) si := by
  have heq : (fun t => chordSq t sj d) = (fun t => t ^ 2 + sj ^ 2 - 2 * t * sj * Real.cos d) :=
    funext fun t => chordSq_eq_cos t sj d
  rw [heq, dxI_eq_cos]
  have h1 : HasDerivAt (fun t => t ^ 2 + sj ^ 2) (2 * si) si := by
    simpa using ((hasDerivAt_pow 2 si).add_const (sj ^ 2))
  have h2 : HasDerivAt (fun t => 2 * t * sj * Real.cos d) (2 * sj * Real.cos d) si := by
    have heq2 : (fun t => 2 * t * sj * Real.cos d) = (fun t => (2 * sj * Real.cos d) * t) := by
      funext t; ring
    rw [heq2]
    simpa using (hasDerivAt_id si).const_mul (2 * sj * Real.cos d)
  convert h1.sub h2 using 1; ring

theorem hasDerivAt_chordSq_sj (si sj d : ℝ) :
    HasDerivAt (fun t => chordSq si t d) (2 * dxJ si sj d) sj := by
  have heq : (fun t => chordSq si t d) = (fun t => si ^ 2 + t ^ 2 - 2 * si * t * Real.cos d) :=
    funext fun t => chordSq_eq_cos si t d
  rw [heq, dxJ_eq_cos]
  have h1 : HasDerivAt (fun t => si ^ 2 + t ^ 2) (2 * sj) sj := by
    have h := (hasDerivAt_const sj (si ^ 2)).add (hasDerivAt_pow 2 sj)
    convert h using 1; ring
  have h2 : HasDerivAt (fun t => 2 * si * t * Real.cos d) (2 * si * Real.cos d) sj := by
    have heq2 : (fun t => 2 * si * t * Real.cos d) = (fun t => (2 * si * Real.cos d) * t) := by
      funext t; ring
    rw [heq2]
    simpa using (hasDerivAt_id sj).const_mul (2 * si * Real.cos d)
  convert h1.sub h2 using 1; ring

theorem hasDerivAt_chordSq_d (si sj d : ℝ) :
    HasDerivAt (fun t => chordSq si sj t) (2 * si * sj * Real.sin d) d := by
  have heq : (fun t => chordSq si sj t) = (fun t => si ^ 2 + sj ^ 2 - 2 * si * sj * Real.cos t) :=
    funext fun t => chordSq_eq_cos si sj t
  rw [heq]
  have h := (hasDerivAt_const d (si ^ 2 + sj ^ 2)).sub
    ((Real.hasDerivAt_cos d).const_mul (2 * si * sj))
  convert h using 1; ring

private theorem hasDerivAt_halfChord_si {si sj d : ℝ} (hr2 : 0 < chordSq si sj d) :
    HasDerivAt (fun t => halfChord t sj d) (dxI si sj d / (2 * Real.sqrt (chordSq si sj d))) si := by
  unfold halfChord
  have hdiv : HasDerivAt (fun t => chordSq t sj d / 4) (dxI si sj d / 2) si := by
    convert (hasDerivAt_chordSq_si si sj d).div_const 4 using 1; ring
  have hsq := hdiv.sqrt (by positivity : chordSq si sj d / 4 ≠ 0)
  convert hsq using 1
  rw [Real.sqrt_div hr2.le, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hr : Real.sqrt (chordSq si sj d) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  field_simp [hr]

private theorem hasDerivAt_halfChord_sj {si sj d : ℝ} (hr2 : 0 < chordSq si sj d) :
    HasDerivAt (fun t => halfChord si t d) (dxJ si sj d / (2 * Real.sqrt (chordSq si sj d))) sj := by
  unfold halfChord
  have hdiv : HasDerivAt (fun t => chordSq si t d / 4) (dxJ si sj d / 2) sj := by
    convert (hasDerivAt_chordSq_sj si sj d).div_const 4 using 1; ring
  have hsq := hdiv.sqrt (by positivity : chordSq si sj d / 4 ≠ 0)
  convert hsq using 1
  rw [Real.sqrt_div hr2.le, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hr : Real.sqrt (chordSq si sj d) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  field_simp [hr]

private theorem hasDerivAt_halfChord_d {si sj d : ℝ} (hr2 : 0 < chordSq si sj d) :
    HasDerivAt (fun t => halfChord si sj t)
      (si * sj * Real.sin d / (2 * Real.sqrt (chordSq si sj d))) d := by
  unfold halfChord
  have hdiv : HasDerivAt (fun t => chordSq si sj t / 4) (si * sj * Real.sin d / 2) d := by
    convert (hasDerivAt_chordSq_d si sj d).div_const 4 using 1; ring
  have hsq := hdiv.sqrt (by positivity : chordSq si sj d / 4 ≠ 0)
  convert hsq using 1
  rw [Real.sqrt_div hr2.le, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hr : Real.sqrt (chordSq si sj d) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  field_simp [hr]

theorem hasDerivAt_smoothBoundaryObj_xi {sp : BoundarySpec} {branch : Nat} {xi xj d : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ))
    (hcond : SmoothBranchCond branch (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) :
    HasDerivAt (fun t => smoothBoundaryObj sp branch t xj d)
      (dSmoothBoundaryDxi sp xi xj d) xi := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi
  set sj := sOfX Q xj
  have hr2 : 0 < chordSq si sj d := smoothBranchCond_chordSq_pos hcond
  have hs_d := hasDerivAt_sOfX (Q := Q) (x := xi) hQ
  have hb_d := hasDerivAt_betaOfX (Q := Q) (x := xi) hQ
  have heta_s := hasDerivAt_smoothEtaI_si hcond
  have heta_d := heta_s.comp xi hs_d
  have hr2_d := (hasDerivAt_chordSq_si si sj d).comp xi hs_d
  have hhc_d := (hasDerivAt_halfChord_si hr2).comp xi hs_d
  -- Assemble all pieces of `smoothBoundaryObj` as a function of `t`
  have hang : HasDerivAt
      (fun t => (sp.L : ℝ) * d - (sp.pi : ℝ) * smoothEtaI branch (sOfX Q t) sj d -
        (sp.pj : ℝ) * (Real.pi - d - smoothEtaI branch (sOfX Q t) sj d))
      (((sp.pj : ℝ) - (sp.pi : ℝ)) * (-dyI sj d / chordSq si sj d * (Q * Real.sin xi / si))) xi := by
    have h1 := (hasDerivAt_const xi ((sp.L : ℝ) * d)).sub (heta_d.const_mul (sp.pi : ℝ))
    have h2 := ((hasDerivAt_const xi (Real.pi - d)).sub heta_d).const_mul (sp.pj : ℝ)
    apply (h1.sub h2).congr_deriv; ring
  have harea : HasDerivAt
      (fun t => sOfX Q t * sj * Real.sin d / 2)
      ((sj * Real.sin d / 2) * (Q * Real.sin xi / si)) xi := by
    have h := ((hs_d.mul_const sj).mul_const (Real.sin d)).div_const 2
    apply h.congr_deriv; ring
  have hedge : HasDerivAt
      (fun t => (sp.lx : ℝ) * (chordSq (sOfX Q t) sj d / 4) +
        (sp.le : ℝ) * halfChord (sOfX Q t) sj d)
      (((sp.lx : ℝ) * (2 * dxI si sj d / 4) +
        (sp.le : ℝ) * (dxI si sj d / (2 * Real.sqrt (chordSq si sj d)))) *
        (Q * Real.sin xi / si)) xi := by
    have h1 := (hr2_d.div_const 4).const_mul (sp.lx : ℝ)
    have h2 := hhc_d.const_mul (sp.le : ℝ)
    apply (h1.add h2).congr_deriv; ring
  have hphi : HasDerivAt
      (fun t => ((sp.p1i : ℝ) * sOfX Q t + (sp.p2i : ℝ) * sOfX Q t ^ 2) -
        ((sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2))
      (((sp.p1i : ℝ) + 2 * (sp.p2i : ℝ) * si) * (Q * Real.sin xi / si)) xi := by
    have h1 := (hs_d.const_mul (sp.p1i : ℝ)).add (((hs_d.pow 2).const_mul (sp.p2i : ℝ)))
    have h2 := h1.sub_const ((sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2)
    apply h2.congr_deriv; ring
  have hpsi : HasDerivAt
      (fun t => (sp.wi : ℝ) * (betaOfX Q t - alphaMax Q) +
        (sp.wj : ℝ) * (betaOfX Q xj - alphaMax Q))
      ((sp.wi : ℝ) * ((Q * Real.cos xi - 1) / si ^ 2)) xi := by
    have h := ((hb_d.sub_const (alphaMax Q)).const_mul (sp.wi : ℝ)).add_const
      ((sp.wj : ℝ) * (betaOfX Q xj - alphaMax Q))
    exact h
  have htot := (((hang.sub harea).sub hedge).add hphi).add hpsi
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · dsimp only [smoothBoundaryObj, boundaryObj, Pi.add_apply, Pi.sub_apply]
  · unfold dSmoothBoundaryDxi dBoundaryDsi
    have hr2_ne : chordSq si sj d ≠ 0 := hr2.ne'
    have hr_ne : Real.sqrt (chordSq si sj d) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
    have hsi_ne : si ≠ 0 := (sOfX_pos hQ).ne'
    dsimp only [si, sj, Q] at hr2_ne hr_ne hsi_ne ⊢
    field_simp [hr2_ne, hr_ne, hsi_ne]
    ring

theorem hasDerivAt_smoothBoundaryObj_xj {sp : BoundarySpec} {branch : Nat} {xi xj d : ℝ}
    (hQ : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ))
    (hcond : SmoothBranchCond branch (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) :
    HasDerivAt (fun t => smoothBoundaryObj sp branch xi t d)
      (dSmoothBoundaryDxj sp xi xj d) xj := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi
  set sj := sOfX Q xj
  have hr2 : 0 < chordSq si sj d := smoothBranchCond_chordSq_pos hcond
  have hs_d := hasDerivAt_sOfX (Q := Q) (x := xj) hQ
  have hb_d := hasDerivAt_betaOfX (Q := Q) (x := xj) hQ
  have heta_s := hasDerivAt_smoothEtaI_sj hcond
  have heta_d := heta_s.comp xj hs_d
  have hr2_d := (hasDerivAt_chordSq_sj si sj d).comp xj hs_d
  have hhc_d := (hasDerivAt_halfChord_sj hr2).comp xj hs_d
  have hang : HasDerivAt
      (fun t => (sp.L : ℝ) * d - (sp.pi : ℝ) * smoothEtaI branch si (sOfX Q t) d -
        (sp.pj : ℝ) * (Real.pi - d - smoothEtaI branch si (sOfX Q t) d))
      (((sp.pj : ℝ) - (sp.pi : ℝ)) * (dyJ si d / chordSq si sj d * (Q * Real.sin xj / sj))) xj := by
    have h1 := (hasDerivAt_const xj ((sp.L : ℝ) * d)).sub (heta_d.const_mul (sp.pi : ℝ))
    have h2 := ((hasDerivAt_const xj (Real.pi - d)).sub heta_d).const_mul (sp.pj : ℝ)
    apply (h1.sub h2).congr_deriv; ring
  have harea : HasDerivAt
      (fun t => si * sOfX Q t * Real.sin d / 2)
      ((si * Real.sin d / 2) * (Q * Real.sin xj / sj)) xj := by
    have h := ((hs_d.const_mul si).mul_const (Real.sin d)).div_const 2
    apply h.congr_deriv; ring
  have hedge : HasDerivAt
      (fun t => (sp.lx : ℝ) * (chordSq si (sOfX Q t) d / 4) +
        (sp.le : ℝ) * halfChord si (sOfX Q t) d)
      (((sp.lx : ℝ) * (2 * dxJ si sj d / 4) +
        (sp.le : ℝ) * (dxJ si sj d / (2 * Real.sqrt (chordSq si sj d)))) *
        (Q * Real.sin xj / sj)) xj := by
    have h1 := (hr2_d.div_const 4).const_mul (sp.lx : ℝ)
    have h2 := hhc_d.const_mul (sp.le : ℝ)
    apply (h1.add h2).congr_deriv; ring
  have hphi : HasDerivAt
      (fun t => ((sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2) -
        ((sp.p1j : ℝ) * sOfX Q t + (sp.p2j : ℝ) * sOfX Q t ^ 2))
      (-(((sp.p1j : ℝ) + 2 * (sp.p2j : ℝ) * sj) * (Q * Real.sin xj / sj))) xj := by
    have h1 := (hs_d.const_mul (sp.p1j : ℝ)).add (((hs_d.pow 2).const_mul (sp.p2j : ℝ)))
    have h2 := (hasDerivAt_const xj ((sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2)).sub h1
    apply h2.congr_deriv; ring
  have hpsi : HasDerivAt
      (fun t => (sp.wi : ℝ) * (betaOfX Q xi - alphaMax Q) +
        (sp.wj : ℝ) * (betaOfX Q t - alphaMax Q))
      ((sp.wj : ℝ) * ((Q * Real.cos xj - 1) / sj ^ 2)) xj := by
    have h := (hasDerivAt_const xj ((sp.wi : ℝ) * (betaOfX Q xi - alphaMax Q))).add
      ((hb_d.sub_const (alphaMax Q)).const_mul (sp.wj : ℝ))
    apply h.congr_deriv; ring
  have htot := (((hang.sub harea).sub hedge).add hphi).add hpsi
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · dsimp only [smoothBoundaryObj, boundaryObj, Pi.add_apply, Pi.sub_apply]
  · unfold dSmoothBoundaryDxj dBoundaryDsj
    have hr2_ne : chordSq si sj d ≠ 0 := hr2.ne'
    have hr_ne : Real.sqrt (chordSq si sj d) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
    have hsj_ne : sj ≠ 0 := (sOfX_pos hQ).ne'
    dsimp only [si, sj, Q] at hr2_ne hr_ne hsj_ne ⊢
    field_simp [hr2_ne, hr_ne, hsj_ne]
    ring

theorem hasDerivAt_smoothBoundaryObj_d {sp : BoundarySpec} {branch : Nat} {xi xj d : ℝ}
    (hcond : SmoothBranchCond branch (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) :
    HasDerivAt (fun t => smoothBoundaryObj sp branch xi xj t)
      (dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
        (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) d := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi
  set sj := sOfX Q xj
  have hr2 : 0 < chordSq si sj d := smoothBranchCond_chordSq_pos hcond
  have heta_d := hasDerivAt_smoothEtaI_d hcond
  have hr2_d := hasDerivAt_chordSq_d si sj d
  have hhc_d := hasDerivAt_halfChord_d hr2
  have hang : HasDerivAt
      (fun t => (sp.L : ℝ) * t - (sp.pi : ℝ) * smoothEtaI branch si sj t -
        (sp.pj : ℝ) * (Real.pi - t - smoothEtaI branch si sj t))
      (((sp.L : ℝ) + (sp.pj : ℝ)) +
        ((sp.pj : ℝ) - (sp.pi : ℝ)) * (-(sj * dxJ si sj d) / chordSq si sj d)) d := by
    have h1 := ((hasDerivAt_id d).const_mul (sp.L : ℝ)).sub (heta_d.const_mul (sp.pi : ℝ))
    have h2 := (((hasDerivAt_const d Real.pi).sub (hasDerivAt_id d)).sub heta_d).const_mul (sp.pj : ℝ)
    apply (h1.sub h2).congr_deriv; ring
  have harea : HasDerivAt
      (fun t => si * sj * Real.sin t / 2)
      (si * sj * Real.cos d / 2) d := by
    have h := ((Real.hasDerivAt_sin d).const_mul (si * sj)).div_const 2
    apply h.congr_deriv; ring
  have hedge : HasDerivAt
      (fun t => (sp.lx : ℝ) * (chordSq si sj t / 4) + (sp.le : ℝ) * halfChord si sj t)
      ((sp.lx : ℝ) * (2 * si * sj * Real.sin d / 4) +
        (sp.le : ℝ) * (si * sj * Real.sin d / (2 * Real.sqrt (chordSq si sj d)))) d := by
    have h1 := (hr2_d.div_const 4).const_mul (sp.lx : ℝ)
    have h2 := hhc_d.const_mul (sp.le : ℝ)
    exact h1.add h2
  have hconst1 : HasDerivAt
      (fun _ => ((sp.p1i : ℝ) * si + (sp.p2i : ℝ) * si ^ 2) -
        ((sp.p1j : ℝ) * sj + (sp.p2j : ℝ) * sj ^ 2)) 0 d := hasDerivAt_const d _
  have hconst2 : HasDerivAt
      (fun _ => (sp.wi : ℝ) * (betaOfX Q xi - alphaMax Q) +
        (sp.wj : ℝ) * (betaOfX Q xj - alphaMax Q)) 0 d := hasDerivAt_const d _
  have htot := (((hang.sub harea).sub hedge).add hconst1).add hconst2
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · dsimp only [smoothBoundaryObj, boundaryObj, Pi.add_apply, Pi.sub_apply]
  · unfold dBoundaryDd
    have hr2_ne : chordSq si sj d ≠ 0 := hr2.ne'
    have hr_ne : Real.sqrt (chordSq si sj d) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
    field_simp [hr2_ne, hr_ne]
    ring

/-! #### Interval Soundness Lemmas and Master Certification Theorems -/

/-- Validated relation between a `BoundarySpec` and its precomputed `BoundaryIv`. -/
structure ValidBoundaryIv (sp : BoundarySpec) (p : BoundaryIv) : Prop where
  qDen_pos : (0 : ℝ) < (sp.qDen : ℝ)
  q_gt_one : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ)
  Q : p.Q.Contains ((sp.qNum : ℝ) / (sp.qDen : ℝ))
  Q2p1 : p.Q2p1.Contains (((sp.qNum : ℝ) / (sp.qDen : ℝ)) ^ 2 + 1)
  twoQ : p.twoQ.Contains (2 * ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
  alpha : p.alpha.Contains (alphaMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
  dMax : p.dMax.Contains (xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
  dMax_le : p.dMax.hi ≤ piLo
  L : p.L.Contains (sp.L : ℝ)
  pi : p.pi.Contains (sp.pi : ℝ)
  pj : p.pj.Contains (sp.pj : ℝ)
  lx : p.lx.Contains (sp.lx : ℝ)
  le : p.le.Contains (sp.le : ℝ)
  p1i : p.p1i.Contains (sp.p1i : ℝ)
  p1j : p.p1j.Contains (sp.p1j : ℝ)
  p2i : p.p2i.Contains (sp.p2i : ℝ)
  p2j : p.p2j.Contains (sp.p2j : ℝ)
  wi : p.wi.Contains (sp.wi : ℝ)
  wj : p.wj.Contains (sp.wj : ℝ)
  enforceLo : p.enforceLo = sp.enforceLo
  cutMult : p.cutMult = sp.cutMult
  lMaxSq : p.lMaxSq.Contains (sp.lMaxSq : ℝ)

theorem toIv_sound {sp : BoundarySpec} {p : BoundaryIv} (h : sp.toIv = some p) :
    ValidBoundaryIv sp p := by
  unfold BoundarySpec.toIv at h
  split_ifs at h with hbad
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
  have hden_pos : (0 : Int) < sp.qDen := hbad.1
  have hnum_gt : sp.qDen < sp.qNum := hbad.2
  have hden_real : (0 : ℝ) < (sp.qDen : ℝ) := by exact_mod_cast hden_pos
  have hnum_real : (sp.qDen : ℝ) < (sp.qNum : ℝ) := by exact_mod_cast hnum_gt
  have hQ_gt : 1 < (sp.qNum : ℝ) / (sp.qDen : ℝ) := (one_lt_div hden_real).mpr hnum_real
  have hQ_pos : 0 < (sp.qNum : ℝ) / (sp.qDen : ℝ) := by linarith
  have hQ : (FixedIv.ofFrac sp.qNum sp.qDen).Contains ((sp.qNum : ℝ) / (sp.qDen : ℝ)) :=
    FixedIv.ofFrac_contains (by omega)
  cases hinv : FixedIv.inv (FixedIv.ofFrac sp.qNum sp.qDen) with
  | none => simp [hinv] at h
  | some invQ =>
    simp only [hinv] at h
    have hinvC : invQ.Contains (1 / ((sp.qNum : ℝ) / (sp.qDen : ℝ))) := by
      simpa [one_div] using (FixedIv.inv_contains hinv hQ).1
    cases hasin : FixedIv.asin invQ with
    | none => simp [hasin] at h
    | some alphaIv =>
      cases hacos : FixedIv.acos invQ with
      | none => simp [hasin, hacos] at h
      | some dMaxIv =>
        simp only [hasin, hacos] at h
        split_ifs at h with hdmax
        cases h
        exact
          { qDen_pos := hden_real
            q_gt_one := hQ_gt
            Q := hQ
            Q2p1 := FixedIv.add_contains (FixedIv.sq_contains hQ) FixedIv.one_contains
            twoQ := by simpa using FixedIv.scaleInt_contains 2 hQ
            alpha := (FixedIv.asin_contains hasin hinvC).1
            dMax := (FixedIv.acos_contains hacos hinvC).1
            dMax_le := hdmax
            L := FixedIv.ofRat_contains sp.L
            pi := FixedIv.ofRat_contains sp.pi
            pj := FixedIv.ofRat_contains sp.pj
            lx := FixedIv.ofRat_contains sp.lx
            le := FixedIv.ofRat_contains sp.le
            p1i := FixedIv.ofRat_contains sp.p1i
            p1j := FixedIv.ofRat_contains sp.p1j
            p2i := FixedIv.ofRat_contains sp.p2i
            p2j := FixedIv.ofRat_contains sp.p2j
            wi := FixedIv.ofRat_contains sp.wi
            wj := FixedIv.ofRat_contains sp.wj
            enforceLo := rfl
            cutMult := rfl
            lMaxSq := FixedIv.ofRat_contains sp.lMaxSq }

private theorem evalSBetaIv_sound {sp : BoundarySpec} {p : BoundaryIv}
    (hp : ValidBoundaryIv sp p) {xIv : FixedIv} {sb : SBetaIv}
    (he : evalSBetaIv p xIv = some sb) {x : ℝ}
    (hx : xIv.Contains x) (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    sb.s.Contains (sOfX Q x) ∧
    sb.beta.Contains (betaOfX Q x) ∧
    sb.dsdx.Contains (Q * Real.sin x / sOfX Q x) ∧
    sb.dbdx.Contains ((Q * Real.cos x - 1) / sOfX Q x ^ 2) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hQ : 1 < Q := hp.q_gt_one
  dsimp only [evalSBetaIv] at he
  have hsx : (FixedIv.sin xIv).Contains (Real.sin x) := FixedIv.sin_contains hx
  have hcx : (FixedIv.cos xIv).Contains (Real.cos x) := FixedIv.cos_contains hx
  have hs2_eq : Q ^ 2 + 1 - 2 * Q * Real.cos x = sOfX Q x ^ 2 := (sOfX_sq hQ).symm
  have hs2 : (FixedIv.clampNonneg (FixedIv.sub p.Q2p1 (FixedIv.mul p.twoQ (FixedIv.cos xIv)))).Contains
      (sOfX Q x ^ 2) := by
    rw [← hs2_eq]
    refine FixedIv.clampNonneg_contains ?_ (sOfX_sq_pos hQ).le
    have hm := FixedIv.mul_contains hp.twoQ hcx
    have hsub := FixedIv.sub_contains hp.Q2p1 hm
    simpa [mul_assoc] using hsub
  cases hsq : FixedIv.sqrt (FixedIv.clampNonneg (FixedIv.sub p.Q2p1 (FixedIv.mul p.twoQ (FixedIv.cos xIv)))) with
  | none => simp [hsq] at he
  | some sIv =>
    simp only [hsq] at he
    have hsIv : sIv.Contains (sOfX Q x) := by
      have h := (FixedIv.sqrt_contains hsq hs2).1
      rwa [Real.sqrt_sq (sOfX_pos hQ).le] at h
    cases hd1 : FixedIv.div (FixedIv.sin xIv) (FixedIv.sub p.Q (FixedIv.cos xIv)) with
    | none => simp [hd1] at he
    | some ratio =>
      cases hd2 : FixedIv.div (FixedIv.mul p.Q (FixedIv.sin xIv)) sIv with
      | none => simp [hd1, hd2] at he
      | some dsdx =>
        cases hd3 : FixedIv.div (FixedIv.sub (FixedIv.mul p.Q (FixedIv.cos xIv)) FixedIv.one)
            (FixedIv.clampNonneg (FixedIv.sub p.Q2p1 (FixedIv.mul p.twoQ (FixedIv.cos xIv)))) with
        | none => simp [hd1, hd2, hd3] at he
        | some dbdx =>
          simp only [hd1, hd2, hd3, Option.some.injEq] at he
          cases he
          have hratio : ratio.Contains (Real.sin x / (Q - Real.cos x)) :=
            (FixedIv.div_contains hd1 hsx (FixedIv.sub_contains hp.Q hcx)).1
          have hbm := betaOfX_mem_Icc_pi hQ hx0 hxpi
          have hbeta : (FixedIv.clamp (FixedIv.atan ratio) 0 p.alpha.hi).Contains (betaOfX Q x) :=
            FixedIv.clamp_contains (FixedIv.atan_contains hratio)
              (by simpa using hbm.1) (hbm.2.trans hp.alpha.2)
          have hds : dsdx.Contains (Q * Real.sin x / sOfX Q x) :=
            (FixedIv.div_contains hd2 (FixedIv.mul_contains hp.Q hsx) hsIv).1
          have hdb : dbdx.Contains ((Q * Real.cos x - 1) / sOfX Q x ^ 2) :=
            (FixedIv.div_contains hd3
              (FixedIv.sub_contains (FixedIv.mul_contains hp.Q hcx) FixedIv.one_contains)
              hs2).1
          exact ⟨hsIv, hbeta, hds, hdb⟩

private theorem evalBoundaryObjIv_sound {sp : BoundarySpec} {p : BoundaryIv}
    (hp : ValidBoundaryIv sp p)
    {siIv sjIv biIv bjIv dIv sdIv r2Iv ellIv etaIv : FixedIv}
    {si sj bi bj d etaI : ℝ}
    (hsi : siIv.Contains si) (hsj : sjIv.Contains sj)
    (hbi : biIv.Contains bi) (hbj : bjIv.Contains bj)
    (hd : dIv.Contains d) (hsd : sdIv.Contains (Real.sin d))
    (hr2 : r2Iv.Contains (chordSq si sj d))
    (hell : ellIv.Contains (halfChord si sj d))
    (heta : etaIv.Contains etaI) :
    (evalBoundaryObjIv p siIv sjIv biIv bjIv dIv sdIv r2Iv ellIv etaIv).Contains
      (boundaryObj sp si sj bi bj d etaI) := by
  unfold evalBoundaryObjIv boundaryObj
  have harea := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
    (FixedIv.mul_contains (FixedIv.mul_contains hsi hsj) hsd)
  have hang : (FixedIv.add
      (FixedIv.sub (FixedIv.mul (FixedIv.add p.L p.pj) dIv) (FixedIv.mul p.pj FixedIv.pi))
      (FixedIv.mul (FixedIv.sub p.pj p.pi) etaIv)).Contains
      ((sp.L : ℝ) * d - (sp.pi : ℝ) * etaI - (sp.pj : ℝ) * (Real.pi - d - etaI)) := by
    have h := FixedIv.add_contains
      (FixedIv.sub_contains (FixedIv.mul_contains (FixedIv.add_contains hp.L hp.pj) hd)
        (FixedIv.mul_contains hp.pj FixedIv.pi_contains))
      (FixedIv.mul_contains (FixedIv.sub_contains hp.pj hp.pi) heta)
    convert h using 1; ring
  have hedge := FixedIv.add_contains
    (FixedIv.mul_contains hp.lx (FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hr2))
    (FixedIv.mul_contains hp.le hell)
  have hphiI := FixedIv.add_contains (FixedIv.mul_contains hp.p1i hsi)
    (FixedIv.mul_contains hp.p2i (FixedIv.sq_contains hsi))
  have hphiJ := FixedIv.add_contains (FixedIv.mul_contains hp.p1j hsj)
    (FixedIv.mul_contains hp.p2j (FixedIv.sq_contains hsj))
  have hpsiI := FixedIv.mul_contains hp.wi (FixedIv.sub_contains hbi hp.alpha)
  have hpsiJ := FixedIv.mul_contains hp.wj (FixedIv.sub_contains hbj hp.alpha)
  have htot := FixedIv.add_contains
    (FixedIv.add_contains (FixedIv.sub_contains (FixedIv.sub_contains hang harea) hedge)
      (FixedIv.sub_contains hphiI hphiJ))
    (FixedIv.add_contains hpsiI hpsiJ)
  simpa only [Int.cast_ofNat] using htot

theorem evalEtaBranchIv_sound {dIv dxiIv dxjIv dyiIv dyjIv r2Iv : FixedIv}
    {si sj d etaI : ℝ}
    (hsi : 0 ≤ si) (hsj : 0 ≤ sj) (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi)
    (heta0 : 0 ≤ etaI) (heta1 : etaI ≤ Real.pi)
    (hetaEq : 0 < chordSq si sj d → etaI = geomEtaI si sj d)
    (hd : dIv.Contains d)
    (hdxi : dxiIv.Contains (dxI si sj d)) (hdxj : dxjIv.Contains (dxJ si sj d))
    (hdyi : dyiIv.Contains (dyI sj d)) (hdyj : dyjIv.Contains (dyJ si d))
    (hr2 : r2Iv.Contains (chordSq si sj d)) :
    let res := evalEtaBranchIv dIv dxiIv dxjIv dyiIv dyjIv r2Iv
    res.2.Contains etaI ∧
    (res.1 ≠ 0 → SmoothBranchCond res.1 si sj d ∧
      (∀ si' sj' d', dxiIv.Contains (dxI si' sj' d') →
        dxjIv.Contains (dxJ si' sj' d') → dyiIv.Contains (dyI sj' d') →
        SmoothBranchCond res.1 si' sj' d')) := by
  have hpi_le : Real.pi ≤ (piHi : ℝ) / (S : ℝ) := FixedIv.pi_contains.2
  have hfallback : (⟨0, piHi⟩ : FixedIv).Contains etaI :=
    ⟨by simpa using heta0, heta1.trans hpi_le⟩
  unfold evalEtaBranchIv
  split_ifs with h1 h2 h3
  · obtain ⟨hr2_lo, hdxi_lo⟩ := Bool.and_eq_true_iff.mp h1
    have hr2_lo' : (0 : Int) < r2Iv.lo := by simpa using hr2_lo
    have hdxi_lo' : (0 : Int) < dxiIv.lo := by simpa using hdxi_lo
    have hr2_pos : 0 < chordSq si sj d :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hr2_lo') S_pos_real) hr2.1
    have hdxi_pos : 0 < dxI si sj d :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hdxi_lo') S_pos_real) hdxi.1
    cases hdiv : FixedIv.div dyiIv dxiIv with
    | none => exact ⟨hfallback, fun h => (h rfl).elim⟩
    | some q =>
      have heq : etaI = Real.arctan (dyI sj d / dxI si sj d) := by
        rw [hetaEq hr2_pos, geomEtaI_eq_atan_branch1 hsj hd0 hd1 hdxi_pos]
      have hq := (FixedIv.div_contains hdiv hdyi hdxi).1
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact FixedIv.clamp_contains (FixedIv.atan_contains hq)
          (by simpa [heq] using heta0) (by rw [← heq]; exact heta1.trans hpi_le)
      · intro _
        refine ⟨Or.inl ⟨rfl, hdxi_pos⟩, fun si' sj' d' hdxi' _ _ => Or.inl ⟨rfl, ?_⟩⟩
        exact lt_of_lt_of_le (div_pos (by exact_mod_cast hdxi_lo') S_pos_real) hdxi'.1
  · obtain ⟨hr2_lo, hdxj_lo⟩ := Bool.and_eq_true_iff.mp h2
    have hr2_lo' : (0 : Int) < r2Iv.lo := by simpa using hr2_lo
    have hdxj_lo' : (0 : Int) < dxjIv.lo := by simpa using hdxj_lo
    have hr2_pos : 0 < chordSq si sj d :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hr2_lo') S_pos_real) hr2.1
    have hdxj_pos : 0 < dxJ si sj d :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hdxj_lo') S_pos_real) hdxj.1
    cases hdiv : FixedIv.div dyjIv dxjIv with
    | none => exact ⟨hfallback, fun h => (h rfl).elim⟩
    | some q =>
      have heq : etaI = Real.pi - d - Real.arctan (dyJ si d / dxJ si sj d) := by
        rw [hetaEq hr2_pos, geomEtaI_eq_atan_branch2 hsi hsj hd0 hd1 hdxj_pos]
      have hq := (FixedIv.div_contains hdiv hdyj hdxj).1
      have hsub := FixedIv.sub_contains (FixedIv.sub_contains FixedIv.pi_contains hd)
        (FixedIv.atan_contains hq)
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact FixedIv.clamp_contains hsub
          (by simpa [heq] using heta0) (by rw [← heq]; exact heta1.trans hpi_le)
      · intro _
        refine ⟨Or.inr (Or.inl ⟨rfl, hdxj_pos⟩), fun si' sj' d' _ hdxj' _ => Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
        exact lt_of_lt_of_le (div_pos (by exact_mod_cast hdxj_lo') S_pos_real) hdxj'.1
  · obtain ⟨hr2_lo, hdyi_lo⟩ := Bool.and_eq_true_iff.mp h3
    have hr2_lo' : (0 : Int) < r2Iv.lo := by simpa using hr2_lo
    have hdyi_lo' : (0 : Int) < dyiIv.lo := by simpa using hdyi_lo
    have hr2_pos : 0 < chordSq si sj d :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hr2_lo') S_pos_real) hr2.1
    have hdyi_pos : 0 < dyI sj d :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hdyi_lo') S_pos_real) hdyi.1
    cases hdiv : FixedIv.div dxiIv dyiIv with
    | none => exact ⟨hfallback, fun h => (h rfl).elim⟩
    | some q =>
      have heq : etaI = Real.pi / 2 - Real.arctan (dxI si sj d / dyI sj d) := by
        rw [hetaEq hr2_pos, geomEtaI_eq_atan_branch3 hdyi_pos]
      have hq := (FixedIv.div_contains hdiv hdxi hdyi).1
      have hsub := FixedIv.sub_contains FixedIv.halfPi_contains (FixedIv.atan_contains hq)
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact FixedIv.clamp_contains hsub
          (by simpa [heq] using heta0) (by rw [← heq]; exact heta1.trans hpi_le)
      · intro _
        refine ⟨Or.inr (Or.inr ⟨rfl, hdyi_pos⟩), fun si' sj' d' _ _ hdyi' => Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        exact lt_of_lt_of_le (div_pos (by exact_mod_cast hdyi_lo') S_pos_real) hdyi'.1
  · exact ⟨hfallback, fun h => (h rfl).elim⟩

private theorem evalGrad3Iv_sound {sp : BoundarySpec} {p : BoundaryIv}
    (hp : ValidBoundaryIv sp p) {bi bj : SBetaIv}
    {sdIv cdIv dxiIv dxjIv dyiIv dyjIv r2Iv rIv gxi gxj gd : FixedIv}
    (he : evalGrad3Iv p bi bj sdIv cdIv dxiIv dxjIv dyiIv dyjIv r2Iv rIv = some (gxi, gxj, gd))
    {xi xj d : ℝ}
    (hbi : bi.s.Contains (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) ∧
      bi.dsdx.Contains (((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.sin xi /
        sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) ∧
      bi.dbdx.Contains ((((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.cos xi - 1) /
        sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi ^ 2))
    (hbj : bj.s.Contains (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) ∧
      bj.dsdx.Contains (((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.sin xj /
        sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) ∧
      bj.dbdx.Contains ((((sp.qNum : ℝ) / (sp.qDen : ℝ)) * Real.cos xj - 1) /
        sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj ^ 2))
    (hsd : sdIv.Contains (Real.sin d)) (hcd : cdIv.Contains (Real.cos d))
    (hdxi : dxiIv.Contains (dxI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hdxj : dxjIv.Contains (dxJ (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hdyi : dyiIv.Contains (dyI (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hdyj : dyjIv.Contains (dyJ (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi) d))
    (hr2 : r2Iv.Contains (chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))
    (hr : rIv.Contains (Real.sqrt (chordSq (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d))) :
    gxi.Contains (dSmoothBoundaryDxi sp xi xj d) ∧
    gxj.Contains (dSmoothBoundaryDxj sp xi xj d) ∧
    gd.Contains (dBoundaryDd sp (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi
  set sj := sOfX Q xj
  unfold evalGrad3Iv at he
  cases hi1 : FixedIv.inv r2Iv with
  | none => simp [hi1] at he
  | some invR2 =>
    cases hi2 : FixedIv.inv rIv with
    | none => simp [hi1, hi2] at he
    | some invR =>
      simp only [hi1, hi2, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, rfl⟩
      have hinvR2 := (FixedIv.inv_contains hi1 hr2).1
      have hinvR := (FixedIv.inv_contains hi2 hr).1
      have hdp := FixedIv.sub_contains hp.pj hp.pi
      have hdetaDsi := FixedIv.mul_contains (FixedIv.neg_contains hdyi) hinvR2
      have hdetaDsj := FixedIv.mul_contains hdyj hinvR2
      have hdetaDd := FixedIv.mul_contains
        (FixedIv.neg_contains (FixedIv.mul_contains hbj.1 hdxj)) hinvR2
      have hgSi : (FixedIv.sub
        (FixedIv.add
          (FixedIv.add
            (FixedIv.add (FixedIv.neg (FixedIv.divPosInt (FixedIv.mul bj.s sdIv) 2)) p.p1i)
            (FixedIv.mul (FixedIv.scaleInt 2 p.p2i) bi.s))
          (FixedIv.mul (FixedIv.sub p.pj p.pi) (FixedIv.mul (FixedIv.neg dyiIv) invR2)))
        (FixedIv.divPosInt
          (FixedIv.add (FixedIv.mul p.lx dxiIv) (FixedIv.mul p.le (FixedIv.mul dxiIv invR))) 2)).Contains
        (dBoundaryDsi sp si sj d) := by
        unfold dBoundaryDsi
        have h := FixedIv.sub_contains
          (FixedIv.add_contains
            (FixedIv.add_contains
              (FixedIv.add_contains
                (FixedIv.neg_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                  (FixedIv.mul_contains hbj.1 hsd)))
                hp.p1i)
              (FixedIv.mul_contains (FixedIv.scaleInt_contains 2 hp.p2i) hbi.1))
            (FixedIv.mul_contains hdp hdetaDsi))
          (FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
            (FixedIv.add_contains (FixedIv.mul_contains hp.lx hdxi)
              (FixedIv.mul_contains hp.le (FixedIv.mul_contains hdxi hinvR))))
        simpa only [Int.cast_ofNat] using h
      have hgSj : (FixedIv.sub
        (FixedIv.add
          (FixedIv.sub
            (FixedIv.sub (FixedIv.neg (FixedIv.divPosInt (FixedIv.mul bi.s sdIv) 2)) p.p1j)
            (FixedIv.mul (FixedIv.scaleInt 2 p.p2j) bj.s))
          (FixedIv.mul (FixedIv.sub p.pj p.pi) (FixedIv.mul dyjIv invR2)))
        (FixedIv.divPosInt
          (FixedIv.add (FixedIv.mul p.lx dxjIv) (FixedIv.mul p.le (FixedIv.mul dxjIv invR))) 2)).Contains
        (dBoundaryDsj sp si sj d) := by
        unfold dBoundaryDsj
        have h := FixedIv.sub_contains
          (FixedIv.add_contains
            (FixedIv.sub_contains
              (FixedIv.sub_contains
                (FixedIv.neg_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                  (FixedIv.mul_contains hbi.1 hsd)))
                hp.p1j)
              (FixedIv.mul_contains (FixedIv.scaleInt_contains 2 hp.p2j) hbj.1))
            (FixedIv.mul_contains hdp hdetaDsj))
          (FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
            (FixedIv.add_contains (FixedIv.mul_contains hp.lx hdxj)
              (FixedIv.mul_contains hp.le (FixedIv.mul_contains hdxj hinvR))))
        simpa only [Int.cast_ofNat] using h
      have hsisj := FixedIv.mul_contains hbi.1 hbj.1
      have hgD : (FixedIv.sub
        (FixedIv.add
          (FixedIv.sub (FixedIv.add p.L p.pj)
            (FixedIv.divPosInt (FixedIv.mul (FixedIv.mul bi.s bj.s) cdIv) 2))
          (FixedIv.mul (FixedIv.sub p.pj p.pi)
            (FixedIv.mul (FixedIv.neg (FixedIv.mul bj.s dxjIv)) invR2)))
        (FixedIv.mul
          (FixedIv.divPosInt (FixedIv.add p.lx (FixedIv.mul p.le invR)) 2)
          (FixedIv.mul (FixedIv.mul bi.s bj.s) sdIv))).Contains
        (dBoundaryDd sp si sj d) := by
        unfold dBoundaryDd
        have h := FixedIv.sub_contains
          (FixedIv.add_contains
            (FixedIv.sub_contains (FixedIv.add_contains hp.L hp.pj)
              (FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                (FixedIv.mul_contains hsisj hcd)))
            (FixedIv.mul_contains hdp hdetaDd))
          (FixedIv.mul_contains
            (FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
              (FixedIv.add_contains hp.lx (FixedIv.mul_contains hp.le hinvR)))
            (FixedIv.mul_contains hsisj hsd))
        simpa only [Int.cast_ofNat] using h
      refine ⟨?_, ?_, hgD⟩
      · unfold dSmoothBoundaryDxi
        exact FixedIv.add_contains (FixedIv.mul_contains hgSi hbi.2.1)
          (FixedIv.mul_contains hp.wi hbi.2.2)
      · unfold dSmoothBoundaryDxj
        exact FixedIv.add_contains (FixedIv.mul_contains hgSj hbj.2.1)
          (FixedIv.mul_contains hp.wj hbj.2.2)

private theorem evalBoundaryMidIv_sound {sp : BoundarySpec} {p : BoundaryIv}
    (hp : ValidBoundaryIv sp p) {branch : Nat} {b : Box3} {vm : FixedIv}
    (he : evalBoundaryMidIv p branch b = some vm)
    (hx0 : 0 ≤ (b.x.midpoint : ℝ) / (S : ℝ)) (hxpi : (b.x.midpoint : ℝ) / (S : ℝ) ≤ Real.pi)
    (hy0 : 0 ≤ (b.y.midpoint : ℝ) / (S : ℝ)) (hypi : (b.y.midpoint : ℝ) / (S : ℝ) ≤ Real.pi)
    (hz0 : 0 ≤ (b.z.midpoint : ℝ) / (S : ℝ)) (hzpi : (b.z.midpoint : ℝ) / (S : ℝ) ≤ Real.pi)
    (hcond : SmoothBranchCond branch
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((b.x.midpoint : ℝ) / (S : ℝ)))
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) ((b.y.midpoint : ℝ) / (S : ℝ)))
      ((b.z.midpoint : ℝ) / (S : ℝ))) :
    vm.Contains (smoothBoundaryObj sp branch
      ((b.x.midpoint : ℝ) / (S : ℝ)) ((b.y.midpoint : ℝ) / (S : ℝ))
      ((b.z.midpoint : ℝ) / (S : ℝ))) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set mx : ℝ := (b.x.midpoint : ℝ) / (S : ℝ)
  set my : ℝ := (b.y.midpoint : ℝ) / (S : ℝ)
  set mz : ℝ := (b.z.midpoint : ℝ) / (S : ℝ)
  set si := sOfX Q mx
  set sj := sOfX Q my
  have hQ : 1 < Q := hp.q_gt_one
  have hsi_pos : 0 < si := sOfX_pos hQ
  have hsj_pos : 0 < sj := sOfX_pos hQ
  unfold evalBoundaryMidIv at he
  cases hbi : evalSBetaIv p (FixedIv.point b.x.midpoint) with
  | none => simp [hbi] at he
  | some bi =>
    cases hbj : evalSBetaIv p (FixedIv.point b.y.midpoint) with
    | none => simp [hbi, hbj] at he
    | some bj =>
      simp only [hbi, hbj] at he
      have hbiC := evalSBetaIv_sound hp hbi (FixedIv.point_contains b.x.midpoint) hx0 hxpi
      have hbjC := evalSBetaIv_sound hp hbj (FixedIv.point_contains b.y.midpoint) hy0 hypi
      have hdm : (FixedIv.point b.z.midpoint).Contains mz := FixedIv.point_contains b.z.midpoint
      have hsd := FixedIv.sin_contains hdm
      have hsd2 := FixedIv.sin_contains
        (by simpa only [Int.cast_ofNat] using
          FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hdm)
      have hsd2sq := FixedIv.sq_contains hsd2
      have hds := FixedIv.sub_contains hbiC.1 hbjC.1
      have hr2_nn : 0 ≤ chordSq si sj mz := by unfold chordSq; positivity
      have hr2 : (FixedIv.clampNonneg
          (FixedIv.add (FixedIv.sq (FixedIv.sub bi.s bj.s))
            (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul bi.s bj.s)
              (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2))))))).Contains
          (chordSq si sj mz) := by
        refine FixedIv.clampNonneg_contains ?_ hr2_nn
        have h := FixedIv.add_contains (FixedIv.sq_contains hds)
          (FixedIv.scaleInt_contains 4 (FixedIv.mul_contains (FixedIv.mul_contains hbiC.1 hbjC.1) hsd2sq))
        unfold chordSq
        simpa only [Int.cast_ofNat, mul_assoc] using h
      cases hell : FixedIv.sqrt (FixedIv.divPosInt
          (FixedIv.clampNonneg (FixedIv.add (FixedIv.sq (FixedIv.sub bi.s bj.s))
            (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul bi.s bj.s)
              (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2))))))) 4) with
      | none => simp [hell] at he
      | some ell =>
        simp only [hell] at he
        have hellC : ell.Contains (halfChord si sj mz) := by
          unfold halfChord
          have hdiv := FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hr2
          exact (FixedIv.sqrt_contains hell (by simpa only [Int.cast_ofNat] using hdiv)).1
        have hdxi : (FixedIv.add (FixedIv.sub bi.s bj.s)
            (FixedIv.scaleInt 2 (FixedIv.mul bj.s
              (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2)))))).Contains
            (dxI si sj mz) := by
          unfold dxI
          have h := FixedIv.add_contains hds (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hbjC.1 hsd2sq))
          simpa only [Int.cast_ofNat, mul_assoc] using h
        have hdxj : (FixedIv.add (FixedIv.neg (FixedIv.sub bi.s bj.s))
            (FixedIv.scaleInt 2 (FixedIv.mul bi.s
              (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2)))))).Contains
            (dxJ si sj mz) := by
          unfold dxJ
          have h := FixedIv.add_contains (FixedIv.neg_contains hds)
            (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hbiC.1 hsd2sq))
          convert h using 1; norm_num; ring
        have hdyi : (FixedIv.mul bj.s (FixedIv.sin (FixedIv.point b.z.midpoint))).Contains (dyI sj mz) :=
          FixedIv.mul_contains hbjC.1 hsd
        have hdyj : (FixedIv.mul bi.s (FixedIv.sin (FixedIv.point b.z.midpoint))).Contains (dyJ si mz) :=
          FixedIv.mul_contains hbiC.1 hsd
        have heta_eq : smoothEtaI branch si sj mz = geomEtaI si sj mz :=
          smoothEtaI_eq_geom hsi_pos.le hsj_pos.le hz0 hzpi hcond
        have heta_lo : 0 ≤ smoothEtaI branch si sj mz := by
          rw [heta_eq]; exact Real.arccos_nonneg _
        have heta_hi : smoothEtaI branch si sj mz ≤ (piHi : ℝ) / (S : ℝ) := by
          rw [heta_eq]; exact (Real.arccos_le_pi _).trans FixedIv.pi_contains.2
        rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simp only [beq_self_eq_true, ↓reduceIte] at he
          cases hdiv : FixedIv.div (FixedIv.mul bj.s (FixedIv.sin (FixedIv.point b.z.midpoint)))
              (FixedIv.add (FixedIv.sub bi.s bj.s)
                (FixedIv.scaleInt 2 (FixedIv.mul bj.s
                  (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2)))))) with
          | none => simp [hdiv] at he
          | some q =>
            simp only [hdiv, Option.map_some, Option.some.injEq] at he
            subst he
            have hq := (FixedIv.div_contains hdiv hdyi hdxi).1
            have hetaC : (FixedIv.clamp (FixedIv.atan q) 0 piHi).Contains (smoothEtaI 1 si sj mz) := by
              simp only [smoothEtaI, ↓reduceIte] at heta_lo heta_hi ⊢
              exact FixedIv.clamp_contains (FixedIv.atan_contains hq)
                (by simpa using heta_lo) heta_hi
            exact evalBoundaryObjIv_sound hp hbiC.1 hbjC.1 hbiC.2.1 hbjC.2.1 hdm hsd hr2 hellC hetaC
        · simp only [show ((2 : Nat) == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
            Bool.false_eq_true] at he
          cases hdiv : FixedIv.div (FixedIv.mul bi.s (FixedIv.sin (FixedIv.point b.z.midpoint)))
              (FixedIv.add (FixedIv.neg (FixedIv.sub bi.s bj.s))
                (FixedIv.scaleInt 2 (FixedIv.mul bi.s
                  (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2)))))) with
          | none => simp [hdiv] at he
          | some q =>
            simp only [hdiv, Option.map_some, Option.some.injEq] at he
            subst he
            have hq := (FixedIv.div_contains hdiv hdyj hdxj).1
            have hetaC : (FixedIv.clamp (FixedIv.sub (FixedIv.sub FixedIv.pi (FixedIv.point b.z.midpoint))
                (FixedIv.atan q)) 0 piHi).Contains (smoothEtaI 2 si sj mz) := by
              simp only [smoothEtaI, OfNat.ofNat_ne_one, ↓reduceIte] at heta_lo heta_hi ⊢
              exact FixedIv.clamp_contains
                (FixedIv.sub_contains (FixedIv.sub_contains FixedIv.pi_contains hdm) (FixedIv.atan_contains hq))
                (by simpa using heta_lo) heta_hi
            exact evalBoundaryObjIv_sound hp hbiC.1 hbjC.1 hbiC.2.1 hbjC.2.1 hdm hsd hr2 hellC hetaC
        · simp only [show ((3 : Nat) == 1) = false by decide, show ((3 : Nat) == 2) = false by decide,
            beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at he
          cases hdiv : FixedIv.div
              (FixedIv.add (FixedIv.sub bi.s bj.s)
                (FixedIv.scaleInt 2 (FixedIv.mul bj.s
                  (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2))))))
              (FixedIv.mul bj.s (FixedIv.sin (FixedIv.point b.z.midpoint))) with
          | none => simp [hdiv] at he
          | some q =>
            simp only [hdiv, Option.map_some, Option.some.injEq] at he
            subst he
            have hq := (FixedIv.div_contains hdiv hdxi hdyi).1
            have hetaC : (FixedIv.clamp (FixedIv.sub FixedIv.halfPi (FixedIv.atan q)) 0 piHi).Contains
                (smoothEtaI 3 si sj mz) := by
              simp only [smoothEtaI, OfNat.ofNat_ne_one, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
                at heta_lo heta_hi ⊢
              exact FixedIv.clamp_contains
                (FixedIv.sub_contains FixedIv.halfPi_contains (FixedIv.atan_contains hq))
                (by simpa using heta_lo) heta_hi
            exact evalBoundaryObjIv_sound hp hbiC.1 hbjC.1 hbiC.2.1 hbjC.2.1 hdm hsd hr2 hellC hetaC

/-- Pointwise soundness of `boundaryLeafCheck` on a single 3D `(x_i, x_j, δ)` box. -/
theorem boundaryLeafCheck_sound {sp : BoundarySpec} {p : BoundaryIv}
    (hp : ValidBoundaryIv sp p) {boundRaw : Int} {b : Box3}
    (hleaf : boundaryLeafCheck p boundRaw b = true)
    {xi xj d etaI : ℝ} (hxyz : b.Contains xi xj d)
    (hdom : BoundaryDomain sp
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xi)
      (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) xj) d etaI)
    (hxi_le : xi ≤ xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)))
    (hxj_le : xj ≤ xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ))) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp (sOfX Q xi) (sOfX Q xj) (betaOfX Q xi) (betaOfX Q xj) d etaI ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  set si := sOfX Q xi
  set sj := sOfX Q xj
  have hQ : 1 < Q := hp.q_gt_one
  have hsi_pos : 0 < si := sOfX_pos hQ
  have hsj_pos : 0 < sj := sOfX_pos hQ
  rcases hdom with ⟨_, _, _, _, hd0, hd1, hlo_cond, hhi_cond, hlmax, heta0, heta1, hetaEq⟩
  have hox : b.x.lo ≤ b.x.hi := by
    have h1 := (contains_iff_mul b.x xi).mp hxyz.1
    exact_mod_cast (by linarith : (b.x.lo : ℝ) ≤ b.x.hi)
  have hoy : b.y.lo ≤ b.y.hi := by
    have h1 := (contains_iff_mul b.y xj).mp hxyz.2.1
    exact_mod_cast (by linarith : (b.y.lo : ℝ) ≤ b.y.hi)
  have hoz : b.z.lo ≤ b.z.hi := by
    have h1 := (contains_iff_mul b.z d).mp hxyz.2.2
    exact_mod_cast (by linarith : (b.z.lo : ℝ) ≤ b.z.hi)
  have hnot_empty : (b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo) = false := by
    simp [not_lt.mpr hox, not_lt.mpr hoy, not_lt.mpr hoz]
  have hz_hi_nn : 0 ≤ b.z.hi := by
    have h1 := hxyz.2.2.2
    have h2 : (0 : ℝ) ≤ (b.z.hi : ℝ) / (S : ℝ) := hd0.trans h1
    have h3 : (0 : ℝ) ≤ (b.z.hi : ℝ) := by
      nlinarith [S_pos_real, div_mul_cancel₀ (b.z.hi : ℝ) S_ne_zero_real]
    exact_mod_cast h3
  unfold boundaryLeafCheck at hleaf
  simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte, not_lt.mpr hz_hi_nn] at hleaf
  by_cases hxy_dom : (0 ≤ b.x.lo && b.x.hi ≤ piLo && 0 ≤ b.y.lo && b.y.hi ≤ piLo) = true
  swap
  · simp [hxy_dom] at hleaf
  simp only [hxy_dom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
  have hxy_parts : (0 ≤ b.x.lo ∧ b.x.hi ≤ piLo) ∧ (0 ≤ b.y.lo ∧ b.y.hi ≤ piLo) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy_dom
    exact ⟨⟨hxy_dom.1.1.1, hxy_dom.1.1.2⟩, ⟨hxy_dom.1.2, hxy_dom.2⟩⟩
  have hpiLo_le : (piLo : ℝ) / (S : ℝ) ≤ Real.pi := FixedIv.pi_contains.1
  have hxi0 : 0 ≤ xi := le_trans (div_nonneg (by exact_mod_cast hxy_parts.1.1) S_pos_real.le) hxyz.1.1
  have hxj0 : 0 ≤ xj := le_trans (div_nonneg (by exact_mod_cast hxy_parts.2.1) S_pos_real.le) hxyz.2.1.1
  have hxipi : xi ≤ Real.pi := hxyz.1.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hxy_parts.1.2) S_pos_real.le).trans hpiLo_le)
  have hxjpi : xj ≤ Real.pi := hxyz.2.1.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hxy_parts.2.2) S_pos_real.le).trans hpiLo_le)
  have hbi_eq : betaOfX Q xi = betaOfS Q si := betaOfX_eq_betaOfS hQ hxi0 hxi_le
  have hbj_eq : betaOfX Q xj = betaOfS Q sj := betaOfX_eq_betaOfS hQ hxj0 hxj_le
  cases hbi : evalSBetaIv p b.x with
  | none => simp [hbi] at hleaf
  | some bi =>
    cases hbj : evalSBetaIv p b.y with
    | none => simp [hbi, hbj] at hleaf
    | some bj =>
      simp only [hbi, hbj] at hleaf
      have hbiC := evalSBetaIv_sound hp hbi hxyz.1 hxi0 hxipi
      have hbjC := evalSBetaIv_sound hp hbj hxyz.2.1 hxj0 hxjpi
      -- Check domain pruning branch 1: `enforceLo`
      by_cases hpr1 : (p.enforceLo && (b.z.hi < bi.beta.lo - bj.beta.hi || b.z.hi < bj.beta.lo - bi.beta.hi)) = true
      · obtain ⟨henf, hord⟩ := Bool.and_eq_true_iff.mp hpr1
        rw [hp.enforceLo] at henf
        have habs := hlo_cond henf
        rw [← hbi_eq, ← hbj_eq] at habs
        rcases Bool.or_eq_true_iff.mp hord with hlt | hlt
        · have hlt' : (b.z.hi : ℝ) < (bi.beta.lo : ℝ) - (bj.beta.hi : ℝ) := by
            have : b.z.hi < bi.beta.lo - bj.beta.hi := by simpa using hlt
            exact_mod_cast this
          have h1 : d ≤ (b.z.hi : ℝ) / (S : ℝ) := hxyz.2.2.2
          have h2 : (bi.beta.lo : ℝ) / (S : ℝ) ≤ betaOfX Q xi := hbiC.2.1.1
          have h3 : betaOfX Q xj ≤ (bj.beta.hi : ℝ) / (S : ℝ) := hbjC.2.1.2
          have h4 : (b.z.hi : ℝ) / (S : ℝ) < (bi.beta.lo : ℝ) / (S : ℝ) - (bj.beta.hi : ℝ) / (S : ℝ) := by
            rw [← sub_div]; exact div_lt_div_of_pos_right hlt' S_pos_real
          linarith [(abs_le.mp habs).2]
        · have hlt' : (b.z.hi : ℝ) < (bj.beta.lo : ℝ) - (bi.beta.hi : ℝ) := by
            have : b.z.hi < bj.beta.lo - bi.beta.hi := by simpa using hlt
            exact_mod_cast this
          have h1 : d ≤ (b.z.hi : ℝ) / (S : ℝ) := hxyz.2.2.2
          have h2 : (bj.beta.lo : ℝ) / (S : ℝ) ≤ betaOfX Q xj := hbjC.2.1.1
          have h3 : betaOfX Q xi ≤ (bi.beta.hi : ℝ) / (S : ℝ) := hbiC.2.1.2
          have h4 : (b.z.hi : ℝ) / (S : ℝ) < (bj.beta.lo : ℝ) / (S : ℝ) - (bi.beta.hi : ℝ) / (S : ℝ) := by
            rw [← sub_div]; exact div_lt_div_of_pos_right hlt' S_pos_real
          linarith [(abs_le.mp habs).1]
      simp only [hpr1, Bool.false_eq_true, ↓reduceIte] at hleaf
      -- Check domain pruning branch 2: `cutTerm`
      by_cases hpr2 : bi.beta.hi + (p.cutMult : Int) * p.alpha.hi + bj.beta.hi < b.z.lo
      · have hlt' : (bi.beta.hi : ℝ) + (sp.cutMult : ℝ) * (p.alpha.hi : ℝ) + (bj.beta.hi : ℝ) < (b.z.lo : ℝ) := by
          rw [← hp.cutMult]; exact_mod_cast hpr2
        have hlt_div : (bi.beta.hi : ℝ) / (S : ℝ) + (sp.cutMult : ℝ) * ((p.alpha.hi : ℝ) / (S : ℝ)) +
            (bj.beta.hi : ℝ) / (S : ℝ) < (b.z.lo : ℝ) / (S : ℝ) := by
          have : ((bi.beta.hi : ℝ) + (sp.cutMult : ℝ) * (p.alpha.hi : ℝ) + (bj.beta.hi : ℝ)) / (S : ℝ) <
              (b.z.lo : ℝ) / (S : ℝ) := div_lt_div_of_pos_right hlt' S_pos_real
          simpa [add_div, mul_div_assoc] using this
        have hcm_nn : (0 : ℝ) ≤ (sp.cutMult : ℝ) := Nat.cast_nonneg _
        have hmul : (sp.cutMult : ℝ) * alphaMax Q ≤ (sp.cutMult : ℝ) * ((p.alpha.hi : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hp.alpha.2 hcm_nn
        rw [← hbi_eq, ← hbj_eq] at hhi_cond
        linarith [hbiC.2.1.2, hbjC.2.1.2, hxyz.2.2.1]
      simp only [hpr2, ↓reduceIte] at hleaf
      -- Build geometric intervals on `b`
      set sd := FixedIv.sin b.z
      set cd := FixedIv.cos b.z
      set sd2 := FixedIv.sin (FixedIv.divPosInt b.z 2)
      set sd2sq := FixedIv.sq sd2
      set ds := FixedIv.sub bi.s bj.s
      set r2 := FixedIv.add (FixedIv.sq ds) (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul bi.s bj.s) sd2sq))
      set cosLhs := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul bi.s bj.s) cd)
      set cosRhs := FixedIv.sub (FixedIv.add (FixedIv.sq bi.s) (FixedIv.sq bj.s)) p.lMaxSq
      have hsd : sd.Contains (Real.sin d) := FixedIv.sin_contains hxyz.2.2
      have hcd : cd.Contains (Real.cos d) := FixedIv.cos_contains hxyz.2.2
      have hsd2 : sd2.Contains (Real.sin (d / 2)) :=
        FixedIv.sin_contains (by simpa only [Int.cast_ofNat] using
          FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hxyz.2.2)
      have hsd2sq : sd2sq.Contains (Real.sin (d / 2) ^ 2) := FixedIv.sq_contains hsd2
      have hds : ds.Contains (si - sj) := FixedIv.sub_contains hbiC.1 hbjC.1
      have hr2 : r2.Contains (chordSq si sj d) := by
        unfold chordSq
        have h := FixedIv.add_contains (FixedIv.sq_contains hds)
          (FixedIv.scaleInt_contains 4 (FixedIv.mul_contains (FixedIv.mul_contains hbiC.1 hbjC.1) hsd2sq))
        simpa only [Int.cast_ofNat, mul_assoc] using h
      have hcosLhs : cosLhs.Contains (2 * si * sj * Real.cos d) := by
        have h := FixedIv.scaleInt_contains 2 (FixedIv.mul_contains (FixedIv.mul_contains hbiC.1 hbjC.1) hcd)
        simpa only [Int.cast_ofNat, mul_assoc] using h
      have hcosRhs : cosRhs.Contains (si ^ 2 + sj ^ 2 - (sp.lMaxSq : ℝ)) :=
        FixedIv.sub_contains (FixedIv.add_contains (FixedIv.sq_contains hbiC.1) (FixedIv.sq_contains hbjC.1))
          hp.lMaxSq
      -- Check domain pruning branch 3: chord length / Law-of-Cosines clip
      by_cases hpr3 : (p.lMaxSq.hi < r2.lo || cosLhs.hi < cosRhs.lo) = true
      · rcases Bool.or_eq_true_iff.mp hpr3 with hlt | hlt
        · have hlt' : (p.lMaxSq.hi : ℝ) < (r2.lo : ℝ) := by
            have : p.lMaxSq.hi < r2.lo := by simpa using hlt
            exact_mod_cast this
          have hdiv := div_lt_div_of_pos_right hlt' S_pos_real
          linarith [hp.lMaxSq.2, hr2.1, hlmax]
        · have hlt' : (cosLhs.hi : ℝ) < (cosRhs.lo : ℝ) := by
            have : cosLhs.hi < cosRhs.lo := by simpa using hlt
            exact_mod_cast this
          have hdiv := div_lt_div_of_pos_right hlt' S_pos_real
          have hcos_eq := chordSq_eq_cos si sj d
          linarith [hcosLhs.2, hcosRhs.1, hlmax]
      simp only [hpr3, Bool.false_eq_true, ↓reduceIte] at hleaf
      -- Clamped `r2cl` and `ell`
      set r2cl := FixedIv.clamp r2 0 p.lMaxSq.hi
      have hr2_nn : 0 ≤ chordSq si sj d := by unfold chordSq; positivity
      have hr2cl : r2cl.Contains (chordSq si sj d) :=
        FixedIv.clamp_contains hr2 (by simpa using hr2_nn) (hlmax.trans hp.lMaxSq.2)
      cases hell : FixedIv.sqrt (FixedIv.divPosInt r2cl 4) with
      | none => simp [hell] at hleaf
      | some ell =>
        simp only [hell] at hleaf
        have hellC : ell.Contains (halfChord si sj d) := by
          unfold halfChord
          have hdiv := FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hr2cl
          exact (FixedIv.sqrt_contains hell (by simpa only [Int.cast_ofNat] using hdiv)).1
        set dxi := FixedIv.add ds (FixedIv.scaleInt 2 (FixedIv.mul bj.s sd2sq))
        set dxj := FixedIv.add (FixedIv.neg ds) (FixedIv.scaleInt 2 (FixedIv.mul bi.s sd2sq))
        set dyi := FixedIv.mul bj.s sd
        set dyj := FixedIv.mul bi.s sd
        have hdxi : dxi.Contains (dxI si sj d) := by
          unfold dxI
          have h := FixedIv.add_contains hds (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hbjC.1 hsd2sq))
          simpa only [Int.cast_ofNat, mul_assoc] using h
        have hdxj : dxj.Contains (dxJ si sj d) := by
          unfold dxJ
          have h := FixedIv.add_contains (FixedIv.neg_contains hds)
            (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hbiC.1 hsd2sq))
          have hneg : -(si - sj) = sj - si := by ring
          simpa only [Int.cast_ofNat, mul_assoc, hneg] using h
        have hdyi : dyi.Contains (dyI sj d) := FixedIv.mul_contains hbjC.1 hsd
        have hdyj : dyj.Contains (dyJ si d) := FixedIv.mul_contains hbiC.1 hsd
        have heta_res := evalEtaBranchIv_sound hsi_pos.le hsj_pos.le hd0 hd1 heta0 heta1 hetaEq
          hxyz.2.2 hdxi hdxj hdyi hdyj hr2
        set res := evalEtaBranchIv b.z dxi dxj dyi dyj r2
        set nat := evalBoundaryObjIv p bi.s bj.s bi.beta bj.beta b.z sd r2cl ell res.2
        have hnat : nat.Contains (boundaryObj sp si sj (betaOfX Q xi) (betaOfX Q xj) d etaI) :=
          evalBoundaryObjIv_sound hp hbiC.1 hbjC.1 hbiC.2.1 hbjC.2.1 hxyz.2.2 hsd hr2cl hellC heta_res.1
        by_cases hnat_ok : nat.hi ≤ boundRaw
        · exact hnat.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hnat_ok) S_pos_real.le)
        simp only [hnat_ok, ↓reduceIte] at hleaf
        -- MVT branch
        by_cases hmvt_cond : (res.1 != 0 && 0 ≤ b.z.lo && b.z.hi ≤ piLo) = true
        swap
        · simp [hmvt_cond] at hleaf
        simp only [hmvt_cond, ↓reduceIte] at hleaf
        have hmvt_parts : res.1 ≠ 0 ∧ 0 ≤ b.z.lo ∧ b.z.hi ≤ piLo := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hmvt_cond
          exact ⟨hmvt_cond.1.1, hmvt_cond.1.2, hmvt_cond.2⟩
        cases hrIv : FixedIv.sqrt r2 with
        | none => simp [hrIv] at hleaf
        | some rIv =>
          simp only [hrIv] at hleaf
          cases hg : evalGrad3Iv p bi bj sd cd dxi dxj dyi dyj r2 rIv with
          | none => simp [hg] at hleaf
          | some g3 =>
            rcases g3 with ⟨gxi, gxj, gd⟩
            cases hmid : evalBoundaryMidIv p res.1 b with
            | none => simp [hg, hmid] at hleaf
            | some vm =>
              simp only [hg, hmid, decide_eq_true_eq] at hleaf
              -- Helper: every point `(u, v, w) ∈ b` satisfies `SmoothBranchCond` and interval enclosures
              have hpt : ∀ u v w, b.Contains u v w →
                  0 ≤ u ∧ u ≤ Real.pi ∧ 0 ≤ v ∧ v ≤ Real.pi ∧ 0 ≤ w ∧ w ≤ Real.pi ∧
                  SmoothBranchCond res.1 (sOfX Q u) (sOfX Q v) w ∧
                  gxi.Contains (dSmoothBoundaryDxi sp u v w) ∧
                  gxj.Contains (dSmoothBoundaryDxj sp u v w) ∧
                  gd.Contains (dBoundaryDd sp (sOfX Q u) (sOfX Q v) w) := by
                intro u v w huvw
                have hu0 : 0 ≤ u := le_trans (div_nonneg (by exact_mod_cast hxy_parts.1.1) S_pos_real.le) huvw.1.1
                have hupi : u ≤ Real.pi := huvw.1.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hxy_parts.1.2) S_pos_real.le).trans hpiLo_le)
                have hv0 : 0 ≤ v := le_trans (div_nonneg (by exact_mod_cast hxy_parts.2.1) S_pos_real.le) huvw.2.1.1
                have hvpi : v ≤ Real.pi := huvw.2.1.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hxy_parts.2.2) S_pos_real.le).trans hpiLo_le)
                have hw0 : 0 ≤ w := le_trans (div_nonneg (by exact_mod_cast hmvt_parts.2.1) S_pos_real.le) huvw.2.2.1
                have hwpi : w ≤ Real.pi := huvw.2.2.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hmvt_parts.2.2) S_pos_real.le).trans hpiLo_le)
                have hbi' := evalSBetaIv_sound hp hbi huvw.1 hu0 hupi
                have hbj' := evalSBetaIv_sound hp hbj huvw.2.1 hv0 hvpi
                have hsd' := FixedIv.sin_contains huvw.2.2
                have hcd' := FixedIv.cos_contains huvw.2.2
                have hdiv2' : (FixedIv.divPosInt b.z 2).Contains (w / 2) := by
                  simpa only [Int.cast_ofNat] using
                    FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) huvw.2.2
                have hsd2' := FixedIv.sin_contains hdiv2'
                have hsd2sq' := FixedIv.sq_contains hsd2'
                have hds' := FixedIv.sub_contains hbi'.1 hbj'.1
                have hdxi' : dxi.Contains (dxI (sOfX Q u) (sOfX Q v) w) := by
                  unfold dxI
                  have h := FixedIv.add_contains hds' (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hbj'.1 hsd2sq'))
                  simpa only [Int.cast_ofNat, mul_assoc] using h
                have hdxj' : dxj.Contains (dxJ (sOfX Q u) (sOfX Q v) w) := by
                  unfold dxJ
                  have h := FixedIv.add_contains (FixedIv.neg_contains hds')
                    (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hbi'.1 hsd2sq'))
                  convert h using 1; norm_num; ring
                have hdyi' : dyi.Contains (dyI (sOfX Q v) w) := FixedIv.mul_contains hbj'.1 hsd'
                have hdyj' : dyj.Contains (dyJ (sOfX Q u) w) := FixedIv.mul_contains hbi'.1 hsd'
                have hcond' := (heta_res.2 hmvt_parts.1).2 (sOfX Q u) (sOfX Q v) w hdxi' hdxj' hdyi'
                have hr2_pos' : 0 < chordSq (sOfX Q u) (sOfX Q v) w := smoothBranchCond_chordSq_pos hcond'
                have hr2' : r2.Contains (chordSq (sOfX Q u) (sOfX Q v) w) := by
                  unfold chordSq
                  have h := FixedIv.add_contains (FixedIv.sq_contains hds')
                    (FixedIv.scaleInt_contains 4 (FixedIv.mul_contains (FixedIv.mul_contains hbi'.1 hbj'.1) hsd2sq'))
                  simpa only [Int.cast_ofNat, mul_assoc] using h
                have hr' : rIv.Contains (Real.sqrt (chordSq (sOfX Q u) (sOfX Q v) w)) :=
                  (FixedIv.sqrt_contains hrIv hr2').1
                have hg' := evalGrad3Iv_sound hp hg ⟨hbi'.1, hbi'.2.2.1, hbi'.2.2.2⟩
                  ⟨hbj'.1, hbj'.2.2.1, hbj'.2.2.2⟩ hsd' hcd' hdxi' hdxj' hdyi' hdyj' hr2' hr'
                exact ⟨hu0, hupi, hv0, hvpi, hw0, hwpi, hcond', hg'.1, hg'.2.1, hg'.2.2⟩
              have hmid_in : b.Contains ((b.x.midpoint : ℝ) / (S : ℝ))
                  ((b.y.midpoint : ℝ) / (S : ℝ)) ((b.z.midpoint : ℝ) / (S : ℝ)) :=
                ⟨midpoint_contains hox, midpoint_contains hoy, midpoint_contains hoz⟩
              have hmp := hpt _ _ _ hmid_in
              have hvm := evalBoundaryMidIv_sound hp hmid hmp.1 hmp.2.1 hmp.2.2.1 hmp.2.2.2.1
                hmp.2.2.2.2.1 hmp.2.2.2.2.2.1 hmp.2.2.2.2.2.2.1
              have hmvt := mvtUpper3_sound
                (f := smoothBoundaryObj sp res.1)
                (fx := dSmoothBoundaryDxi sp)
                (fy := dSmoothBoundaryDxj sp)
                (fz := fun u v w => dBoundaryDd sp (sOfX Q u) (sOfX Q v) w)
                hvm
                (fun u v w huvw => hasDerivAt_smoothBoundaryObj_xi hQ (hpt u v w huvw).2.2.2.2.2.2.1)
                (fun u v w huvw => hasDerivAt_smoothBoundaryObj_xj hQ (hpt u v w huvw).2.2.2.2.2.2.1)
                (fun u v w huvw => hasDerivAt_smoothBoundaryObj_d (hpt u v w huvw).2.2.2.2.2.2.1)
                (fun u v w huvw => (hpt u v w huvw).2.2.2.2.2.2.2.1)
                (fun u v w huvw => (hpt u v w huvw).2.2.2.2.2.2.2.2.1)
                (fun u v w huvw => (hpt u v w huvw).2.2.2.2.2.2.2.2.2)
                hxyz
              have hcond_self := (heta_res.2 hmvt_parts.1).1
              have hr2_pos_self : 0 < chordSq si sj d := smoothBranchCond_chordSq_pos hcond_self
              have hobj_eq : boundaryObj sp si sj (betaOfX Q xi) (betaOfX Q xj) d etaI =
                  smoothBoundaryObj sp res.1 xi xj d := by
                dsimp only [smoothBoundaryObj]
                rw [hetaEq hr2_pos_self, smoothEtaI_eq_geom hsi_pos.le hsj_pos.le hd0 hd1 hcond_self]
              change boundaryObj sp si sj (betaOfX Q xi) (betaOfX Q xj) d etaI ≤ _
              rw [hobj_eq]
              exact hmvt.trans (div_le_div_of_nonneg_right (by exact_mod_cast hleaf) S_pos_real.le)

private theorem boundaryDomain_in_rootBox {sp : BoundarySpec} {p : BoundaryIv}
    (hp : ValidBoundaryIv sp p) {si sj d etaI : ℝ}
    (hdom : BoundaryDomain sp si sj d etaI) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    ∃ xi xj, (boundaryRootBox p).Contains xi xj d ∧
      xi ≤ xMax Q ∧ xj ≤ xMax Q ∧
      sOfX Q xi = si ∧ betaOfX Q xi = betaOfS Q si ∧
      sOfX Q xj = sj ∧ betaOfX Q xj = betaOfS Q sj := by
  set Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
  have hQ : 1 < Q := hp.q_gt_one
  rcases hdom with ⟨hsi0, hsi1, hsj0, hsj1, hd0, hd1, _, hhi_cond, _, _, _, _⟩
  obtain ⟨xi, ⟨hxi0, hxi1⟩, hsi_eq, hbi_eq⟩ := exists_x_of_s hQ hsi0 hsi1
  obtain ⟨xj, ⟨hxj0, hxj1⟩, hsj_eq, hbj_eq⟩ := exists_x_of_s hQ hsj0 hsj1
  have hbi_le : betaOfS Q si ≤ alphaMax Q := by
    rw [← hbi_eq]; exact (betaOfX_mem hQ hxi0 hxi1).2
  have hbj_le : betaOfS Q sj ≤ alphaMax Q := by
    rw [← hbj_eq]; exact (betaOfX_mem hQ hxj0 hxj1).2
  have hd_le_piHi : d ≤ (piHi : ℝ) / (S : ℝ) := hd1.trans FixedIv.pi_contains.2
  have hd_le_cut : d ≤ (((2 + (p.cutMult : Int)) * p.alpha.hi : Int) : ℝ) / (S : ℝ) := by
    have h1 : d ≤ (2 + (sp.cutMult : ℝ)) * alphaMax Q := by linarith
    have h2 : (0 : ℝ) ≤ 2 + (sp.cutMult : ℝ) := by positivity
    have h3 : (2 + (sp.cutMult : ℝ)) * alphaMax Q ≤
        (2 + (sp.cutMult : ℝ)) * ((p.alpha.hi : ℝ) / (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hp.alpha.2 h2
    have h4 : (2 + (sp.cutMult : ℝ)) * ((p.alpha.hi : ℝ) / (S : ℝ)) =
        (((2 + (p.cutMult : Int)) * p.alpha.hi : Int) : ℝ) / (S : ℝ) := by
      rw [hp.cutMult]; push_cast; ring
    linarith
  have hd_cap : d ≤ ((min piHi ((2 + (p.cutMult : Int)) * p.alpha.hi) : Int) : ℝ) / (S : ℝ) := by
    by_cases hcmp : piHi ≤ (2 + (p.cutMult : Int)) * p.alpha.hi
    · rwa [min_eq_left hcmp]
    · rwa [min_eq_right (le_of_not_ge hcmp)]
  refine ⟨xi, xj, ⟨⟨by dsimp [boundaryRootBox]; simpa using hxi0, hxi1.trans hp.dMax.2⟩,
    ⟨by dsimp [boundaryRootBox]; simpa using hxj0, hxj1.trans hp.dMax.2⟩,
    ⟨by dsimp [boundaryRootBox]; simpa using hd0, hd_cap⟩⟩, hxi1, hxj1, hsi_eq, hbi_eq, hsj_eq, hbj_eq⟩

/-- **Master Unified Boundary Certification Theorem (Explicit Tree)**:
If `checkBoundaryTree sp boundRaw t = true`, then `boundaryObj ≤ boundRaw / S`
for EVERY feasible `(si, sj, d, etaI)` in `BoundaryDomain sp` — covering `C_ij`,
`D_cut`, `C_e2`, and `C_leaf` in one theorem. -/
theorem checkBoundaryTree_sound {sp : BoundarySpec} {boundRaw : Int} {t : BoxTree 3}
    (h : checkBoundaryTree sp boundRaw t = true)
    {si sj d etaI : ℝ} (hdom : BoundaryDomain sp si sj d etaI) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp si sj (betaOfS Q si) (betaOfS Q sj) d etaI ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  unfold checkBoundaryTree at h
  cases hto : sp.toIv with
  | none => simp [hto] at h
  | some p =>
    simp only [hto] at h
    have hp := toIv_sound hto
    obtain ⟨xi, xj, hin, hxi1, hxj1, hsi_eq, hbi_eq, hsj_eq, hbj_eq⟩ :=
      boundaryDomain_in_rootBox hp hdom
    have htree := checkTree3_sound
      (P := fun u v w =>
        u ≤ xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) →
        v ≤ xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) →
        ∀ e, BoundaryDomain sp
          (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u)
          (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w e →
        boundaryObj sp
          (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u)
          (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v)
          (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u)
          (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w e ≤
          (boundRaw : ℝ) / (S : ℝ))
      (fun b hleaf u v w huvw hu hv e hde =>
        boundaryLeafCheck_sound hp hleaf huvw hde hu hv)
      t (boundaryRootBox p) h xi xj d hin hxi1 hxj1 etaI
      (by rwa [hsi_eq, hsj_eq])
    simpa only [hsi_eq, hsj_eq, hbi_eq, hbj_eq] using htree

/-- **Master Unified Boundary Certification Theorem (Adaptive Subdivision)**:
If `autoCheckBoundary sp boundRaw depth = true`, then `boundaryObj ≤ boundRaw / S`
for EVERY feasible `(si, sj, d, etaI)` in `BoundaryDomain sp`. -/
theorem autoCheckBoundary_sound {sp : BoundarySpec} {boundRaw : Int} {depth : Nat}
    (h : autoCheckBoundary sp boundRaw depth = true)
    {si sj d etaI : ℝ} (hdom : BoundaryDomain sp si sj d etaI) :
    let Q : ℝ := (sp.qNum : ℝ) / (sp.qDen : ℝ)
    boundaryObj sp si sj (betaOfS Q si) (betaOfS Q sj) d etaI ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  unfold autoCheckBoundary at h
  cases hto : sp.toIv with
  | none => simp [hto] at h
  | some p =>
    simp only [hto] at h
    have hp := toIv_sound hto
    obtain ⟨xi, xj, hin, hxi1, hxj1, hsi_eq, hbi_eq, hsj_eq, hbj_eq⟩ :=
      boundaryDomain_in_rootBox hp hdom
    have hauto := autoCheck3_sound
      (P := fun u v w =>
        u ≤ xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) →
        v ≤ xMax ((sp.qNum : ℝ) / (sp.qDen : ℝ)) →
        ∀ e, BoundaryDomain sp
          (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u)
          (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w e →
        boundaryObj sp
          (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u)
          (sOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v)
          (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) u)
          (betaOfX ((sp.qNum : ℝ) / (sp.qDen : ℝ)) v) w e ≤
          (boundRaw : ℝ) / (S : ℝ))
      (fun b hleaf u v w huvw hu hv e hde =>
        boundaryLeafCheck_sound hp hleaf huvw hde hu hv)
      depth (boundaryRootBox p) h xi xj d hin hxi1 hxj1 etaI
      (by rwa [hsi_eq, hsj_eq])
    simpa only [hsi_eq, hsj_eq, hbi_eq, hbj_eq] using hauto

end

/-! ### Kernel Self-Check at Actual `N = 30` Radius `U_30 = 218039432 / 10^9` -/

/-- Representative `C_ij` boundary edge specification at actual `U_30 = 218039432 / 10^9`
(`Q_0 = 10^9 / 218039432`, `L = 4`, `p_i = p_j = 1/2`, `l_x = 1/2`, `enforceLo = true`,
`cutMult = 0`, `lMaxSq = 4`). -/
def sampleCijSpecU30 : BoundarySpec where
  qNum := 1000000000
  qDen := 218039432
  L := 4
  pi := 1 / 2
  pj := 1 / 2
  lx := 1 / 2
  le := 0
  p1i := 0
  p1j := 0
  p2i := 0
  p2j := 0
  wi := 0
  wj := 0
  enforceLo := true
  cutMult := 0
  lMaxSq := 4

/-- Representative `D_cut` (`cutMult = 2, enforceLo = false`) specification at actual
`U_30 = 218039432 / 10^9`. -/
def sampleDcutSpecU30 : BoundarySpec where
  qNum := 1000000000
  qDen := 218039432
  L := 4
  pi := 1 / 2
  pj := 1 / 2
  lx := 1 / 2
  le := 0
  p1i := 0
  p1j := 0
  p2i := 0
  p2j := 0
  wi := 0
  wj := 0
  enforceLo := false
  cutMult := 2
  lMaxSq := 4

/-- Uniform binary split tree along the angular separation axis `δ` (axis 2). -/
def splitDeltaTree : Nat → BoxTree 3
  | 0 => .leaf
  | n + 1 => .split ⟨2, by decide⟩ (splitDeltaTree n) (splitDeltaTree n)

/-- Pure-kernel self-check (`decide +kernel`) verifying non-vacuous
numerical tightness of `BoundaryOracle` on `C_ij` at actual `N = 30` scale `U_30 = 218039432/10^9`:
certifies `boundaryObj ≤ -5/4` across the entire 3D feasible domain (true max `-π/2 ≈ -1.5708`). -/
theorem sampleCijSpecU30_certified :
    checkBoundaryTree sampleCijSpecU30 (-(5 * S / 4)) (splitDeltaTree 3) = true := by
  decide +kernel

/-- Real consequence of `sampleCijSpecU30_certified` via `checkBoundaryTree_sound`. -/
theorem sampleCijSpecU30_bound {si sj d etaI : ℝ}
    (hdom : BoundaryDomain sampleCijSpecU30 si sj d etaI) :
    let Q : ℝ := (sampleCijSpecU30.qNum : ℝ) / (sampleCijSpecU30.qDen : ℝ)
    boundaryObj sampleCijSpecU30 si sj (betaOfS Q si) (betaOfS Q sj) d etaI ≤
      (-(5 * S / 4) : Int) / (S : ℝ) :=
  checkBoundaryTree_sound sampleCijSpecU30_certified hdom

end DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
