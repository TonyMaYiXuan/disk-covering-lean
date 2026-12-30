module

public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Exact.CoordinateMVT
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.Geometry.Basic.TriangleChordAngles
public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial
public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section

/-!
Unified exact interval + MVT oracles and analytic lemmas for the remaining
K2 residual primitives:
1. **Face capacity `H_f` (`A_ij`)**: exact `ρ ∈ [0, 1]` quadratic elimination
   plus 2D MVT box-tree certification on `(θ_0, θ_1)` (`θ_0 + θ_1 + θ_2 = π`),
   bridged to inscribed triangles via `TriangleChordAngles`.
2. **Virtual leaf pad triangle `T_pad` (`a = 1`, CCW & CW)**: 3D `(u, v, θ)`
   `FixedIv` + MVT box-tree certification reusing the smooth `atan` branch
   family from `BoundaryOracle`.
3. **Radial chain & cap (`open_chain` and `three_edge_cap`)**: `log ρ` strict
   convexity directly via `SupportCapacityRadial` & `SupportCapacityRadialTwoSevenths`,
   exact shared-chain rational identities (`D_0..D_3`, `b_n`, `x_n²`, `area_n`,
   `κ_3 = 7/20`, `P48`), and 1D/2D `FixedIv` radial checkers.
-/

namespace DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle

open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Exact.CoordinateMVT
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (chordSq dxI dxJ dyI dyJ geomEtaI smoothEtaI SmoothBranchCond
   chordSq_eq_cos dxI_eq_cos dxJ_eq_cos dxI_sq_add_dyI_sq dxJ_sq_add_dyJ_sq
   smoothBranchCond_chordSq_pos smoothEtaI_eq_geom
   hasDerivAt_smoothEtaI_si hasDerivAt_smoothEtaI_sj hasDerivAt_smoothEtaI_d
   hasDerivAt_chordSq_si hasDerivAt_chordSq_sj hasDerivAt_chordSq_d
   evalEtaBranchIv evalEtaBranchIv_sound)
open DiskCovering.Geometry.Basic
open DiskCovering.Geometry.Basic.TriangleChordAngles
open DiskCovering.Geometry.Basic.VectorAngle
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Energy.SupportCapacity

/-! ## Section 1: Face Capacity `H_f` (`A_ij`) -/

/-- Rational specification of a face capacity problem
`H_f(ρ, θ_0, θ_1, θ_2) = ∑ p_k θ_k + (2 ∏ sin θ_k + ∑ l_k sin² θ_k) ρ² + (∑ m_k sin θ_k) ρ`. -/
structure FaceSpec where
  p0 : ℚ
  p1 : ℚ
  p2 : ℚ
  l0 : ℚ
  l1 : ℚ
  l2 : ℚ
  m0 : ℚ
  m1 : ℚ
  m2 : ℚ
  ordered : Bool
  deriving DecidableEq, Repr

/-- Precomputed `FixedIv` face coefficients. -/
structure FaceIv where
  p0 : FixedIv
  p1 : FixedIv
  p2 : FixedIv
  l0 : FixedIv
  l1 : FixedIv
  l2 : FixedIv
  m0 : FixedIv
  m1 : FixedIv
  m2 : FixedIv
  ordered : Bool
  deriving DecidableEq, Repr

def FaceSpec.toIv (sp : FaceSpec) : FaceIv where
  p0 := FixedIv.ofRat sp.p0
  p1 := FixedIv.ofRat sp.p1
  p2 := FixedIv.ofRat sp.p2
  l0 := FixedIv.ofRat sp.l0
  l1 := FixedIv.ofRat sp.l1
  l2 := FixedIv.ofRat sp.l2
  m0 := FixedIv.ofRat sp.m0
  m1 := FixedIv.ofRat sp.m1
  m2 := FixedIv.ofRat sp.m2
  ordered := sp.ordered

/-- Evaluate the quadratic coefficients `(c, a, b)` of `H_f` on `(t0Iv, t1Iv, t2Iv)`. -/
def evalFaceCoeffsIv (p : FaceIv) (t0Iv t1Iv t2Iv : FixedIv) :
    FixedIv × FixedIv × FixedIv :=
  let s0 := FixedIv.sin t0Iv
  let s1 := FixedIv.sin t1Iv
  let s2 := FixedIv.sin t2Iv
  let cIv := FixedIv.add
    (FixedIv.add (FixedIv.mul p.p0 t0Iv) (FixedIv.mul p.p1 t1Iv))
    (FixedIv.mul p.p2 t2Iv)
  let areaIv := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul s0 s1) s2)
  let aIv := FixedIv.add
    (FixedIv.add (FixedIv.add areaIv (FixedIv.mul p.l0 (FixedIv.sq s0)))
      (FixedIv.mul p.l1 (FixedIv.sq s1)))
    (FixedIv.mul p.l2 (FixedIv.sq s2))
  let bIv := FixedIv.add
    (FixedIv.add (FixedIv.mul p.m0 s0) (FixedIv.mul p.m1 s1))
    (FixedIv.mul p.m2 s2)
  (cIv, aIv, bIv)

/-- Component gradient helper `p_k + ρ² (cos 2θ + l_k sin 2θ) + ρ m_k cos θ`. -/
def faceGradCompIv (pk lk mk rhoIv rho2Iv thIv : FixedIv) : FixedIv :=
  let twoTh := FixedIv.scaleInt 2 thIv
  let c2 := FixedIv.cos twoTh
  let s2 := FixedIv.sin twoTh
  let c1 := FixedIv.cos thIv
  let da := FixedIv.add c2 (FixedIv.mul lk s2)
  let db := FixedIv.mul mk c1
  FixedIv.add (FixedIv.add pk (FixedIv.mul rho2Iv da)) (FixedIv.mul rhoIv db)

/-- Single-box 2D leaf checker for `H_f`:
1. Prunes boxes disjoint from the simplex `t0 ≥ 0, t1 ≥ 0, t0 + t1 ≤ π`
   (and `t0 ≤ t1 ≤ π - t0 - t1` when `ordered = true`).
2. Checks natural interval enclosure with `quadMax01UpperIv`.
3. Refines via 2D MVT centered-form on the active branches (`ρ = 0`, `ρ = 1`,
   and interior `ρ* = -b / (2a)` via the envelope theorem when `a < 0`). -/
def faceLeafCheck (p : FaceIv) (boundRaw : Int) (b : Box2) : Bool :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo then true
  else if b.x.hi < 0 || b.y.hi < 0 || piHi < b.x.lo + b.y.lo then true
  else if p.ordered && (b.y.hi < b.x.lo || piHi < b.x.lo + 2 * b.y.lo) then true
  else
    let t2Iv := FixedIv.clamp (FixedIv.sub FixedIv.pi (FixedIv.add b.x b.y)) 0 piHi
    let (cIv, aIv, bIv) := evalFaceCoeffsIv p b.x b.y t2Iv
    let natHi := (FixedIv.add cIv (FixedIv.point (quadMax01UpperIv aIv bIv))).hi
    if natHi ≤ boundRaw then true
    else
      -- Unclamped `t2` for valid MVT derivatives across the entire box `b`
      let t2Full := FixedIv.sub FixedIv.pi (FixedIv.add b.x b.y)
      let xm := FixedIv.point b.x.midpoint
      let ym := FixedIv.point b.y.midpoint
      let tm := FixedIv.sub FixedIv.pi (FixedIv.add xm ym)
      let (cm, am, bm) := evalFaceCoeffsIv p xm ym tm
      -- Branch ρ = 0 (exact affine): `f_0(t0, t1) = p0 t0 + p1 t1 + p2 (π - t0 - t1)`
      let g0x := FixedIv.sub p.p0 p.p2
      let g0y := FixedIv.sub p.p1 p.p2
      if boundRaw < mvtUpper2 cm g0x g0y b then false
      else
        -- Branch ρ = 1: `f_1(t0, t1) = c + a + b`
        let h0 := faceGradCompIv p.p0 p.l0 p.m0 FixedIv.one FixedIv.one b.x
        let h1 := faceGradCompIv p.p1 p.l1 p.m1 FixedIv.one FixedIv.one b.y
        let h2 := faceGradCompIv p.p2 p.l2 p.m2 FixedIv.one FixedIv.one t2Full
        let v1m := FixedIv.add (FixedIv.add cm am) bm
        if boundRaw < mvtUpper2 v1m (FixedIv.sub h0 h2) (FixedIv.sub h1 h2) b then false
        else
          -- Check whether interior `ρ* ∈ (0, 1)` can ever be active on `b`
          let needInt := aIv.lo < 0 && 0 < bIv.hi &&
            (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0
          if !needInt then true
          else
            -- Interior active: require `a < 0` on the ENTIRE box `b` (using unclamped `t2Full`)
            let (_, aFull, bFull) := evalFaceCoeffsIv p b.x b.y t2Full
            if !(aFull.hi < 0) then false
            else
              match FixedIv.div (FixedIv.neg bFull) (FixedIv.scaleInt 2 aFull),
                    FixedIv.div (FixedIv.sq bm) (FixedIv.scaleInt 4 am) with
              | some rhoIv, some quadTerm =>
                let rho2Iv := FixedIv.sq rhoIv
                let k0 := faceGradCompIv p.p0 p.l0 p.m0 rhoIv rho2Iv b.x
                let k1 := faceGradCompIv p.p1 p.l1 p.m1 rhoIv rho2Iv b.y
                let k2 := faceGradCompIv p.p2 p.l2 p.m2 rhoIv rho2Iv t2Full
                let vintm := FixedIv.sub cm quadTerm
                mvtUpper2 vintm (FixedIv.sub k0 k2) (FixedIv.sub k1 k2) b ≤ boundRaw
              | _, _ => false

/-- Canonical root box for `FaceSpec`:
`[0, π/3] × [0, π/2]` when `ordered = true`, else `[0, π] × [0, π]`. -/
def faceRootBox (ordered : Bool) : Box2 :=
  if ordered then
    ⟨⟨0, cdivPos piHi 3⟩, ⟨0, cdivPos piHi 2⟩⟩
  else
    ⟨⟨0, piHi⟩, ⟨0, piHi⟩⟩

/-- Certify a `FaceSpec` upper bound via an explicit 2D `BoxTree 2`. -/
def checkFaceTree (sp : FaceSpec) (boundRaw : Int) (t : BoxTree 2) : Bool :=
  checkTree2 (faceLeafCheck sp.toIv boundRaw) t (faceRootBox sp.ordered)

/-- Self-contained adaptive 2D certification of a `FaceSpec`. -/
def autoCheckFace (sp : FaceSpec) (boundRaw : Int) (depth : Nat) : Bool :=
  autoCheck2 (faceLeafCheck sp.toIv boundRaw) depth (faceRootBox sp.ordered)

/-! ### Exact Real Face Capacity Semantics & Soundness -/

noncomputable section

def faceLinC (sp : FaceSpec) (t0 t1 t2 : ℝ) : ℝ :=
  (sp.p0 : ℝ) * t0 + (sp.p1 : ℝ) * t1 + (sp.p2 : ℝ) * t2

def faceQuadA (sp : FaceSpec) (t0 t1 t2 : ℝ) : ℝ :=
  2 * Real.sin t0 * Real.sin t1 * Real.sin t2 +
    (sp.l0 : ℝ) * Real.sin t0 ^ 2 +
    (sp.l1 : ℝ) * Real.sin t1 ^ 2 +
    (sp.l2 : ℝ) * Real.sin t2 ^ 2

def faceQuadB (sp : FaceSpec) (t0 t1 t2 : ℝ) : ℝ :=
  (sp.m0 : ℝ) * Real.sin t0 + (sp.m1 : ℝ) * Real.sin t1 + (sp.m2 : ℝ) * Real.sin t2

def faceObj (sp : FaceSpec) (ρ t0 t1 t2 : ℝ) : ℝ :=
  faceLinC sp t0 t1 t2 + faceQuadA sp t0 t1 t2 * ρ ^ 2 + faceQuadB sp t0 t1 t2 * ρ

/-- Triangle angle domain for `H_f` (`ordered = true` restricts to `θ_0 ≤ θ_1 ≤ θ_2`). -/
def FaceDomain (ordered : Bool) (ρ t0 t1 t2 : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧
  0 ≤ t0 ∧ 0 ≤ t1 ∧ 0 ≤ t2 ∧
  t0 + t1 + t2 = Real.pi ∧
  (ordered = true → t0 ≤ t1 ∧ t1 ≤ t2)

/-- Fundamental trigonometric triangle identity:
when `t0 + t1 + t2 = π`, `2 sin t0 sin t1 sin t2 = (sin 2t0 + sin 2t1 + sin 2t2) / 2`. -/
theorem two_mul_sin_prod_eq_half_sin_two_sum {t0 t1 t2 : ℝ} (hsum : t0 + t1 + t2 = Real.pi) :
    2 * Real.sin t0 * Real.sin t1 * Real.sin t2 =
      (Real.sin (2 * t0) + Real.sin (2 * t1) + Real.sin (2 * t2)) / 2 := by
  have ht2 : t2 = Real.pi - (t0 + t1) := by linarith
  rw [ht2, Real.sin_pi_sub, show 2 * (Real.pi - (t0 + t1)) = 2 * Real.pi - (2 * t0 + 2 * t1) by ring]
  have h2pi : Real.sin (2 * Real.pi - (2 * t0 + 2 * t1)) = -Real.sin (2 * t0 + 2 * t1) := by
    rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
  rw [h2pi, Real.sin_add (2 * t0) (2 * t1), Real.sin_two_mul t0, Real.sin_two_mul t1,
    Real.cos_two_mul' t0, Real.cos_two_mul' t1, Real.sin_add t0 t1]
  linear_combination
    Real.sin t0 * Real.cos t0 * Real.sin_sq_add_cos_sq t1 +
    Real.sin t1 * Real.cos t1 * Real.sin_sq_add_cos_sq t0

/-- Exact geometric bridge to `TriangleChordAngles`: for any non-degenerate triangle
`(a, b, c)` inscribed in a circle of radius `R ∈ [0, U]`, the three interior angles
satisfy `FaceDomain false (R / U) θ_0 θ_1 θ_2` and each normalized half-chord equals
`(R / U) * sin θ_k`. -/
theorem triangle_inscribed_faceDomain
    {a b c o : Point} {R U : ℝ}
    (hR : 0 ≤ R) (hU : 0 < U) (hRU : R ≤ U)
    (ha : sqDist a o = R ^ 2) (hb : sqDist b o = R ^ 2) (hc : sqDist c o = R ^ 2)
    (hne : cross (vsub b a) (vsub c a) ≠ 0) :
    let t0 := angle (vsub b a) (vsub c a)
    let t1 := angle (vsub c b) (vsub a b)
    let t2 := angle (vsub a c) (vsub b c)
    FaceDomain false (R / U) t0 t1 t2 ∧
      length (vsub b c) / (2 * U) = (R / U) * Real.sin t0 := by
  refine ⟨⟨div_nonneg hR hU.le, (div_le_one hU).mpr hRU,
    (angle_mem_Icc _ _).1, (angle_mem_Icc _ _).1, (angle_mem_Icc _ _).1,
    triangle_angle_sum hne, fun h => by cases h⟩, ?_⟩
  rw [actual_sine hR ha hb hc hne]
  field_simp [hU.ne']

/-- Exact `ρ ∈ [0, 1]` quadratic elimination for `faceObj`. -/
theorem faceObj_le_elim (sp : FaceSpec) {ρ t0 t1 t2 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    faceObj sp ρ t0 t1 t2 ≤
      faceLinC sp t0 t1 t2 + quadMax01 (faceQuadA sp t0 t1 t2) (faceQuadB sp t0 t1 t2) := by
  unfold faceObj
  have h := quad_le_quadMax01 (a := faceQuadA sp t0 t1 t2) (b := faceQuadB sp t0 t1 t2) hρ0 hρ1
  linarith

/-- Component derivative formula `p_k + ρ² (cos 2θ + l_k sin 2θ) + ρ m_k cos θ`. -/
def faceGradComp (pk lk mk rho th : ℝ) : ℝ :=
  pk + rho ^ 2 * (Real.cos (2 * th) + lk * Real.sin (2 * th)) + rho * (mk * Real.cos th)

private theorem hasDerivAt_faceQuadA_t0 (sp : FaceSpec) (t0 t1 : ℝ) :
    HasDerivAt (fun u => faceQuadA sp u t1 (Real.pi - u - t1))
      ((Real.cos (2 * t0) + (sp.l0 : ℝ) * Real.sin (2 * t0)) -
        (Real.cos (2 * (Real.pi - t0 - t1)) +
          (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - t1)))) t0 := by
  have heq : (fun u => faceQuadA sp u t1 (Real.pi - u - t1)) =
      (fun u => (Real.sin (2 * u) + Real.sin (2 * t1) +
        Real.sin (2 * (Real.pi - u - t1))) / 2 +
        (sp.l0 : ℝ) * Real.sin u ^ 2 + (sp.l1 : ℝ) * Real.sin t1 ^ 2 +
        (sp.l2 : ℝ) * Real.sin (Real.pi - u - t1) ^ 2) := by
    funext u
    unfold faceQuadA
    rw [two_mul_sin_prod_eq_half_sin_two_sum (by ring)]
  rw [heq]
  have hu2 : HasDerivAt (fun u => 2 * u) 2 t0 := by
    simpa using (hasDerivAt_id t0).const_mul 2
  have ht2 : HasDerivAt (fun u => Real.pi - u - t1) (-1) t0 := by
    have h := ((hasDerivAt_const t0 Real.pi).sub (hasDerivAt_id t0)).sub_const t1
    exact h.congr_deriv (by ring)
  have ht22 : HasDerivAt (fun u => 2 * (Real.pi - u - t1)) (-2) t0 := by
    have h := ht2.const_mul 2
    exact h.congr_deriv (by ring)
  have harea : HasDerivAt (fun u => (Real.sin (2 * u) + Real.sin (2 * t1) +
      Real.sin (2 * (Real.pi - u - t1))) / 2)
      (Real.cos (2 * t0) - Real.cos (2 * (Real.pi - t0 - t1))) t0 := by
    have h1 := ((hu2.sin.add_const (Real.sin (2 * t1))).add ht22.sin).div_const 2
    exact h1.congr_deriv (by ring)
  have hl0 : HasDerivAt (fun u => (sp.l0 : ℝ) * Real.sin u ^ 2)
      ((sp.l0 : ℝ) * Real.sin (2 * t0)) t0 := by
    have h := ((Real.hasDerivAt_sin t0).pow 2).const_mul (sp.l0 : ℝ)
    apply h.congr_deriv
    rw [Real.sin_two_mul]; ring
  have hl2 : HasDerivAt (fun u => (sp.l2 : ℝ) * Real.sin (Real.pi - u - t1) ^ 2)
      (-((sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - t1)))) t0 := by
    have h := ((ht2.sin).pow 2).const_mul (sp.l2 : ℝ)
    apply h.congr_deriv
    rw [Real.sin_two_mul]; ring
  have htot := ((harea.add hl0).add_const ((sp.l1 : ℝ) * Real.sin t1 ^ 2)).add hl2
  exact htot.congr_deriv (by ring)

private theorem hasDerivAt_faceQuadA_t1 (sp : FaceSpec) (t0 t1 : ℝ) :
    HasDerivAt (fun v => faceQuadA sp t0 v (Real.pi - t0 - v))
      ((Real.cos (2 * t1) + (sp.l1 : ℝ) * Real.sin (2 * t1)) -
        (Real.cos (2 * (Real.pi - t0 - t1)) +
          (sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - t1)))) t1 := by
  have heq : (fun v => faceQuadA sp t0 v (Real.pi - t0 - v)) =
      (fun v => (Real.sin (2 * t0) + Real.sin (2 * v) +
        Real.sin (2 * (Real.pi - t0 - v))) / 2 +
        (sp.l0 : ℝ) * Real.sin t0 ^ 2 + (sp.l1 : ℝ) * Real.sin v ^ 2 +
        (sp.l2 : ℝ) * Real.sin (Real.pi - t0 - v) ^ 2) := by
    funext v
    unfold faceQuadA
    rw [two_mul_sin_prod_eq_half_sin_two_sum (by ring)]
  rw [heq]
  have hv2 : HasDerivAt (fun v => 2 * v) 2 t1 := by
    simpa using (hasDerivAt_id t1).const_mul 2
  have ht2 : HasDerivAt (fun v => Real.pi - t0 - v) (-1) t1 := by
    have h := (hasDerivAt_const t1 (Real.pi - t0)).sub (hasDerivAt_id t1)
    exact h.congr_deriv (by ring)
  have ht22 : HasDerivAt (fun v => 2 * (Real.pi - t0 - v)) (-2) t1 := by
    have h := ht2.const_mul 2
    exact h.congr_deriv (by ring)
  have harea : HasDerivAt (fun v => (Real.sin (2 * t0) + Real.sin (2 * v) +
      Real.sin (2 * (Real.pi - t0 - v))) / 2)
      (Real.cos (2 * t1) - Real.cos (2 * (Real.pi - t0 - t1))) t1 := by
    have h1 := (((hasDerivAt_const t1 (Real.sin (2 * t0))).add hv2.sin).add ht22.sin).div_const 2
    exact h1.congr_deriv (by ring)
  have hl1 : HasDerivAt (fun v => (sp.l1 : ℝ) * Real.sin v ^ 2)
      ((sp.l1 : ℝ) * Real.sin (2 * t1)) t1 := by
    have h := ((Real.hasDerivAt_sin t1).pow 2).const_mul (sp.l1 : ℝ)
    apply h.congr_deriv
    rw [Real.sin_two_mul]; ring
  have hl2 : HasDerivAt (fun v => (sp.l2 : ℝ) * Real.sin (Real.pi - t0 - v) ^ 2)
      (-((sp.l2 : ℝ) * Real.sin (2 * (Real.pi - t0 - t1)))) t1 := by
    have h := ((ht2.sin).pow 2).const_mul (sp.l2 : ℝ)
    apply h.congr_deriv
    rw [Real.sin_two_mul]; ring
  have htot := ((harea.add_const ((sp.l0 : ℝ) * Real.sin t0 ^ 2)).add hl1).add hl2
  exact htot.congr_deriv (by ring)

private theorem hasDerivAt_faceQuadB_t0 (sp : FaceSpec) (t0 t1 : ℝ) :
    HasDerivAt (fun u => faceQuadB sp u t1 (Real.pi - u - t1))
      ((sp.m0 : ℝ) * Real.cos t0 - (sp.m2 : ℝ) * Real.cos (Real.pi - t0 - t1)) t0 := by
  have ht2 : HasDerivAt (fun u => Real.pi - u - t1) (-1) t0 := by
    have h := ((hasDerivAt_const t0 Real.pi).sub (hasDerivAt_id t0)).sub_const t1
    exact h.congr_deriv (by ring)
  have h0 := (Real.hasDerivAt_sin t0).const_mul (sp.m0 : ℝ)
  have h2 := (ht2.sin).const_mul (sp.m2 : ℝ)
  have htot := (h0.add_const ((sp.m1 : ℝ) * Real.sin t1)).add h2
  exact htot.congr_deriv (by ring)

private theorem hasDerivAt_faceQuadB_t1 (sp : FaceSpec) (t0 t1 : ℝ) :
    HasDerivAt (fun v => faceQuadB sp t0 v (Real.pi - t0 - v))
      ((sp.m1 : ℝ) * Real.cos t1 - (sp.m2 : ℝ) * Real.cos (Real.pi - t0 - t1)) t1 := by
  have ht2 : HasDerivAt (fun v => Real.pi - t0 - v) (-1) t1 := by
    have h := (hasDerivAt_const t1 (Real.pi - t0)).sub (hasDerivAt_id t1)
    exact h.congr_deriv (by ring)
  have h1 := (Real.hasDerivAt_sin t1).const_mul (sp.m1 : ℝ)
  have h2 := (ht2.sin).const_mul (sp.m2 : ℝ)
  have htot := ((hasDerivAt_const t1 ((sp.m0 : ℝ) * Real.sin t0)).add h1).add h2
  exact htot.congr_deriv (by ring)

private theorem hasDerivAt_faceLinC_t0 (sp : FaceSpec) (t0 t1 : ℝ) :
    HasDerivAt (fun u => faceLinC sp u t1 (Real.pi - u - t1))
      ((sp.p0 : ℝ) - (sp.p2 : ℝ)) t0 := by
  have ht2 : HasDerivAt (fun u => Real.pi - u - t1) (-1) t0 := by
    have h := ((hasDerivAt_const t0 Real.pi).sub (hasDerivAt_id t0)).sub_const t1
    exact h.congr_deriv (by ring)
  have h0 := (hasDerivAt_id t0).const_mul (sp.p0 : ℝ)
  have h2 := ht2.const_mul (sp.p2 : ℝ)
  have htot := (h0.add_const ((sp.p1 : ℝ) * t1)).add h2
  exact htot.congr_deriv (by ring)

private theorem hasDerivAt_faceLinC_t1 (sp : FaceSpec) (t0 t1 : ℝ) :
    HasDerivAt (fun v => faceLinC sp t0 v (Real.pi - t0 - v))
      ((sp.p1 : ℝ) - (sp.p2 : ℝ)) t1 := by
  have ht2 : HasDerivAt (fun v => Real.pi - t0 - v) (-1) t1 := by
    have h := (hasDerivAt_const t1 (Real.pi - t0)).sub (hasDerivAt_id t1)
    exact h.congr_deriv (by ring)
  have h1 := (hasDerivAt_id t1).const_mul (sp.p1 : ℝ)
  have h2 := ht2.const_mul (sp.p2 : ℝ)
  have htot := ((hasDerivAt_const t1 ((sp.p0 : ℝ) * t0)).add h1).add h2
  exact htot.congr_deriv (by ring)

private theorem hasDerivAt_faceInt_t0 (sp : FaceSpec) {t0 t1 : ℝ}
    (ha : faceQuadA sp t0 t1 (Real.pi - t0 - t1) ≠ 0) :
    let t2 := Real.pi - t0 - t1
    let rho := -faceQuadB sp t0 t1 t2 / (2 * faceQuadA sp t0 t1 t2)
    HasDerivAt (fun u => faceLinC sp u t1 (Real.pi - u - t1) -
        faceQuadB sp u t1 (Real.pi - u - t1) ^ 2 /
          (4 * faceQuadA sp u t1 (Real.pi - u - t1)))
      (faceGradComp (sp.p0 : ℝ) (sp.l0 : ℝ) (sp.m0 : ℝ) rho t0 -
        faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) rho t2) t0 := by
  have hc := hasDerivAt_faceLinC_t0 sp t0 t1
  have ha' := hasDerivAt_faceQuadA_t0 sp t0 t1
  have hb' := hasDerivAt_faceQuadB_t0 sp t0 t1
  have h4a : 4 * faceQuadA sp t0 t1 (Real.pi - t0 - t1) ≠ 0 := mul_ne_zero (by norm_num) ha
  have hq := (hb'.pow 2).div (ha'.const_mul 4) h4a
  have htot := hc.sub hq
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => ?_)).congr_deriv ?_
  · dsimp only [Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
  · dsimp only [Pi.pow_apply, faceGradComp]
    field_simp [ha]
    ring

private theorem hasDerivAt_faceInt_t1 (sp : FaceSpec) {t0 t1 : ℝ}
    (ha : faceQuadA sp t0 t1 (Real.pi - t0 - t1) ≠ 0) :
    let t2 := Real.pi - t0 - t1
    let rho := -faceQuadB sp t0 t1 t2 / (2 * faceQuadA sp t0 t1 t2)
    HasDerivAt (fun v => faceLinC sp t0 v (Real.pi - t0 - v) -
        faceQuadB sp t0 v (Real.pi - t0 - v) ^ 2 /
          (4 * faceQuadA sp t0 v (Real.pi - t0 - v)))
      (faceGradComp (sp.p1 : ℝ) (sp.l1 : ℝ) (sp.m1 : ℝ) rho t1 -
        faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) rho t2) t1 := by
  have hc := hasDerivAt_faceLinC_t1 sp t0 t1
  have ha' := hasDerivAt_faceQuadA_t1 sp t0 t1
  have hb' := hasDerivAt_faceQuadB_t1 sp t0 t1
  have h4a : 4 * faceQuadA sp t0 t1 (Real.pi - t0 - t1) ≠ 0 := mul_ne_zero (by norm_num) ha
  have hq := (hb'.pow 2).div (ha'.const_mul 4) h4a
  have htot := hc.sub hq
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => ?_)).congr_deriv ?_
  · dsimp only [Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
  · dsimp only [Pi.pow_apply, faceGradComp]
    field_simp [ha]
    ring

private theorem evalFaceCoeffsIv_sound (sp : FaceSpec)
    {t0Iv t1Iv t2Iv : FixedIv} {t0 t1 t2 : ℝ}
    (ht0 : t0Iv.Contains t0) (ht1 : t1Iv.Contains t1) (ht2 : t2Iv.Contains t2) :
    let res := evalFaceCoeffsIv sp.toIv t0Iv t1Iv t2Iv
    res.1.Contains (faceLinC sp t0 t1 t2) ∧
    res.2.1.Contains (faceQuadA sp t0 t1 t2) ∧
    res.2.2.Contains (faceQuadB sp t0 t1 t2) := by
  unfold evalFaceCoeffsIv faceLinC faceQuadA faceQuadB FaceSpec.toIv
  have hs0 := FixedIv.sin_contains ht0
  have hs1 := FixedIv.sin_contains ht1
  have hs2 := FixedIv.sin_contains ht2
  refine ⟨?_, ?_, ?_⟩
  · exact FixedIv.add_contains
      (FixedIv.add_contains (FixedIv.mul_contains (FixedIv.ofRat_contains sp.p0) ht0)
        (FixedIv.mul_contains (FixedIv.ofRat_contains sp.p1) ht1))
      (FixedIv.mul_contains (FixedIv.ofRat_contains sp.p2) ht2)
  · have harea := FixedIv.scaleInt_contains 2 (FixedIv.mul_contains (FixedIv.mul_contains hs0 hs1) hs2)
    have htot := FixedIv.add_contains
      (FixedIv.add_contains
        (FixedIv.add_contains harea (FixedIv.mul_contains (FixedIv.ofRat_contains sp.l0) (FixedIv.sq_contains hs0)))
        (FixedIv.mul_contains (FixedIv.ofRat_contains sp.l1) (FixedIv.sq_contains hs1)))
      (FixedIv.mul_contains (FixedIv.ofRat_contains sp.l2) (FixedIv.sq_contains hs2))
    simpa only [Int.cast_ofNat, mul_assoc] using htot
  · exact FixedIv.add_contains
      (FixedIv.add_contains (FixedIv.mul_contains (FixedIv.ofRat_contains sp.m0) hs0)
        (FixedIv.mul_contains (FixedIv.ofRat_contains sp.m1) hs1))
      (FixedIv.mul_contains (FixedIv.ofRat_contains sp.m2) hs2)

private theorem faceGradCompIv_sound {pkIv lkIv mkIv rhoIv rho2Iv thIv : FixedIv}
    {pk lk mk rho th : ℝ}
    (hpk : pkIv.Contains pk) (hlk : lkIv.Contains lk) (hmk : mkIv.Contains mk)
    (hrho : rhoIv.Contains rho) (hrho2 : rho2Iv.Contains (rho ^ 2)) (hth : thIv.Contains th) :
    (faceGradCompIv pkIv lkIv mkIv rhoIv rho2Iv thIv).Contains (faceGradComp pk lk mk rho th) := by
  unfold faceGradCompIv faceGradComp
  have h2t : (FixedIv.scaleInt 2 thIv).Contains (2 * th) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hth
  have hc2 := FixedIv.cos_contains h2t
  have hs2 := FixedIv.sin_contains h2t
  have hc1 := FixedIv.cos_contains hth
  exact FixedIv.add_contains
    (FixedIv.add_contains hpk (FixedIv.mul_contains hrho2 (FixedIv.add_contains hc2 (FixedIv.mul_contains hlk hs2))))
    (FixedIv.mul_contains hrho (FixedIv.mul_contains hmk hc1))

theorem faceLeafCheck_sound (sp : FaceSpec) {boundRaw : Int} {b : Box2}
    (hleaf : faceLeafCheck sp.toIv boundRaw b = true)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain sp.ordered ρ t0 t1 t2) (hb : b.Contains t0 t1) :
    faceObj sp ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
  rcases hdom with ⟨hρ0, hρ1, ht0, ht1, ht2, hsum, hord⟩
  have ht2_eq : t2 = Real.pi - t0 - t1 := by linarith
  have hox : b.x.lo ≤ b.x.hi := by
    have h1 := (contains_iff_mul b.x t0).mp hb.1
    exact_mod_cast (by linarith : (b.x.lo : ℝ) ≤ b.x.hi)
  have hoy : b.y.lo ≤ b.y.hi := by
    have h1 := (contains_iff_mul b.y t1).mp hb.2
    exact_mod_cast (by linarith : (b.y.lo : ℝ) ≤ b.y.hi)
  have hnot_empty : (b.x.hi < b.x.lo || b.y.hi < b.y.lo) = false := by
    simp [not_lt.mpr hox, not_lt.mpr hoy]
  have hx_hi_nn : 0 ≤ b.x.hi := by
    have : (0 : ℝ) ≤ (b.x.hi : ℝ) / (S : ℝ) := ht0.trans hb.1.2
    have h3 : (0 : ℝ) ≤ (b.x.hi : ℝ) := by
      nlinarith [S_pos_real, div_mul_cancel₀ (b.x.hi : ℝ) S_ne_zero_real]
    exact_mod_cast h3
  have hy_hi_nn : 0 ≤ b.y.hi := by
    have : (0 : ℝ) ≤ (b.y.hi : ℝ) / (S : ℝ) := ht1.trans hb.2.2
    have h3 : (0 : ℝ) ≤ (b.y.hi : ℝ) := by
      nlinarith [S_pos_real, div_mul_cancel₀ (b.y.hi : ℝ) S_ne_zero_real]
    exact_mod_cast h3
  have hxy_le_pi : b.x.lo + b.y.lo ≤ piHi := by
    have h1 : ((b.x.lo + b.y.lo : Int) : ℝ) / (S : ℝ) ≤ t0 + t1 := by
      push_cast; rw [add_div]; linarith [hb.1.1, hb.2.1]
    have h2 : t0 + t1 ≤ (piHi : ℝ) / (S : ℝ) := (by linarith : t0 + t1 ≤ Real.pi).trans FixedIv.pi_contains.2
    have h3 : ((b.x.lo + b.y.lo : Int) : ℝ) ≤ (piHi : ℝ) := by
      have := h1.trans h2
      exact (div_le_div_iff_of_pos_right S_pos_real).mp this
    exact_mod_cast h3
  have hnot_dom : (b.x.hi < 0 || b.y.hi < 0 || piHi < b.x.lo + b.y.lo) = false := by
    simp [not_lt.mpr hx_hi_nn, not_lt.mpr hy_hi_nn, not_lt.mpr hxy_le_pi]
  have hnot_ord : (sp.toIv.ordered && (b.y.hi < b.x.lo || piHi < b.x.lo + 2 * b.y.lo)) = false := by
    cases ho : sp.ordered
    · simp [FaceSpec.toIv, ho]
    · obtain ⟨h01, h12⟩ := hord ho
      have hle1 : b.x.lo ≤ b.y.hi := by
        have h1 : (b.x.lo : ℝ) / (S : ℝ) ≤ (b.y.hi : ℝ) / (S : ℝ) := by linarith [hb.1.1, hb.2.2]
        exact_mod_cast (div_le_div_iff_of_pos_right S_pos_real).mp h1
      have hle2 : b.x.lo + 2 * b.y.lo ≤ piHi := by
        have h1 : ((b.x.lo + 2 * b.y.lo : Int) : ℝ) / (S : ℝ) ≤ t0 + 2 * t1 := by
          push_cast; rw [add_div, mul_div_assoc]; linarith [hb.1.1, hb.2.1]
        have h2 : t0 + 2 * t1 ≤ (piHi : ℝ) / (S : ℝ) :=
          (by linarith : t0 + 2 * t1 ≤ Real.pi).trans FixedIv.pi_contains.2
        exact_mod_cast (div_le_div_iff_of_pos_right S_pos_real).mp (h1.trans h2)
      simp [FaceSpec.toIv, ho, not_lt.mpr hle1, not_lt.mpr hle2]
  dsimp only [faceLeafCheck] at hleaf
  simp only [hnot_empty, hnot_dom, hnot_ord, Bool.false_eq_true, ↓reduceIte] at hleaf
  set t2Full := FixedIv.sub FixedIv.pi (FixedIv.add b.x b.y)
  set t2Iv := FixedIv.clamp t2Full 0 piHi
  have ht2Full : t2Full.Contains t2 := by
    have h := FixedIv.sub_contains FixedIv.pi_contains (FixedIv.add_contains hb.1 hb.2)
    convert h using 1; linarith
  have ht2Iv : t2Iv.Contains t2 :=
    FixedIv.clamp_contains ht2Full (by simpa using ht2) ((by linarith : t2 ≤ Real.pi).trans FixedIv.pi_contains.2)
  have hcoeff := evalFaceCoeffsIv_sound sp hb.1 hb.2 ht2Iv
  set coeffs := evalFaceCoeffsIv sp.toIv b.x b.y t2Iv
  set cIv := coeffs.1
  set aIv := coeffs.2.1
  set bIv := coeffs.2.2
  by_cases hnat : (FixedIv.add cIv (FixedIv.point (quadMax01UpperIv aIv bIv))).hi ≤ boundRaw
  · have hq := quadMax01UpperIv_sound hcoeff.2.1 hcoeff.2.2 hρ0 hρ1
    have hadd := FixedIv.add_contains hcoeff.1 (FixedIv.point_contains (quadMax01UpperIv aIv bIv))
    have hle : faceObj sp ρ t0 t1 t2 ≤
        faceLinC sp t0 t1 t2 + (quadMax01UpperIv aIv bIv : ℝ) / (S : ℝ) := by
      unfold faceObj; linarith
    exact hle.trans (hadd.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hnat) S_pos_real.le))
  simp only [hnat, ↓reduceIte] at hleaf
  -- MVT refinement
  set mx : ℝ := (b.x.midpoint : ℝ) / (S : ℝ)
  set my : ℝ := (b.y.midpoint : ℝ) / (S : ℝ)
  set mt2 : ℝ := Real.pi - mx - my
  have hmx : (FixedIv.point b.x.midpoint).Contains mx := FixedIv.point_contains _
  have hmy : (FixedIv.point b.y.midpoint).Contains my := FixedIv.point_contains _
  have htm : (FixedIv.sub FixedIv.pi (FixedIv.add (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint))).Contains mt2 := by
    have h := FixedIv.sub_contains FixedIv.pi_contains (FixedIv.add_contains hmx hmy)
    convert h using 1; linarith
  have hcm := evalFaceCoeffsIv_sound sp hmx hmy htm
  set cm := (evalFaceCoeffsIv sp.toIv (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint)
    (FixedIv.sub FixedIv.pi (FixedIv.add (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint)))).1
  set am := (evalFaceCoeffsIv sp.toIv (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint)
    (FixedIv.sub FixedIv.pi (FixedIv.add (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint)))).2.1
  set bm := (evalFaceCoeffsIv sp.toIv (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint)
    (FixedIv.sub FixedIv.pi (FixedIv.add (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint)))).2.2
  -- Branch ρ = 0
  set g0x := FixedIv.sub sp.toIv.p0 sp.toIv.p2
  set g0y := FixedIv.sub sp.toIv.p1 sp.toIv.p2
  by_cases hb0 : boundRaw < mvtUpper2 cm g0x g0y b
  · simp [hb0] at hleaf
  simp only [hb0, ↓reduceIte] at hleaf
  have h0_le : faceLinC sp t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
    rw [ht2_eq]
    have hm := mvtUpper2_sound
      (f := fun u v => faceLinC sp u v (Real.pi - u - v))
      (fx := fun _ _ => (sp.p0 : ℝ) - (sp.p2 : ℝ))
      (fy := fun _ _ => (sp.p1 : ℝ) - (sp.p2 : ℝ))
      hcm.1
      (fun u v _ => hasDerivAt_faceLinC_t0 sp u v)
      (fun u v _ => hasDerivAt_faceLinC_t1 sp u v)
      (fun _ _ _ => FixedIv.sub_contains (FixedIv.ofRat_contains sp.p0) (FixedIv.ofRat_contains sp.p2))
      (fun _ _ _ => FixedIv.sub_contains (FixedIv.ofRat_contains sp.p1) (FixedIv.ofRat_contains sp.p2))
      hb
    exact hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast (not_lt.mp hb0)) S_pos_real.le)
  -- Branch ρ = 1
  set h0 := faceGradCompIv sp.toIv.p0 sp.toIv.l0 sp.toIv.m0 FixedIv.one FixedIv.one b.x
  set h1 := faceGradCompIv sp.toIv.p1 sp.toIv.l1 sp.toIv.m1 FixedIv.one FixedIv.one b.y
  set h2 := faceGradCompIv sp.toIv.p2 sp.toIv.l2 sp.toIv.m2 FixedIv.one FixedIv.one t2Full
  set v1m := FixedIv.add (FixedIv.add cm am) bm
  by_cases hb1 : boundRaw < mvtUpper2 v1m (FixedIv.sub h0 h2) (FixedIv.sub h1 h2) b
  · simp [hb1] at hleaf
  simp only [hb1, ↓reduceIte] at hleaf
  have h1_le : faceLinC sp t0 t1 t2 + faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2 ≤
      (boundRaw : ℝ) / (S : ℝ) := by
    rw [ht2_eq]
    have hvm1 : v1m.Contains (faceLinC sp mx my mt2 + faceQuadA sp mx my mt2 + faceQuadB sp mx my mt2) :=
      FixedIv.add_contains (FixedIv.add_contains hcm.1 hcm.2.1) hcm.2.2
    have ht2_in : ∀ u v, b.Contains u v → t2Full.Contains (Real.pi - u - v) := fun u v huv => by
      have h := FixedIv.sub_contains FixedIv.pi_contains (FixedIv.add_contains huv.1 huv.2)
      convert h using 1; ring
    have hm := mvtUpper2_sound
      (f := fun u v => faceLinC sp u v (Real.pi - u - v) +
        faceQuadA sp u v (Real.pi - u - v) + faceQuadB sp u v (Real.pi - u - v))
      (fx := fun u v => faceGradComp (sp.p0 : ℝ) (sp.l0 : ℝ) (sp.m0 : ℝ) 1 u -
        faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) 1 (Real.pi - u - v))
      (fy := fun u v => faceGradComp (sp.p1 : ℝ) (sp.l1 : ℝ) (sp.m1 : ℝ) 1 v -
        faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) 1 (Real.pi - u - v))
      hvm1
      (fun u v _ => by
        have h := ((hasDerivAt_faceLinC_t0 sp u v).add (hasDerivAt_faceQuadA_t0 sp u v)).add
          (hasDerivAt_faceQuadB_t0 sp u v)
        apply h.congr_deriv; unfold faceGradComp; ring)
      (fun u v _ => by
        have h := ((hasDerivAt_faceLinC_t1 sp u v).add (hasDerivAt_faceQuadA_t1 sp u v)).add
          (hasDerivAt_faceQuadB_t1 sp u v)
        apply h.congr_deriv; unfold faceGradComp; ring)
      (fun u v huv => FixedIv.sub_contains
        (faceGradCompIv_sound (FixedIv.ofRat_contains _) (FixedIv.ofRat_contains _)
          (FixedIv.ofRat_contains _) FixedIv.one_contains (by simpa using FixedIv.one_contains) huv.1)
        (faceGradCompIv_sound (FixedIv.ofRat_contains _) (FixedIv.ofRat_contains _)
          (FixedIv.ofRat_contains _) FixedIv.one_contains (by simpa using FixedIv.one_contains) (ht2_in u v huv)))
      (fun u v huv => FixedIv.sub_contains
        (faceGradCompIv_sound (FixedIv.ofRat_contains _) (FixedIv.ofRat_contains _)
          (FixedIv.ofRat_contains _) FixedIv.one_contains (by simpa using FixedIv.one_contains) huv.2)
        (faceGradCompIv_sound (FixedIv.ofRat_contains _) (FixedIv.ofRat_contains _)
          (FixedIv.ofRat_contains _) FixedIv.one_contains (by simpa using FixedIv.one_contains) (ht2_in u v huv)))
      hb
    exact hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast (not_lt.mp hb1)) S_pos_real.le)
  -- Combine with `faceObj_le_elim`
  have helim := faceObj_le_elim sp (t0 := t0) (t1 := t1) (t2 := t2) hρ0 hρ1
  unfold quadMax01 at helim
  by_cases hint_real : faceQuadA sp t0 t1 t2 < 0 ∧ 0 ≤ faceQuadB sp t0 t1 t2 ∧
      faceQuadB sp t0 t1 t2 + 2 * faceQuadA sp t0 t1 t2 ≤ 0
  · obtain ⟨ha_neg, hb_nn, hba_le⟩ := hint_real
    by_cases hb0_eq : faceQuadB sp t0 t1 t2 = 0
    · have h0 : -(faceQuadB sp t0 t1 t2) ^ 2 / (4 * faceQuadA sp t0 t1 t2) = 0 := by
        rw [hb0_eq]; simp
      have hle : faceObj sp ρ t0 t1 t2 ≤
          max (faceLinC sp t0 t1 t2) (faceLinC sp t0 t1 t2 + faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) := by
        simp only [ha_neg, hb_nn, hba_le, and_self, ↓reduceIte, h0] at helim
        rcases le_total (0 : ℝ) (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) with hc | hc
        · have hm : max (0 : ℝ) (max (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) 0) =
              faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2 := by
            rw [max_eq_left hc, max_eq_right hc]
          rw [hm] at helim; exact le_trans (by linarith) (le_max_right _ _)
        · have hm : max (0 : ℝ) (max (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) 0) = 0 := by
            rw [max_eq_right hc, max_self]
          rw [hm] at helim; exact le_trans (by linarith) (le_max_left _ _)
      exact hle.trans (max_le h0_le h1_le)
    · by_cases hba_eq : faceQuadB sp t0 t1 t2 + 2 * faceQuadA sp t0 t1 t2 = 0
      · have h1 : -(faceQuadB sp t0 t1 t2) ^ 2 / (4 * faceQuadA sp t0 t1 t2) =
            faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2 := by
          have hb_eq : faceQuadB sp t0 t1 t2 = -2 * faceQuadA sp t0 t1 t2 := by linarith
          rw [hb_eq]; field_simp [ha_neg.ne]; ring
        have hle : faceObj sp ρ t0 t1 t2 ≤
            max (faceLinC sp t0 t1 t2) (faceLinC sp t0 t1 t2 + faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) := by
          simp only [ha_neg, hb_nn, hba_le, and_self, ↓reduceIte, h1, max_self] at helim
          rcases le_total (0 : ℝ) (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) with hc | hc
          · rw [max_eq_right hc] at helim; exact le_trans (by linarith) (le_max_right _ _)
          · rw [max_eq_left hc] at helim; exact le_trans (by linarith) (le_max_left _ _)
        exact hle.trans (max_le h0_le h1_le)
      · have hb_pos : 0 < faceQuadB sp t0 t1 t2 := lt_of_le_of_ne hb_nn (Ne.symm hb0_eq)
        have hba_neg : faceQuadB sp t0 t1 t2 + 2 * faceQuadA sp t0 t1 t2 < 0 :=
          lt_of_le_of_ne hba_le hba_eq
        have ha_lo : aIv.lo < 0 := by
          have h1 : (aIv.lo : ℝ) / (S : ℝ) < 0 := lt_of_le_of_lt hcoeff.2.1.1 ha_neg
          have h2 : (aIv.lo : ℝ) < 0 := by nlinarith [S_pos_real, div_mul_cancel₀ (aIv.lo : ℝ) S_ne_zero_real]
          exact_mod_cast h2
        have hb_hi : 0 < bIv.hi := by
          have h1 : 0 < (bIv.hi : ℝ) / (S : ℝ) := lt_of_lt_of_le hb_pos hcoeff.2.2.2
          have h2 : 0 < (bIv.hi : ℝ) := by nlinarith [S_pos_real, div_mul_cancel₀ (bIv.hi : ℝ) S_ne_zero_real]
          exact_mod_cast h2
        have hba_iv : (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).Contains
            (faceQuadB sp t0 t1 t2 + 2 * faceQuadA sp t0 t1 t2) := by
          have h := FixedIv.add_contains hcoeff.2.2 (FixedIv.scaleInt_contains 2 hcoeff.2.1)
          simpa only [Int.cast_ofNat] using h
        have hba_lo : (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0 := by
          have h1 : ((FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo : ℝ) / (S : ℝ) < 0 :=
            lt_of_le_of_lt hba_iv.1 hba_neg
          have h2 : ((FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo : ℝ) < 0 := by
            nlinarith [S_pos_real, div_mul_cancel₀ ((FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo : ℝ) S_ne_zero_real]
          exact_mod_cast h2
        have hneed : (aIv.lo < 0 && 0 < bIv.hi &&
            (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0) = true := by
          simp [ha_lo, hb_hi, hba_lo]
        simp only [hneed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
        set aFull := (evalFaceCoeffsIv sp.toIv b.x b.y t2Full).2.1
        set bFull := (evalFaceCoeffsIv sp.toIv b.x b.y t2Full).2.2
        by_cases haf : aFull.hi < 0
        swap
        · simp [haf] at hleaf
        simp only [haf, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
        cases hrho_div : FixedIv.div (FixedIv.neg bFull) (FixedIv.scaleInt 2 aFull) with
        | none => simp [hrho_div] at hleaf
        | some rhoIv =>
          cases hq_div : FixedIv.div (FixedIv.sq bm) (FixedIv.scaleInt 4 am) with
          | none => simp [hrho_div, hq_div] at hleaf
          | some quadTerm =>
            simp only [hrho_div, hq_div, decide_eq_true_eq] at hleaf
            have ht2_in : ∀ u v, b.Contains u v → t2Full.Contains (Real.pi - u - v) := fun u v huv => by
              have h := FixedIv.sub_contains FixedIv.pi_contains (FixedIv.add_contains huv.1 huv.2)
              convert h using 1; ring
            have ha_neg_all : ∀ u v, b.Contains u v → faceQuadA sp u v (Real.pi - u - v) < 0 := by
              intro u v huv
              have hc := evalFaceCoeffsIv_sound sp huv.1 huv.2 (ht2_in u v huv)
              have hhi : (aFull.hi : ℝ) / (S : ℝ) < 0 :=
                div_neg_of_neg_of_pos (by exact_mod_cast haf) S_pos_real
              exact lt_of_le_of_lt hc.2.1.2 hhi
            have hmid_in : b.Contains mx my := ⟨midpoint_contains hox, midpoint_contains hoy⟩
            have ham_neg : faceQuadA sp mx my mt2 < 0 := ha_neg_all mx my hmid_in
            have hq_mid : quadTerm.Contains (faceQuadB sp mx my mt2 ^ 2 / (4 * faceQuadA sp mx my mt2)) := by
              have h4 : (FixedIv.scaleInt 4 am).Contains (4 * faceQuadA sp mx my mt2) := by
                simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hcm.2.1
              exact (FixedIv.div_contains hq_div (FixedIv.sq_contains hcm.2.2) h4).1
            have hvintm : (FixedIv.sub cm quadTerm).Contains
                (faceLinC sp mx my mt2 - faceQuadB sp mx my mt2 ^ 2 / (4 * faceQuadA sp mx my mt2)) :=
              FixedIv.sub_contains hcm.1 hq_mid
            have hrho_all : ∀ u v, b.Contains u v →
                rhoIv.Contains (-faceQuadB sp u v (Real.pi - u - v) /
                  (2 * faceQuadA sp u v (Real.pi - u - v))) := by
              intro u v huv
              have hc := evalFaceCoeffsIv_sound sp huv.1 huv.2 (ht2_in u v huv)
              have h2a : (FixedIv.scaleInt 2 aFull).Contains (2 * faceQuadA sp u v (Real.pi - u - v)) := by
                simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hc.2.1
              exact (FixedIv.div_contains hrho_div (FixedIv.neg_contains hc.2.2) h2a).1
            have hm := mvtUpper2_sound
              (f := fun u v => faceLinC sp u v (Real.pi - u - v) -
                faceQuadB sp u v (Real.pi - u - v) ^ 2 /
                  (4 * faceQuadA sp u v (Real.pi - u - v)))
              (fx := fun u v =>
                let rho := -faceQuadB sp u v (Real.pi - u - v) / (2 * faceQuadA sp u v (Real.pi - u - v))
                faceGradComp (sp.p0 : ℝ) (sp.l0 : ℝ) (sp.m0 : ℝ) rho u -
                  faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) rho (Real.pi - u - v))
              (fy := fun u v =>
                let rho := -faceQuadB sp u v (Real.pi - u - v) / (2 * faceQuadA sp u v (Real.pi - u - v))
                faceGradComp (sp.p1 : ℝ) (sp.l1 : ℝ) (sp.m1 : ℝ) rho v -
                  faceGradComp (sp.p2 : ℝ) (sp.l2 : ℝ) (sp.m2 : ℝ) rho (Real.pi - u - v))
              hvintm
              (fun u v huv => hasDerivAt_faceInt_t0 sp (ha_neg_all u v huv).ne)
              (fun u v huv => hasDerivAt_faceInt_t1 sp (ha_neg_all u v huv).ne)
              (fun u v huv => FixedIv.sub_contains
                (faceGradCompIv_sound (FixedIv.ofRat_contains _) (FixedIv.ofRat_contains _)
                  (FixedIv.ofRat_contains _) (hrho_all u v huv) (FixedIv.sq_contains (hrho_all u v huv)) huv.1)
                (faceGradCompIv_sound (FixedIv.ofRat_contains _) (FixedIv.ofRat_contains _)
                  (FixedIv.ofRat_contains _) (hrho_all u v huv) (FixedIv.sq_contains (hrho_all u v huv)) (ht2_in u v huv)))
              (fun u v huv => FixedIv.sub_contains
                (faceGradCompIv_sound (FixedIv.ofRat_contains _) (FixedIv.ofRat_contains _)
                  (FixedIv.ofRat_contains _) (hrho_all u v huv) (FixedIv.sq_contains (hrho_all u v huv)) huv.2)
                (faceGradCompIv_sound (FixedIv.ofRat_contains _) (FixedIv.ofRat_contains _)
                  (FixedIv.ofRat_contains _) (hrho_all u v huv) (FixedIv.sq_contains (hrho_all u v huv)) (ht2_in u v huv)))
              hb
            have hint_le : faceLinC sp t0 t1 t2 -
                faceQuadB sp t0 t1 t2 ^ 2 / (4 * faceQuadA sp t0 t1 t2) ≤ (boundRaw : ℝ) / (S : ℝ) := by
              rw [ht2_eq]
              exact hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast hleaf) S_pos_real.le)
            simp only [ha_neg, hb_nn, hba_le, and_self, ↓reduceIte] at helim
            have hneg_div : -(faceQuadB sp t0 t1 t2 ^ 2 / (4 * faceQuadA sp t0 t1 t2)) =
                -(faceQuadB sp t0 t1 t2) ^ 2 / (4 * faceQuadA sp t0 t1 t2) := by ring
            have hcase : faceObj sp ρ t0 t1 t2 ≤
                max (faceLinC sp t0 t1 t2)
                  (max (faceLinC sp t0 t1 t2 + faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2)
                    (faceLinC sp t0 t1 t2 - faceQuadB sp t0 t1 t2 ^ 2 / (4 * faceQuadA sp t0 t1 t2))) := by
              rcases le_total (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2)
                (-(faceQuadB sp t0 t1 t2) ^ 2 / (4 * faceQuadA sp t0 t1 t2)) with h2 | h2
              · rw [max_eq_right h2] at helim
                rcases le_total (0 : ℝ) (-(faceQuadB sp t0 t1 t2) ^ 2 / (4 * faceQuadA sp t0 t1 t2)) with h3 | h3
                · rw [max_eq_right h3] at helim
                  exact le_trans (by linarith [hneg_div]) (le_trans (le_max_right _ _) (le_max_right _ _))
                · rw [max_eq_left h3] at helim
                  exact le_trans (by linarith) (le_max_left _ _)
              · rw [max_eq_left h2] at helim
                rcases le_total (0 : ℝ) (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) with h3 | h3
                · rw [max_eq_right h3] at helim
                  exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
                · rw [max_eq_left h3] at helim
                  exact le_trans (by linarith) (le_max_left _ _)
            exact hcase.trans (max_le h0_le (max_le h1_le hint_le))
  · simp only [hint_real, ↓reduceIte] at helim
    have hmax : max (0 : ℝ) (max (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) 0) ≤
        max (0 : ℝ) (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) := by
      rw [max_comm (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) 0, ← max_assoc, max_self]
    have : faceObj sp ρ t0 t1 t2 ≤
        max (faceLinC sp t0 t1 t2) (faceLinC sp t0 t1 t2 + faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) := by
      rcases le_total (0 : ℝ) (faceQuadA sp t0 t1 t2 + faceQuadB sp t0 t1 t2) with hle | hle
      · rw [max_eq_right hle] at hmax; exact le_trans (by linarith) (le_max_right _ _)
      · rw [max_eq_left hle] at hmax; exact le_trans (by linarith) (le_max_left _ _)
    exact this.trans (max_le h0_le h1_le)

private theorem faceDomain_in_rootBox {ordered : Bool} {ρ t0 t1 t2 : ℝ}
    (hdom : FaceDomain ordered ρ t0 t1 t2) : (faceRootBox ordered).Contains t0 t1 := by
  rcases hdom with ⟨_, _, ht0, ht1, ht2, hsum, hord⟩
  unfold faceRootBox
  cases ordered
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨by simpa using ht0, (by linarith : t0 ≤ Real.pi).trans FixedIv.pi_contains.2⟩,
      ⟨by simpa using ht1, (by linarith : t1 ≤ Real.pi).trans FixedIv.pi_contains.2⟩⟩
  · simp only [↓reduceIte]
    obtain ⟨h01, h12⟩ := hord rfl
    have ht0_le : t0 ≤ Real.pi / 3 := by linarith
    have ht1_le : t1 ≤ Real.pi / 2 := by linarith
    have hc3 : Real.pi / 3 ≤ (cdivPos piHi 3 : ℝ) / (S : ℝ) := by
      have h1 : Real.pi / 3 ≤ ((piHi : ℝ) / (S : ℝ)) / 3 :=
        div_le_div_of_nonneg_right FixedIv.pi_contains.2 (by norm_num)
      have h2 : ((piHi : ℝ) / (S : ℝ)) / 3 = (piHi : ℝ) / (3 * (S : ℝ)) := by ring
      have h3 : (piHi : ℝ) / 3 ≤ (cdivPos piHi 3 : ℝ) := by
        simpa using FixedIv.real_le_cdivPos piHi 3 (by decide)
      have h4 : ((piHi : ℝ) / 3) / (S : ℝ) ≤ (cdivPos piHi 3 : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right h3 S_pos_real.le
      linarith [show ((piHi : ℝ) / (S : ℝ)) / 3 = ((piHi : ℝ) / 3) / (S : ℝ) by ring]
    have hc2 : Real.pi / 2 ≤ (cdivPos piHi 2 : ℝ) / (S : ℝ) := by
      have h1 : Real.pi / 2 ≤ ((piHi : ℝ) / (S : ℝ)) / 2 :=
        div_le_div_of_nonneg_right FixedIv.pi_contains.2 (by norm_num)
      have h3 : (piHi : ℝ) / 2 ≤ (cdivPos piHi 2 : ℝ) := by
        simpa using FixedIv.real_le_cdivPos piHi 2 (by decide)
      have h4 : ((piHi : ℝ) / 2) / (S : ℝ) ≤ (cdivPos piHi 2 : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right h3 S_pos_real.le
      linarith [show ((piHi : ℝ) / (S : ℝ)) / 2 = ((piHi : ℝ) / 2) / (S : ℝ) by ring]
    exact ⟨⟨by simpa using ht0, ht0_le.trans hc3⟩, ⟨by simpa using ht1, ht1_le.trans hc2⟩⟩

/-- **Master Face Capacity Certification Theorem (Explicit Tree)**:
If `checkFaceTree sp boundRaw t = true`, then `faceObj sp ρ t0 t1 t2 ≤ boundRaw / S`
for ALL `(ρ, t0, t1, t2)` in `FaceDomain sp.ordered`. -/
theorem checkFaceTree_sound {sp : FaceSpec} {boundRaw : Int} {t : BoxTree 2}
    (h : checkFaceTree sp boundRaw t = true)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain sp.ordered ρ t0 t1 t2) :
    faceObj sp ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ) :=
  checkTree2_sound
    (P := fun u v => ∀ ρ' t2', FaceDomain sp.ordered ρ' u v t2' →
      faceObj sp ρ' u v t2' ≤ (boundRaw : ℝ) / (S : ℝ))
    (fun _b hleaf _u _v huv _ρ' _t2' hd => faceLeafCheck_sound sp hleaf hd huv)
    t (faceRootBox sp.ordered) h t0 t1 (faceDomain_in_rootBox hdom) ρ t2 hdom

/-- **Master Face Capacity Certification Theorem (Adaptive Subdivision)**:
If `autoCheckFace sp boundRaw depth = true`, then `faceObj sp ρ t0 t1 t2 ≤ boundRaw / S`
for ALL `(ρ, t0, t1, t2)` in `FaceDomain sp.ordered`. -/
theorem autoCheckFace_sound {sp : FaceSpec} {boundRaw : Int} {depth : Nat}
    (h : autoCheckFace sp boundRaw depth = true)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain sp.ordered ρ t0 t1 t2) :
    faceObj sp ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ) :=
  autoCheck2_sound
    (P := fun u v => ∀ ρ' t2', FaceDomain sp.ordered ρ' u v t2' →
      faceObj sp ρ' u v t2' ≤ (boundRaw : ℝ) / (S : ℝ))
    (fun _b hleaf _u _v huv _ρ' _t2' hd => faceLeafCheck_sound sp hleaf hd huv)
    depth (faceRootBox sp.ordered) h t0 t1 (faceDomain_in_rootBox hdom) ρ t2 hdom

end

/-- Pure inscribed-triangle area face specification (`H_f = 2 ρ² sin θ_0 sin θ_1 sin θ_2`,
whose global maximum is `A_0 = 3√3 / 4 ≈ 1.299038`). -/
def pureAreaFaceSpec : FaceSpec where
  p0 := 0
  p1 := 0
  p2 := 0
  l0 := 0
  l1 := 0
  l2 := 0
  m0 := 0
  m1 := 0
  m2 := 0
  ordered := true

/-- Pure-kernel self-check (`decide +kernel`): certifies
`2 ρ² sin θ_0 sin θ_1 sin θ_2 ≤ 14 / 10` (close to `3√3 / 4 ≈ 1.2990`). -/
theorem pureAreaFaceSpec_certified :
    autoCheckFace pureAreaFaceSpec (14 * S / 10) 6 = true := by
  decide +kernel

/-! ## Section 2: Virtual Leaf Pad Triangle `T_pad` (`a = 1`, CCW & CW) -/

/-- Rational specification of a `T_pad` (`a = 1`) virtual leaf triangle problem,
covering both CCW (`ccw = true`) and CW (`ccw = false`) orientations. -/
structure PadSpec where
  pP : ℚ
  pA : ℚ
  pD : ℚ
  lxAD : ℚ
  leAD : ℚ
  lxD : ℚ
  leD : ℚ
  lxA : ℚ
  leA : ℚ
  ccw : Bool
  deriving DecidableEq, Repr

/-- Precomputed `FixedIv` parameters for `T_pad`. -/
structure PadIv where
  cConst : FixedIv
  cTheta : FixedIv
  cThetaA : FixedIv
  lxAD : FixedIv
  leAD : FixedIv
  lxD : FixedIv
  leD : FixedIv
  lxA : FixedIv
  leA : FixedIv
  areaSgn : Int
  deriving DecidableEq, Repr

def PadSpec.toIv (sp : PadSpec) : PadIv where
  cConst :=
    if sp.ccw then FixedIv.mul (FixedIv.ofRat sp.pD) FixedIv.pi
    else FixedIv.mul (FixedIv.ofRat (2 * sp.pP - sp.pD)) FixedIv.pi
  cTheta := FixedIv.ofRat (if sp.ccw then sp.pP - sp.pD else sp.pD - sp.pP)
  cThetaA := FixedIv.ofRat (if sp.ccw then sp.pA - sp.pD else sp.pD - sp.pA)
  lxAD := FixedIv.ofRat sp.lxAD
  leAD := FixedIv.ofRat sp.leAD
  lxD := FixedIv.ofRat sp.lxD
  leD := FixedIv.ofRat sp.leD
  lxA := FixedIv.ofRat sp.lxA
  leA := FixedIv.ofRat sp.leA
  areaSgn := if sp.ccw then 2 else -2

/-- Evaluate the unified `T_pad` objective given intervals for `(u, v, θ, sin θ, w², w, θ_A)`. -/
def evalPadObjIv (p : PadIv) (uIv vIv thIv st w2Iv wIv thAIv : FixedIv) : FixedIv :=
  let area := FixedIv.scaleInt p.areaSgn (FixedIv.mul (FixedIv.mul uIv vIv) st)
  let ang := FixedIv.add (FixedIv.add p.cConst (FixedIv.mul p.cTheta thIv))
    (FixedIv.mul p.cThetaA thAIv)
  let eAD := FixedIv.add (FixedIv.mul p.lxAD w2Iv) (FixedIv.mul p.leAD wIv)
  let eD := FixedIv.add (FixedIv.mul p.lxD (FixedIv.sq vIv)) (FixedIv.mul p.leD vIv)
  let eA := FixedIv.add (FixedIv.mul p.lxA (FixedIv.sq uIv)) (FixedIv.mul p.leA uIv)
  FixedIv.add (FixedIv.add area ang) (FixedIv.add (FixedIv.add eAD eD) eA)

/-- Analytic 3D partial derivative enclosures `(∂F/∂u, ∂F/∂v, ∂F/∂θ)` for `T_pad` on a smooth box. -/
def evalPadGrad3Iv (p : PadIv) (uIv vIv st ct dxA dxD dyA dyD w2Iv wIv : FixedIv) :
    Option (FixedIv × FixedIv × FixedIv) :=
  match FixedIv.inv w2Iv, FixedIv.inv wIv with
  | some invW2, some invW =>
    let coeffW := FixedIv.add (FixedIv.scaleInt 2 p.lxAD) (FixedIv.mul p.leAD invW)
    let gu := FixedIv.add
      (FixedIv.add
        (FixedIv.add (FixedIv.scaleInt p.areaSgn (FixedIv.mul vIv st))
          (FixedIv.mul p.cThetaA (FixedIv.mul (FixedIv.neg dyA) invW2)))
        (FixedIv.mul coeffW dxA))
      (FixedIv.add (FixedIv.mul (FixedIv.scaleInt 2 p.lxA) uIv) p.leA)
    let gv := FixedIv.add
      (FixedIv.add
        (FixedIv.add (FixedIv.scaleInt p.areaSgn (FixedIv.mul uIv st))
          (FixedIv.mul p.cThetaA (FixedIv.mul dyD invW2)))
        (FixedIv.mul coeffW dxD))
      (FixedIv.add (FixedIv.mul (FixedIv.scaleInt 2 p.lxD) vIv) p.leD)
    let uv := FixedIv.mul uIv vIv
    let gt := FixedIv.add
      (FixedIv.add
        (FixedIv.add (FixedIv.scaleInt p.areaSgn (FixedIv.mul uv ct)) p.cTheta)
        (FixedIv.mul p.cThetaA (FixedIv.mul (FixedIv.neg (FixedIv.mul vIv dxD)) invW2)))
      (FixedIv.mul coeffW (FixedIv.mul uv st))
    some (gu, gv, gt)
  | _, _ => none

/-- Evaluate `T_pad` at the exact box midpoint using the certified smooth branch `branch ∈ {1, 2, 3}`. -/
def evalPadMidIv (p : PadIv) (branch : Nat) (b : Box3) : Option FixedIv :=
  let uIv := FixedIv.point b.x.midpoint
  let vIv := FixedIv.point b.y.midpoint
  let thIv := FixedIv.point b.z.midpoint
  let st := FixedIv.sin thIv
  let st2 := FixedIv.sin (FixedIv.divPosInt thIv 2)
  let st2sq := FixedIv.sq st2
  let du := FixedIv.sub uIv vIv
  let w2 := FixedIv.clampNonneg
    (FixedIv.add (FixedIv.sq du) (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul uIv vIv) st2sq)))
  match FixedIv.sqrt w2 with
  | none => none
  | some wIv =>
    let dxA := FixedIv.add du (FixedIv.scaleInt 2 (FixedIv.mul vIv st2sq))
    let dxD := FixedIv.add (FixedIv.neg du) (FixedIv.scaleInt 2 (FixedIv.mul uIv st2sq))
    let dyA := FixedIv.mul vIv st
    let dyD := FixedIv.mul uIv st
    let thAOpt : Option FixedIv :=
      if branch == 1 then
        (FixedIv.div dyA dxA).map (fun q => FixedIv.clamp (FixedIv.atan q) 0 piHi)
      else if branch == 2 then
        (FixedIv.div dyD dxD).map (fun q =>
          FixedIv.clamp (FixedIv.sub (FixedIv.sub FixedIv.pi thIv) (FixedIv.atan q)) 0 piHi)
      else if branch == 3 then
        (FixedIv.div dxA dyA).map (fun q =>
          FixedIv.clamp (FixedIv.sub FixedIv.halfPi (FixedIv.atan q)) 0 piHi)
      else none
    match thAOpt with
    | none => none
    | some thAIv => some (evalPadObjIv p uIv vIv thIv st w2 wIv thAIv)

/-- Single-box 3D leaf checker for `T_pad` (`[0, 1] × [0, 1] × [0, π]`). -/
def padLeafCheck (p : PadIv) (boundRaw : Int) (b : Box3) : Bool :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo then true
  else if b.x.hi < 0 || S < b.x.lo || b.y.hi < 0 || S < b.y.lo || b.z.hi < 0 then true
  else
    let st := FixedIv.sin b.z
    let ct := FixedIv.cos b.z
    let st2 := FixedIv.sin (FixedIv.divPosInt b.z 2)
    let st2sq := FixedIv.sq st2
    let du := FixedIv.sub b.x b.y
    let w2 := FixedIv.clampNonneg
      (FixedIv.add (FixedIv.sq du) (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul b.x b.y) st2sq)))
    match FixedIv.sqrt w2 with
    | none => false
    | some wIv =>
      let dxA := FixedIv.add du (FixedIv.scaleInt 2 (FixedIv.mul b.y st2sq))
      let dxD := FixedIv.add (FixedIv.neg du) (FixedIv.scaleInt 2 (FixedIv.mul b.x st2sq))
      let dyA := FixedIv.mul b.y st
      let dyD := FixedIv.mul b.x st
      let (branch, thAIv) := evalEtaBranchIv b.z dxA dxD dyA dyD w2
      let nat := evalPadObjIv p b.x b.y b.z st w2 wIv thAIv
      if nat.hi ≤ boundRaw then true
      else if branch != 0 && 0 ≤ b.x.lo && 0 ≤ b.y.lo && 0 ≤ b.z.lo && b.z.hi ≤ piLo then
        match evalPadGrad3Iv p b.x b.y st ct dxA dxD dyA dyD w2 wIv,
              evalPadMidIv p branch b with
        | some (gu, gv, gt), some vm => mvtUpper3 vm gu gv gt b ≤ boundRaw
        | _, _ => false
      else false

/-- Canonical root box `[0, 1] × [0, 1] × [0, π]` for `T_pad`. -/
def padRootBox : Box3 := ⟨⟨0, S⟩, ⟨0, S⟩, ⟨0, piHi⟩⟩

def checkPadTree (sp : PadSpec) (boundRaw : Int) (t : BoxTree 3) : Bool :=
  checkTree3 (padLeafCheck sp.toIv boundRaw) t padRootBox

def autoCheckPad (sp : PadSpec) (boundRaw : Int) (depth : Nat) : Bool :=
  autoCheck3 (padLeafCheck sp.toIv boundRaw) depth padRootBox

noncomputable section

/-- Unified real `T_pad` objective covering both CCW (`ccw = true`) and CW (`ccw = false`). -/
def padObj (sp : PadSpec) (u v th thA : ℝ) : ℝ :=
  let sgn : ℝ := if sp.ccw then 2 else -2
  let cConst : ℝ := if sp.ccw then (sp.pD : ℝ) * Real.pi else (2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi
  let cTh : ℝ := if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)
  let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
  let w2 := chordSq u v th
  let w := Real.sqrt w2
  let area := sgn * (u * v * Real.sin th)
  let ang := cConst + cTh * th + cThA * thA
  let eAD := (sp.lxAD : ℝ) * w2 + (sp.leAD : ℝ) * w
  let eD := (sp.lxD : ℝ) * v ^ 2 + (sp.leD : ℝ) * v
  let eA := (sp.lxA : ℝ) * u ^ 2 + (sp.leA : ℝ) * u
  (area + ang) + ((eAD + eD) + eA)

/-- Feasible domain of `T_pad` (`a = 1`, `u, v ∈ [0, 1]`, `θ ∈ [0, π]`). -/
def PadDomain (u v th thA : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧
  0 ≤ v ∧ v ≤ 1 ∧
  0 ≤ th ∧ th ≤ Real.pi ∧
  0 ≤ thA ∧ thA ≤ Real.pi ∧
  (0 < chordSq u v th → thA = geomEtaI u v th)

def smoothPadObj (sp : PadSpec) (branch : Nat) (u v th : ℝ) : ℝ :=
  padObj sp u v th (smoothEtaI branch u v th)

def dPadDu (sp : PadSpec) (u v th : ℝ) : ℝ :=
  let sgn : ℝ := if sp.ccw then 2 else -2
  let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
  let w2 := chordSq u v th
  let w := Real.sqrt w2
  (((sgn * (v * Real.sin th) + cThA * (-(dyI v th) * w2⁻¹)) +
      (2 * (sp.lxAD : ℝ) + (sp.leAD : ℝ) * w⁻¹) * dxI u v th) +
    ((2 * (sp.lxA : ℝ)) * u + (sp.leA : ℝ)))

def dPadDv (sp : PadSpec) (u v th : ℝ) : ℝ :=
  let sgn : ℝ := if sp.ccw then 2 else -2
  let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
  let w2 := chordSq u v th
  let w := Real.sqrt w2
  (((sgn * (u * Real.sin th) + cThA * (dyJ u th * w2⁻¹)) +
      (2 * (sp.lxAD : ℝ) + (sp.leAD : ℝ) * w⁻¹) * dxJ u v th) +
    ((2 * (sp.lxD : ℝ)) * v + (sp.leD : ℝ)))

def dPadDth (sp : PadSpec) (u v th : ℝ) : ℝ :=
  let sgn : ℝ := if sp.ccw then 2 else -2
  let cTh : ℝ := if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)
  let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
  let w2 := chordSq u v th
  let w := Real.sqrt w2
  (((sgn * ((u * v) * Real.cos th) + cTh) +
      cThA * (-(v * dxJ u v th) * w2⁻¹)) +
    (2 * (sp.lxAD : ℝ) + (sp.leAD : ℝ) * w⁻¹) * ((u * v) * Real.sin th))

private theorem hasDerivAt_smoothPadObj_u (sp : PadSpec) {branch : Nat} {u v th : ℝ}
    (hcond : SmoothBranchCond branch u v th) :
    HasDerivAt (fun t => smoothPadObj sp branch t v th) (dPadDu sp u v th) u := by
  have hw2 : 0 < chordSq u v th := smoothBranchCond_chordSq_pos hcond
  have hw_ne : Real.sqrt (chordSq u v th) ≠ 0 := (Real.sqrt_pos.mpr hw2).ne'
  let sgn : ℝ := if sp.ccw then 2 else -2
  let cConst : ℝ := if sp.ccw then (sp.pD : ℝ) * Real.pi else (2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi
  let cTh : ℝ := if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)
  let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
  have harea : HasDerivAt (fun t => sgn * (t * v * Real.sin th)) (sgn * (v * Real.sin th)) u := by
    have h := (((hasDerivAt_id u).mul_const v).mul_const (Real.sin th)).const_mul sgn
    exact h.congr_deriv (by ring)
  have hang : HasDerivAt (fun t => cConst + cTh * th + cThA * smoothEtaI branch t v th)
      (cThA * (-dyI v th / chordSq u v th)) u := by
    have h := (hasDerivAt_const u (cConst + cTh * th)).add
      ((hasDerivAt_smoothEtaI_si hcond).const_mul cThA)
    exact h.congr_deriv (by ring)
  have hw2_d := hasDerivAt_chordSq_si u v th
  have hw_d : HasDerivAt (fun t => Real.sqrt (chordSq t v th))
      (dxI u v th / Real.sqrt (chordSq u v th)) u := by
    apply (hw2_d.sqrt hw2.ne').congr_deriv
    field_simp [hw_ne]
  have heAD := (hw2_d.const_mul (sp.lxAD : ℝ)).add (hw_d.const_mul (sp.leAD : ℝ))
  have heD : HasDerivAt (fun _ => (sp.lxD : ℝ) * v ^ 2 + (sp.leD : ℝ) * v) 0 u := hasDerivAt_const u _
  have heA : HasDerivAt (fun t => (sp.lxA : ℝ) * t ^ 2 + (sp.leA : ℝ) * t)
      (2 * (sp.lxA : ℝ) * u + (sp.leA : ℝ)) u := by
    have h := ((hasDerivAt_pow 2 u).const_mul (sp.lxA : ℝ)).add ((hasDerivAt_id u).const_mul (sp.leA : ℝ))
    exact h.congr_deriv (by ring)
  have htot := (harea.add hang).add ((heAD.add heD).add heA)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · dsimp only [smoothPadObj, padObj, Pi.add_apply, sgn, cConst, cTh, cThA]
  · unfold dPadDu; dsimp only [sgn, cThA]
    field_simp [hw2.ne', hw_ne]
    ring

private theorem hasDerivAt_smoothPadObj_v (sp : PadSpec) {branch : Nat} {u v th : ℝ}
    (hcond : SmoothBranchCond branch u v th) :
    HasDerivAt (fun t => smoothPadObj sp branch u t th) (dPadDv sp u v th) v := by
  have hw2 : 0 < chordSq u v th := smoothBranchCond_chordSq_pos hcond
  have hw_ne : Real.sqrt (chordSq u v th) ≠ 0 := (Real.sqrt_pos.mpr hw2).ne'
  let sgn : ℝ := if sp.ccw then 2 else -2
  let cConst : ℝ := if sp.ccw then (sp.pD : ℝ) * Real.pi else (2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi
  let cTh : ℝ := if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)
  let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
  have harea : HasDerivAt (fun t => sgn * (u * t * Real.sin th)) (sgn * (u * Real.sin th)) v := by
    have h := (((hasDerivAt_id v).const_mul u).mul_const (Real.sin th)).const_mul sgn
    exact h.congr_deriv (by ring)
  have hang : HasDerivAt (fun t => cConst + cTh * th + cThA * smoothEtaI branch u t th)
      (cThA * (dyJ u th / chordSq u v th)) v := by
    have h := (hasDerivAt_const v (cConst + cTh * th)).add
      ((hasDerivAt_smoothEtaI_sj hcond).const_mul cThA)
    exact h.congr_deriv (by ring)
  have hw2_d := hasDerivAt_chordSq_sj u v th
  have hw_d : HasDerivAt (fun t => Real.sqrt (chordSq u t th))
      (dxJ u v th / Real.sqrt (chordSq u v th)) v := by
    apply (hw2_d.sqrt hw2.ne').congr_deriv
    field_simp [hw_ne]
  have heAD := (hw2_d.const_mul (sp.lxAD : ℝ)).add (hw_d.const_mul (sp.leAD : ℝ))
  have heD : HasDerivAt (fun t => (sp.lxD : ℝ) * t ^ 2 + (sp.leD : ℝ) * t)
      (2 * (sp.lxD : ℝ) * v + (sp.leD : ℝ)) v := by
    have h := ((hasDerivAt_pow 2 v).const_mul (sp.lxD : ℝ)).add ((hasDerivAt_id v).const_mul (sp.leD : ℝ))
    exact h.congr_deriv (by ring)
  have heA : HasDerivAt (fun _ => (sp.lxA : ℝ) * u ^ 2 + (sp.leA : ℝ) * u) 0 v := hasDerivAt_const v _
  have htot := (harea.add hang).add ((heAD.add heD).add heA)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · dsimp only [smoothPadObj, padObj, Pi.add_apply, sgn, cConst, cTh, cThA]
  · unfold dPadDv; dsimp only [sgn, cThA]
    field_simp [hw2.ne', hw_ne]
    ring

private theorem hasDerivAt_smoothPadObj_th (sp : PadSpec) {branch : Nat} {u v th : ℝ}
    (hcond : SmoothBranchCond branch u v th) :
    HasDerivAt (fun t => smoothPadObj sp branch u v t) (dPadDth sp u v th) th := by
  have hw2 : 0 < chordSq u v th := smoothBranchCond_chordSq_pos hcond
  have hw_ne : Real.sqrt (chordSq u v th) ≠ 0 := (Real.sqrt_pos.mpr hw2).ne'
  let sgn : ℝ := if sp.ccw then 2 else -2
  let cConst : ℝ := if sp.ccw then (sp.pD : ℝ) * Real.pi else (2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi
  let cTh : ℝ := if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)
  let cThA : ℝ := if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)
  have harea : HasDerivAt (fun t => sgn * (u * v * Real.sin t)) (sgn * (u * v * Real.cos th)) th := by
    have h := ((Real.hasDerivAt_sin th).const_mul (u * v)).const_mul sgn
    exact h.congr_deriv (by ring)
  have hang : HasDerivAt (fun t => cConst + cTh * t + cThA * smoothEtaI branch u v t)
      (cTh + cThA * (-(v * dxJ u v th) / chordSq u v th)) th := by
    have h := ((hasDerivAt_const th cConst).add ((hasDerivAt_id th).const_mul cTh)).add
      ((hasDerivAt_smoothEtaI_d hcond).const_mul cThA)
    exact h.congr_deriv (by ring)
  have hw2_d := hasDerivAt_chordSq_d u v th
  have hw_d : HasDerivAt (fun t => Real.sqrt (chordSq u v t))
      (u * v * Real.sin th / Real.sqrt (chordSq u v th)) th := by
    apply (hw2_d.sqrt hw2.ne').congr_deriv
    field_simp [hw_ne]
  have heAD := (hw2_d.const_mul (sp.lxAD : ℝ)).add (hw_d.const_mul (sp.leAD : ℝ))
  have heD : HasDerivAt (fun _ => (sp.lxD : ℝ) * v ^ 2 + (sp.leD : ℝ) * v) 0 th := hasDerivAt_const th _
  have heA : HasDerivAt (fun _ => (sp.lxA : ℝ) * u ^ 2 + (sp.leA : ℝ) * u) 0 th := hasDerivAt_const th _
  have htot := (harea.add hang).add ((heAD.add heD).add heA)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · dsimp only [smoothPadObj, padObj, Pi.add_apply, sgn, cConst, cTh, cThA]
  · unfold dPadDth; dsimp only [sgn, cTh, cThA]
    field_simp [hw2.ne', hw_ne]
    ring

private theorem padIv_coeffs_contains (sp : PadSpec) :
    sp.toIv.cConst.Contains
      (if sp.ccw then (sp.pD : ℝ) * Real.pi else (2 * (sp.pP : ℝ) - (sp.pD : ℝ)) * Real.pi) ∧
    sp.toIv.cTheta.Contains
      (if sp.ccw then (sp.pP : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pP : ℝ)) ∧
    sp.toIv.cThetaA.Contains
      (if sp.ccw then (sp.pA : ℝ) - (sp.pD : ℝ) else (sp.pD : ℝ) - (sp.pA : ℝ)) ∧
    ((sp.toIv.areaSgn : ℝ) = if sp.ccw then 2 else -2) := by
  unfold PadSpec.toIv
  cases sp.ccw
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, by norm_num⟩
    · have h := FixedIv.mul_contains (FixedIv.ofRat_contains (2 * sp.pP - sp.pD)) FixedIv.pi_contains
      simpa [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] using h
    · simpa [Rat.cast_sub] using FixedIv.ofRat_contains (sp.pD - sp.pP)
    · simpa [Rat.cast_sub] using FixedIv.ofRat_contains (sp.pD - sp.pA)
  · simp only [↓reduceIte]
    refine ⟨FixedIv.mul_contains (FixedIv.ofRat_contains sp.pD) FixedIv.pi_contains, ?_, ?_, by norm_num⟩
    · simpa [Rat.cast_sub] using FixedIv.ofRat_contains (sp.pP - sp.pD)
    · simpa [Rat.cast_sub] using FixedIv.ofRat_contains (sp.pA - sp.pD)

private theorem evalPadObjIv_sound (sp : PadSpec)
    {uIv vIv thIv stIv w2Iv wIv thAIv : FixedIv} {u v th thA : ℝ}
    (hu : uIv.Contains u) (hv : vIv.Contains v) (hth : thIv.Contains th)
    (hst : stIv.Contains (Real.sin th)) (hw2 : w2Iv.Contains (chordSq u v th))
    (hw : wIv.Contains (Real.sqrt (chordSq u v th))) (hthA : thAIv.Contains thA) :
    (evalPadObjIv sp.toIv uIv vIv thIv stIv w2Iv wIv thAIv).Contains (padObj sp u v th thA) := by
  have hc := padIv_coeffs_contains sp
  unfold evalPadObjIv padObj
  have harea := FixedIv.scaleInt_contains sp.toIv.areaSgn
    (FixedIv.mul_contains (FixedIv.mul_contains hu hv) hst)
  rw [hc.2.2.2] at harea
  have hang := FixedIv.add_contains
    (FixedIv.add_contains hc.1 (FixedIv.mul_contains hc.2.1 hth))
    (FixedIv.mul_contains hc.2.2.1 hthA)
  have heAD := FixedIv.add_contains (FixedIv.mul_contains (FixedIv.ofRat_contains sp.lxAD) hw2)
    (FixedIv.mul_contains (FixedIv.ofRat_contains sp.leAD) hw)
  have heD := FixedIv.add_contains
    (FixedIv.mul_contains (FixedIv.ofRat_contains sp.lxD) (FixedIv.sq_contains hv))
    (FixedIv.mul_contains (FixedIv.ofRat_contains sp.leD) hv)
  have heA := FixedIv.add_contains
    (FixedIv.mul_contains (FixedIv.ofRat_contains sp.lxA) (FixedIv.sq_contains hu))
    (FixedIv.mul_contains (FixedIv.ofRat_contains sp.leA) hu)
  exact FixedIv.add_contains (FixedIv.add_contains harea hang)
    (FixedIv.add_contains (FixedIv.add_contains heAD heD) heA)

private theorem evalPadGrad3Iv_sound (sp : PadSpec)
    {uIv vIv stIv ctIv dxAIv dxDIv dyAIv dyDIv w2Iv wIv gu gv gt : FixedIv}
    (he : evalPadGrad3Iv sp.toIv uIv vIv stIv ctIv dxAIv dxDIv dyAIv dyDIv w2Iv wIv = some (gu, gv, gt))
    {u v th : ℝ}
    (hu : uIv.Contains u) (hv : vIv.Contains v)
    (hst : stIv.Contains (Real.sin th)) (hct : ctIv.Contains (Real.cos th))
    (hdxA : dxAIv.Contains (dxI u v th)) (hdxD : dxDIv.Contains (dxJ u v th))
    (hdyA : dyAIv.Contains (dyI v th)) (hdyD : dyDIv.Contains (dyJ u th))
    (hw2 : w2Iv.Contains (chordSq u v th)) (hw : wIv.Contains (Real.sqrt (chordSq u v th))) :
    gu.Contains (dPadDu sp u v th) ∧
    gv.Contains (dPadDv sp u v th) ∧
    gt.Contains (dPadDth sp u v th) := by
  have hc := padIv_coeffs_contains sp
  unfold evalPadGrad3Iv at he
  cases hi1 : FixedIv.inv w2Iv with
  | none => simp [hi1] at he
  | some invW2 =>
    cases hi2 : FixedIv.inv wIv with
    | none => simp [hi1, hi2] at he
    | some invW =>
      simp only [hi1, hi2, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, rfl⟩
      have hinvW2 := (FixedIv.inv_contains hi1 hw2).1
      have hinvW := (FixedIv.inv_contains hi2 hw).1
      have hcw : (FixedIv.add (FixedIv.scaleInt 2 sp.toIv.lxAD) (FixedIv.mul sp.toIv.leAD invW)).Contains
          (2 * (sp.lxAD : ℝ) + (sp.leAD : ℝ) * (Real.sqrt (chordSq u v th))⁻¹) := by
        dsimp only [PadSpec.toIv]
        have h := FixedIv.add_contains (FixedIv.scaleInt_contains 2 (FixedIv.ofRat_contains sp.lxAD))
          (FixedIv.mul_contains (FixedIv.ofRat_contains sp.leAD) hinvW)
        simpa only [Int.cast_ofNat] using h
      refine ⟨?_, ?_, ?_⟩
      · unfold dPadDu
        have h1 := FixedIv.scaleInt_contains sp.toIv.areaSgn (FixedIv.mul_contains hv hst)
        rw [hc.2.2.2] at h1
        have h2 := FixedIv.mul_contains hc.2.2.1 (FixedIv.mul_contains (FixedIv.neg_contains hdyA) hinvW2)
        have h3 := FixedIv.mul_contains hcw hdxA
        have h4 : (FixedIv.add (FixedIv.mul (FixedIv.scaleInt 2 sp.toIv.lxA) uIv) sp.toIv.leA).Contains
            ((2 * (sp.lxA : ℝ)) * u + (sp.leA : ℝ)) := by
          dsimp only [PadSpec.toIv]
          have h := FixedIv.add_contains
            (FixedIv.mul_contains (FixedIv.scaleInt_contains 2 (FixedIv.ofRat_contains sp.lxA)) hu)
            (FixedIv.ofRat_contains sp.leA)
          simpa only [Int.cast_ofNat] using h
        exact FixedIv.add_contains (FixedIv.add_contains (FixedIv.add_contains h1 h2) h3) h4
      · unfold dPadDv
        have h1 := FixedIv.scaleInt_contains sp.toIv.areaSgn (FixedIv.mul_contains hu hst)
        rw [hc.2.2.2] at h1
        have h2 := FixedIv.mul_contains hc.2.2.1 (FixedIv.mul_contains hdyD hinvW2)
        have h3 := FixedIv.mul_contains hcw hdxD
        have h4 : (FixedIv.add (FixedIv.mul (FixedIv.scaleInt 2 sp.toIv.lxD) vIv) sp.toIv.leD).Contains
            ((2 * (sp.lxD : ℝ)) * v + (sp.leD : ℝ)) := by
          dsimp only [PadSpec.toIv]
          have h := FixedIv.add_contains
            (FixedIv.mul_contains (FixedIv.scaleInt_contains 2 (FixedIv.ofRat_contains sp.lxD)) hv)
            (FixedIv.ofRat_contains sp.leD)
          simpa only [Int.cast_ofNat] using h
        exact FixedIv.add_contains (FixedIv.add_contains (FixedIv.add_contains h1 h2) h3) h4
      · unfold dPadDth
        have huv := FixedIv.mul_contains hu hv
        have h1 := FixedIv.scaleInt_contains sp.toIv.areaSgn (FixedIv.mul_contains huv hct)
        rw [hc.2.2.2] at h1
        have h2 := FixedIv.mul_contains hc.2.2.1
          (FixedIv.mul_contains (FixedIv.neg_contains (FixedIv.mul_contains hv hdxD)) hinvW2)
        have h3 := FixedIv.mul_contains hcw (FixedIv.mul_contains huv hst)
        exact FixedIv.add_contains (FixedIv.add_contains (FixedIv.add_contains h1 hc.2.1) h2) h3

private theorem evalPadMidIv_sound (sp : PadSpec) {branch : Nat} {b : Box3} {vm : FixedIv}
    (he : evalPadMidIv sp.toIv branch b = some vm)
    (hu0 : 0 ≤ (b.x.midpoint : ℝ) / (S : ℝ)) (hv0 : 0 ≤ (b.y.midpoint : ℝ) / (S : ℝ))
    (hz0 : 0 ≤ (b.z.midpoint : ℝ) / (S : ℝ)) (hzpi : (b.z.midpoint : ℝ) / (S : ℝ) ≤ Real.pi)
    (hcond : SmoothBranchCond branch ((b.x.midpoint : ℝ) / (S : ℝ))
      ((b.y.midpoint : ℝ) / (S : ℝ)) ((b.z.midpoint : ℝ) / (S : ℝ))) :
    vm.Contains (smoothPadObj sp branch ((b.x.midpoint : ℝ) / (S : ℝ))
      ((b.y.midpoint : ℝ) / (S : ℝ)) ((b.z.midpoint : ℝ) / (S : ℝ))) := by
  set mx : ℝ := (b.x.midpoint : ℝ) / (S : ℝ)
  set my : ℝ := (b.y.midpoint : ℝ) / (S : ℝ)
  set mz : ℝ := (b.z.midpoint : ℝ) / (S : ℝ)
  dsimp only [evalPadMidIv] at he
  have hmx : (FixedIv.point b.x.midpoint).Contains mx := FixedIv.point_contains _
  have hmy : (FixedIv.point b.y.midpoint).Contains my := FixedIv.point_contains _
  have hmz : (FixedIv.point b.z.midpoint).Contains mz := FixedIv.point_contains _
  have hst := FixedIv.sin_contains hmz
  have hmz2 : (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2).Contains (mz / 2) := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hmz
  have hst2 := FixedIv.sin_contains hmz2
  have hst2sq := FixedIv.sq_contains hst2
  have hdu := FixedIv.sub_contains hmx hmy
  have hw2_nn : 0 ≤ chordSq mx my mz := by unfold chordSq; positivity
  have hw2 : (FixedIv.clampNonneg
      (FixedIv.add (FixedIv.sq (FixedIv.sub (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint)))
        (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint))
          (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2))))))).Contains
      (chordSq mx my mz) := by
    refine FixedIv.clampNonneg_contains ?_ hw2_nn
    have h := FixedIv.add_contains (FixedIv.sq_contains hdu)
      (FixedIv.scaleInt_contains 4 (FixedIv.mul_contains (FixedIv.mul_contains hmx hmy) hst2sq))
    unfold chordSq; simpa only [Int.cast_ofNat, mul_assoc] using h
  cases hw : FixedIv.sqrt (FixedIv.clampNonneg
      (FixedIv.add (FixedIv.sq (FixedIv.sub (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint)))
        (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint))
          (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2))))))) with
  | none => simp [hw] at he
  | some wIv =>
    simp only [hw] at he
    have hwC : wIv.Contains (Real.sqrt (chordSq mx my mz)) := (FixedIv.sqrt_contains hw hw2).1
    have hdxA : (FixedIv.add (FixedIv.sub (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint))
        (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.point b.y.midpoint)
          (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2)))))).Contains
        (dxI mx my mz) := by
      unfold dxI
      have h := FixedIv.add_contains hdu (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hmy hst2sq))
      simpa only [Int.cast_ofNat, mul_assoc] using h
    have hdxD : (FixedIv.add (FixedIv.neg (FixedIv.sub (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint)))
        (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.point b.x.midpoint)
          (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2)))))).Contains
        (dxJ mx my mz) := by
      unfold dxJ
      have h := FixedIv.add_contains (FixedIv.neg_contains hdu)
        (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hmx hst2sq))
      convert h using 1; norm_num; ring
    have hdyA : (FixedIv.mul (FixedIv.point b.y.midpoint) (FixedIv.sin (FixedIv.point b.z.midpoint))).Contains
        (dyI my mz) := FixedIv.mul_contains hmy hst
    have hdyD : (FixedIv.mul (FixedIv.point b.x.midpoint) (FixedIv.sin (FixedIv.point b.z.midpoint))).Contains
        (dyJ mx mz) := FixedIv.mul_contains hmx hst
    have heta_eq := smoothEtaI_eq_geom hu0 hv0 hz0 hzpi hcond
    have heta_lo : 0 ≤ smoothEtaI branch mx my mz := by rw [heta_eq]; exact Real.arccos_nonneg _
    have heta_hi : smoothEtaI branch mx my mz ≤ (piHi : ℝ) / (S : ℝ) := by
      rw [heta_eq]; exact (Real.arccos_le_pi _).trans FixedIv.pi_contains.2
    rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simp only [beq_self_eq_true, ↓reduceIte] at he
      cases hdiv : FixedIv.div (FixedIv.mul (FixedIv.point b.y.midpoint) (FixedIv.sin (FixedIv.point b.z.midpoint)))
          (FixedIv.add (FixedIv.sub (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint))
            (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.point b.y.midpoint)
              (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2)))))) with
      | none => simp [hdiv] at he
      | some q =>
        simp only [hdiv, Option.map_some, Option.some.injEq] at he
        subst he
        have hq := (FixedIv.div_contains hdiv hdyA hdxA).1
        have hthAC : (FixedIv.clamp (FixedIv.atan q) 0 piHi).Contains (smoothEtaI 1 mx my mz) := by
          simp only [smoothEtaI, ↓reduceIte] at heta_lo heta_hi ⊢
          exact FixedIv.clamp_contains (FixedIv.atan_contains hq) (by simpa using heta_lo) heta_hi
        exact evalPadObjIv_sound sp hmx hmy hmz hst hw2 hwC hthAC
    · simp only [show ((2 : Nat) == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true] at he
      cases hdiv : FixedIv.div (FixedIv.mul (FixedIv.point b.x.midpoint) (FixedIv.sin (FixedIv.point b.z.midpoint)))
          (FixedIv.add (FixedIv.neg (FixedIv.sub (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint)))
            (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.point b.x.midpoint)
              (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2)))))) with
      | none => simp [hdiv] at he
      | some q =>
        simp only [hdiv, Option.map_some, Option.some.injEq] at he
        subst he
        have hq := (FixedIv.div_contains hdiv hdyD hdxD).1
        have hthAC : (FixedIv.clamp (FixedIv.sub (FixedIv.sub FixedIv.pi (FixedIv.point b.z.midpoint))
            (FixedIv.atan q)) 0 piHi).Contains (smoothEtaI 2 mx my mz) := by
          simp only [smoothEtaI, OfNat.ofNat_ne_one, ↓reduceIte] at heta_lo heta_hi ⊢
          exact FixedIv.clamp_contains
            (FixedIv.sub_contains (FixedIv.sub_contains FixedIv.pi_contains hmz) (FixedIv.atan_contains hq))
            (by simpa using heta_lo) heta_hi
        exact evalPadObjIv_sound sp hmx hmy hmz hst hw2 hwC hthAC
    · simp only [show ((3 : Nat) == 1) = false by decide, show ((3 : Nat) == 2) = false by decide,
        beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at he
      cases hdiv : FixedIv.div
          (FixedIv.add (FixedIv.sub (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint))
            (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.point b.y.midpoint)
              (FixedIv.sq (FixedIv.sin (FixedIv.divPosInt (FixedIv.point b.z.midpoint) 2))))))
          (FixedIv.mul (FixedIv.point b.y.midpoint) (FixedIv.sin (FixedIv.point b.z.midpoint))) with
      | none => simp [hdiv] at he
      | some q =>
        simp only [hdiv, Option.map_some, Option.some.injEq] at he
        subst he
        have hq := (FixedIv.div_contains hdiv hdxA hdyA).1
        have hthAC : (FixedIv.clamp (FixedIv.sub FixedIv.halfPi (FixedIv.atan q)) 0 piHi).Contains
            (smoothEtaI 3 mx my mz) := by
          simp only [smoothEtaI, OfNat.ofNat_ne_one, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
            at heta_lo heta_hi ⊢
          exact FixedIv.clamp_contains
            (FixedIv.sub_contains FixedIv.halfPi_contains (FixedIv.atan_contains hq))
            (by simpa using heta_lo) heta_hi
        exact evalPadObjIv_sound sp hmx hmy hmz hst hw2 hwC hthAC

theorem padLeafCheck_sound (sp : PadSpec) {boundRaw : Int} {b : Box3}
    (hleaf : padLeafCheck sp.toIv boundRaw b = true)
    {u v th thA : ℝ} (hdom : PadDomain u v th thA) (hxyz : b.Contains u v th) :
    padObj sp u v th thA ≤ (boundRaw : ℝ) / (S : ℝ) := by
  rcases hdom with ⟨hu0, hu1, hv0, hv1, hth0, hth1, hthA0, hthA1, hthAEq⟩
  have hox : b.x.lo ≤ b.x.hi := by
    have h1 := (contains_iff_mul b.x u).mp hxyz.1
    exact_mod_cast (by linarith : (b.x.lo : ℝ) ≤ b.x.hi)
  have hoy : b.y.lo ≤ b.y.hi := by
    have h1 := (contains_iff_mul b.y v).mp hxyz.2.1
    exact_mod_cast (by linarith : (b.y.lo : ℝ) ≤ b.y.hi)
  have hoz : b.z.lo ≤ b.z.hi := by
    have h1 := (contains_iff_mul b.z th).mp hxyz.2.2
    exact_mod_cast (by linarith : (b.z.lo : ℝ) ≤ b.z.hi)
  have hnot_empty : (b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo) = false := by
    simp [not_lt.mpr hox, not_lt.mpr hoy, not_lt.mpr hoz]
  have hnot_dom : (b.x.hi < 0 || S < b.x.lo || b.y.hi < 0 || S < b.y.lo || b.z.hi < 0) = false := by
    have hxhi : 0 ≤ b.x.hi := by
      have : (0 : ℝ) ≤ (b.x.hi : ℝ) / (S : ℝ) := hu0.trans hxyz.1.2
      exact_mod_cast (by nlinarith [S_pos_real, div_mul_cancel₀ (b.x.hi : ℝ) S_ne_zero_real] : (0 : ℝ) ≤ b.x.hi)
    have hxlo : b.x.lo ≤ S := by
      have : (b.x.lo : ℝ) / (S : ℝ) ≤ 1 := hxyz.1.1.trans hu1
      exact_mod_cast (by nlinarith [S_pos_real, div_mul_cancel₀ (b.x.lo : ℝ) S_ne_zero_real] : (b.x.lo : ℝ) ≤ S)
    have hyhi : 0 ≤ b.y.hi := by
      have : (0 : ℝ) ≤ (b.y.hi : ℝ) / (S : ℝ) := hv0.trans hxyz.2.1.2
      exact_mod_cast (by nlinarith [S_pos_real, div_mul_cancel₀ (b.y.hi : ℝ) S_ne_zero_real] : (0 : ℝ) ≤ b.y.hi)
    have hylo : b.y.lo ≤ S := by
      have : (b.y.lo : ℝ) / (S : ℝ) ≤ 1 := hxyz.2.1.1.trans hv1
      exact_mod_cast (by nlinarith [S_pos_real, div_mul_cancel₀ (b.y.lo : ℝ) S_ne_zero_real] : (b.y.lo : ℝ) ≤ S)
    have hzhi : 0 ≤ b.z.hi := by
      have : (0 : ℝ) ≤ (b.z.hi : ℝ) / (S : ℝ) := hth0.trans hxyz.2.2.2
      exact_mod_cast (by nlinarith [S_pos_real, div_mul_cancel₀ (b.z.hi : ℝ) S_ne_zero_real] : (0 : ℝ) ≤ b.z.hi)
    simp [not_lt.mpr hxhi, not_lt.mpr hxlo, not_lt.mpr hyhi, not_lt.mpr hylo, not_lt.mpr hzhi]
  dsimp only [padLeafCheck] at hleaf
  simp only [hnot_empty, hnot_dom, Bool.false_eq_true, ↓reduceIte] at hleaf
  set st := FixedIv.sin b.z
  set ct := FixedIv.cos b.z
  set st2 := FixedIv.sin (FixedIv.divPosInt b.z 2)
  set st2sq := FixedIv.sq st2
  set du := FixedIv.sub b.x b.y
  set w2 := FixedIv.clampNonneg
    (FixedIv.add (FixedIv.sq du) (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul b.x b.y) st2sq)))
  have hst := FixedIv.sin_contains hxyz.2.2
  have hz2 : (FixedIv.divPosInt b.z 2).Contains (th / 2) := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hxyz.2.2
  have hst2 := FixedIv.sin_contains hz2
  have hst2sq := FixedIv.sq_contains hst2
  have hdu := FixedIv.sub_contains hxyz.1 hxyz.2.1
  have hw2_nn : 0 ≤ chordSq u v th := by unfold chordSq; positivity
  have hw2 : w2.Contains (chordSq u v th) := by
    refine FixedIv.clampNonneg_contains ?_ hw2_nn
    have h := FixedIv.add_contains (FixedIv.sq_contains hdu)
      (FixedIv.scaleInt_contains 4 (FixedIv.mul_contains (FixedIv.mul_contains hxyz.1 hxyz.2.1) hst2sq))
    unfold chordSq; simpa only [Int.cast_ofNat, mul_assoc] using h
  cases hw : FixedIv.sqrt w2 with
  | none => simp [hw] at hleaf
  | some wIv =>
    simp only [hw] at hleaf
    have hwC : wIv.Contains (Real.sqrt (chordSq u v th)) := (FixedIv.sqrt_contains hw hw2).1
    set dxA := FixedIv.add du (FixedIv.scaleInt 2 (FixedIv.mul b.y st2sq))
    set dxD := FixedIv.add (FixedIv.neg du) (FixedIv.scaleInt 2 (FixedIv.mul b.x st2sq))
    set dyA := FixedIv.mul b.y st
    set dyD := FixedIv.mul b.x st
    have hdxA : dxA.Contains (dxI u v th) := by
      unfold dxI
      have h := FixedIv.add_contains hdu (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hxyz.2.1 hst2sq))
      simpa only [Int.cast_ofNat, mul_assoc] using h
    have hdxD : dxD.Contains (dxJ u v th) := by
      unfold dxJ
      have h := FixedIv.add_contains (FixedIv.neg_contains hdu)
        (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hxyz.1 hst2sq))
      convert h using 1; norm_num; ring
    have hdyA : dyA.Contains (dyI v th) := FixedIv.mul_contains hxyz.2.1 hst
    have hdyD : dyD.Contains (dyJ u th) := FixedIv.mul_contains hxyz.1 hst
    have heta_res := evalEtaBranchIv_sound hu0 hv0 hth0 hth1 hthA0 hthA1 hthAEq
      hxyz.2.2 hdxA hdxD hdyA hdyD hw2
    set res := evalEtaBranchIv b.z dxA dxD dyA dyD w2
    set nat := evalPadObjIv sp.toIv b.x b.y b.z st w2 wIv res.2
    have hnat : nat.Contains (padObj sp u v th thA) :=
      evalPadObjIv_sound sp hxyz.1 hxyz.2.1 hxyz.2.2 hst hw2 hwC heta_res.1
    by_cases hnat_ok : nat.hi ≤ boundRaw
    · exact hnat.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hnat_ok) S_pos_real.le)
    simp only [hnat_ok, ↓reduceIte] at hleaf
    by_cases hmvt_cond : (res.1 != 0 && 0 ≤ b.x.lo && 0 ≤ b.y.lo && 0 ≤ b.z.lo && b.z.hi ≤ piLo) = true
    swap
    · simp [hmvt_cond] at hleaf
    simp only [hmvt_cond, ↓reduceIte] at hleaf
    have hmvt_parts : res.1 ≠ 0 ∧ 0 ≤ b.x.lo ∧ 0 ≤ b.y.lo ∧ 0 ≤ b.z.lo ∧ b.z.hi ≤ piLo := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hmvt_cond
      exact ⟨hmvt_cond.1.1.1.1, hmvt_cond.1.1.1.2, hmvt_cond.1.1.2, hmvt_cond.1.2, hmvt_cond.2⟩
    cases hg : evalPadGrad3Iv sp.toIv b.x b.y st ct dxA dxD dyA dyD w2 wIv with
    | none => simp [hg] at hleaf
    | some g3 =>
      rcases g3 with ⟨gu, gv, gt⟩
      cases hmid : evalPadMidIv sp.toIv res.1 b with
      | none => simp [hg, hmid] at hleaf
      | some vm =>
        simp only [hg, hmid, decide_eq_true_eq] at hleaf
        have hpiLo_le : (piLo : ℝ) / (S : ℝ) ≤ Real.pi := FixedIv.pi_contains.1
        have hpt : ∀ u' v' w', b.Contains u' v' w' →
            0 ≤ u' ∧ 0 ≤ v' ∧ 0 ≤ w' ∧ w' ≤ Real.pi ∧
            SmoothBranchCond res.1 u' v' w' ∧
            gu.Contains (dPadDu sp u' v' w') ∧
            gv.Contains (dPadDv sp u' v' w') ∧
            gt.Contains (dPadDth sp u' v' w') := by
          intro u' v' w' h
          have hu0' : 0 ≤ u' := le_trans (div_nonneg (by exact_mod_cast hmvt_parts.2.1) S_pos_real.le) h.1.1
          have hv0' : 0 ≤ v' := le_trans (div_nonneg (by exact_mod_cast hmvt_parts.2.2.1) S_pos_real.le) h.2.1.1
          have hw0' : 0 ≤ w' := le_trans (div_nonneg (by exact_mod_cast hmvt_parts.2.2.2.1) S_pos_real.le) h.2.2.1
          have hwpi' : w' ≤ Real.pi := h.2.2.2.trans
            ((div_le_div_of_nonneg_right (by exact_mod_cast hmvt_parts.2.2.2.2) S_pos_real.le).trans hpiLo_le)
          have hst' := FixedIv.sin_contains h.2.2
          have hct' := FixedIv.cos_contains h.2.2
          have hdiv2' : (FixedIv.divPosInt b.z 2).Contains (w' / 2) := by
            simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) h.2.2
          have hst2sq' := FixedIv.sq_contains (FixedIv.sin_contains hdiv2')
          have hdu' := FixedIv.sub_contains h.1 h.2.1
          have hdxA' : dxA.Contains (dxI u' v' w') := by
            unfold dxI
            have h1 := FixedIv.add_contains hdu' (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains h.2.1 hst2sq'))
            simpa only [Int.cast_ofNat, mul_assoc] using h1
          have hdxD' : dxD.Contains (dxJ u' v' w') := by
            unfold dxJ
            have h1 := FixedIv.add_contains (FixedIv.neg_contains hdu')
              (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains h.1 hst2sq'))
            convert h1 using 1; norm_num; ring
          have hdyA' : dyA.Contains (dyI v' w') := FixedIv.mul_contains h.2.1 hst'
          have hdyD' : dyD.Contains (dyJ u' w') := FixedIv.mul_contains h.1 hst'
          have hcond' := (heta_res.2 hmvt_parts.1).2 u' v' w' hdxA' hdxD' hdyA'
          have hw2_pos' : 0 < chordSq u' v' w' := smoothBranchCond_chordSq_pos hcond'
          have hw2' : w2.Contains (chordSq u' v' w') := by
            refine FixedIv.clampNonneg_contains ?_ hw2_pos'.le
            have h1 := FixedIv.add_contains (FixedIv.sq_contains hdu')
              (FixedIv.scaleInt_contains 4 (FixedIv.mul_contains (FixedIv.mul_contains h.1 h.2.1) hst2sq'))
            unfold chordSq; simpa only [Int.cast_ofNat, mul_assoc] using h1
          have hwC' : wIv.Contains (Real.sqrt (chordSq u' v' w')) := (FixedIv.sqrt_contains hw hw2').1
          have hg' := evalPadGrad3Iv_sound sp hg h.1 h.2.1 hst' hct' hdxA' hdxD' hdyA' hdyD' hw2' hwC'
          exact ⟨hu0', hv0', hw0', hwpi', hcond', hg'.1, hg'.2.1, hg'.2.2⟩
        have hmid_in : b.Contains ((b.x.midpoint : ℝ) / (S : ℝ))
            ((b.y.midpoint : ℝ) / (S : ℝ)) ((b.z.midpoint : ℝ) / (S : ℝ)) :=
          ⟨midpoint_contains hox, midpoint_contains hoy, midpoint_contains hoz⟩
        have hmp := hpt _ _ _ hmid_in
        have hvm := evalPadMidIv_sound sp hmid hmp.1 hmp.2.1 hmp.2.2.1 hmp.2.2.2.1 hmp.2.2.2.2.1
        have hmvt := mvtUpper3_sound
          (f := smoothPadObj sp res.1)
          (fx := dPadDu sp) (fy := dPadDv sp) (fz := dPadDth sp)
          hvm
          (fun u' v' w' h => hasDerivAt_smoothPadObj_u sp (hpt u' v' w' h).2.2.2.2.1)
          (fun u' v' w' h => hasDerivAt_smoothPadObj_v sp (hpt u' v' w' h).2.2.2.2.1)
          (fun u' v' w' h => hasDerivAt_smoothPadObj_th sp (hpt u' v' w' h).2.2.2.2.1)
          (fun u' v' w' h => (hpt u' v' w' h).2.2.2.2.2.1)
          (fun u' v' w' h => (hpt u' v' w' h).2.2.2.2.2.2.1)
          (fun u' v' w' h => (hpt u' v' w' h).2.2.2.2.2.2.2)
          hxyz
        have hcond_self := (heta_res.2 hmvt_parts.1).1
        have hw2_pos_self : 0 < chordSq u v th := smoothBranchCond_chordSq_pos hcond_self
        have hobj_eq : padObj sp u v th thA = smoothPadObj sp res.1 u v th := by
          dsimp only [smoothPadObj]
          rw [hthAEq hw2_pos_self, smoothEtaI_eq_geom hu0 hv0 hth0 hth1 hcond_self]
        rw [hobj_eq]
        exact hmvt.trans (div_le_div_of_nonneg_right (by exact_mod_cast hleaf) S_pos_real.le)

private theorem padDomain_in_rootBox {u v th thA : ℝ} (hdom : PadDomain u v th thA) :
    padRootBox.Contains u v th := by
  rcases hdom with ⟨hu0, hu1, hv0, hv1, hth0, hth1, _, _, _⟩
  exact ⟨⟨by dsimp [padRootBox]; simpa using hu0, by dsimp [padRootBox]; simpa [div_self S_ne_zero_real] using hu1⟩,
    ⟨by dsimp [padRootBox]; simpa using hv0, by dsimp [padRootBox]; simpa [div_self S_ne_zero_real] using hv1⟩,
    ⟨by dsimp [padRootBox]; simpa using hth0, hth1.trans FixedIv.pi_contains.2⟩⟩

/-- **Master `T_pad` Certification Theorem (Explicit Tree)** covering both CCW and CW. -/
theorem checkPadTree_sound {sp : PadSpec} {boundRaw : Int} {t : BoxTree 3}
    (h : checkPadTree sp boundRaw t = true)
    {u v th thA : ℝ} (hdom : PadDomain u v th thA) :
    padObj sp u v th thA ≤ (boundRaw : ℝ) / (S : ℝ) :=
  checkTree3_sound
    (P := fun u' v' th' => ∀ thA', PadDomain u' v' th' thA' →
      padObj sp u' v' th' thA' ≤ (boundRaw : ℝ) / (S : ℝ))
    (fun _b hleaf _u' _v' _th' huv _thA' hd => padLeafCheck_sound sp hleaf hd huv)
    t padRootBox h u v th (padDomain_in_rootBox hdom) thA hdom

/-- **Master `T_pad` Certification Theorem (Adaptive Subdivision)** covering both CCW and CW. -/
theorem autoCheckPad_sound {sp : PadSpec} {boundRaw : Int} {depth : Nat}
    (h : autoCheckPad sp boundRaw depth = true)
    {u v th thA : ℝ} (hdom : PadDomain u v th thA) :
    padObj sp u v th thA ≤ (boundRaw : ℝ) / (S : ℝ) :=
  autoCheck3_sound
    (P := fun u' v' th' => ∀ thA', PadDomain u' v' th' thA' →
      padObj sp u' v' th' thA' ≤ (boundRaw : ℝ) / (S : ℝ))
    (fun _b hleaf _u' _v' _th' huv _thA' hd => padLeafCheck_sound sp hleaf hd huv)
    depth padRootBox h u v th (padDomain_in_rootBox hdom) thA hdom

/-! ## Section 3: `open_chain` (`log ρ` Strict Convexity) & `three_edge_cap` -/

/-! ### 3A. `open_chain`: `log ρ` Strict Convexity via `SupportCapacityRadial` -/

/-- Normalized radial coordinate in radians, directly reusing `SupportCapacity.radialT`:
`radialRho r t = (cos t - √(r² - sin² t)) / r = Q cos t - √(1 - Q² sin² t)`. -/
def radialRho (r t : ℝ) : ℝ := radialT r (t / Real.pi)

/-- Logarithmic derivative `b_Q(t) = (log (radialRho r))'(t) = sin t / √(r² - sin² t)`. -/
def radialLogDeriv (r t : ℝ) : ℝ := Real.sin t / Real.sqrt (r ^ 2 - Real.sin t ^ 2)

theorem radialRho_eq_cos_sub_sqrt (r t : ℝ) :
    radialRho r t = (Real.cos t - Real.sqrt (r ^ 2 - Real.sin t ^ 2)) / r := by
  unfold radialRho radialT outerRadius radialRoot
  rw [mul_div_cancel₀ t Real.pi_ne_zero]

theorem radialRho_eq_Q {r : ℝ} (hr : 0 < r) (t : ℝ) :
    radialRho r t = (1 / r) * Real.cos t - Real.sqrt (1 - (1 / r) ^ 2 * Real.sin t ^ 2) := by
  rw [radialRho_eq_cos_sub_sqrt]
  have hrad : (r ^ 2 - Real.sin t ^ 2) / r ^ 2 = 1 - (1 / r) ^ 2 * Real.sin t ^ 2 := by
    field_simp [hr.ne']
  have hsq : Real.sqrt (r ^ 2 - Real.sin t ^ 2) / r =
      Real.sqrt ((r ^ 2 - Real.sin t ^ 2) / r ^ 2) := by
    rw [Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [sub_div, hsq, hrad, one_div]
  ring

theorem radialRho_ge_five_halves {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.arcsin r) : 5 / 2 ≤ radialRho r t := by
  have hlt_pi2 : t < Real.pi / 2 := ht1.trans_lt (Real.arcsin_lt_pi_div_two.mpr (by linarith))
  have hc : 0 ≤ Real.cos (Real.pi * (t / Real.pi)) := by
    rw [mul_div_cancel₀ t Real.pi_ne_zero]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hlt_pi2.le⟩
  have hsin_le : Real.sin t ≤ r := by
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ t) (Real.arcsin_le_pi_div_two r) ht1
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at hs
  have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
  have hrad : Real.sin (Real.pi * (t / Real.pi)) ^ 2 ≤ r ^ 2 := by
    rw [mul_div_cancel₀ t Real.pi_ne_zero]; nlinarith
  exact RadialCalculus.radial_lower hr hr' hc hrad

theorem radialRho_pos {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.arcsin r) : 0 < radialRho r t :=
  lt_of_lt_of_le (by norm_num) (radialRho_ge_five_halves hr hr' ht0 ht1)

theorem hasDerivAt_radialRho {r t : ℝ} (hr : r ≠ 0) (hrad : Real.sin t ^ 2 < r ^ 2) :
    HasDerivAt (radialRho r) (radialLogDeriv r t * radialRho r t) t := by
  have hrad' : Real.sin (Real.pi * (t / Real.pi)) ^ 2 < r ^ 2 := by
    rwa [mul_div_cancel₀ t Real.pi_ne_zero]
  have hdT := RadialCalculus.hasDerivAt_radial hr hrad'
  have hdiv : HasDerivAt (fun x => x / Real.pi) (1 / Real.pi) t := by
    simpa using (hasDerivAt_id t).div_const Real.pi
  have hcomp : HasDerivAt (radialRho r) (RadialCalculus.radialFirst r (t / Real.pi) * (1 / Real.pi)) t :=
    hdT.comp t hdiv
  apply hcomp.congr_deriv
  unfold RadialCalculus.radialFirst radialFirst radialRoot radialLogDeriv radialRho
  rw [mul_div_cancel₀ t Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]

theorem hasDerivAt_log_radialRho {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ht0 : 0 ≤ t) (ht1 : t < Real.arcsin r) :
    HasDerivAt (fun x => Real.log (radialRho r x)) (radialLogDeriv r t) t := by
  have hsin_lt : Real.sin t < r := by
    have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ t) (Real.arcsin_le_pi_div_two r) ht1
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at hs
  have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0
    (ht1.le.trans ((Real.arcsin_le_pi_div_two r).trans (by linarith [Real.pi_pos])))
  have hrad : Real.sin t ^ 2 < r ^ 2 := by nlinarith
  have hrho_pos := radialRho_pos hr hr' ht0 ht1.le
  have hlog := (hasDerivAt_radialRho hr.ne' hrad).log hrho_pos.ne'
  apply hlog.congr_deriv
  field_simp [hrho_pos.ne']

/-- Exact second derivative of `log (radialRho r)`: directly invokes
`RadialCalculus.radialSecond_gt_twice_square` (`2 (T')² < T''`) and `radial_lower` (`T ≥ 5/2`)
to prove `(log ρ)'' > 0` on `(0, arcsin r)`. -/
theorem hasDerivAt_radialLogDeriv_pos {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ht0 : 0 < t) (ht1 : t < Real.arcsin r) :
    ∃ d2 > 0, HasDerivAt (radialLogDeriv r) d2 t := by
  have ha_mem : t / Real.pi ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin r / Real.pi)) := by
    rw [interior_Icc]
    exact ⟨div_pos ht0 Real.pi_pos, div_lt_div_of_pos_right ht1 Real.pi_pos⟩
  have hcurv := RadialCalculus.radialSecond_gt_twice_square hr hr' ha_mem
  obtain ⟨hs, _, hrad'⟩ := RadialCalculus.interior_bounds hr hr' ha_mem
  have hrho_ge := radialRho_ge_five_halves hr hr' ht0.le ht1.le
  have hrho_pos : 0 < radialRho r t := by linarith
  have hdiv : HasDerivAt (fun x => x / Real.pi) (1 / Real.pi) t := by
    simpa using (hasDerivAt_id t).div_const Real.pi
  have hd1 := (RadialCalculus.hasDerivAt_radial hr.ne' hrad').comp t hdiv
  have hd2 := (RadialCalculus.hasDerivAt_radialFirst hr.ne' hrad').comp t hdiv
  have hlogd_eq : ∀ᶠ x in nhds t,
      radialLogDeriv r x =
        RadialCalculus.radialFirst r (x / Real.pi) / (Real.pi * RadialCalculus.radial r (x / Real.pi)) := by
    have hopen : ∀ᶠ x in nhds t, x ∈ Set.Ioo (0 : ℝ) (Real.arcsin r) :=
      isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩
    refine hopen.mono fun x hx => ?_
    have hxp : 0 < radialRho r x := radialRho_pos hr hr' hx.1.le hx.2.le
    unfold radialLogDeriv RadialCalculus.radialFirst radialFirst radialRoot RadialCalculus.radial
    rw [mul_div_cancel₀ x Real.pi_ne_zero]
    change Real.sin x / Real.sqrt (r ^ 2 - Real.sin x ^ 2) =
      Real.pi * Real.sin x * radialRho r x / Real.sqrt (r ^ 2 - Real.sin x ^ 2) / (Real.pi * radialRho r x)
    field_simp [Real.pi_ne_zero, hxp.ne']
  have hden_d : HasDerivAt (fun x => Real.pi * RadialCalculus.radial r (x / Real.pi))
      (Real.pi * (RadialCalculus.radialFirst r (t / Real.pi) * (1 / Real.pi))) t :=
    hd1.const_mul Real.pi
  have hden_ne : Real.pi * RadialCalculus.radial r (t / Real.pi) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero hrho_pos.ne'
  have hquot := hd2.div hden_d hden_ne
  have hderiv : HasDerivAt (radialLogDeriv r) _ t :=
    hquot.congr_of_eventuallyEq (hlogd_eq.mono fun _ hx => hx)
  refine ⟨_, ?_, hderiv⟩
  have hF_pos : 0 < RadialCalculus.radialFirst r (t / Real.pi) := by
    unfold RadialCalculus.radialFirst radialFirst radialRoot
    have hq_pos : 0 < Real.sqrt (r ^ 2 - Real.sin (Real.pi * (t / Real.pi)) ^ 2) :=
      Real.sqrt_pos.mpr (sub_pos.mpr hrad')
    have hT_pos : 0 < radialT r (t / Real.pi) := hrho_pos
    positivity
  have hnum_eq :
      RadialCalculus.radialSecond r (t / Real.pi) * (1 / Real.pi) *
          (Real.pi * RadialCalculus.radial r (t / Real.pi)) -
        RadialCalculus.radialFirst r (t / Real.pi) *
          (Real.pi * (RadialCalculus.radialFirst r (t / Real.pi) * (1 / Real.pi))) =
      RadialCalculus.radialSecond r (t / Real.pi) * radialRho r t -
        RadialCalculus.radialFirst r (t / Real.pi) ^ 2 := by
    have hr_eq : RadialCalculus.radial r (t / Real.pi) = radialRho r t := rfl
    rw [hr_eq]
    field_simp [Real.pi_ne_zero]
  change 0 < (RadialCalculus.radialSecond r (t / Real.pi) * (1 / Real.pi) *
      (Real.pi * RadialCalculus.radial r (t / Real.pi)) -
      RadialCalculus.radialFirst r (t / Real.pi) *
      (Real.pi * (RadialCalculus.radialFirst r (t / Real.pi) * (1 / Real.pi)))) /
    (Real.pi * RadialCalculus.radial r (t / Real.pi)) ^ 2
  rw [hnum_eq]
  apply div_pos
  · have h1 : 2 * RadialCalculus.radialFirst r (t / Real.pi) ^ 2 * radialRho r t <
        RadialCalculus.radialSecond r (t / Real.pi) * radialRho r t :=
      mul_lt_mul_of_pos_right hcurv hrho_pos
    nlinarith [sq_pos_of_pos hF_pos]
  · exact sq_pos_of_ne_zero hden_ne

/-- Strict monotonicity of `radialRho r` on `[0, arcsin r]`. -/
theorem strictMonoOn_radialRho {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    StrictMonoOn (radialRho r) (Set.Icc 0 (Real.arcsin r)) := by
  have hcont : ContinuousOn (radialRho r) (Set.Icc 0 (Real.arcsin r)) :=
    ((continuous_radialT r).comp (continuous_id.div_const Real.pi)).continuousOn
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
  intro t ht
  rw [interior_Icc] at ht
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans ((Real.arcsin_le_pi_div_two r).trans_lt (by linarith [Real.pi_pos])))
  have hsin_lt : Real.sin t < r := by
    have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos, ht.1] : -(Real.pi / 2) ≤ t) (Real.arcsin_le_pi_div_two r) ht.2
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at hs
  have hrad : Real.sin t ^ 2 < r ^ 2 := by nlinarith
  have hd := hasDerivAt_radialRho hr.ne' hrad
  rw [hd.deriv]
  have hrho_pos := radialRho_pos hr hr' ht.1.le ht.2.le
  unfold radialLogDeriv
  have hq_pos : 0 < Real.sqrt (r ^ 2 - Real.sin t ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hrad)
  positivity

/-- **Strict convexity of `log (radialRho r)` on `[0, arcsin r]`** (`open_chain` core theorem),
proved directly from `SupportCapacityRadialTwoSevenths.radialSecond_gt_twice_square`. -/
theorem strictConvexOn_log_radialRho {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    StrictConvexOn ℝ (Set.Icc 0 (Real.arcsin r)) (fun t => Real.log (radialRho r t)) := by
  have hcont : ContinuousOn (fun t => Real.log (radialRho r t)) (Set.Icc 0 (Real.arcsin r)) := by
    refine ContinuousOn.log ?_ (fun t ht => (radialRho_pos hr hr' ht.1 ht.2).ne')
    exact ((continuous_radialT r).comp (continuous_id.div_const Real.pi)).continuousOn
  have hmono_deriv : StrictMonoOn (deriv (fun t => Real.log (radialRho r t)))
      (interior (Set.Icc 0 (Real.arcsin r))) := by
    rw [interior_Icc]
    have hcont_d : ContinuousOn (radialLogDeriv r) (Set.Ioo 0 (Real.arcsin r)) := by
      intro t ht
      obtain ⟨_, _, hd⟩ := hasDerivAt_radialLogDeriv_pos hr hr' ht.1 ht.2
      exact hd.continuousAt.continuousWithinAt
    have hsm : StrictMonoOn (radialLogDeriv r) (Set.Ioo 0 (Real.arcsin r)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont_d
      intro t ht
      rw [interior_Ioo] at ht
      obtain ⟨d2, hd2_pos, hd2⟩ := hasDerivAt_radialLogDeriv_pos hr hr' ht.1 ht.2
      rwa [hd2.deriv]
    intro x hx y hy hxy
    rw [(hasDerivAt_log_radialRho hr hr' hx.1.le hx.2).deriv,
        (hasDerivAt_log_radialRho hr hr' hy.1.le hy.2).deriv]
    exact hsm hx hy hxy
  exact hmono_deriv.strictConvexOn_of_deriv (convex_Icc _ _) hcont

/-- **`open_chain` product lower bound**: for `0 < r ≤ 2/7` and `t_A, t_D ∈ [0, arcsin r]`
with `0 ≤ t_0 ≤ t_A + t_D`, `ρ(t_0 / 2)² ≤ ρ(t_A) * ρ(t_D)`. -/
theorem open_chain_radial_product_ge {r t0 tA tD : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (htA0 : 0 ≤ tA) (htA1 : tA ≤ Real.arcsin r)
    (htD0 : 0 ≤ tD) (htD1 : tD ≤ Real.arcsin r)
    (ht0_nn : 0 ≤ t0) (ht0_le : t0 ≤ tA + tD) :
    radialRho r (t0 / 2) ^ 2 ≤ radialRho r tA * radialRho r tD := by
  have hconv := (strictConvexOn_log_radialRho hr hr').convexOn
  have hmono := (strictMonoOn_radialRho hr hr').monotoneOn
  have hmid_mem : (tA + tD) / 2 ∈ Set.Icc (0 : ℝ) (Real.arcsin r) := ⟨by linarith, by linarith⟩
  have ht0_mem : t0 / 2 ∈ Set.Icc (0 : ℝ) (Real.arcsin r) := ⟨by linarith, by linarith⟩
  have hrho_le : radialRho r (t0 / 2) ≤ radialRho r ((tA + tD) / 2) :=
    hmono ht0_mem hmid_mem (by linarith)
  have hrho0_pos := radialRho_pos hr hr' ht0_mem.1 ht0_mem.2
  have hrhoA_pos := radialRho_pos hr hr' htA0 htA1
  have hrhoD_pos := radialRho_pos hr hr' htD0 htD1
  have hrhoM_pos := radialRho_pos hr hr' hmid_mem.1 hmid_mem.2
  have hjensen := hconv.2 ⟨htA0, htA1⟩ ⟨htD0, htD1⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hjensen
  have harg : 1 / 2 * tA + 1 / 2 * tD = (tA + tD) / 2 := by ring
  rw [harg] at hjensen
  have hlog_ineq : Real.log (radialRho r ((tA + tD) / 2) ^ 2) ≤
      Real.log (radialRho r tA * radialRho r tD) := by
    rw [Real.log_pow, Real.log_mul hrhoA_pos.ne' hrhoD_pos.ne']
    push_cast; linarith
  have hsq_le : radialRho r ((tA + tD) / 2) ^ 2 ≤ radialRho r tA * radialRho r tD :=
    (Real.log_le_log_iff (sq_pos_of_pos hrhoM_pos) (mul_pos hrhoA_pos hrhoD_pos)).mp hlog_ineq
  nlinarith

/-! ### 3B. `three_edge_cap`: `h_Q`, Shared-Chain Rational Identities, `κ_3 = 7/20`, `P48` -/

/-- Exact radial-wedge area term `h_Q(r, δ) = (1/2) ρ(r, δ/2)² sin δ`. -/
def threeEdgeH (r d : ℝ) : ℝ := (1 / 2) * radialRho r (d / 2) ^ 2 * Real.sin d

theorem hasDerivAt_threeEdgeH {r d : ℝ} (hr : r ≠ 0) (hrad : Real.sin (d / 2) ^ 2 < r ^ 2) :
    HasDerivAt (threeEdgeH r)
      ((1 / 2) * radialRho r (d / 2) ^ 2 * (Real.cos d + Real.sin d * radialLogDeriv r (d / 2))) d := by
  have hhalf : HasDerivAt (fun x => x / 2) (1 / 2) d := by
    simpa using (hasDerivAt_id d).div_const 2
  have hrho := (hasDerivAt_radialRho hr hrad).comp d hhalf
  have hrho2 := hrho.pow 2
  have hprod := (hrho2.const_mul (1 / 2)).mul (Real.hasDerivAt_sin d)
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · dsimp only [threeEdgeH, Pi.mul_apply, Pi.pow_apply, Function.comp_def]
  · dsimp only [Pi.pow_apply, Function.comp_def]; ring

/-- Shared-chain denominator sequence `D_0, D_1, D_2, D_3`. -/
def chainD0 : ℝ := 1
def chainD1 : ℝ := 2
def chainD2 (u : ℝ) : ℝ := 3 - u ^ 2
def chainD3 (u : ℝ) : ℝ := 4 * (1 - u ^ 2)

/-- Exact shared-chain rational recurrence identities for `n = 2, 3, 4` (`field_simp; ring`). -/
theorem chain_recurrence_identities (u : ℝ) :
    chainD2 u = 2 * chainD1 - chainD0 - u ^ 2 ∧
    chainD3 u = 2 * chainD2 u - chainD1 - 2 * u ^ 2 ∧
    chainD2 u + 1 = 4 - u ^ 2 := by
  unfold chainD0 chainD1 chainD2 chainD3
  constructor <;> [ring; constructor <;> ring]

/-- Exact shared-chain `b_n`, `b'_n`, `x_n²`, and `area_n` rational identities for `n = 2, 3, 4`. -/
theorem chain_n2_identity {u : ℝ} (hu : u ≠ 0) :
    let b2 := (1 + u ^ 2) / (2 * u)
    let x2sq := 1 - (1 - u ^ 2) ^ 2 / (4 * u ^ 2)
    b2 ^ 2 - 1 = (1 - u ^ 2) ^ 2 / (4 * u ^ 2) ∧
    x2sq = 2 - b2 ^ 2 ∧
    x2sq = (4 * u ^ 2 - (1 - u ^ 2) ^ 2) / (4 * u ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hu]; ring
  · field_simp [hu]; ring
  · field_simp [hu]

theorem chain_n3_identity {u : ℝ} (hD2 : chainD2 u ≠ 0) :
    let d2 := chainD2 u
    let b3 := 2 * u / d2
    let x3sq := 4 * u ^ 2 * (1 - u ^ 2) / d2 ^ 2
    1 - u ^ 2 = d2 - 2 ∧
    b3 ^ 2 + (3 - 5 * u ^ 2) / d2 ^ 2 = (3 - u ^ 2) / d2 ^ 2 ∧
    x3sq = b3 ^ 2 * (1 - u ^ 2) := by
  dsimp only
  unfold chainD2 at hD2 ⊢
  refine ⟨by ring, ?_, ?_⟩ <;> (field_simp [hD2]; ring)

theorem chain_n4_identity {u : ℝ} (hD3 : chainD3 u ≠ 0) :
    let d2 := chainD2 u
    let d3 := chainD3 u
    let b4 := d2 / d3
    b4 = (3 - u ^ 2) / (4 * (1 - u ^ 2)) ∧
    4 * b4 - 1 = 2 / (1 - u ^ 2) := by
  dsimp only
  unfold chainD3 at hD3 ⊢
  unfold chainD2
  have hu1 : 1 - u ^ 2 ≠ 0 := by intro h; apply hD3; rw [h]; ring
  refine ⟨rfl, ?_⟩
  field_simp [hu1]
  ring

/-- Exact `κ_3 = 7/20` arithmetic margins. -/
theorem kappa3_exact_margins :
    (1 : ℝ) < 3 * (7 / 12 : ℝ) ^ 2 ∧
    (243 * 3025 - 64 * 11449 : ℤ) = 2339 ∧
    (0 : ℤ) < 2339 := by
  norm_num

/-- Exact `P48` polynomial identity. -/
def p48Poly (x : ℝ) : ℝ :=
  9216 + 9216 * x + 22272 * x ^ 2 - 9984 * x ^ 3 + 640 * x ^ 4 + 64 * x ^ 5

theorem p48_exact_identity (x : ℝ) :
    (96 + 48 * x + 104 * x ^ 2 - 32 * x ^ 3 + 2 * x ^ 4) ^ 2 -
      4 * x ^ 3 * (36 - 12 * x + x ^ 2) * (12 + 12 * x - x ^ 2) * (8 - x) =
    p48Poly x := by
  unfold p48Poly; ring

/-- Strict positivity of `P48(x)` on `[0, 3]` (covers the full physical domain `x ∈ [0, 3]`). -/
theorem p48_pos_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) : 0 < p48Poly x := by
  unfold p48Poly
  have hdecomp : 9216 + 9216 * x + 22272 * x ^ 2 - 9984 * x ^ 3 + 640 * x ^ 4 + 64 * x ^ 5 =
      64 * (144 + 3 * x * (48 - x) + x ^ 2 * (3 - x) * (69 + (3 - x) * (16 + x))) := by ring
  rw [hdecomp]
  have h1 : 0 ≤ 3 - x := by linarith
  have h2 : 0 ≤ 48 - x := by linarith
  have h3 : 0 ≤ 16 + x := by linarith
  positivity

end

/-! ### 3C. Computable `FixedIv` Radial Primitives and 1D / 2D Checkers -/

/-- Outward interval enclosure of `radialRho r t = (cos t - √(r² - sin² t)) / r`. -/
def evalRadialRhoIv (rIv tIv : FixedIv) : Option FixedIv :=
  let st := FixedIv.sin tIv
  let ct := FixedIv.cos tIv
  let rad := FixedIv.sub (FixedIv.sq rIv) (FixedIv.sq st)
  match FixedIv.sqrt rad with
  | none => none
  | some qIv => FixedIv.div (FixedIv.sub ct qIv) rIv

/-- Outward interval enclosure of `radialLogDeriv r t = sin t / √(r² - sin² t)`. -/
def evalRadialLogDerivIv (rIv tIv : FixedIv) : Option FixedIv :=
  let st := FixedIv.sin tIv
  let rad := FixedIv.sub (FixedIv.sq rIv) (FixedIv.sq st)
  match FixedIv.sqrt rad with
  | none => none
  | some qIv => FixedIv.div st qIv

/-- Outward interval enclosure of `threeEdgeH r d = (1/2) ρ(r, d/2)² sin d`. -/
def evalThreeEdgeHIv (rIv dIv : FixedIv) : Option FixedIv :=
  let halfD := FixedIv.divPosInt dIv 2
  match evalRadialRhoIv rIv halfD with
  | none => none
  | some rhoIv =>
    let sd := FixedIv.sin dIv
    some (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq rhoIv) sd) 2)

/-- Outward interval enclosure of `threeEdgeH' r d = (1/2) ρ(r, d/2)² (cos d + sin d * b_Q(d/2))`. -/
def evalThreeEdgeHDerivIv (rIv dIv : FixedIv) : Option FixedIv :=
  let halfD := FixedIv.divPosInt dIv 2
  match evalRadialRhoIv rIv halfD, evalRadialLogDerivIv rIv halfD with
  | some rhoIv, some bIv =>
    let sd := FixedIv.sin dIv
    let cd := FixedIv.cos dIv
    let factor := FixedIv.add cd (FixedIv.mul sd bIv)
    some (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq rhoIv) factor) 2)
  | _, _ => none

/-- 1D radial objective specification (`open_chain` & 1D `three_edge_cap` tangent checks):
`c0 + c1 * δ + c2 * h_Q(r, δ) + c3 * ρ(r, δ/2) + c4 * ρ(r, δ/2)²`. -/
structure Radial1DSpec where
  r : ℚ
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  deriving DecidableEq, Repr

structure Radial1DIv where
  r : FixedIv
  c0 : FixedIv
  c1 : FixedIv
  c2 : FixedIv
  c3 : FixedIv
  c4 : FixedIv
  deriving DecidableEq, Repr

def Radial1DSpec.toIv (sp : Radial1DSpec) : Radial1DIv where
  r := FixedIv.ofRat sp.r
  c0 := FixedIv.ofRat sp.c0
  c1 := FixedIv.ofRat sp.c1
  c2 := FixedIv.ofRat sp.c2
  c3 := FixedIv.ofRat sp.c3
  c4 := FixedIv.ofRat sp.c4

def evalRadial1DIv (p : Radial1DIv) (dIv : FixedIv) : Option FixedIv :=
  let halfD := FixedIv.divPosInt dIv 2
  match evalRadialRhoIv p.r halfD, evalThreeEdgeHIv p.r dIv with
  | some rhoIv, some hIv =>
    let v := FixedIv.add
      (FixedIv.add (FixedIv.add p.c0 (FixedIv.mul p.c1 dIv)) (FixedIv.mul p.c2 hIv))
      (FixedIv.add (FixedIv.mul p.c3 rhoIv) (FixedIv.mul p.c4 (FixedIv.sq rhoIv)))
    some v
  | _, _ => none

def evalRadial1DDerivIv (p : Radial1DIv) (dIv : FixedIv) : Option FixedIv :=
  let halfD := FixedIv.divPosInt dIv 2
  match evalRadialRhoIv p.r halfD, evalRadialLogDerivIv p.r halfD, evalThreeEdgeHDerivIv p.r dIv with
  | some rhoIv, some bIv, some hdIv =>
    let drho := FixedIv.divPosInt (FixedIv.mul bIv rhoIv) 2
    let drho2 := FixedIv.mul bIv (FixedIv.sq rhoIv)
    some (FixedIv.add (FixedIv.add p.c1 (FixedIv.mul p.c2 hdIv))
      (FixedIv.add (FixedIv.mul p.c3 drho) (FixedIv.mul p.c4 drho2)))
  | _, _, _ => none

/-- 1D leaf checker (natural + 1D MVT centered-form) on `seg: Box1`. -/
def radial1DLeafCheck (p : Radial1DIv) (boundRaw : Int) (seg : Box1) : Bool :=
  if seg.x.hi < seg.x.lo then true
  else
    match evalRadial1DIv p seg.x with
    | none => false
    | some nat =>
      if nat.hi ≤ boundRaw then true
      else
        match evalRadial1DIv p (FixedIv.point seg.x.midpoint), evalRadial1DDerivIv p seg.x with
        | some vm, some gx => mvtUpper1 vm gx seg ≤ boundRaw
        | _, _ => false

def checkRadial1DTree (sp : Radial1DSpec) (boundRaw : Int) (t : BoxTree 1) (dom : Box1) : Bool :=
  checkTree1 (radial1DLeafCheck sp.toIv boundRaw) t dom

def autoCheckRadial1D (sp : Radial1DSpec) (boundRaw : Int) (depth : Nat) (dom : Box1) : Bool :=
  autoCheck1 (radial1DLeafCheck sp.toIv boundRaw) depth dom

/-- Coupled 2D `three_edge_cap` specification on `(δ_1, δ_2)`:
`c0 + a1 * δ_1 + a2 * δ_2 + b1 * h_Q(r, δ_1) + b2 * h_Q(r, δ_2) + g * h_Q(r, δ_1 + δ_2)`. -/
structure ThreeEdge2DSpec where
  r : ℚ
  c0 : ℚ
  a1 : ℚ
  a2 : ℚ
  b1 : ℚ
  b2 : ℚ
  g : ℚ
  deriving DecidableEq, Repr

structure ThreeEdge2DIv where
  r : FixedIv
  c0 : FixedIv
  a1 : FixedIv
  a2 : FixedIv
  b1 : FixedIv
  b2 : FixedIv
  g : FixedIv
  deriving DecidableEq, Repr

def ThreeEdge2DSpec.toIv (sp : ThreeEdge2DSpec) : ThreeEdge2DIv where
  r := FixedIv.ofRat sp.r
  c0 := FixedIv.ofRat sp.c0
  a1 := FixedIv.ofRat sp.a1
  a2 := FixedIv.ofRat sp.a2
  b1 := FixedIv.ofRat sp.b1
  b2 := FixedIv.ofRat sp.b2
  g := FixedIv.ofRat sp.g

def evalThreeEdge2DIv (p : ThreeEdge2DIv) (d1Iv d2Iv : FixedIv) : Option FixedIv :=
  match evalThreeEdgeHIv p.r d1Iv, evalThreeEdgeHIv p.r d2Iv,
        evalThreeEdgeHIv p.r (FixedIv.add d1Iv d2Iv) with
  | some h1, some h2, some h12 =>
    some (FixedIv.add
      (FixedIv.add (FixedIv.add p.c0 (FixedIv.mul p.a1 d1Iv)) (FixedIv.mul p.a2 d2Iv))
      (FixedIv.add (FixedIv.add (FixedIv.mul p.b1 h1) (FixedIv.mul p.b2 h2)) (FixedIv.mul p.g h12)))
  | _, _, _ => none

def evalThreeEdge2DGradIv (p : ThreeEdge2DIv) (d1Iv d2Iv : FixedIv) :
    Option (FixedIv × FixedIv) :=
  match evalThreeEdgeHDerivIv p.r d1Iv, evalThreeEdgeHDerivIv p.r d2Iv,
        evalThreeEdgeHDerivIv p.r (FixedIv.add d1Iv d2Iv) with
  | some hd1, some hd2, some hd12 =>
    let g1 := FixedIv.add (FixedIv.add p.a1 (FixedIv.mul p.b1 hd1)) (FixedIv.mul p.g hd12)
    let g2 := FixedIv.add (FixedIv.add p.a2 (FixedIv.mul p.b2 hd2)) (FixedIv.mul p.g hd12)
    some (g1, g2)
  | _, _, _ => none

/-- 2D coupled `three_edge_cap` leaf checker (natural + 2D MVT centered-form). -/
def threeEdge2DLeafCheck (p : ThreeEdge2DIv) (boundRaw : Int) (b : Box2) : Bool :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo then true
  else
    match evalThreeEdge2DIv p b.x b.y with
    | none => false
    | some nat =>
      if nat.hi ≤ boundRaw then true
      else
        match evalThreeEdge2DIv p (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint),
              evalThreeEdge2DGradIv p b.x b.y with
        | some vm, some (gx, gy) => mvtUpper2 vm gx gy b ≤ boundRaw
        | _, _ => false

def checkThreeEdge2DTree (sp : ThreeEdge2DSpec) (boundRaw : Int) (t : BoxTree 2) (dom : Box2) : Bool :=
  checkTree2 (threeEdge2DLeafCheck sp.toIv boundRaw) t dom

def autoCheckThreeEdge2D (sp : ThreeEdge2DSpec) (boundRaw : Int) (depth : Nat) (dom : Box2) : Bool :=
  autoCheck2 (threeEdge2DLeafCheck sp.toIv boundRaw) depth dom

noncomputable section

def radial1DObj (sp : Radial1DSpec) (d : ℝ) : ℝ :=
  (((sp.c0 : ℝ) + (sp.c1 : ℝ) * d) + (sp.c2 : ℝ) * threeEdgeH (sp.r : ℝ) d) +
    ((sp.c3 : ℝ) * radialRho (sp.r : ℝ) (d / 2) + (sp.c4 : ℝ) * radialRho (sp.r : ℝ) (d / 2) ^ 2)

def radial1DDeriv (sp : Radial1DSpec) (d : ℝ) : ℝ :=
  ((sp.c1 : ℝ) + (sp.c2 : ℝ) *
      ((1 / 2) * radialRho (sp.r : ℝ) (d / 2) ^ 2 *
        (Real.cos d + Real.sin d * radialLogDeriv (sp.r : ℝ) (d / 2)))) +
    ((sp.c3 : ℝ) * (radialLogDeriv (sp.r : ℝ) (d / 2) * radialRho (sp.r : ℝ) (d / 2) / 2) +
      (sp.c4 : ℝ) * (radialLogDeriv (sp.r : ℝ) (d / 2) * radialRho (sp.r : ℝ) (d / 2) ^ 2))

def threeEdge2DObj (sp : ThreeEdge2DSpec) (d1 d2 : ℝ) : ℝ :=
  (((sp.c0 : ℝ) + (sp.a1 : ℝ) * d1) + (sp.a2 : ℝ) * d2) +
    (((sp.b1 : ℝ) * threeEdgeH (sp.r : ℝ) d1 + (sp.b2 : ℝ) * threeEdgeH (sp.r : ℝ) d2) +
      (sp.g : ℝ) * threeEdgeH (sp.r : ℝ) (d1 + d2))

theorem evalRadialRhoIv_sound {rIv tIv res : FixedIv} {r t : ℝ}
    (he : evalRadialRhoIv rIv tIv = some res) (hr : rIv.Contains r) (ht : tIv.Contains t) :
    res.Contains (radialRho r t) ∧ r ≠ 0 ∧ 0 ≤ r ^ 2 - Real.sin t ^ 2 := by
  unfold evalRadialRhoIv at he
  cases hsq : FixedIv.sqrt (FixedIv.sub (FixedIv.sq rIv) (FixedIv.sq (FixedIv.sin tIv))) with
  | none => simp [hsq] at he
  | some qIv =>
    simp only [hsq] at he
    have hrad := FixedIv.sub_contains (FixedIv.sq_contains hr)
      (FixedIv.sq_contains (FixedIv.sin_contains ht))
    obtain ⟨hqC, hrad_nn⟩ := FixedIv.sqrt_contains hsq hrad
    obtain ⟨hdC, hr_ne⟩ := FixedIv.div_contains he (FixedIv.sub_contains (FixedIv.cos_contains ht) hqC) hr
    rw [← radialRho_eq_cos_sub_sqrt] at hdC
    exact ⟨hdC, hr_ne, hrad_nn⟩

theorem evalRadialLogDerivIv_sound {rIv tIv res : FixedIv} {r t : ℝ}
    (he : evalRadialLogDerivIv rIv tIv = some res) (hr : rIv.Contains r) (ht : tIv.Contains t) :
    res.Contains (radialLogDeriv r t) ∧ Real.sin t ^ 2 < r ^ 2 := by
  unfold evalRadialLogDerivIv at he
  cases hsq : FixedIv.sqrt (FixedIv.sub (FixedIv.sq rIv) (FixedIv.sq (FixedIv.sin tIv))) with
  | none => simp [hsq] at he
  | some qIv =>
    simp only [hsq] at he
    have hrad := FixedIv.sub_contains (FixedIv.sq_contains hr)
      (FixedIv.sq_contains (FixedIv.sin_contains ht))
    obtain ⟨hqC, hrad_nn⟩ := FixedIv.sqrt_contains hsq hrad
    obtain ⟨hdC, hq_ne⟩ := FixedIv.div_contains he (FixedIv.sin_contains ht) hqC
    have hrad_pos : 0 < r ^ 2 - Real.sin t ^ 2 := by
      rcases lt_or_eq_of_le hrad_nn with hlt | heq
      · exact hlt
      · exfalso; apply hq_ne; rw [← heq, Real.sqrt_zero]
    exact ⟨hdC, by linarith⟩

theorem evalThreeEdgeHIv_sound {rIv dIv res : FixedIv} {r d : ℝ}
    (he : evalThreeEdgeHIv rIv dIv = some res) (hr : rIv.Contains r) (hd : dIv.Contains d) :
    res.Contains (threeEdgeH r d) ∧ r ≠ 0 := by
  unfold evalThreeEdgeHIv at he
  cases hrho : evalRadialRhoIv rIv (FixedIv.divPosInt dIv 2) with
  | none => simp [hrho] at he
  | some rhoIv =>
    simp only [hrho, Option.some.injEq] at he
    subst he
    have hd2 : (FixedIv.divPosInt dIv 2).Contains (d / 2) := by
      simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hd
    obtain ⟨hrhoC, hr_ne, _⟩ := evalRadialRhoIv_sound hrho hr hd2
    have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains (FixedIv.sq_contains hrhoC) (FixedIv.sin_contains hd))
    refine ⟨?_, hr_ne⟩
    unfold threeEdgeH
    convert h using 1; norm_num; ring

theorem evalThreeEdgeHDerivIv_sound {rIv dIv res : FixedIv} {r d : ℝ}
    (he : evalThreeEdgeHDerivIv rIv dIv = some res) (hr : rIv.Contains r) (hd : dIv.Contains d) :
    res.Contains ((1 / 2) * radialRho r (d / 2) ^ 2 *
      (Real.cos d + Real.sin d * radialLogDeriv r (d / 2))) ∧
    r ≠ 0 ∧ Real.sin (d / 2) ^ 2 < r ^ 2 := by
  unfold evalThreeEdgeHDerivIv at he
  cases hrho : evalRadialRhoIv rIv (FixedIv.divPosInt dIv 2) with
  | none => simp [hrho] at he
  | some rhoIv =>
    cases hb : evalRadialLogDerivIv rIv (FixedIv.divPosInt dIv 2) with
    | none => simp [hrho, hb] at he
    | some bIv =>
      simp only [hrho, hb, Option.some.injEq] at he
      subst he
      have hd2 : (FixedIv.divPosInt dIv 2).Contains (d / 2) := by
        simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hd
      obtain ⟨hrhoC, hr_ne, _⟩ := evalRadialRhoIv_sound hrho hr hd2
      obtain ⟨hbC, hrad⟩ := evalRadialLogDerivIv_sound hb hr hd2
      have hfac := FixedIv.add_contains (FixedIv.cos_contains hd)
        (FixedIv.mul_contains (FixedIv.sin_contains hd) hbC)
      have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
        (FixedIv.mul_contains (FixedIv.sq_contains hrhoC) hfac)
      refine ⟨?_, hr_ne, hrad⟩
      convert h using 1; norm_num; ring

private theorem evalRadial1DIv_sound (sp : Radial1DSpec) {dIv res : FixedIv} {d : ℝ}
    (he : evalRadial1DIv sp.toIv dIv = some res) (hd : dIv.Contains d) :
    res.Contains (radial1DObj sp d) := by
  unfold evalRadial1DIv at he
  cases hrho : evalRadialRhoIv sp.toIv.r (FixedIv.divPosInt dIv 2) with
  | none => simp [hrho] at he
  | some rhoIv =>
    cases hh : evalThreeEdgeHIv sp.toIv.r dIv with
    | none => simp [hrho, hh] at he
    | some hIv =>
      simp only [hrho, hh, Option.some.injEq] at he
      subst he
      have hd2 : (FixedIv.divPosInt dIv 2).Contains (d / 2) := by
        simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hd
      have hrhoC := (evalRadialRhoIv_sound hrho (FixedIv.ofRat_contains sp.r) hd2).1
      have hhC := (evalThreeEdgeHIv_sound hh (FixedIv.ofRat_contains sp.r) hd).1
      unfold radial1DObj
      exact FixedIv.add_contains
        (FixedIv.add_contains
          (FixedIv.add_contains (FixedIv.ofRat_contains sp.c0)
            (FixedIv.mul_contains (FixedIv.ofRat_contains sp.c1) hd))
          (FixedIv.mul_contains (FixedIv.ofRat_contains sp.c2) hhC))
        (FixedIv.add_contains (FixedIv.mul_contains (FixedIv.ofRat_contains sp.c3) hrhoC)
          (FixedIv.mul_contains (FixedIv.ofRat_contains sp.c4) (FixedIv.sq_contains hrhoC)))

private theorem evalRadial1DDerivIv_sound (sp : Radial1DSpec) {dIv res : FixedIv} {d : ℝ}
    (he : evalRadial1DDerivIv sp.toIv dIv = some res) (hd : dIv.Contains d) :
    res.Contains (radial1DDeriv sp d) ∧ HasDerivAt (radial1DObj sp) (radial1DDeriv sp d) d := by
  unfold evalRadial1DDerivIv at he
  cases hrho : evalRadialRhoIv sp.toIv.r (FixedIv.divPosInt dIv 2) with
  | none => simp [hrho] at he
  | some rhoIv =>
    cases hb : evalRadialLogDerivIv sp.toIv.r (FixedIv.divPosInt dIv 2) with
    | none => simp [hrho, hb] at he
    | some bIv =>
      cases hhd : evalThreeEdgeHDerivIv sp.toIv.r dIv with
      | none => simp [hrho, hb, hhd] at he
      | some hdIv =>
        simp only [hrho, hb, hhd, Option.some.injEq] at he
        subst he
        have hd2 : (FixedIv.divPosInt dIv 2).Contains (d / 2) := by
          simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hd
        obtain ⟨hrhoC, hr_ne, _⟩ := evalRadialRhoIv_sound hrho (FixedIv.ofRat_contains sp.r) hd2
        obtain ⟨hbC, hrad⟩ := evalRadialLogDerivIv_sound hb (FixedIv.ofRat_contains sp.r) hd2
        obtain ⟨hhdC, _, _⟩ := evalThreeEdgeHDerivIv_sound hhd (FixedIv.ofRat_contains sp.r) hd
        refine ⟨?_, ?_⟩
        · unfold radial1DDeriv
          have hdrho : (FixedIv.divPosInt (FixedIv.mul bIv rhoIv) 2).Contains
              (radialLogDeriv (sp.r : ℝ) (d / 2) * radialRho (sp.r : ℝ) (d / 2) / 2) := by
            simpa only [Int.cast_ofNat] using
              FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hbC hrhoC)
          have hdrho2 := FixedIv.mul_contains hbC (FixedIv.sq_contains hrhoC)
          exact FixedIv.add_contains
            (FixedIv.add_contains (FixedIv.ofRat_contains sp.c1)
              (FixedIv.mul_contains (FixedIv.ofRat_contains sp.c2) hhdC))
            (FixedIv.add_contains (FixedIv.mul_contains (FixedIv.ofRat_contains sp.c3) hdrho)
              (FixedIv.mul_contains (FixedIv.ofRat_contains sp.c4) hdrho2))
        · have hhalf : HasDerivAt (fun x => x / 2) (1 / 2) d := by
            simpa using (hasDerivAt_id d).div_const 2
          have hrho_d := (hasDerivAt_radialRho hr_ne hrad).comp d hhalf
          have hrho2_d := hrho_d.pow 2
          have hh_d := hasDerivAt_threeEdgeH hr_ne hrad
          have h1 := ((hasDerivAt_const d (sp.c0 : ℝ)).add ((hasDerivAt_id d).const_mul (sp.c1 : ℝ))).add
            (hh_d.const_mul (sp.c2 : ℝ))
          have h2 := (hrho_d.const_mul (sp.c3 : ℝ)).add (hrho2_d.const_mul (sp.c4 : ℝ))
          have htot := h1.add h2
          refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
          · dsimp only [radial1DObj, Pi.add_apply, Pi.pow_apply, Function.comp_def, id_eq]
          · dsimp only [Pi.pow_apply, Function.comp_def, radial1DDeriv]; ring

theorem radial1DLeafCheck_sound (sp : Radial1DSpec) {boundRaw : Int} {seg : Box1}
    (hleaf : radial1DLeafCheck sp.toIv boundRaw seg = true) {d : ℝ} (hd : seg.Contains d) :
    radial1DObj sp d ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hox : seg.x.lo ≤ seg.x.hi := by
    have h1 := (contains_iff_mul seg.x d).mp hd
    exact_mod_cast (by linarith : (seg.x.lo : ℝ) ≤ seg.x.hi)
  dsimp only [radial1DLeafCheck] at hleaf
  simp only [not_lt.mpr hox, ↓reduceIte] at hleaf
  cases hnat : evalRadial1DIv sp.toIv seg.x with
  | none => simp [hnat] at hleaf
  | some nat =>
    simp only [hnat] at hleaf
    by_cases hok : nat.hi ≤ boundRaw
    · exact (evalRadial1DIv_sound sp hnat hd).2.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hok) S_pos_real.le)
    simp only [hok, ↓reduceIte] at hleaf
    cases hmid : evalRadial1DIv sp.toIv (FixedIv.point seg.x.midpoint) with
    | none => simp [hmid] at hleaf
    | some vm =>
      cases hgx : evalRadial1DDerivIv sp.toIv seg.x with
      | none => simp [hmid, hgx] at hleaf
      | some gx =>
        simp only [hmid, hgx, decide_eq_true_eq] at hleaf
        have hvm := evalRadial1DIv_sound sp hmid (FixedIv.point_contains seg.x.midpoint)
        have hm := mvtUpper1_sound (f := radial1DObj sp) (f' := radial1DDeriv sp)
          hvm
          (fun x hx => (evalRadial1DDerivIv_sound sp hgx hx).2)
          (fun x hx => (evalRadial1DDerivIv_sound sp hgx hx).1)
          hd
        exact hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast hleaf) S_pos_real.le)

theorem checkRadial1DTree_sound {sp : Radial1DSpec} {boundRaw : Int} {t : BoxTree 1} {dom : Box1}
    (h : checkRadial1DTree sp boundRaw t dom = true) {d : ℝ} (hd : dom.Contains d) :
    radial1DObj sp d ≤ (boundRaw : ℝ) / (S : ℝ) :=
  checkTree1_sound (fun _b hleaf _x hx => radial1DLeafCheck_sound sp hleaf hx) t dom h d hd

theorem autoCheckRadial1D_sound {sp : Radial1DSpec} {boundRaw : Int} {depth : Nat} {dom : Box1}
    (h : autoCheckRadial1D sp boundRaw depth dom = true) {d : ℝ} (hd : dom.Contains d) :
    radial1DObj sp d ≤ (boundRaw : ℝ) / (S : ℝ) :=
  autoCheck1_sound (fun _b hleaf _x hx => radial1DLeafCheck_sound sp hleaf hx) depth dom h d hd

private theorem evalThreeEdge2DIv_sound (sp : ThreeEdge2DSpec) {d1Iv d2Iv res : FixedIv}
    {d1 d2 : ℝ} (he : evalThreeEdge2DIv sp.toIv d1Iv d2Iv = some res)
    (hd1 : d1Iv.Contains d1) (hd2 : d2Iv.Contains d2) :
    res.Contains (threeEdge2DObj sp d1 d2) := by
  unfold evalThreeEdge2DIv at he
  cases hh1 : evalThreeEdgeHIv sp.toIv.r d1Iv with
  | none => simp [hh1] at he
  | some h1 =>
    cases hh2 : evalThreeEdgeHIv sp.toIv.r d2Iv with
    | none => simp [hh1, hh2] at he
    | some h2 =>
      cases hh12 : evalThreeEdgeHIv sp.toIv.r (FixedIv.add d1Iv d2Iv) with
      | none => simp [hh1, hh2, hh12] at he
      | some h12 =>
        simp only [hh1, hh2, hh12, Option.some.injEq] at he
        subst he
        have hc1 := (evalThreeEdgeHIv_sound hh1 (FixedIv.ofRat_contains sp.r) hd1).1
        have hc2 := (evalThreeEdgeHIv_sound hh2 (FixedIv.ofRat_contains sp.r) hd2).1
        have hc12 := (evalThreeEdgeHIv_sound hh12 (FixedIv.ofRat_contains sp.r)
          (FixedIv.add_contains hd1 hd2)).1
        unfold threeEdge2DObj
        exact FixedIv.add_contains
          (FixedIv.add_contains
            (FixedIv.add_contains (FixedIv.ofRat_contains sp.c0)
              (FixedIv.mul_contains (FixedIv.ofRat_contains sp.a1) hd1))
            (FixedIv.mul_contains (FixedIv.ofRat_contains sp.a2) hd2))
          (FixedIv.add_contains
            (FixedIv.add_contains (FixedIv.mul_contains (FixedIv.ofRat_contains sp.b1) hc1)
              (FixedIv.mul_contains (FixedIv.ofRat_contains sp.b2) hc2))
            (FixedIv.mul_contains (FixedIv.ofRat_contains sp.g) hc12))

def dThreeEdge2Dd1 (sp : ThreeEdge2DSpec) (d1 d2 : ℝ) : ℝ :=
  ((sp.a1 : ℝ) + (sp.b1 : ℝ) *
      ((1 / 2) * radialRho (sp.r : ℝ) (d1 / 2) ^ 2 *
        (Real.cos d1 + Real.sin d1 * radialLogDeriv (sp.r : ℝ) (d1 / 2)))) +
    (sp.g : ℝ) *
      ((1 / 2) * radialRho (sp.r : ℝ) ((d1 + d2) / 2) ^ 2 *
        (Real.cos (d1 + d2) + Real.sin (d1 + d2) * radialLogDeriv (sp.r : ℝ) ((d1 + d2) / 2)))

def dThreeEdge2Dd2 (sp : ThreeEdge2DSpec) (d1 d2 : ℝ) : ℝ :=
  ((sp.a2 : ℝ) + (sp.b2 : ℝ) *
      ((1 / 2) * radialRho (sp.r : ℝ) (d2 / 2) ^ 2 *
        (Real.cos d2 + Real.sin d2 * radialLogDeriv (sp.r : ℝ) (d2 / 2)))) +
    (sp.g : ℝ) *
      ((1 / 2) * radialRho (sp.r : ℝ) ((d1 + d2) / 2) ^ 2 *
        (Real.cos (d1 + d2) + Real.sin (d1 + d2) * radialLogDeriv (sp.r : ℝ) ((d1 + d2) / 2)))

private theorem evalThreeEdge2DGradIv_sound (sp : ThreeEdge2DSpec) {d1Iv d2Iv g1 g2 : FixedIv}
    {d1 d2 : ℝ} (he : evalThreeEdge2DGradIv sp.toIv d1Iv d2Iv = some (g1, g2))
    (hd1 : d1Iv.Contains d1) (hd2 : d2Iv.Contains d2) :
    g1.Contains (dThreeEdge2Dd1 sp d1 d2) ∧
    g2.Contains (dThreeEdge2Dd2 sp d1 d2) ∧
    HasDerivAt (fun t => threeEdge2DObj sp t d2) (dThreeEdge2Dd1 sp d1 d2) d1 ∧
    HasDerivAt (fun t => threeEdge2DObj sp d1 t) (dThreeEdge2Dd2 sp d1 d2) d2 := by
  unfold evalThreeEdge2DGradIv at he
  cases hh1 : evalThreeEdgeHDerivIv sp.toIv.r d1Iv with
  | none => simp [hh1] at he
  | some hd1Iv =>
    cases hh2 : evalThreeEdgeHDerivIv sp.toIv.r d2Iv with
    | none => simp [hh1, hh2] at he
    | some hd2Iv =>
      cases hh12 : evalThreeEdgeHDerivIv sp.toIv.r (FixedIv.add d1Iv d2Iv) with
      | none => simp [hh1, hh2, hh12] at he
      | some hd12Iv =>
        simp only [hh1, hh2, hh12, Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        obtain ⟨hc1, hr_ne, hrad1⟩ := evalThreeEdgeHDerivIv_sound hh1 (FixedIv.ofRat_contains sp.r) hd1
        obtain ⟨hc2, _, hrad2⟩ := evalThreeEdgeHDerivIv_sound hh2 (FixedIv.ofRat_contains sp.r) hd2
        obtain ⟨hc12, _, hrad12⟩ := evalThreeEdgeHDerivIv_sound hh12 (FixedIv.ofRat_contains sp.r)
          (FixedIv.add_contains hd1 hd2)
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold dThreeEdge2Dd1
          exact FixedIv.add_contains
            (FixedIv.add_contains (FixedIv.ofRat_contains sp.a1)
              (FixedIv.mul_contains (FixedIv.ofRat_contains sp.b1) hc1))
            (FixedIv.mul_contains (FixedIv.ofRat_contains sp.g) hc12)
        · unfold dThreeEdge2Dd2
          exact FixedIv.add_contains
            (FixedIv.add_contains (FixedIv.ofRat_contains sp.a2)
              (FixedIv.mul_contains (FixedIv.ofRat_contains sp.b2) hc2))
            (FixedIv.mul_contains (FixedIv.ofRat_contains sp.g) hc12)
        · have h1 := ((hasDerivAt_const d1 (sp.c0 : ℝ)).add ((hasDerivAt_id d1).const_mul (sp.a1 : ℝ))).add_const
            ((sp.a2 : ℝ) * d2)
          have hs1 := (hasDerivAt_threeEdgeH hr_ne hrad1).const_mul (sp.b1 : ℝ)
          have hs12 := ((hasDerivAt_threeEdgeH hr_ne hrad12).comp d1 ((hasDerivAt_id d1).add_const d2)).const_mul (sp.g : ℝ)
          have htot := h1.add ((hs1.add_const ((sp.b2 : ℝ) * threeEdgeH (sp.r : ℝ) d2)).add hs12)
          refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
          · dsimp only [threeEdge2DObj, Pi.add_apply, Function.comp_def, id_eq]
          · unfold dThreeEdge2Dd1; ring
        · have h1 := (hasDerivAt_const d2 ((sp.c0 : ℝ) + (sp.a1 : ℝ) * d1)).add
            ((hasDerivAt_id d2).const_mul (sp.a2 : ℝ))
          have hs2 := (hasDerivAt_threeEdgeH hr_ne hrad2).const_mul (sp.b2 : ℝ)
          have hs12 := ((hasDerivAt_threeEdgeH hr_ne hrad12).comp d2 ((hasDerivAt_const d2 d1).add (hasDerivAt_id d2))).const_mul (sp.g : ℝ)
          have htot := h1.add (((hasDerivAt_const d2 ((sp.b1 : ℝ) * threeEdgeH (sp.r : ℝ) d1)).add hs2).add hs12)
          refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
          · dsimp only [threeEdge2DObj, Pi.add_apply, Function.comp_def, id_eq]
          · unfold dThreeEdge2Dd2; ring

theorem threeEdge2DLeafCheck_sound (sp : ThreeEdge2DSpec) {boundRaw : Int} {b : Box2}
    (hleaf : threeEdge2DLeafCheck sp.toIv boundRaw b = true)
    {d1 d2 : ℝ} (hb : b.Contains d1 d2) :
    threeEdge2DObj sp d1 d2 ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hox : b.x.lo ≤ b.x.hi := by
    have h1 := (contains_iff_mul b.x d1).mp hb.1
    exact_mod_cast (by linarith : (b.x.lo : ℝ) ≤ b.x.hi)
  have hoy : b.y.lo ≤ b.y.hi := by
    have h1 := (contains_iff_mul b.y d2).mp hb.2
    exact_mod_cast (by linarith : (b.y.lo : ℝ) ≤ b.y.hi)
  have hnot_empty : (b.x.hi < b.x.lo || b.y.hi < b.y.lo) = false := by
    simp [not_lt.mpr hox, not_lt.mpr hoy]
  dsimp only [threeEdge2DLeafCheck] at hleaf
  simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte] at hleaf
  cases hnat : evalThreeEdge2DIv sp.toIv b.x b.y with
  | none => simp [hnat] at hleaf
  | some nat =>
    simp only [hnat] at hleaf
    by_cases hok : nat.hi ≤ boundRaw
    · exact (evalThreeEdge2DIv_sound sp hnat hb.1 hb.2).2.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hok) S_pos_real.le)
    simp only [hok, ↓reduceIte] at hleaf
    cases hmid : evalThreeEdge2DIv sp.toIv (FixedIv.point b.x.midpoint) (FixedIv.point b.y.midpoint) with
    | none => simp [hmid] at hleaf
    | some vm =>
      cases hg : evalThreeEdge2DGradIv sp.toIv b.x b.y with
      | none => simp [hmid, hg] at hleaf
      | some g2 =>
        rcases g2 with ⟨gx, gy⟩
        simp only [hmid, hg, decide_eq_true_eq] at hleaf
        have hvm := evalThreeEdge2DIv_sound sp hmid (FixedIv.point_contains _) (FixedIv.point_contains _)
        have hm := mvtUpper2_sound (f := threeEdge2DObj sp)
          (fx := dThreeEdge2Dd1 sp) (fy := dThreeEdge2Dd2 sp)
          hvm
          (fun x y hxy => (evalThreeEdge2DGradIv_sound sp hg hxy.1 hxy.2).2.2.1)
          (fun x y hxy => (evalThreeEdge2DGradIv_sound sp hg hxy.1 hxy.2).2.2.2)
          (fun x y hxy => (evalThreeEdge2DGradIv_sound sp hg hxy.1 hxy.2).1)
          (fun x y hxy => (evalThreeEdge2DGradIv_sound sp hg hxy.1 hxy.2).2.1)
          hb
        exact hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast hleaf) S_pos_real.le)

theorem checkThreeEdge2DTree_sound {sp : ThreeEdge2DSpec} {boundRaw : Int}
    {t : BoxTree 2} {dom : Box2}
    (h : checkThreeEdge2DTree sp boundRaw t dom = true) {d1 d2 : ℝ} (hd : dom.Contains d1 d2) :
    threeEdge2DObj sp d1 d2 ≤ (boundRaw : ℝ) / (S : ℝ) :=
  checkTree2_sound (fun _b hleaf _x _y hxy => threeEdge2DLeafCheck_sound sp hleaf hxy) t dom h d1 d2 hd

theorem autoCheckThreeEdge2D_sound {sp : ThreeEdge2DSpec} {boundRaw : Int}
    {depth : Nat} {dom : Box2}
    (h : autoCheckThreeEdge2D sp boundRaw depth dom = true) {d1 d2 : ℝ} (hd : dom.Contains d1 d2) :
    threeEdge2DObj sp d1 d2 ≤ (boundRaw : ℝ) / (S : ℝ) :=
  autoCheck2_sound (fun _b hleaf _x _y hxy => threeEdge2DLeafCheck_sound sp hleaf hxy) depth dom h d1 d2 hd

end
end DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
