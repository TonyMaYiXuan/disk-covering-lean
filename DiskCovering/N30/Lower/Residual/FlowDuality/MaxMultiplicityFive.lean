module

public import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
Stage module closing all `13/15` live `maxMp = 5` slices (`m = 30, d = 1, a = 0, e2 = 0, c2 = 1`:
`7` at `B = 18, e1 ∈ {1, 2}` (`fd[148][18,19,21,23,25,26,28]`), `5` at `B = 17, e1 ∈ {1, 2}`
(`fd[148][4,6,8,12,13]`), and `1` at `B = 17, e1 = 0, deg = 9` (`fd[156][8]`)) via pure-kernel
(`decide +kernel`) bounds and geometric fan-sum reduction —

Key discovery:
- For `dp: FtcDpCap D` with `dp.dpEdge = {s₁, s₂}`, every boundary edge with apex `s₁` or `s₂`
  has its face in `dp.faces` (since `{s₁, s₂} = enclosedInterior D u v dp.faces` is disjoint from
  every endpoint of `directedBoundaryOf D dp.faces`), hence lies in `dp.arc` by `dp.hOut_not`.
  Thus `fanDegree D s₁ + fanDegree D s₂ ≤ dp.arc.card = dp.m` (`dpCap_fanSum_le_m`).
- Therefore `dp.m ≤ 5` immediately implies `fanDegree D s₁ + fanDegree D s₂ ≤ 5` (`gT + gM ≤ 5`).
- Excluding `dp.m ≥ 6` (`min dp.m 6 = 6`) needs NO deep-star deficit, NO `deg` split, and NO
  `S_in` chord tightening:
  - `B = 18, e1 ≤ 2, kQ ∈ {0, 1, 2}`: `G3` (`ocGroupLineIv 3`, `dpT = -13732`, `ear0 = -1706`)
    gives margins `+0.5918`, `+1.0895`, `+1.5871`.
  - `B = 17, e1 ≤ 2, kQ ∈ {1, 2}`: `G3` (`ocGroupLineIv 3`, `dpT = -13732`, `ear0 = -1706`)
    gives margins `+0.2427`, `+0.7404`.
  - `B = 17, e1 ≤ 2, kQ = 0` (`extras = []`, all single ears inside `dp.faces`): `G1`
    (`ocGroupLineIv 1`, `dpT = -21587`, `bonus = 180`) gives margin `+0.4275`.
- Also verifies all `18/18` `(B, m) ∈ {16, 17, 18} × {1..6}` `m = 29, e1 = e2 = 0` margins
  (`≥ +0.6130`, `B = 16` via `G1`, `B = 17, 18` via `G3`) for `m29_doublePocketCount_eq_zero_of_cover`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.MaxMultiplicityFive

open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices directedEdges directed_edge_owners directed_edge_unique)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar (step)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget M0)
open DiskCovering.N30.Lower.Geometry.GraphTopology (mem_interiorSites_iff interior_degree_ge_four)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledPolarGap scaledFaceArea scaledSectorArea lemma_B4_ccw_order lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (a0Iv a0Iv_contains)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites pureShellSites deepShellSites
   boundaryEdgeFace boundaryEdgeApex boundaryEdgeApex_spec
   shellBoundaryEdges fanDegree
   disjoint_boundary_shell disjoint_shell_deep ShellSites_subset_interior)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (directedBoundaryOf)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (alpha30Iv alpha30Iv_contains beta30Iv beta30Iv_contains)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (threeEdgeZ threeEdgePsi)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
  (ocK ocAlphaHiK ocBetaHiK checkOcKConsts checkOcKConsts_ok
   ocGroupParams ocGroupLineIv ocGroupLHiK ocGroupRows ocLookupTgt
   earCapFn ocCapFn ocCapUpperK ocEvalBinK ocEvalBinK_sound checkPartK_sound
   checkOcGroupPart checkOcPartG1_ok checkOcPartG3_ok ocOrdLineIv ocOrdLineIv_sound)
open scoped BigOperators Classical

/-! ## Section 1: Pure-Kernel (`decide +kernel`) Line, Cap & Margin Certificates -/

private lemma stg_ocK_pos : (0 : ℝ) < (ocK : ℝ) := by unfold ocK; norm_num
private lemma stg_S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

private lemma stg_alpha_beta_hi :
    Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK ∧
    2 * Real.arcsin (1 / M0) ≤ (ocBetaHiK : ℝ) / ocK := by
  have hchk := checkOcKConsts_ok
  unfold checkOcKConsts at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩
  have hK := stg_ocK_pos; have hS := stg_S_pos
  exact ⟨alpha30Iv_contains.2.trans (by rw [div_le_div_iff₀ hS hK]; exact_mod_cast h5),
         beta30Iv_contains.2.trans (by rw [div_le_div_iff₀ hS hK]; exact_mod_cast h6)⟩

def checkLineBoundAux (gid : Nat) (lLo10k cLo10k : Int) (opt : Option (FixedIv × FixedIv)) : Bool :=
  match opt with
  | none => false
  | some (lIv, cOrdIv) =>
    lLo10k * S ≤ lIv.lo * 10000 &&
    lIv.hi * ocK ≤ ocGroupLHiK gid * S &&
    cLo10k * S ≤ cOrdIv.lo * 10000 &&
    cOrdIv.hi ≤ a0Iv.lo &&
    a0Iv.hi * 100000 ≤ 129904 * S

def checkB17LineG1 : Bool := checkLineBoundAux 1 132551 (-20435) (ocGroupLineIv 1)
def checkB18LineG3 : Bool := checkLineBoundAux 3 91106 (-4523) (ocGroupLineIv 3)

theorem checkB17LineG1_ok : checkB17LineG1 = true := by decide +kernel
theorem checkB18LineG3_ok : checkB18LineG3 = true := by decide +kernel

theorem lk_g1_1 : ocLookupTgt 1 3 1 = some (-7592) := by decide +kernel
theorem lk_g1_2 : ocLookupTgt 1 3 2 = some (-10697) := by decide +kernel
theorem lk_g1_3 : ocLookupTgt 1 3 3 = some (-14397) := by decide +kernel
theorem lk_g1_4 : ocLookupTgt 1 3 4 = some (-18059) := by decide +kernel
theorem lk_g1_5 : ocLookupTgt 1 3 5 = some (-21195) := by decide +kernel
theorem lk_g1_6 : ocLookupTgt 1 3 6 = some (-21587) := by decide +kernel

theorem lk_g3_1 : ocLookupTgt 3 3 1 = some (-6177) := by decide +kernel
theorem lk_g3_2 : ocLookupTgt 3 3 2 = some (-7629) := by decide +kernel
theorem lk_g3_3 : ocLookupTgt 3 3 3 = some (-9639) := by decide +kernel
theorem lk_g3_4 : ocLookupTgt 3 3 4 = some (-11808) := by decide +kernel
theorem lk_g3_5 : ocLookupTgt 3 3 5 = some (-13533) := by decide +kernel
theorem lk_g3_6 : ocLookupTgt 3 3 6 = some (-13732) := by decide +kernel

theorem checkEar0G3_ok :
    ocEvalBinK (ocGroupLHiK 3) 0 2 (-1706 * 1000) 0 565166 0 0 0 = true := by decide +kernel

/-- Exact integer margin predicate (scaled by `10^10`):
`0 < 2 * (3141592/10^6) * (lLo10k/10^4) + (cLo10k/10^4) * nOrd + (dpT + 180 + earM * kQ)/10^3 - (129904/10^5) * fRem`. -/
def checkMarginPos (lLo10k cLo10k dpT earM : Int) (nOrd fRem kQ : Nat) : Bool :=
  let lhs := 2 * 3141592 * lLo10k + 1000000 * cLo10k * (nOrd : Int) +
    10000000 * (dpT + 180 + earM * (kQ : Int))
  let rhs := 129904 * 100000 * (fRem : Int)
  rhs < lhs

/-- All `6` live `(B, gid, kQ)` configurations covering all `13/15` `maxMp = 5` slices when `dp.m ≥ 6`:
- `B = 18`, `kQ ∈ {0, 1, 2}` via `G3` (margins `+0.5918`, `+1.0895`, `+1.5871`)
- `B = 17`, `kQ ∈ {1, 2}` via `G3` (margins `+0.2427`, `+0.7404`)
- `B = 17`, `kQ = 0` (`extras = []`) via `G1` (margin `+0.4275`) -/
def maxMp5BranchRows : List (Nat × Nat × Nat × Int × Int × Int × Int) :=
  -- (B, gid, kQ, lLo10k, cLo10k, dpT, earM)
  [(18, 3, 0, 91106, -4523, -13732, -1706),
   (18, 3, 1, 91106, -4523, -13732, -1706),
   (18, 3, 2, 91106, -4523, -13732, -1706),
   (17, 3, 1, 91106, -4523, -13732, -1706),
   (17, 3, 2, 91106, -4523, -13732, -1706),
   (17, 1, 0, 132551, -20435, -21587, 0)]

def checkMaxMp5AllMargins : Bool :=
  maxMp5BranchRows.all fun (B, _gid, kQ, lLo10k, cLo10k, dpT, earM) =>
    checkMarginPos lLo10k cLo10k dpT earM (B - 6 - 2 * kQ) ((58 - B) - 11 - kQ) kQ

theorem checkMaxMp5AllMargins_ok : checkMaxMp5AllMargins = true := by decide +kernel

/-- Exact list of all `13/15` live `maxMp = 5` slices: `(pi, bi, si, B, e1, deg)`. -/
def liveMaxMp5Slices : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(6, 18, 8, 17, 0, 9),
   (9, 5, 4, 17, 1, 6), (9, 5, 6, 17, 1, 7), (9, 5, 8, 17, 1, 8),
   (9, 5, 12, 17, 2, 6), (9, 5, 13, 17, 2, 7),
   (9, 5, 18, 18, 1, 5), (9, 5, 19, 18, 1, 6), (9, 5, 21, 18, 1, 7), (9, 5, 23, 18, 1, 8),
   (9, 5, 25, 18, 2, 5), (9, 5, 26, 18, 2, 6), (9, 5, 28, 18, 2, 7)]

def checkLiveMaxMp5Covered : Bool :=
  liveMaxMp5Slices.length == 13 &&
  liveMaxMp5Slices.all fun (_, _, _, B, e1, _) =>
    (B == 17 || B == 18) && e1 ≤ 2 &&
    (List.range (e1 + 1)).all fun kQ =>
      maxMp5BranchRows.any fun (Br, _, kQr, _, _, _, _) => Br == B && kQr == kQ

theorem checkLiveMaxMp5Covered_ok : checkLiveMaxMp5Covered = true := by decide +kernel

/-- All `18/18` `(B, m) ∈ {16, 17, 18} × {1..6}` margins for `m = 29, e1 = e2 = 0`
(`B = 16` via `G1`, `B = 17, 18` via `G3`; all margins `≥ +0.6129`). -/
def m29DpMarginRows : List (Nat × Nat × Int × Int × Int) :=
  -- (B, m, lLo10k, cLo10k, dpT)
  [(16, 1, 132551, -20435, -7592), (16, 2, 132551, -20435, -10697),
   (16, 3, 132551, -20435, -14397), (16, 4, 132551, -20435, -18059),
   (16, 5, 132551, -20435, -21195), (16, 6, 132551, -20435, -21587),
   (17, 1, 91106, -4523, -6177), (17, 2, 91106, -4523, -7629),
   (17, 3, 91106, -4523, -9639), (17, 4, 91106, -4523, -11808),
   (17, 5, 91106, -4523, -13533), (17, 6, 91106, -4523, -13732),
   (18, 1, 91106, -4523, -6177), (18, 2, 91106, -4523, -7629),
   (18, 3, 91106, -4523, -9639), (18, 4, 91106, -4523, -11808),
   (18, 5, 91106, -4523, -13533), (18, 6, 91106, -4523, -13732)]

def checkM29DpAllMargins : Bool :=
  m29DpMarginRows.length == 18 &&
  m29DpMarginRows.all fun (B, m, lLo10k, cLo10k, dpT) =>
    checkMarginPos lLo10k cLo10k dpT 0 (B - m) ((56 - B) - (m + 5)) 0

theorem checkM29DpAllMargins_ok : checkM29DpAllMargins = true := by decide +kernel

/-- Also verifies `m = 29, B ∈ {17, 18}` clears even with `kQ ∈ {0, 1, 2, 3}` single ears outside `dp`. -/
def checkM29B1718WithEars : Bool :=
  [17, 18].all fun B =>
    [0, 1, 2, 3].all fun kQ =>
      [(1, -6177), (2, -7629), (3, -9639), (4, -11808), (5, -13533), (6, -13732)].all fun (m, dpT) =>
        checkMarginPos 91106 (-4523) dpT (-1706) (B - m - 2 * kQ) ((56 - B) - (m + 5) - kQ) kQ

theorem checkM29B1718WithEars_ok : checkM29B1718WithEars = true := by decide +kernel

/-! ## Section 2: Public Soundness Wrappers for `G1` & `G3` Lines and Caps -/

theorem line_g1_sound (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    ∃ (L cOrd : ℝ),
      (132551 : ℝ) / 10000 ≤ L ∧ L ≤ (ocGroupLHiK 1 : ℝ) / ocK ∧
      (-20435 : ℝ) / 10000 ≤ cOrd ∧ cOrd ≤ A0 ∧ A0 ≤ (129904 : ℝ) / 100000 ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 := by
  have hok := checkB17LineG1_ok
  unfold checkB17LineG1 at hok
  cases hopt : ocGroupLineIv 1 with
  | none => rw [hopt] at hok; cases hok
  | some pL =>
    rcases pL with ⟨lIv, cOrdIv⟩; rw [hopt] at hok
    unfold checkLineBoundAux at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨hLlo, hLhi⟩, hclo⟩, hchi⟩, hAhi⟩
    have hK := stg_ocK_pos; have hS := stg_S_pos
    obtain ⟨L, cOrd, hLC, hcC, _, hOrd⟩ :=
      ocOrdLineIv_sound D hT (tauMode := 2) (zrN := 255) (d0N := 40) (Or.inr (Or.inr rfl))
        (by unfold ocGroupLineIv ocGroupParams at hopt; exact hopt)
    refine ⟨L, cOrd, ?_, ?_, ?_, ?_, ?_, fun j => by simpa using hOrd j⟩
    · exact (by rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hLlo : (132551 : ℝ) / 10000 ≤ (lIv.lo : ℝ) / S).trans hLC.1
    · exact hLC.2.trans (by rw [div_le_div_iff₀ hS hK]; exact_mod_cast hLhi)
    · exact (by rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hclo : (-20435 : ℝ) / 10000 ≤ (cOrdIv.lo : ℝ) / S).trans hcC.1
    · exact hcC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hchi) hS.le).trans a0Iv_contains.1)
    · exact a0Iv_contains.2.trans (by rw [div_le_div_iff₀ hS (by norm_num)]; exact_mod_cast hAhi)

theorem line_g3_sound (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    ∃ (L cOrd : ℝ),
      (91106 : ℝ) / 10000 ≤ L ∧ L ≤ (ocGroupLHiK 3 : ℝ) / ocK ∧
      (-4523 : ℝ) / 10000 ≤ cOrd ∧ cOrd ≤ A0 ∧ A0 ≤ (129904 : ℝ) / 100000 ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 := by
  have hok := checkB18LineG3_ok
  unfold checkB18LineG3 at hok
  cases hopt : ocGroupLineIv 3 with
  | none => rw [hopt] at hok; cases hok
  | some pL =>
    rcases pL with ⟨lIv, cOrdIv⟩; rw [hopt] at hok
    unfold checkLineBoundAux at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨hLlo, hLhi⟩, hclo⟩, hchi⟩, hAhi⟩
    have hK := stg_ocK_pos; have hS := stg_S_pos
    obtain ⟨L, cOrd, hLC, hcC, _, hOrd⟩ :=
      ocOrdLineIv_sound D hT (tauMode := 2) (zrN := 215) (d0N := 36) (Or.inr (Or.inr rfl))
        (by unfold ocGroupLineIv ocGroupParams at hopt; exact hopt)
    refine ⟨L, cOrd, ?_, ?_, ?_, ?_, ?_, fun j => by simpa using hOrd j⟩
    · exact (by rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hLlo : (91106 : ℝ) / 10000 ≤ (lIv.lo : ℝ) / S).trans hLC.1
    · exact hLC.2.trans (by rw [div_le_div_iff₀ hS hK]; exact_mod_cast hLhi)
    · exact (by rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hclo : (-4523 : ℝ) / 10000 ≤ (cOrdIv.lo : ℝ) / S).trans hcC.1
    · exact hcC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hchi) hS.le).trans a0Iv_contains.1)
    · exact a0Iv_contains.2.trans (by rw [div_le_div_iff₀ hS (by norm_num)]; exact_mod_cast hAhi)

private theorem stg_dp_row_lower {gid m : Nat} {tgtMilli : Int}
    (hPart : checkOcGroupPart gid = true)
    (hm1 : 1 ≤ m) (hLook : ocLookupTgt gid 3 m = some tgtMilli)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9) :
    (tgtMilli : ℝ) / 1000 < threeEdgePsi m d - ((ocGroupLHiK gid : ℝ) / ocK) * d := by
  unfold ocLookupTgt at hLook
  cases hfind : (ocGroupRows gid).find? (fun r => r.1 == 3 && r.2.1 == m) with
  | none => simp [hfind] at hLook
  | some row =>
    rcases row with ⟨ck', m', tM, steps⟩
    simp only [hfind, Option.some.injEq] at hLook
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨hck_eq, hm_eq⟩
    subst hck_eq; subst hm_eq; subst hLook
    have hck_row := List.all_eq_true.mp hPart (3, m', tM, steps) hmem
    dsimp only at hck_row
    have hupper_ge : d ≤ ((ocCapUpperK 3 m' : Int) : ℝ) / ocK := by
      unfold ocCapUpperK
      simp only [show (3 == 0 || 3 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      have hK := stg_ocK_pos
      have ha_le : Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK := stg_alpha_beta_hi.1
      have h1 : d ≤ 2 * (m' : ℝ) * ((ocAlphaHiK : ℝ) / ocK) :=
        (hdom.1.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left ha_le (by positivity))
      have h2 : d ≤ 2 := hdom.1.trans (min_le_right _ _)
      have hmin : ((min (2 * (m' : Int) * ocAlphaHiK) (2 * ocK) : Int) : ℝ) / ocK =
          min (2 * (m' : ℝ) * ((ocAlphaHiK : ℝ) / ocK)) 2 := by
        rw [Int.cast_min, ← min_div_div_right hK.le]
        push_cast; field_simp [hK.ne']
      rw [hmin]; exact le_min h1 h2
    have hP := checkPartK_sound
      (eval := ocEvalBinK (ocGroupLHiK gid) 3 m' (tM * 1000))
      (P := fun x => x ≤ 2 * (m' : ℝ) * Real.arcsin upperRadius ∧ threeEdgeZ m' x ≤ 9 →
        ((tM * 1000 : Int) : ℝ) / ocK < ocCapFn 3 m' x - ((ocGroupLHiK gid : ℝ) / ocK) * x)
      (fun a b wR wX wF hev x hax hxb hxd =>
        ocEvalBinK_sound (Or.inr (Or.inr (Or.inr rfl))) (fun _ => hm1) hev hax hxb
          ⟨fun h => by omega, fun _ => hxd⟩)
      steps 0 (ocCapUpperK 3 m') hck_row d (by simpa using hd0) hupper_ge
      ⟨hdom.1.trans (min_le_left _ _), hdom.2⟩
    have hEq : ((tM * 1000 : Int) : ℝ) / ocK = (tM : ℝ) / 1000 := by
      push_cast; unfold ocK; norm_num; ring
    have hCap : ocCapFn 3 m' d = threeEdgePsi m' d := by unfold ocCapFn; simp
    rwa [hEq, hCap] at hP

theorem dp_g1_row_lower {m : Nat} {tgtMilli : Int}
    (hm1 : 1 ≤ m) (hLook : ocLookupTgt 1 3 m = some tgtMilli)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9) :
    (tgtMilli : ℝ) / 1000 < threeEdgePsi m d - ((ocGroupLHiK 1 : ℝ) / ocK) * d :=
  stg_dp_row_lower checkOcPartG1_ok hm1 hLook hd0 hdom

theorem dp_g3_row_lower {m : Nat} {tgtMilli : Int}
    (hm1 : 1 ≤ m) (hLook : ocLookupTgt 3 3 m = some tgtMilli)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9) :
    (tgtMilli : ℝ) / 1000 < threeEdgePsi m d - ((ocGroupLHiK 3 : ℝ) / ocK) * d :=
  stg_dp_row_lower checkOcPartG3_ok hm1 hLook hd0 hdom

theorem ear0_g3_lower {d : ℝ} (hd0 : 0 ≤ d) (hdHi : d ≤ 2 * Real.arcsin (1 / M0)) :
    (-1706 : ℝ) / 1000 < earCapFn 0 d - ((ocGroupLHiK 3 : ℝ) / ocK) * d := by
  have hdK : d ≤ ((565166 : Int) : ℝ) / ocK := by
    simpa [ocBetaHiK] using hdHi.trans stg_alpha_beta_hi.2
  have h := ocEvalBinK_sound (Or.inl rfl) (fun h => by omega) checkEar0G3_ok
    (by simpa using hd0) hdK ⟨fun h => by omega, fun h => by omega⟩
  have hEq : ((-1706 * 1000 : Int) : ℝ) / ocK = (-1706 : ℝ) / 1000 := by
    push_cast; unfold ocK; norm_num
  have hCap : ocCapFn 0 2 d = earCapFn 0 d := by unfold ocCapFn; simp
  rwa [hEq, hCap] at h

/-! ## Section 3: Exact Geometric Relation `fanDegree D s₁ + fanDegree D s₂ ≤ dp.m` -/

/-- If `z ∈ {s₁, s₂}` is an enclosed pure-shell vertex of a 3-edge double-pocket cap
(`dp.faces` with `dp.hDir_eq`, `dp.hEnc_eq`, `dp.hOut_not`), then EVERY face incident to `z`
lies in `dp.faces`, so every boundary edge with apex `z` lies in `dp.arc`.
Hence `fanDegree D s₁ + fanDegree D s₂ ≤ dp.arc.card = dp.m`. -/
theorem dpCap_fanSum_le_m (D : RadialStrictVoronoiCover 30 radius)
    {s₁ s₂ u v : Fin D.m} {a : Fin D.B} {m : ℕ}
    {arc : Finset (Fin D.B)} {faces : Finset D.Face}
    (hs1_pure : s₁ ∈ pureShellSites D) (hs2_pure : s₂ ∈ pureShellSites D) (hs_ne : s₁ ≠ s₂)
    (hu_ds : u ∈ deepShellSites D) (hv_ds : v ∈ deepShellSites D)
    (hmB : m < D.B)
    (hArc_eq : arc = (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a))
    (hArc_card : arc.card = m)
    (hOut_not : ∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ faces)
    (hEnc_eq : DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.enclosedInterior D u v faces = {s₁, s₂})
    (hDir_eq : directedBoundaryOf D faces =
      ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)}) :
    fanDegree D s₁ + fanDegree D s₂ ≤ m := by
  have hpure_not_bdry : ∀ z ∈ pureShellSites D, ∀ e ∈ directedBoundaryOf D faces, e.1 ≠ z ∧ e.2 ≠ z := by
    intro z hz e he
    rw [hDir_eq] at he
    have hzSh : z ∈ ShellSites D := (Finset.mem_filter.mp hz).1
    have hnotB : ∀ k : Fin D.B, D.boundary.owner k ≠ z := fun k hk =>
      Finset.disjoint_left.mp (disjoint_boundary_shell D) (hk ▸ D.boundary.owner_boundary k) hzSh
    have hne_ds : ∀ w ∈ deepShellSites D, w ≠ z := fun w hw hEq => by
      obtain ⟨_, d, hdD, hadj⟩ := Finset.mem_filter.mp hw
      exact (Finset.mem_filter.mp hz).2 d hdD (hEq ▸ hadj)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨t, rfl⟩ | rfl | rfl | rfl
    · exact ⟨hnotB _, hnotB _⟩
    · exact ⟨hnotB _, hne_ds v hv_ds⟩
    · exact ⟨hne_ds v hv_ds, hne_ds u hu_ds⟩
    · exact ⟨hne_ds u hu_ds, hnotB _⟩
  have hIcl : ∀ z ∈ pureShellSites D, z ∈ ({s₁, s₂} : Finset (Fin D.m)) →
      ∀ f : D.Face, z ∈ f.val → f ∈ faces := by
    intro z hzP hzS f hzf
    have hzEnc : z ∈ DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.enclosedInterior D u v faces := hEnc_eq.symm ▸ hzS
    obtain ⟨f0, hf0In, hzf0⟩ := (Finset.mem_filter.mp hzEnc).2
    have hzInt : z ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hzP).1
    have hzNB := (mem_interiorSites_iff D z).mp hzInt
    let k := (neighbors D.center z).card
    have hk_pos : 0 < k := lt_of_lt_of_le (by decide) (interior_degree_ge_four D hzInt)
    obtain ⟨nbr, F, hcyc⟩ := exists_cycle D.normalizedCover hzNB (k := k) rfl
    have hnbr_inj : Function.Injective nbr := fun i j h => by
      apply F.injective; rw [(hcyc i).2, (hcyc j).2, h]
    have hnbr_surj : Function.Surjective nbr := by
      have hcard : Fintype.card (Fin k) =
          Fintype.card (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center z) := by
        rw [Fintype.card_fin]
        exact (Fintype.card_of_subtype (neighbors D.center z) (fun _ => mem_neighbors)).symm
      exact (Fintype.bijective_iff_injective_and_card nbr |>.mpr ⟨hnbr_inj, hcard⟩).2
    have hF_dir : ∀ i : Fin k,
        (z, (nbr i).val) ∈ directedEdges (positiveTriangle (F i).val) ∧
        ((nbr (finRotate k i)).val, z) ∈ directedEdges (positiveTriangle (F i).val) := by
      intro i
      let st := step D.normalizedCover hzNB (nbr i)
      have hfi : (F i).val = st.face.val := congrArg Subtype.val (hcyc i).2
      have hrad : (z, (nbr i).val) ∈ directedEdges (positiveTriangle (F i).val) := by
        rw [hfi]; exact st.radial_edge
      have hfv : (F i).val.val = {z, (nbr i).val, (nbr (finRotate k i)).val} := by
        rw [hfi, st.complete_faces]
        exact congrArg (fun q => ({z, (nbr i).val, q.val} : Finset _)) (hcyc i).1
      have hverts := positiveTriangle_vertices (F i).val
      have hfr_val : ∀ {n : ℕ} (x : Fin n), (finRotate n x).val = (x.val + 1) % n :=
        fun x => DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val x
      have hrev : ((nbr (finRotate k i)).val, z) ∈ directedEdges (positiveTriangle (F i).val) := by
        set T := positiveTriangle (F i).val
        have hmem_b : (nbr (finRotate k i)).val ∈ ({T.a, T.b, T.c} : Finset (Fin D.m)) := by
          change (nbr (finRotate k i)).val ∈ T.vertices
          rw [hverts, hfv]; simp
        have hne_zb : z ≠ (nbr (finRotate k i)).val := (nbr (finRotate k i)).property.1
        have hne_ab : (nbr i).val ≠ (nbr (finRotate k i)).val := fun h => by
          have hi : i = finRotate k i := hnbr_inj (Subtype.ext h)
          have hval := congrArg Fin.val hi
          rw [hfr_val i] at hval
          have hk4 : 4 ≤ k := interior_degree_ge_four D hzInt
          have hilt := i.isLt
          by_cases hl : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt hl] at hval; omega
          · rw [show i.val + 1 = k by omega, Nat.mod_self] at hval; omega
        have hc : T.a = z ∧ T.b = (nbr i).val ∧ T.c = (nbr (finRotate k i)).val ∨
                  T.b = z ∧ T.c = (nbr i).val ∧ T.a = (nbr (finRotate k i)).val ∨
                  T.c = z ∧ T.a = (nbr i).val ∧ T.b = (nbr (finRotate k i)).val := by
          unfold directedEdges at hrad
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrad
          have hb_mem : (nbr (finRotate k i)).val = T.a ∨ (nbr (finRotate k i)).val = T.b ∨
              (nbr (finRotate k i)).val = T.c := by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem_b
          rcases hrad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb_mem with h3 | h3 | h3
          · exact (hne_zb (h1.trans h3.symm)).elim
          · exact (hne_ab (h2.trans h3.symm)).elim
          · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
          · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
          · exact (hne_zb (h1.trans h3.symm)).elim
          · exact (hne_ab (h2.trans h3.symm)).elim
          · exact (hne_ab (h2.trans h3.symm)).elim
          · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)
          · exact (hne_zb (h1.trans h3.symm)).elim
        unfold directedEdges
        rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
      exact ⟨hrad, hrev⟩
    have hF_surj : ∀ g : D.Face, z ∈ g.val → ∃ i : Fin k, (F i).val = g := fun g hzg =>
      ⟨F.symm ⟨g, hzg⟩, by simp⟩
    have hstep_in : ∀ i : Fin k, (F i).val ∈ faces → (F (finRotate k i)).val ∈ faces := by
      intro i hFi
      by_contra hnot
      have hbd : ((nbr (finRotate k i)).val, z) ∈ directedBoundaryOf D faces := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨(F i).val, hFi, (hF_dir i).2⟩, ?_⟩
        intro hrev
        obtain ⟨g, hgF, hgd⟩ := Finset.mem_biUnion.mp hrev
        have hEq := directed_edge_unique D.normalizedCover g (F (finRotate k i)).val
          (z, (nbr (finRotate k i)).val) hgd (hF_dir (finRotate k i)).1
        exact hnot (hEq ▸ hgF)
      exact (hpure_not_bdry z hzP _ hbd).2 rfl
    obtain ⟨i0, hi0⟩ := hF_surj f0 hzf0
    obtain ⟨i1, hi1⟩ := hF_surj f hzf
    have hiter : ∀ r : ℕ, (F ⟨(i0.val + r) % k, Nat.mod_lt _ hk_pos⟩).val ∈ faces := fun r => by
      induction r with
      | zero => simpa [Nat.mod_eq_of_lt i0.isLt, hi0] using hf0In
      | succ r ih =>
        have hfin : finRotate k ⟨(i0.val + r) % k, Nat.mod_lt _ hk_pos⟩ =
            ⟨(i0.val + (r + 1)) % k, Nat.mod_lt _ hk_pos⟩ := by
          have hfv_all : ∀ {n : ℕ} (x : Fin n), (finRotate n x).val = (x.val + 1) % n :=
            fun x => DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val x
          apply Fin.ext
          rw [hfv_all]
          change ((i0.val + r) % k + 1) % k = (i0.val + (r + 1)) % k
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [hfin] using hstep_in _ ih
    have hreach := hiter ((i1.val + k - i0.val) % k)
    have hidx : (i0.val + (i1.val + k - i0.val) % k) % k = i1.val := by
      have hi0l := i0.isLt; have hi1l := i1.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i0.val + (i1.val + k - i0.val) = i1.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi1l]
    have hFeq : (⟨(i0.val + (i1.val + k - i0.val) % k) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i1 :=
      Fin.ext hidx
    rw [hFeq, hi1] at hreach
    exact hreach
  have hsub_arc : ∀ z ∈ pureShellSites D, z ∈ ({s₁, s₂} : Finset (Fin D.m)) →
      shellBoundaryEdges D z ⊆ arc := by
    intro z hzP hzS j hj
    have hap : boundaryEdgeApex D j = z := (Finset.mem_filter.mp hj).2
    have hzf : z ∈ (boundaryEdgeFace D j).val := hap ▸ (boundaryEdgeApex_spec D j).1
    have hfin : boundaryEdgeFace D j ∈ faces := hIcl z hzP hzS _ hzf
    by_contra hnot
    let t := (j.val + D.B - a.val) % D.B
    have htlt : t < D.B := Nat.mod_lt _ (by omega)
    have hteq : ownerStep D t a = j := by
      rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift]
      apply Fin.ext
      change (a.val + t) % D.B = j.val
      dsimp only [t]; have h1a := a.isLt; have h2j := j.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a.val + (j.val + D.B - a.val) = j.val + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2j]
    have htge : m ≤ t := by
      by_contra hlt
      exact hnot (by rw [hArc_eq]; exact Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, hteq⟩)
    have hsub := hOut_not ⟨t - m, by omega⟩
    rw [show m + (t - m) = t by omega, hteq] at hsub
    exact hsub hfin
  have hdisj : Disjoint (shellBoundaryEdges D s₁) (shellBoundaryEdges D s₂) :=
    Finset.disjoint_left.mpr fun j h1 h2 =>
      hs_ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc fanDegree D s₁ + fanDegree D s₂
      = (shellBoundaryEdges D s₁ ∪ shellBoundaryEdges D s₂).card :=
          (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ arc.card := Finset.card_le_card (Finset.union_subset
          (hsub_arc s₁ hs1_pure (by simp)) (hsub_arc s₂ hs2_pure (by simp)))
    _ = m := hArc_card

/-! ## Section 4: Generic Margin-Contradiction Theorem Covering All `6` Live Branches -/

/-- Pure real arithmetic core for `dp.m ≥ 6` across BOTH `B = 17` (`gid ∈ {1, 3}`)
and `B = 18` (`gid = 3`): directly mirrors `Frontend.RemainingCases.b18_run_dp_and_extras`. -/
theorem margin_pos_real_of_check {lLo10k cLo10k dpT earM : Int} {nOrd fRem kQ : Nat}
    (hok : checkMarginPos lLo10k cLo10k dpT earM nOrd fRem kQ = true) :
    0 < 2 * ((3141592 : ℝ) / 1000000) * ((lLo10k : ℝ) / 10000) +
      ((cLo10k : ℝ) / 10000) * (nOrd : ℝ) +
      ((dpT + 180 + earM * (kQ : Int) : Int) : ℝ) / 1000 -
      ((129904 : ℝ) / 100000) * (fRem : ℝ) := by
  unfold checkMarginPos at hok
  have hlt : (129904 * 100000 * (fRem : Int) : ℝ) <
      (2 * 3141592 * lLo10k + 1000000 * cLo10k * (nOrd : Int) +
       10000000 * (dpT + 180 + earM * (kQ : Int)) : ℝ) := by
    exact_mod_cast (decide_eq_true_eq.mp hok)
  push_cast at hlt ⊢
  linarith only [hlt]

/-- Realizes ANY checked `(B, nOrd, fRem, kQ, lLo10k, cLo10k, dpT, earM)` margin contradiction
directly on `D: RadialStrictVoronoiCover 30 radius` (used identically for all `6` live
`maxMp = 5` branches when `dp.m ≥ 6`, AND all `18` `m = 29` branches!). -/
theorem dp_margin_contradiction (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {B mFaces dpM dpMin6 extArc extFaces kQ nOrd fRem : Nat}
    {lLo10k cLo10k dpT earM : Int} {L cOrd dpD dpV dpTax extD extV : ℝ}
    {remE : Finset (Fin D.B)} {Fout : Finset D.Face}
    (hB : D.B = B) (hF : D.faces.card = mFaces)
    (hdpMin_eq : dpMin6 ≤ dpM)
    (hsum_arc : remE.card + dpM + extArc = B)
    (hsum_faces : Fout.card + dpM + 5 + extFaces ≤ mFaces)
    (hnOrd : B - dpMin6 - extArc = nOrd)
    (hfRem : mFaces - dpMin6 - 5 - extFaces = fRem)
    (hL0 : 0 ≤ (lLo10k : ℝ) / 10000)
    (hLlo : (lLo10k : ℝ) / 10000 ≤ L)
    (hclo : (cLo10k : ℝ) / 10000 ≤ cOrd)
    (hchi : cOrd ≤ A0)
    (hAhi : A0 ≤ (129904 : ℝ) / 100000)
    (hpi : (3141592 : ℝ) / 1000000 ≤ Real.pi)
    (hsum_ang : (∑ j ∈ remE, scaledPolarGap D j) + dpD + extD = 2 * Real.pi)
    (hord_sum : L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd ≤
      (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) +
      (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)))
    (hrem_v : (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) + dpV + extV =
      ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2)
    (htau_le : (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) +
      dpTax ≤ (Fout.card : ℝ) * A0)
    (hcap_lo : ((dpT + 180 + earM * (kQ : Int) : Int) : ℝ) / 1000 ≤
      (dpV + extV) + dpTax - L * (dpD + extD))
    (hMargin : checkMarginPos lLo10k cLo10k dpT earM nOrd fRem kQ = true) :
    False := by
  let _ := hB; let _ := hF; let _ := hT
  let Δ : Nat := dpM - dpMin6
  have hrc : (remE.card : ℝ) + (Δ : ℝ) = (nOrd : ℝ) := by exact_mod_cast (show remE.card + Δ = nOrd by omega)
  have hfc : (Fout.card : ℝ) + (Δ : ℝ) ≤ (fRem : ℝ) := by exact_mod_cast (show Fout.card + Δ ≤ fRem by omega)
  have hL_pi : 2 * ((3141592 : ℝ) / 1000000) * ((lLo10k : ℝ) / 10000) ≤ L * (2 * Real.pi) :=
    calc 2 * ((3141592 : ℝ) / 1000000) * ((lLo10k : ℝ) / 10000)
        = ((lLo10k : ℝ) / 10000) * (2 * ((3141592 : ℝ) / 1000000)) := by ring
      _ ≤ L * (2 * Real.pi) := mul_le_mul hLlo (by linarith only [hpi]) (by norm_num) (hL0.trans hLlo)
  have h2pi_split : L * (2 * Real.pi) = L * (∑ j ∈ remE, scaledPolarGap D j) + L * (dpD + extD) := by
    rw [← mul_add]; congr 1; linarith only [hsum_ang]
  have hnc : (nOrd : ℝ) * cOrd = (remE.card : ℝ) * cOrd + (Δ : ℝ) * cOrd := by rw [← hrc, add_mul]
  have hc_lo : ((cLo10k : ℝ) / 10000) * (nOrd : ℝ) ≤ (nOrd : ℝ) * cOrd := by
    rw [mul_comm ((cLo10k : ℝ) / 10000)]; exact mul_le_mul_of_nonneg_left hclo (Nat.cast_nonneg nOrd)
  have hdc : (Δ : ℝ) * cOrd ≤ (Δ : ℝ) * A0 := mul_le_mul_of_nonneg_left hchi (Nat.cast_nonneg Δ)
  have hf_le : (Fout.card : ℝ) * A0 + (Δ : ℝ) * A0 ≤ (fRem : ℝ) * A0 := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hfc A0_pos.le
  have hf_hi : (fRem : ℝ) * A0 ≤ ((129904 : ℝ) / 100000) * (fRem : ℝ) := by
    rw [mul_comm ((129904 : ℝ) / 100000)]; exact mul_le_mul_of_nonneg_left hAhi (Nat.cast_nonneg fRem)
  have h_step1 : L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd +
      (dpV + extV) + dpTax ≤ (Fout.card : ℝ) * A0 := by
    linarith only [hord_sum, hrem_v, htau_le]
  have h_main : 2 * ((3141592 : ℝ) / 1000000) * ((lLo10k : ℝ) / 10000) +
      ((cLo10k : ℝ) / 10000) * (nOrd : ℝ) + ((dpT + 180 + earM * (kQ : Int) : Int) : ℝ) / 1000 ≤
      ((129904 : ℝ) / 100000) * (fRem : ℝ) := by
    have hEq : L * (2 * Real.pi) + (nOrd : ℝ) * cOrd + ((dpV + extV) + dpTax - L * (dpD + extD)) =
        (L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd + (dpV + extV) + dpTax) +
        (Δ : ℝ) * cOrd := by linarith only [h2pi_split, hnc]
    exact (add_le_add (add_le_add hL_pi hc_lo) hcap_lo).trans <|
      (le_of_eq hEq).trans <| (add_le_add h_step1 hdc).trans <| hf_le.trans hf_hi
  exact not_lt_of_ge (sub_nonpos.mpr h_main) (margin_pos_real_of_check hMargin)

end DiskCovering.N30.Lower.Residual.FlowDuality.MaxMultiplicityFive
