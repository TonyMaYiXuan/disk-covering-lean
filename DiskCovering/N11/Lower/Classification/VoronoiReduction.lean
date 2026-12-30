module

public import DiskCovering.Geometry.Basic.Normalization
public import DiskCovering.N11.Lower.Classification.Targets
public import DiskCovering.N11.Lower.Classification.CandidateCaseBridge
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.Basic.GeneralPosition
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
The first, parameterized geometric exit for the 11-disk lower-bound
classification.  It starts from the original cover and only uses the strict
radius slack.  It does not assume general position or a combinatorial Voronoi
dual.  The exact finite census consumes the output of this module later.
-/

namespace DiskCovering.N11.Lower.Classification.Classification11
open Root (radius_positive upper)
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve dot dot_le_length_mul dot_self exists_finite_general_position_perturbation length length_nonneg length_sq normalize_cover_with_caps sqDist_eq sqNorm sqNorm_nonneg strict_cover_perturbation_slack unitDisk_iff vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell cell_distance_le closest_cell_exists irredundant_cell_contains_cap private_centers_injective unitBoundaryCells unitBoundaryCells_card_lt)
open Geometry.Circle (CircularCap)

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.LowerTargets
open Residual.ResidualGeometry
open scoped Topology

noncomputable section

theorem radius_lt_half : radius < (1 / 2 : ℝ) := by
  have hr := radius_positive
  have hs := radius_sq_lt_tPlus
  have ht : tPlus < (1 / 4 : ℝ) := by
    norm_num [tPlus, Candidate.CandidateInput.thresholdSquareUpper]
  nlinarith [hr]

def boundaryTurnCap11 : ℚ := 1240707 / 10000000

/-- The rational turn cap is just below `gapCap/(2π)`, with enough certified
sine margin above the exact radius. The enclosure is evaluated at a rational
lower bound for `π * boundaryTurnCap11`, not by floating point or a root-box
comparison. -/
theorem radius_lt_sin_turn_cap11 :
    radius < Real.sin (Real.pi * (boundaryTurnCap11 : ℝ)) := by
  let xLo : ℚ :=
    ((314159265358979323846 : ℚ) / 10^20) * boundaryTurnCap11
  have hpiLo : (314159265358979323846 : ℝ) / 10^20 < Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    exact h
  have hcapPos : 0 < (boundaryTurnCap11 : ℝ) := by
    norm_num [boundaryTurnCap11]
  have hcapHalf : (boundaryTurnCap11 : ℝ) < 1 / 2 := by
    norm_num [boundaryTurnCap11]
  have hxLo : (xLo : ℝ) < Real.pi * (boundaryTurnCap11 : ℝ) := by
    change ((((314159265358979323846 : ℚ) / 10^20) *
      boundaryTurnCap11 : ℚ) : ℝ) < Real.pi * (boundaryTurnCap11 : ℝ)
    push_cast
    exact mul_lt_mul_of_pos_right hpiLo hcapPos
  have hxLoPos : 0 ≤ (xLo : ℝ) := by
    norm_num [xLo, boundaryTurnCap11]
  have hxUpper : (xLo : ℝ) ≤ Real.pi / 2 := by
    calc
      (xLo : ℝ) ≤ Real.pi * (boundaryTurnCap11 : ℝ) := hxLo.le
      _ ≤ Real.pi * (1 / 2) :=
        mul_le_mul_of_nonneg_left hcapHalf.le (le_of_lt Real.pi_pos)
      _ = Real.pi / 2 := by ring
  have hx : |xLo| ≤ 7 := by
    norm_num [xLo, boundaryTurnCap11]
  have hTaylorLower : (3799845 : ℚ) / 10^7 <
      (Exact.Interval.RationalTrig.sinRadianBounds xLo).1 := by
    have hlo : (37998455 : ℚ) / 10^8 ≤
        (Exact.Interval.RationalTrig.sinRadianBounds xLo).1 := by
      have hcheck : Exact.Interval.RationalTrig.checkSinRadian xLo
          ((37998455 : ℚ) / 10^8) ((37998456 : ℚ) / 10^8) = true := by
        decide +kernel
      have hcheck' : |xLo| ≤ 7 ∧
          ((37998455 : ℚ) / 10^8) ≤
            (Exact.Interval.RationalTrig.sinRadianBounds xLo).1 ∧
          (Exact.Interval.RationalTrig.sinRadianBounds xLo).2 ≤
            ((37998456 : ℚ) / 10^8) := by
        simpa [Exact.Interval.RationalTrig.checkSinRadian] using
          (of_decide_eq_true hcheck)
      exact hcheck'.2.1
    have hbase : (3799845 : ℚ) / 10^7 < (37998455 : ℚ) / 10^8 := by
      norm_num
    exact hbase.trans_le hlo
  have hExactMargin : (Candidate.CandidateInput.thresholdSquareUpper : ℚ) +
      (4916084507 : ℚ) / 10^16 = ((3799845 : ℚ) / 10^7)^2 := by
    norm_num [Candidate.CandidateInput.thresholdSquareUpper]
  have hfinite : Candidate.CandidateInput.thresholdSquareUpper <
      (Exact.Interval.RationalTrig.sinRadianBounds xLo).1 ^ 2 := by
    have hbase : Candidate.CandidateInput.thresholdSquareUpper <
        ((3799845 : ℚ) / 10^7)^2 := by
      have hmargin : 0 < (4916084507 : ℚ) / 10^16 := by norm_num
      linarith [hExactMargin]
    have hqpos : 0 ≤ (3799845 : ℚ) / 10^7 := by norm_num
    have hsinPos : 0 ≤
        (Exact.Interval.RationalTrig.sinRadianBounds xLo).1 :=
      le_of_lt (lt_of_le_of_lt hqpos hTaylorLower)
    have hsq : ((3799845 : ℚ) / 10^7)^2 <
        (Exact.Interval.RationalTrig.sinRadianBounds xLo).1 ^ 2 := by
      nlinarith [hTaylorLower, hsinPos]
    exact hbase.trans hsq
  have hfinitePos : 0 < (Exact.Interval.RationalTrig.sinRadianBounds xLo).1 := by
    exact lt_of_le_of_lt (by norm_num : (0 : ℚ) ≤ (3799845 : ℚ) / 10^7)
      hTaylorLower
  have hsinLower :=
    (Exact.Interval.RationalTrig.sinRadian_enclosed xLo hx).1
  have hpiLoAngle : (xLo : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    exact ⟨by linarith [hxLoPos, Real.pi_pos], hxUpper⟩
  have hangle : Real.pi * (boundaryTurnCap11 : ℝ) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩
    · have hnonneg := mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt hcapPos)
      linarith [Real.pi_pos]
    · calc
        Real.pi * (boundaryTurnCap11 : ℝ) ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hcapHalf.le (le_of_lt Real.pi_pos)
        _ = Real.pi / 2 := by ring
  have hmono := Real.monotoneOn_sin hpiLoAngle hangle hxLo.le
  have hsinAngle :
      (Exact.Interval.RationalTrig.sinRadianBounds xLo).1 ≤
        Real.sin (Real.pi * (boundaryTurnCap11 : ℝ)) := by
    have hsinLowerReal :
        ((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ) ≤
          Real.sin (xLo : ℝ) := by
      exact_mod_cast hsinLower
    exact hsinLowerReal.trans hmono
  have hfiniteR : (DiskCovering.N11.Lower.Classification.LowerTargets.tPlus : ℝ) <
      ((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ)^2 := by
    change (Candidate.CandidateInput.thresholdSquareUpper : ℝ) <
      ((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ)^2
    exact_mod_cast hfinite
  have htRadius := DiskCovering.N11.Lower.Classification.LowerTargets.radius_sq_lt_tPlus
  have hrootPos := radius_positive
  have hsPos : 0 <
      ((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ) := by
    exact_mod_cast hfinitePos
  have hrootLt : radius <
      (Exact.Interval.RationalTrig.sinRadianBounds xLo).1 := by
    have hsq : radius^2 <
        ((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ)^2 :=
      htRadius.trans hfiniteR
    have hsum : 0 <
        ((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ) + radius :=
      add_pos hsPos hrootPos
    have hprod : 0 <
        (((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ) - radius) *
          (((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ) + radius) := by
      rw [show (((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ) - radius) *
          (((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ) + radius) =
          ((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ)^2 - radius^2 by ring]
      linarith
    have hdiff : 0 <
        ((Exact.Interval.RationalTrig.sinRadianBounds xLo).1 : ℝ) - radius :=
      (mul_pos_iff_of_pos_right hsum).mp hprod
    linarith
  exact hrootLt.trans_le hsinAngle

/-- The certified one-cell turn width fits the exact angular cap in the
residual and candidate case interfaces. -/
theorem boundaryTurnCap11_angle_le_gapCap :
    2 * Real.pi * (boundaryTurnCap11 : ℝ) ≤
      (Candidate.CandidateInput.gapCap : ℝ) := by
  have hpi : Real.pi < (314159265358979323847 : ℝ) / 10^20 := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    exact h
  have hscale : 0 < 2 * (boundaryTurnCap11 : ℝ) := by
    norm_num [boundaryTurnCap11]
  have hpiScaled := mul_lt_mul_of_pos_right hpi hscale
  have hrat : ((314159265358979323847 : ℝ) / 10^20) *
      (2 * (boundaryTurnCap11 : ℝ)) <
        (Candidate.CandidateInput.gapCap : ℝ) := by
    norm_num [boundaryTurnCap11, Candidate.CandidateInput.gapCap]
  calc
    2 * Real.pi * (boundaryTurnCap11 : ℝ) =
        Real.pi * (2 * (boundaryTurnCap11 : ℝ)) := by ring
    _ ≤ ((314159265358979323847 : ℝ) / 10^20) *
        (2 * (boundaryTurnCap11 : ℝ)) := hpiScaled.le
    _ ≤ (Candidate.CandidateInput.gapCap : ℝ) := hrat.le

theorem lifted_boundary_interval_angle_le_gapCap {lo hi : ℝ}
    (hlo : lo ≤ hi) (hspan : hi-lo < (boundaryTurnCap11 : ℝ)) :
    0 ≤ 2 * Real.pi * (hi-lo) ∧
      2 * Real.pi * (hi-lo) ≤ (Candidate.CandidateInput.gapCap : ℝ) := by
  have hspanNonneg : 0 ≤ hi-lo := sub_nonneg.mpr hlo
  constructor
  · exact mul_nonneg (by positivity) hspanNonneg
  · calc
      2 * Real.pi * (hi-lo) ≤
          2 * Real.pi * (boundaryTurnCap11 : ℝ) :=
            mul_le_mul_of_nonneg_left hspan.le (by positivity)
      _ ≤ (Candidate.CandidateInput.gapCap : ℝ) := boundaryTurnCap11_angle_le_gapCap

noncomputable def boundaryPoint11 (u : ℝ) : Point :=
  (Real.cos (2 * Real.pi * u), Real.sin (2 * Real.pi * u))

theorem boundaryPoint11_sqNorm (u : ℝ) : sqNorm (boundaryPoint11 u) = 1 := by
  simp [boundaryPoint11, sqNorm, Real.cos_sq_add_sin_sq]

theorem boundaryPoint11_period_one (u : ℝ) :
    boundaryPoint11 (u+1) = boundaryPoint11 u := by
  have harg : 2*Real.pi*(u+1) = 2*Real.pi*u+2*Real.pi := by ring
  unfold boundaryPoint11
  rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem boundaryPoint11_dot (u v : ℝ) :
    dot (boundaryPoint11 u) (boundaryPoint11 v) =
      Real.cos (2*Real.pi*(u-v)) := by
  unfold dot boundaryPoint11
  rw [show 2*Real.pi*(u-v) = 2*Real.pi*u-2*Real.pi*v by ring,
    Real.cos_sub]

theorem boundaryPoint11_chord_sq (u v : ℝ) :
    sqDist (boundaryPoint11 u) (boundaryPoint11 v) =
      4 * (Real.sin (Real.pi * (u - v)))^2 := by
  have hu := boundaryPoint11_sqNorm u
  have hv := boundaryPoint11_sqNorm v
  have hdot : dot (boundaryPoint11 u) (boundaryPoint11 v) =
      Real.cos (2 * Real.pi * (u - v)) := by
    unfold dot boundaryPoint11
    rw [show 2 * Real.pi * (u - v) = 2 * Real.pi * u - 2 * Real.pi * v by ring,
      Real.cos_sub]
  rw [sqDist_eq, hu, hv, hdot]
  rw [show 2 * Real.pi * (u - v) = 2 * (Real.pi * (u - v)) by ring,
    Real.cos_two_mul_eq_one_sub]
  ring

/-- A boundary point between two endpoints on a short arc lies in their
exact chord cap. -/
theorem boundaryPoint11_short_arc_cap {u v w : ℝ}
    (huw : u ≤ w) (hwv : w ≤ v) (hspan : v-u ≤ 1/2) :
    CircularCap (boundaryPoint11 u) (boundaryPoint11 v) (boundaryPoint11 w) := by
  let δ : ℝ := Real.pi*(v-u)
  let ε : ℝ := Real.pi*(2*w-u-v)
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    exact mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr (huw.trans hwv))
  have hδhalf : δ ≤ Real.pi/2 := by
    dsimp [δ]
    nlinarith [Real.pi_pos, hspan]
  have hεplus : ε+δ = 2*Real.pi*(w-u) := by dsimp [δ, ε]; ring
  have hδminusε : δ-ε = 2*Real.pi*(v-w) := by dsimp [δ, ε]; ring
  have hεlo : -δ ≤ ε := by
    have hn : 0 ≤ 2*Real.pi*(w-u) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr huw)
    linarith [hεplus]
  have hεhi : ε ≤ δ := by
    have hn : 0 ≤ 2*Real.pi*(v-w) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hwv)
    linarith [hδminusε]
  have hεabs : |ε| ≤ δ := (abs_le).2 ⟨hεlo, hεhi⟩
  have hcosδ : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδhalf⟩
  have hcosCmp : Real.cos δ ≤ Real.cos ε := by
    have hcmp := Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg ε) (by linarith [hδhalf, Real.pi_pos]) hεabs
    simpa only [Real.cos_abs] using hcmp
  let a := boundaryPoint11 u
  let b := boundaryPoint11 v
  let x := boundaryPoint11 w
  have hdx : dot (vadd a b) x = 2*Real.cos δ*Real.cos ε := by
    have hsum : dot (vadd a b) x = dot a x+dot b x := by
      simp [a, b, x, dot, vadd]
      ring
    have hax := boundaryPoint11_dot u w
    have hbx := boundaryPoint11_dot v w
    have hargA : 2*Real.pi*(u-w) = -(δ+ε) := by dsimp [δ, ε]; ring
    have hargB : 2*Real.pi*(v-w) = δ-ε := by dsimp [δ, ε]; ring
    calc
      dot (vadd a b) x = dot a x+dot b x := hsum
      _ = Real.cos (δ+ε)+Real.cos (δ-ε) := by
        rw [hax, hbx, hargA, hargB, Real.cos_neg]
      _ = 2*Real.cos δ*Real.cos ε := by
        rw [Real.cos_add, Real.cos_sub]
        ring
  have hdaa : dot a a = 1 := by
    rw [dot_self]
    simp [a, boundaryPoint11_sqNorm]
  have hba := boundaryPoint11_dot v u
  have harg : 2*Real.pi*(v-u) = 2*δ := by dsimp [δ]; ring
  have hcosDouble : Real.cos (2*δ) =
      Real.cos δ*Real.cos δ-Real.sin δ*Real.sin δ := by
    rw [show 2*δ = δ+δ by ring, Real.cos_add]
  have htrig := Real.sin_sq_add_cos_sq δ
  have hlevel : dot (vadd a b) a = 2*Real.cos δ*Real.cos δ := by
    have hsum : dot (vadd a b) a = dot a a+dot b a := by
      simp [dot, vadd]
      ring
    rw [hsum, hdaa, hba, harg, hcosDouble]
    nlinarith [htrig]
  have hcap : dot (vadd a b) a ≤ dot (vadd a b) x := by
    rw [hlevel, hdx]
    have hp := mul_le_mul_of_nonneg_left hcosCmp hcosδ
    nlinarith
  have hx : inUnitDisk x := by
    apply (unitDisk_iff x).2
    rw [boundaryPoint11_sqNorm]
  exact ⟨hx, hcap⟩

private theorem sqDist_le_four_of_common_center11 {p q c : Point} {ρ : ℝ}
    (hp : sqDist p c ≤ ρ^2) (hq : sqDist q c ≤ ρ^2) :
    sqDist p q ≤ 4 * ρ^2 := by
  have hnonneg := sqNorm_nonneg (vadd (vsub p c) (vsub q c))
  unfold sqNorm vadd vsub at hnonneg
  unfold sqDist at hp hq ⊢
  nlinarith

/-- Any two unit-circle points in a single cell of a cover below the exact
root have circular turn separation below the fixed rational cap. -/
theorem boundary_cell_turn_diameter11 {n : ℕ} {centers : Fin n → Point}
    {ρ : ℝ} (hcover : covers n centers ρ) (hρ : ρ < radius)
    (i : Fin n) (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (huCell : VoronoiCell centers i (boundaryPoint11 u))
    (hvCell : VoronoiCell centers i (boundaryPoint11 v)) :
    min |u-v| (1-|u-v|) < (boundaryTurnCap11 : ℝ) := by
  let d : ℝ := |u-v|
  let τ : ℝ := min d (1-d)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    rw [abs_le]
    constructor <;> linarith
  have ht0 : 0 ≤ τ := by
    by_cases hhalf : d ≤ 1-d
    · have hmin : τ = d := by dsimp [τ]; exact min_eq_left hhalf
      rw [hmin]
      exact hd0
    · have hmin : τ = 1-d := by
        dsimp [τ]
        exact min_eq_right (le_of_lt (lt_of_not_ge hhalf))
      rw [hmin]
      linarith
  have ht1 : τ ≤ 1/2 := by
    by_cases hhalf : d ≤ 1/2
    · have hmin : τ = d := by
        dsimp [τ]
        exact min_eq_left (by linarith)
      rw [hmin]
      exact hhalf
    · have hmin : τ = 1-d := by
        dsimp [τ]
        exact min_eq_right (by linarith)
      rw [hmin]
      linarith
  have hsinAbs :
      (Real.sin (Real.pi * (u-v)))^2 = (Real.sin (Real.pi*d))^2 := by
    by_cases h : 0 ≤ u-v
    · have hd' : d = u-v := by simp [d, abs_of_nonneg h]
      rw [hd']
    · have hd' : d = -(u-v) := by
        simp [d, abs_of_neg (lt_of_not_ge h)]
      rw [hd', mul_neg, Real.sin_neg]
      ring
  have hsinTau :
      (Real.sin (Real.pi*d))^2 = (Real.sin (Real.pi*τ))^2 := by
    by_cases hhalf : d ≤ 1/2
    · have hmin : τ = d := by
        dsimp [τ]
        exact min_eq_left (by linarith)
      rw [hmin]
    · have hmin : τ = 1-d := by
        dsimp [τ]
        exact min_eq_right (by linarith)
      rw [hmin]
      have hsin : Real.sin (Real.pi*d) = Real.sin (Real.pi*(1-d)) := by
        calc
          Real.sin (Real.pi*d) = Real.sin (Real.pi-Real.pi*d) :=
            (Real.sin_pi_sub (Real.pi*d)).symm
          _ = Real.sin (Real.pi*(1-d)) := by congr 1; ring
      rw [hsin]
  have huDist := cell_distance_le hcover huCell
  have hvDist := cell_distance_le hcover hvCell
  have hchord := sqDist_le_four_of_common_center11 huDist hvDist
  have hchordEq := boundaryPoint11_chord_sq u v
  have hchordTau :
      sqDist (boundaryPoint11 u) (boundaryPoint11 v) =
        4 * (Real.sin (Real.pi*τ))^2 := by
    rw [hchordEq, hsinAbs, hsinTau]
  have hsinSq : (Real.sin (Real.pi*τ))^2 ≤ ρ^2 := by
    nlinarith [hchord, hchordTau]
  have hpiTau : Real.pi*τ ≤ Real.pi/2 := by
    calc
      Real.pi*τ ≤ Real.pi*(1/2) :=
        mul_le_mul_of_nonneg_left ht1 (le_of_lt Real.pi_pos)
      _ = Real.pi/2 := by ring
  have hsinNonneg : 0 ≤ Real.sin (Real.pi*τ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (le_of_lt Real.pi_pos) ht0)
      (hpiTau.trans (by linarith [Real.pi_pos]))
  have hsinLe : Real.sin (Real.pi*τ) ≤ ρ := by
    nlinarith [hsinSq, hcover.1]
  by_contra hnot
  have hcap : (boundaryTurnCap11 : ℝ) ≤ τ := by
    simpa [τ, d] using (le_of_not_gt hnot)
  have hcap0 : 0 ≤ (boundaryTurnCap11 : ℝ) := by
    norm_num [boundaryTurnCap11]
  have hcapHalf : (boundaryTurnCap11 : ℝ) ≤ 1/2 := by
    norm_num [boundaryTurnCap11]
  have hmemCap : Real.pi*(boundaryTurnCap11 : ℝ) ∈
      Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi*(boundaryTurnCap11 : ℝ) :=
        mul_nonneg (le_of_lt Real.pi_pos) hcap0
      linarith [Real.pi_pos]
    · calc
        Real.pi*(boundaryTurnCap11 : ℝ) ≤ Real.pi*(1/2) :=
          mul_le_mul_of_nonneg_left hcapHalf (le_of_lt Real.pi_pos)
        _ = Real.pi/2 := by ring
  have hmemτ : Real.pi*τ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi*τ := mul_nonneg (le_of_lt Real.pi_pos) ht0
      linarith [Real.pi_pos]
    · calc
        Real.pi*τ ≤ Real.pi*(1/2) :=
          mul_le_mul_of_nonneg_left ht1 (le_of_lt Real.pi_pos)
        _ = Real.pi/2 := by ring
  have hangle : Real.pi*(boundaryTurnCap11 : ℝ) ≤ Real.pi*τ :=
    mul_le_mul_of_nonneg_left hcap (le_of_lt Real.pi_pos)
  have hsinMono := Real.monotoneOn_sin hmemCap hmemτ hangle
  have hrSin := hρ.trans radius_lt_sin_turn_cap11
  linarith

/-- The same strict cap estimate for a lifted pair whose linear separation
is already known to be the short arc. -/
theorem boundary_cell_linear_turn_diameter11 {n : ℕ}
    {centers : Fin n → Point} {ρ : ℝ}
    (hcover : covers n centers ρ) (hρ : ρ < radius)
    (i : Fin n) (u v : ℝ) (hspan : |u-v| ≤ 1/2)
    (huCell : VoronoiCell centers i (boundaryPoint11 u))
    (hvCell : VoronoiCell centers i (boundaryPoint11 v)) :
    |u-v| < (boundaryTurnCap11 : ℝ) := by
  let d : ℝ := |u-v|
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdHalf : d ≤ 1/2 := by simpa [d] using hspan
  have hsinAbs :
      (Real.sin (Real.pi * (u-v)))^2 = (Real.sin (Real.pi*d))^2 := by
    by_cases h : 0 ≤ u-v
    · have hd' : d = u-v := by simp [d, abs_of_nonneg h]
      rw [hd']
    · have hd' : d = -(u-v) := by
        simp [d, abs_of_neg (lt_of_not_ge h)]
      rw [hd', mul_neg, Real.sin_neg]
      ring
  have huDist := cell_distance_le hcover huCell
  have hvDist := cell_distance_le hcover hvCell
  have hchord := sqDist_le_four_of_common_center11 huDist hvDist
  have hchordEq := boundaryPoint11_chord_sq u v
  have hchordShort :
      sqDist (boundaryPoint11 u) (boundaryPoint11 v) =
        4 * (Real.sin (Real.pi*d))^2 := by
    rw [hchordEq, hsinAbs]
  have hsinSq : (Real.sin (Real.pi*d))^2 ≤ ρ^2 := by
    nlinarith [hchord, hchordShort]
  have hpiD : Real.pi*d ≤ Real.pi/2 := by
    calc
      Real.pi*d ≤ Real.pi*(1/2) :=
        mul_le_mul_of_nonneg_left hdHalf (le_of_lt Real.pi_pos)
      _ = Real.pi/2 := by ring
  have hsinNonneg : 0 ≤ Real.sin (Real.pi*d) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (le_of_lt Real.pi_pos) hd0)
      (hpiD.trans (by linarith [Real.pi_pos]))
  have hsinLe : Real.sin (Real.pi*d) ≤ ρ := by
    nlinarith [hsinSq, hcover.1]
  by_contra hnot
  have hcap : (boundaryTurnCap11 : ℝ) ≤ d := by
    simpa [d] using (le_of_not_gt hnot)
  have hcap0 : 0 ≤ (boundaryTurnCap11 : ℝ) := by
    norm_num [boundaryTurnCap11]
  have hcapHalf : (boundaryTurnCap11 : ℝ) ≤ 1/2 := by
    norm_num [boundaryTurnCap11]
  have hmemCap : Real.pi*(boundaryTurnCap11 : ℝ) ∈
      Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi*(boundaryTurnCap11 : ℝ) :=
        mul_nonneg (le_of_lt Real.pi_pos) hcap0
      linarith [Real.pi_pos]
    · calc
        Real.pi*(boundaryTurnCap11 : ℝ) ≤ Real.pi*(1/2) :=
          mul_le_mul_of_nonneg_left hcapHalf (le_of_lt Real.pi_pos)
        _ = Real.pi/2 := by ring
  have hmemD : Real.pi*d ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi*d := mul_nonneg (le_of_lt Real.pi_pos) hd0
      linarith [Real.pi_pos]
    · exact hpiD
  have hangle : Real.pi*(boundaryTurnCap11 : ℝ) ≤ Real.pi*d :=
    mul_le_mul_of_nonneg_left hcap (le_of_lt Real.pi_pos)
  have hsinMono := Real.monotoneOn_sin hmemCap hmemD hangle
  have hrSin := hρ.trans radius_lt_sin_turn_cap11
  linarith

def boundaryCellParamSet11 {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) : Set ℝ :=
  {u | VoronoiCell centers i (boundaryPoint11 u)}

def boundaryCellLiftedTurns11 {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) (anchor : ℝ) : Set ℝ :=
  Set.Icc (anchor-(boundaryTurnCap11 : ℝ))
      (anchor+(boundaryTurnCap11 : ℝ)) ∩ boundaryCellParamSet11 centers i

theorem boundaryCellParamSet11_isClosed {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) :
    IsClosed (boundaryCellParamSet11 centers i) := by
  have hpoint : Continuous boundaryPoint11 := by fun_prop [boundaryPoint11]
  have hdist (j : Fin n) :
      Continuous (fun u => sqDist (boundaryPoint11 u) (centers j)) := by
    fun_prop [sqDist, vsub, sqNorm, boundaryPoint11]
  have hcell : IsClosed {u | VoronoiCell centers i (boundaryPoint11 u)} := by
    have hset : {u | VoronoiCell centers i (boundaryPoint11 u)} =
        ⋂ j : Fin n, {u | sqDist (boundaryPoint11 u) (centers i) ≤
          sqDist (boundaryPoint11 u) (centers j)} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, VoronoiCell]
      constructor
      · rintro ⟨_, h⟩ j
        exact h j
      · intro h
        refine ⟨?_, h⟩
        rw [unitDisk_iff, boundaryPoint11_sqNorm]
    rw [hset]
    exact isClosed_iInter fun j => isClosed_le (hdist i) (hdist j)
  simpa [boundaryCellParamSet11] using hcell

theorem boundaryCellLiftedTurns11_isCompact {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (anchor : ℝ) :
    IsCompact (boundaryCellLiftedTurns11 centers i anchor) := by
  unfold boundaryCellLiftedTurns11
  apply IsCompact.of_isClosed_subset isCompact_Icc
    (isClosed_Icc.inter (boundaryCellParamSet11_isClosed centers i))
  intro u hu
  exact hu.1

theorem boundaryCellLiftedTurns11_is_interval {n : ℕ}
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius)
    (i : Fin n) (anchor : ℝ)
    (hnoReturn : ∀ a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (hanchor : VoronoiCell centers i (boundaryPoint11 anchor)) :
    ∃ lo hi, lo ≤ hi ∧ hi-lo < (boundaryTurnCap11 : ℝ) ∧
      boundaryCellLiftedTurns11 centers i anchor = Set.Icc lo hi := by
  have hc0 : 0 ≤ (boundaryTurnCap11 : ℝ) := by norm_num [boundaryTurnCap11]
  have hc2 : 2*(boundaryTurnCap11 : ℝ) < 1/2 := by
    norm_num [boundaryTurnCap11]
  let S := boundaryCellLiftedTurns11 centers i anchor
  have hSne : S.Nonempty := by
    refine ⟨anchor, ?_⟩
    change anchor ∈ Set.Icc (anchor-(boundaryTurnCap11 : ℝ))
      (anchor+(boundaryTurnCap11 : ℝ)) ∩ boundaryCellParamSet11 centers i
    exact ⟨⟨by linarith [hc0], by linarith [hc0]⟩,
      by simpa [boundaryCellParamSet11] using hanchor⟩
  have hScompact : IsCompact S := boundaryCellLiftedTurns11_isCompact centers i anchor
  have hId : ContinuousOn (fun x : ℝ => x) S := continuousOn_id
  obtain ⟨lo, hloMem, hloMin⟩ := hScompact.exists_isMinOn hSne hId
  obtain ⟨hi, hhiMem, hhiMax⟩ := hScompact.exists_isMaxOn hSne hId
  have hloMin' : ∀ x ∈ S, lo ≤ x := by simpa only [isMinOn_iff] using hloMin
  have hhiMax' : ∀ x ∈ S, x ≤ hi := by simpa only [isMaxOn_iff] using hhiMax
  have hloMem' : lo ∈ boundaryCellLiftedTurns11 centers i anchor := by
    simpa [S] using hloMem
  have hhiMem' : hi ∈ boundaryCellLiftedTurns11 centers i anchor := by
    simpa [S] using hhiMem
  have hloPair : lo ∈ Set.Icc (anchor-(boundaryTurnCap11 : ℝ))
      (anchor+(boundaryTurnCap11 : ℝ)) ∧
      lo ∈ boundaryCellParamSet11 centers i := by
    simpa only [boundaryCellLiftedTurns11, Set.mem_inter_iff] using hloMem'
  have hhiPair : hi ∈ Set.Icc (anchor-(boundaryTurnCap11 : ℝ))
      (anchor+(boundaryTurnCap11 : ℝ)) ∧
      hi ∈ boundaryCellParamSet11 centers i := by
    simpa only [boundaryCellLiftedTurns11, Set.mem_inter_iff] using hhiMem'
  have hloBand := hloPair.1
  have hhiBand := hhiPair.1
  have hloCell : VoronoiCell centers i (boundaryPoint11 lo) := by
    simpa [boundaryCellParamSet11] using hloPair.2
  have hhiCell : VoronoiCell centers i (boundaryPoint11 hi) := by
    simpa [boundaryCellParamSet11] using hhiPair.2
  have hlohi : lo ≤ hi := hloMin' hi hhiMem
  have hspanHalf : hi-lo < 1/2 := by
    have hle : hi-lo ≤ 2*(boundaryTurnCap11 : ℝ) := by
      nlinarith [hloBand.1, hhiBand.2]
    exact hle.trans_lt hc2
  have hspan : hi-lo < (boundaryTurnCap11 : ℝ) := by
    have hdiam := boundary_cell_linear_turn_diameter11 hcover hr i lo hi
      (by simpa [abs_of_nonpos (sub_nonpos.mpr hlohi)] using hspanHalf.le)
      hloCell hhiCell
    simpa [abs_of_nonpos (sub_nonpos.mpr hlohi)] using hdiam
  have hsubset : S ⊆ Set.Icc lo hi := by
    intro x hx
    exact ⟨hloMin' x hx, hhiMax' x hx⟩
  have hreverse : Set.Icc lo hi ⊆ S := by
    intro x hx
    have hcap := boundaryPoint11_short_arc_cap hx.1 hx.2 (by linarith [hspanHalf])
    have hxCell := hnoReturn (boundaryPoint11 lo) (boundaryPoint11 hi)
      (boundaryPoint11_sqNorm lo) (boundaryPoint11_sqNorm hi)
      hloCell hhiCell (boundaryPoint11 x) hcap
    have hxBand : x ∈ Set.Icc (anchor-(boundaryTurnCap11 : ℝ))
        (anchor+(boundaryTurnCap11 : ℝ)) := by
      constructor <;> linarith [hx.1, hx.2, hloBand.1, hhiBand.2]
    change x ∈ boundaryCellLiftedTurns11 centers i anchor
    exact (Set.mem_inter_iff x _ _).2 ⟨hxBand,
      by simpa [boundaryCellParamSet11] using hxCell⟩
  exact ⟨lo, hi, hlohi, hspan, Set.Subset.antisymm hsubset hreverse⟩

theorem exists_boundary_turn_param11 {p : Point} (hp : sqNorm p = 1) :
    ∃ u, u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint11 u = p := by
  have hp' : p.1^2+p.2^2=1 := by simpa [sqNorm] using hp
  have hx : -1 ≤ p.1 ∧ p.1 ≤ 1 := by
    constructor <;> nlinarith [hp', sq_nonneg (p.1+1), sq_nonneg (p.1-1)]
  let θ : ℝ := Real.arccos p.1
  let α : ℝ := θ/(2*Real.pi)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; exact Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := by dsimp [θ]; exact Real.arccos_le_pi _
  have hpi2 : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hα0 : 0 ≤ α := by dsimp [α]; exact div_nonneg hθ0 hpi2.le
  have hαhalf : α ≤ 1/2 := by
    dsimp [α]
    apply (div_le_iff₀ hpi2).2
    nlinarith [hθpi]
  have hangle : 2*Real.pi*α = θ := by
    dsimp [α]
    field_simp [ne_of_gt hpi2]
  have hcos : Real.cos θ = p.1 := by
    dsimp [θ]
    exact Real.cos_arccos hx.1 hx.2
  have hrad : 1-p.1^2=p.2^2 := by nlinarith [hp']
  have hsin : Real.sin θ = |p.2| := by
    dsimp [θ]
    rw [Real.sin_arccos, hrad, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ p.2
  · refine ⟨α, ⟨hα0, hαhalf.trans (by norm_num : (1/2:ℝ)≤1)⟩, ?_⟩
    apply Prod.ext
    · change Real.cos (2*Real.pi*α)=p.1
      rw [hangle, hcos]
    · change Real.sin (2*Real.pi*α)=p.2
      rw [hangle, hsin, abs_of_nonneg hy]
  · have hyneg : p.2 < 0 := lt_of_not_ge hy
    let u : ℝ := 1-α
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [hαhalf]
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [hα0]
    have hangle' : 2*Real.pi*u = 2*Real.pi-θ := by
      dsimp [u]
      rw [mul_sub, hangle]
      ring
    have hcos' : Real.cos (2*Real.pi-θ)=Real.cos θ := by
      calc
        Real.cos (2*Real.pi-θ) = Real.cos (-θ+2*Real.pi) := by congr 1; ring
        _ = Real.cos (-θ) := Real.cos_add_two_pi _
        _ = Real.cos θ := Real.cos_neg _
    have hsin' : Real.sin (2*Real.pi-θ)=-Real.sin θ := by
      calc
        Real.sin (2*Real.pi-θ) = Real.sin (-θ+2*Real.pi) := by congr 1; ring
        _ = Real.sin (-θ) := Real.sin_add_two_pi _
        _ = -Real.sin θ := Real.sin_neg _
    refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
    apply Prod.ext
    · change Real.cos (2*Real.pi*u)=p.1
      rw [hangle', hcos', hcos]
    · change Real.sin (2*Real.pi*u)=p.2
      rw [hangle', hsin', hsin, abs_of_neg hyneg]
      ring

theorem boundaryCellContactTurns11_has_lifted_representative {n : ℕ}
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) (i : Fin n)
    (u0 u : ℝ) (hu0 : 0 ≤ u0 ∧ u0 ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (h0Cell : VoronoiCell centers i (boundaryPoint11 u0))
    (hCell : VoronoiCell centers i (boundaryPoint11 u)) :
    ∃ v, v ∈ boundaryCellLiftedTurns11 centers i u0 ∧
      (v = u ∨ v = u+1 ∨ v+1 = u) := by
  have hdiam := boundary_cell_turn_diameter11 hcover hr i u0 u hu0 hu h0Cell hCell
  let d : ℝ := |u0-u|
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    rw [abs_le]
    constructor <;> linarith [hu0.1, hu0.2, hu.1, hu.2]
  have hcap : 0 < (boundaryTurnCap11 : ℝ) := by norm_num [boundaryTurnCap11]
  have makeMem {v : ℝ} (habs : |v-u0| ≤ (boundaryTurnCap11 : ℝ))
      (hvCell : VoronoiCell centers i (boundaryPoint11 v)) :
      v ∈ boundaryCellLiftedTurns11 centers i u0 := by
    change v ∈ Set.Icc (u0-(boundaryTurnCap11 : ℝ))
      (u0+(boundaryTurnCap11 : ℝ)) ∩ boundaryCellParamSet11 centers i
    have hb := abs_le.mp habs
    exact (Set.mem_inter_iff v _ _).2
      ⟨by constructor <;> linarith [hb.1, hb.2],
        by simpa [boundaryCellParamSet11] using hvCell⟩
  by_cases hnear : d ≤ 1-d
  · have hmin : min d (1-d) = d := min_eq_left hnear
    rw [hmin] at hdiam
    have hdCap : d ≤ (boundaryTurnCap11 : ℝ) := le_of_lt hdiam
    refine ⟨u, makeMem ?_ hCell, Or.inl rfl⟩
    simpa [d, abs_sub_comm] using hdCap
  · have hmin : min d (1-d) = 1-d := min_eq_right (le_of_not_ge hnear)
    rw [hmin] at hdiam
    have hwrap : 1-d < (boundaryTurnCap11 : ℝ) := hdiam
    have hdhalf : 1/2 < d := by linarith
    by_cases h0u : u0 ≤ u
    · have hdEq : d = u-u0 := by
        dsimp [d]
        rw [abs_of_nonpos (sub_nonpos.mpr h0u)]
        ring
      let v : ℝ := u-1
      have hdist : |v-u0| = 1-d := by
        have harg : v-u0 = -(1-d) := by dsimp [v]; rw [hdEq]; ring
        rw [harg, abs_neg, abs_of_nonneg (by linarith [hd1])]
      have hperiod : boundaryPoint11 v = boundaryPoint11 u := by
        dsimp [v]
        calc
          boundaryPoint11 (u-1) = boundaryPoint11 ((u-1)+1) :=
            (boundaryPoint11_period_one (u-1)).symm
          _ = boundaryPoint11 u := by congr 1; ring
      refine ⟨v, makeMem (by rw [hdist]; exact le_of_lt hwrap) ?_,
        Or.inr (Or.inr ?_)⟩
      · rw [hperiod]
        exact hCell
      · dsimp [v]
        ring
    · have huBelow : u < u0 := lt_of_not_ge h0u
      have hdEq : d = u0-u := by
        dsimp [d]
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt huBelow))]
      let v : ℝ := u+1
      have hdist : |v-u0| = 1-d := by
        have harg : v-u0 = 1-d := by dsimp [v]; rw [hdEq]; ring
        rw [harg, abs_of_nonneg (by linarith [hd1])]
      have hperiod : boundaryPoint11 v = boundaryPoint11 u := by
        dsimp [v]
        exact boundaryPoint11_period_one u
      refine ⟨v, makeMem (by rw [hdist]; exact le_of_lt hwrap) ?_,
        Or.inr (Or.inl ?_)⟩
      · rw [hperiod]
        exact hCell
      · rfl

theorem unitBoundaryCell_has_single_lifted_interval {n : ℕ}
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius)
    (hnoReturn : ∀ i a b,
      sqNorm a = 1 → sqNorm b = 1 → VoronoiCell centers i a →
      VoronoiCell centers i b → ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (i : Fin n) (hi : i ∈ unitBoundaryCells centers) :
    ∃ anchor lo upper, anchor ∈ Set.Icc (0 : ℝ) 1 ∧
      VoronoiCell centers i (boundaryPoint11 anchor) ∧ lo ≤ upper ∧
      upper-lo < (boundaryTurnCap11 : ℝ) ∧
      boundaryCellLiftedTurns11 centers i anchor = Set.Icc lo upper := by
  classical
  have hi' : i ∈ Finset.univ.filter
      (fun j => ∃ p, sqNorm p = 1 ∧ VoronoiCell centers j p) := by
    simpa [unitBoundaryCells] using hi
  rcases (Finset.mem_filter.mp hi').2 with ⟨p, hpNorm, hpCell⟩
  obtain ⟨anchor, hanchorRange, hanchorEq⟩ := exists_boundary_turn_param11 hpNorm
  have hanchorCell : VoronoiCell centers i (boundaryPoint11 anchor) := by
    rw [hanchorEq]
    exact hpCell
  obtain ⟨lo, upper, hloUpper, hspan, hinterval⟩ :=
    boundaryCellLiftedTurns11_is_interval centers hcover hr i anchor
      (fun a b ha hb hca hcb x hx => hnoReturn i a b ha hb hca hcb x hx)
      hanchorCell
  exact ⟨anchor, lo, upper, hanchorRange, hanchorCell,
    hloUpper, hspan, hinterval⟩

theorem boundaryCell_contact_lies_in_one_lifted_interval {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius)
    (hnoReturn : ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (i : Fin n) (hi : i ∈ unitBoundaryCells centers) :
    ∃ anchor lo upper, anchor ∈ Set.Icc (0 : ℝ) 1 ∧
      VoronoiCell centers i (boundaryPoint11 anchor) ∧ lo ≤ upper ∧
      upper-lo < (boundaryTurnCap11 : ℝ) ∧
      boundaryCellLiftedTurns11 centers i anchor = Set.Icc lo upper ∧
      ∀ u, u ∈ Set.Icc (0 : ℝ) 1 →
        VoronoiCell centers i (boundaryPoint11 u) →
        ∃ v, v ∈ Set.Icc lo upper ∧ boundaryPoint11 v = boundaryPoint11 u := by
  obtain ⟨anchor, lo, upper, hanchorRange, hanchorCell, hloUpper,
    hspan, hinterval⟩ := unitBoundaryCell_has_single_lifted_interval
      centers hcover hr hnoReturn i hi
  refine ⟨anchor, lo, upper, hanchorRange, hanchorCell,
    hloUpper, hspan, hinterval, ?_⟩
  intro u hu huCell
  obtain ⟨v, hvLift, hrep⟩ := boundaryCellContactTurns11_has_lifted_representative
    centers hcover hr i anchor u hanchorRange hu hanchorCell huCell
  have hvIcc : v ∈ Set.Icc lo upper := by
    rw [← hinterval]
    exact hvLift
  have hvpoint : boundaryPoint11 v = boundaryPoint11 u := by
    rcases hrep with h | h | h
    · exact congrArg boundaryPoint11 h
    · rw [h]
      exact boundaryPoint11_period_one u
    · have hvEq : v = u-1 := by linarith
      rw [hvEq]
      have hp := (boundaryPoint11_period_one (u-1)).symm
      simpa using hp
  exact ⟨v, hvIcc, hvpoint⟩

def slackRadius (r : ℝ) : ℝ := (r + radius) / 2

theorem slackRadius_between {r : ℝ} (_hr : 0 ≤ r) (hsmall : r < radius) :
    r < slackRadius r ∧ slackRadius r < radius := by
  constructor <;> dsimp [slackRadius] <;> linarith

private theorem length_vadd_le (a b : Point) :
    length (vadd a b) ≤ length a + length b := by
  have hsq : length (vadd a b)^2 =
      length a^2 + 2 * dot a b + length b^2 := by
    rw [length_sq (vadd a b), length_sq a, length_sq b]
    dsimp [sqNorm, vadd, dot]
    ring
  have hab := dot_le_length_mul a b
  have ha := length_nonneg a
  have hb := length_nonneg b
  have hs := length_nonneg (vadd a b)
  nlinarith

private theorem length_vsub_triangle (a b c : Point) :
    length (vsub a c) ≤ length (vsub a b) + length (vsub b c) := by
  have hvec : vsub a c = vadd (vsub a b) (vsub b c) := by
    apply Prod.ext <;> simp [vsub, vadd]
  rw [hvec]
  exact length_vadd_le _ _

private theorem length_vsub_swap (a b : Point) :
    length (vsub a b) = length (vsub b a) := by
  unfold length
  congr 1
  dsimp [sqNorm, vsub]
  ring

private theorem length_vsub_sqDist (a b : Point) :
    length (vsub a b)^2 = sqDist a b := by
  rw [length_sq]
  rfl

/- The finite positive-margin and perturbation-stability lemmas use statements
   that are generic in the center count and carry no external radius
   premise. Only the radius budget below is specific to the N11 candidate. -/

def CentersWithin {n : ℕ} (c d : Fin n → Point) (ε : ℝ) : Prop :=
  ∀ i, length (vsub (c i) (d i)) ≤ ε

/-- Moving every center by at most ε enlarges the covering radius by ε.
This is the precise continuity statement used to create a generic-position
perturbation inside a pre-existing slack interval. -/
theorem covers_after_center_moves {n : ℕ} {c d : Fin n → Point}
    {r ε ρ : ℝ} (hc : covers n c r) (hmove : CentersWithin c d ε)
    (hε : 0 ≤ ε) (hbudget : r + ε ≤ ρ) : covers n d ρ := by
  refine ⟨by linarith [hc.1], ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := hc.2 p hp
  refine ⟨i, ?_⟩
  have holdSq : length (vsub p (c i))^2 ≤ r^2 := by
    rw [length_vsub_sqDist]
    exact hi
  have holdLen : length (vsub p (c i)) ≤ r := by
    have hnonneg := length_nonneg (vsub p (c i))
    nlinarith [hc.1]
  have hmove' : length (vsub (c i) (d i)) ≤ ε := hmove i
  have htri := length_vsub_triangle p (c i) (d i)
  have hnewLen : length (vsub p (d i)) ≤ ρ := by linarith
  rw [← length_vsub_sqDist]
  have hnonneg := length_nonneg (vsub p (d i))
  nlinarith [hnewLen]

/-- Private-point margins let us perturb inside the N11 radius budget. This
reuses the generic finite-margin and stability lemmas; only the choice of the
new radius is tied to the N11 target. -/
theorem strict_cover_perturbation_slack11
    {n : ℕ} {old : Fin n → Point} {r : ℝ}
    (hcover : covers n old r) (hprivate : PrivateWitnesses old r)
    (hradius : r < radius) :
    ∃ δ ρ, 0 < δ ∧ r < ρ ∧ ρ < radius ∧
      ∀ new : Fin n → Point,
        CentersWithin old new δ →
        (∀ i, inUnitDisk (new i)) →
        covers n new ρ ∧ PrivateWitnesses new ρ ∧ Function.Injective new := by
  obtain ⟨δ, ρ, hδ, hrρ, hρ, hstable⟩ :=
    Geometry.Basic.strict_cover_perturbation_slack hcover hprivate hradius
  refine ⟨δ, ρ, hδ, hrρ, hρ, ?_⟩
  intro new hmove hunit
  have h := hstable new hmove hunit
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every strict counterexample has a nonzero, explicitly quantified radius
margin that tolerates arbitrary sufficiently small center movements. -/
theorem strict_cover_has_perturbation_slack {c : Fin 11 → Point} {r : ℝ}
    (hc : covers 11 c r) (hradius : r < radius) :
    ∃ ρ ε, r < ρ ∧ ρ < radius ∧ 0 < ε ∧ r + ε ≤ ρ ∧
      ∀ d : Fin 11 → Point, CentersWithin c d ε → covers 11 d ρ := by
  have hr : 0 ≤ r := hc.1
  let ρ := slackRadius r
  let ε := (ρ - r) / 2
  have hρ := slackRadius_between hr hradius
  have hε : 0 < ε := by dsimp [ε]; linarith [hρ.1]
  have hbudget : r + ε ≤ ρ := by dsimp [ε]; linarith
  refine ⟨ρ, ε, hρ.1, hρ.2, hε, hbudget, ?_⟩
  intro d hmove
  exact covers_after_center_moves hc hmove hε.le hbudget

def StrictUnitRegion {n : ℕ} (centers : Fin n → Point) (i : Fin n) : Set Point :=
  {p | sqNorm p < 1 ∧ ∀ j, j ≠ i →
    sqDist p (centers i) < sqDist p (centers j)}

def VoronoiCellSet {n : ℕ} (centers : Fin n → Point) (i : Fin n) : Set Point :=
  {p | VoronoiCell centers i p}

def FullDimensionalCell {n : ℕ} (centers : Fin n → Point) (i : Fin n) : Prop :=
  (interior (VoronoiCellSet centers i)).Nonempty

private theorem strictNearestSet_eq_iInter {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) :
    {q : Point | ∀ j, j ≠ i →
      sqDist q (centers i) < sqDist q (centers j)} =
    Set.iInter (fun j : Fin n =>
      {q : Point | j = i ∨ sqDist q (centers i) < sqDist q (centers j)}) := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro h j
    by_cases hji : j = i
    · exact Or.inl hji
    · exact Or.inr (h j hji)
  · intro h j hji
    rcases h j with hEq | hlt
    · exact (hji hEq).elim
    · exact hlt

private theorem strictUnitRegion_isOpen {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) : IsOpen (StrictUnitRegion centers i) := by
  have hnorm : Continuous (fun p : Point => sqNorm p) := by
    fun_prop [sqNorm]
  have hnormOpen : IsOpen {p : Point | sqNorm p < 1} :=
    isOpen_Iio.preimage hnorm
  have hdist (j : Fin n) : Continuous (fun p : Point => sqDist p (centers j)) := by
    fun_prop [sqDist]
  have hstrict : IsOpen (Set.iInter (fun j : Fin n =>
      {p : Point | j = i ∨ sqDist p (centers i) < sqDist p (centers j)})) := by
    let : Finite (Fin n) := inferInstance
    apply isOpen_iInter_of_finite
    intro j
    by_cases hji : j = i
    · simp [hji]
    · have hlt : IsOpen {p : Point |
          sqDist p (centers i) < sqDist p (centers j)} :=
        isOpen_lt (hdist i) (hdist j)
      simpa [hji] using hlt
  have hset : StrictUnitRegion centers i =
      {p : Point | sqNorm p < 1} ∩ Set.iInter (fun j : Fin n =>
        {p : Point | j = i ∨ sqDist p (centers i) < sqDist p (centers j)}) := by
    ext p
    simp only [StrictUnitRegion, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter]
    constructor
    · rintro ⟨hnorm, hstrict⟩
      refine ⟨hnorm, ?_⟩
      intro j
      by_cases hji : j = i
      · exact Or.inl hji
      · exact Or.inr (hstrict j hji)
    · rintro ⟨hnorm, hstrict⟩
      refine ⟨hnorm, ?_⟩
      intro j hji
      rcases hstrict j with h | h
      · exact (hji h).elim
      · exact h
  rw [hset]
  exact hnormOpen.inter hstrict

private theorem strictUnitRegion_subset_cell {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) :
    StrictUnitRegion centers i ⊆ VoronoiCellSet centers i := by
  intro p hp
  have hnorm : sqNorm p ≤ 1 := hp.1.le
  have hpDisk : inUnitDisk p := (unitDisk_iff p).2 hnorm
  refine ⟨hpDisk, ?_⟩
  intro j
  by_cases hji : j = i
  · simp [hji]
  · exact (hp.2 j hji).le

private theorem norm_smul_sq (a : ℝ) (p : Point) :
    sqNorm (vsmul a p) = a^2 * sqNorm p := by
  dsimp [sqNorm, vsmul]
  ring

/-- A strict Voronoi region meeting the closed unit disk also meets its
interior. Consequently every cell of a minimal subcover is full-dimensional
inside the clipped disk; this uses no general-position assumption. -/
theorem private_point_gives_full_dimensional_cell {n : ℕ} {centers : Fin n → Point}
    {r : ℝ} (hprivate : PrivateWitnesses centers r) (i : Fin n) :
    FullDimensionalCell centers i := by
  obtain ⟨p, hp, hown, hother⟩ := hprivate i
  have hpStrict : ∀ j, j ≠ i →
      sqDist p (centers i) < sqDist p (centers j) := by
    intro j hji
    exact (hown.trans_lt (hother j hji))
  have hstrictOpen : IsOpen {q : Point | ∀ j, j ≠ i →
      sqDist q (centers i) < sqDist q (centers j)} := by
    have hdist (j : Fin n) : Continuous (fun q : Point => sqDist q (centers j)) := by
      fun_prop [sqDist]
    have hU : IsOpen (Set.iInter (fun j : Fin n =>
        {q : Point | j = i ∨ sqDist q (centers i) < sqDist q (centers j)})) := by
      let : Finite (Fin n) := inferInstance
      apply isOpen_iInter_of_finite
      intro j
      by_cases hji : j = i
      · simp [hji]
      · simpa [hji] using isOpen_lt (hdist i) (hdist j)
    rw [strictNearestSet_eq_iInter centers i]
    exact hU
  have hpStrictSet : p ∈ {q : Point | ∀ j, j ≠ i →
      sqDist q (centers i) < sqDist q (centers j)} := hpStrict
  have hpStrictNhds :
      {q : Point | ∀ j, j ≠ i →
        sqDist q (centers i) < sqDist q (centers j)} ∈ 𝓝 p := by
    exact IsOpen.mem_nhds hstrictOpen hpStrictSet
  have hnormp : sqNorm p ≤ 1 := (unitDisk_iff p).mp hp
  by_cases hpInside : sqNorm p < 1
  · let q := p
    have hqNorm : sqNorm q < 1 := hpInside
    have hqStrict : ∀ j, j ≠ i →
        sqDist q (centers i) < sqDist q (centers j) := hpStrict
    have hqRegion : q ∈ StrictUnitRegion centers i := ⟨hqNorm, hqStrict⟩
    have hopen := strictUnitRegion_isOpen centers i
    have hsub := strictUnitRegion_subset_cell centers i
    have hstrictNhds : StrictUnitRegion centers i ∈ 𝓝 q :=
      IsOpen.mem_nhds hopen hqRegion
    have hcellNhds : VoronoiCellSet centers i ∈ 𝓝 q :=
      Filter.mem_of_superset hstrictNhds hsub
    have hqInterior : q ∈ interior (VoronoiCellSet centers i) :=
      mem_interior_iff_mem_nhds.mpr hcellNhds
    exact ⟨q, hqInterior⟩
  · have hpNorm : sqNorm p = 1 := le_antisymm hnormp (le_of_not_gt hpInside)
    let γ : ℝ → Point := fun t => vsmul t p
    have hγ : ContinuousAt γ 1 := by
      fun_prop [vsmul]
    have hγ1 : γ 1 = p := by simp [γ, vsmul]
    have hStrictNhdsAtγ1 :
        {q : Point | ∀ j, j ≠ i →
          sqDist q (centers i) < sqDist q (centers j)} ∈ 𝓝 (γ 1) := by
      simpa [hγ1] using hpStrictNhds
    have hpre : {t : ℝ | γ t ∈
        {q : Point | ∀ j, j ≠ i →
          sqDist q (centers i) < sqDist q (centers j)}} ∈ 𝓝 (1 : ℝ) :=
      hγ.tendsto.eventually hStrictNhdsAtγ1
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let e := min (δ / 2) (1 / 2 : ℝ)
    let t := 1 - e
    have hepos : 0 < e := lt_min (by positivity) (by norm_num)
    have hele : e ≤ (1 / 2 : ℝ) := min_le_right _ _
    have hltδ : e < δ := (min_le_left _ _).trans_lt (by linarith)
    have htpos : 0 < t := by dsimp [t]; linarith
    have htlt : t < 1 := by dsimp [t]; linarith
    have htball : t ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [t]
      rw [abs_of_nonpos (by linarith : 1 - e - 1 ≤ 0)]
      linarith
    have hqStrict : ∀ j, j ≠ i →
        sqDist (γ t) (centers i) < sqDist (γ t) (centers j) := by
      exact hball htball
    have hqNorm : sqNorm (γ t) < 1 := by
      rw [show γ t = vsmul t p by rfl, norm_smul_sq, hpNorm]
      nlinarith
    have hqRegion : γ t ∈ StrictUnitRegion centers i := ⟨hqNorm, hqStrict⟩
    have hopen := strictUnitRegion_isOpen centers i
    have hsub := strictUnitRegion_subset_cell centers i
    have hstrictNhds : StrictUnitRegion centers i ∈ 𝓝 (γ t) :=
      IsOpen.mem_nhds hopen hqRegion
    have hcellNhds : VoronoiCellSet centers i ∈ 𝓝 (γ t) :=
      Filter.mem_of_superset hstrictNhds hsub
    have hqInterior : γ t ∈ interior (VoronoiCellSet centers i) :=
      mem_interior_iff_mem_nhds.mpr hcellNhds
    exact ⟨γ t, hqInterior⟩

/- Finite cyclic-grid lemmas, specialized to 4000 samples and the
   497-step angular diameter forced by the exact N11 cap. These are purely
   combinatorial and have no external-root dependency. -/
def boundaryGridSize11 : ℕ := 4000
def boundaryGridStep11 : ℚ := 1 / boundaryGridSize11
def boundaryGridDiameter11 : ℕ := 497

def gridClockwise11 (i j : Fin boundaryGridSize11) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else boundaryGridSize11 - (i.val - j.val)

def gridDistance11 (i j : Fin boundaryGridSize11) : ℕ :=
  min (gridClockwise11 i j) (gridClockwise11 j i)

def GridClockwisePath11 (k j l : Fin boundaryGridSize11) : Prop :=
  gridClockwise11 k j + gridClockwise11 j l = gridClockwise11 k l

def gridSignedOffset11 (p q : Fin boundaryGridSize11) : ℤ :=
  if gridClockwise11 p q < boundaryGridDiameter11 then
    (gridClockwise11 p q : ℤ)
  else -(gridClockwise11 q p : ℤ)

noncomputable def boundaryGridPoint11 (i : Fin boundaryGridSize11) : Point :=
  boundaryPoint11 ((i.val : ℝ) / boundaryGridSize11)

noncomputable def boundaryGridCell11 {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) : Finset (Fin boundaryGridSize11) := by
  classical
  exact Finset.univ.filter (fun k => VoronoiCell centers i (boundaryGridPoint11 k))

noncomputable def boundaryGridSampledCells11 {n : ℕ} (centers : Fin n → Point) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => (boundaryGridCell11 centers i).Nonempty)

theorem boundaryGridPoint11_sqNorm (i : Fin boundaryGridSize11) :
    sqNorm (boundaryGridPoint11 i) = 1 := by
  simpa [boundaryGridPoint11] using
    boundaryPoint11_sqNorm ((i.val : ℝ) / boundaryGridSize11)

theorem boundaryGridTurn_mem_unit_interval (i : Fin boundaryGridSize11) :
    0 ≤ (i.val : ℝ) / boundaryGridSize11 ∧
      (i.val : ℝ) / boundaryGridSize11 ≤ 1 := by
  constructor
  · positivity
  · apply (div_le_one (by norm_num [boundaryGridSize11] :
      (0 : ℝ) < boundaryGridSize11)).2
    exact_mod_cast Nat.le_of_lt i.isLt

theorem gridClockwise11_add_reverse (i j : Fin boundaryGridSize11) :
    gridClockwise11 i j + gridClockwise11 j i =
      if i = j then 0 else boundaryGridSize11 := by
  simp only [gridClockwise11]
  by_cases hij : i.val ≤ j.val
  · by_cases hEq : i = j
    · subst j
      simp
    · have hlt : i.val < j.val := by
        have hne : i.val ≠ j.val := fun h => hEq (Fin.ext h)
        omega
      simp [hij, Nat.not_le_of_gt hlt, ite_eq_right hEq]
      omega
  · have hgt : j.val < i.val := by omega
    by_cases hEq : i = j
    · subst j
      simp at hgt
    · simp [not_le_of_gt hgt, le_of_lt hgt, ite_eq_right hEq]
      omega

theorem gridClockwise11_lt (i j : Fin boundaryGridSize11) :
    gridClockwise11 i j < boundaryGridSize11 := by
  have hi := i.isLt
  have hj := j.isLt
  norm_num [boundaryGridSize11] at hi hj
  simp only [gridClockwise11]
  split_ifs with h
  · omega
  · omega

theorem gridClockwise11_injective_left (p : Fin boundaryGridSize11)
    {i j : Fin boundaryGridSize11}
    (h : gridClockwise11 p i = gridClockwise11 p j) : i = j := by
  apply Fin.ext
  simp only [gridClockwise11] at h
  by_cases hpi : p.val ≤ i.val <;>
    by_cases hpj : p.val ≤ j.val <;> simp [hpi, hpj] at h <;> omega

theorem gridClockwise11_eq_zero_iff {i j : Fin boundaryGridSize11} :
    gridClockwise11 i j = 0 ↔ i = j := by
  constructor
  · intro h
    have h' : gridClockwise11 i j = gridClockwise11 i i := by
      simpa [gridClockwise11] using h
    exact (gridClockwise11_injective_left i h').symm
  · rintro rfl
    simp [gridClockwise11]

theorem gridTurnDistance11_eq (i j : Fin boundaryGridSize11) :
    min |(i.val : ℝ) / boundaryGridSize11 -
        (j.val : ℝ) / boundaryGridSize11|
        (1 - |(i.val : ℝ) / boundaryGridSize11 -
          (j.val : ℝ) / boundaryGridSize11|) =
      (gridDistance11 i j : ℝ) / boundaryGridSize11 := by
  by_cases hij : i.val ≤ j.val
  · by_cases heq : i.val = j.val
    · have heqij : i = j := Fin.ext heq
      subst j
      simp [gridDistance11, gridClockwise11]
    · have hlt : i.val < j.val := by omega
      have hsub : i.val ≤ j.val := le_of_lt hlt
      have hgap :
          |(i.val : ℝ) / boundaryGridSize11 -
            (j.val : ℝ) / boundaryGridSize11| =
            ((j.val - i.val : ℕ) : ℝ) / boundaryGridSize11 := by
        rw [abs_of_nonpos]
        · rw [Nat.cast_sub hsub]
          ring
        · apply sub_nonpos.mpr
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast hsub) (by norm_num [boundaryGridSize11])
      have hsumNat : (j.val - i.val) + (boundaryGridSize11 - (j.val - i.val)) =
          boundaryGridSize11 := by omega
      have hsum : ((j.val - i.val : ℕ) : ℝ) +
          ((boundaryGridSize11 - (j.val - i.val) : ℕ) : ℝ) =
            (boundaryGridSize11 : ℝ) := by exact_mod_cast hsumNat
      have hcomp :
          1 - ((j.val - i.val : ℕ) : ℝ) / boundaryGridSize11 =
            ((boundaryGridSize11 - (j.val - i.val) : ℕ) : ℝ) /
              boundaryGridSize11 := by
        field_simp [boundaryGridSize11]
        norm_num [boundaryGridSize11] at *
        linarith [hsum]
      rw [hgap, hcomp]
      simp [gridDistance11, gridClockwise11, hij, not_le_of_gt hlt,
        Nat.cast_min, min_div_div_right (by norm_num [boundaryGridSize11] :
          (0 : ℝ) ≤ boundaryGridSize11)]
  · have hlt : j.val < i.val := by omega
    have hsub : j.val ≤ i.val := le_of_lt hlt
    have hgap :
        |(i.val : ℝ) / boundaryGridSize11 -
          (j.val : ℝ) / boundaryGridSize11| =
          ((i.val - j.val : ℕ) : ℝ) / boundaryGridSize11 := by
      rw [abs_of_nonneg]
      · rw [Nat.cast_sub hsub]
        ring
      · apply sub_nonneg.mpr
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast hsub) (by norm_num [boundaryGridSize11])
    have hsumNat : (i.val - j.val) + (boundaryGridSize11 - (i.val - j.val)) =
        boundaryGridSize11 := by omega
    have hsum : ((i.val - j.val : ℕ) : ℝ) +
        ((boundaryGridSize11 - (i.val - j.val) : ℕ) : ℝ) =
          (boundaryGridSize11 : ℝ) := by exact_mod_cast hsumNat
    have hcomp :
        1 - ((i.val - j.val : ℕ) : ℝ) / boundaryGridSize11 =
          ((boundaryGridSize11 - (i.val - j.val) : ℕ) : ℝ) /
            boundaryGridSize11 := by
      field_simp [boundaryGridSize11]
      norm_num [boundaryGridSize11] at *
      linarith [hsum]
    rw [hgap, hcomp]
    simp [gridDistance11, gridClockwise11, hij, le_of_lt hlt,
      Nat.cast_min, min_div_div_right (by norm_num [boundaryGridSize11] :
        (0 : ℝ) ≤ boundaryGridSize11)]
    rw [min_comm]

theorem gridClockwise11_turn_span_le {k l : Fin boundaryGridSize11}
    (hshort : gridClockwise11 k l < boundaryGridDiameter11) :
    (gridClockwise11 k l : ℝ) / boundaryGridSize11 ≤ 1/2 := by
  have hnat : gridClockwise11 k l < 497 := by
    simpa [boundaryGridDiameter11] using hshort
  have hreal : (gridClockwise11 k l : ℝ) < 497 := by exact_mod_cast hnat
  have hratio : (gridClockwise11 k l : ℝ) / boundaryGridSize11 <
      (497 : ℝ) / boundaryGridSize11 :=
    (div_lt_div_iff_of_pos_right (by norm_num [boundaryGridSize11] :
      (0 : ℝ) < boundaryGridSize11)).2 hreal
  have hcap : (497 : ℝ) / boundaryGridSize11 < 1/2 := by
    norm_num [boundaryGridSize11]
  exact hratio.le.trans hcap.le

theorem gridClockwise11_rotate (p q r : Fin boundaryGridSize11) :
    gridClockwise11 q r =
      if gridClockwise11 p q ≤ gridClockwise11 p r then
        gridClockwise11 p r - gridClockwise11 p q
      else boundaryGridSize11 - (gridClockwise11 p q - gridClockwise11 p r) := by
  simp only [gridClockwise11]
  by_cases hpq : p.val ≤ q.val <;> by_cases hpr : p.val ≤ r.val <;>
    simp [hpq, hpr] <;> split_ifs <;> omega

theorem gridSignedOffset11_spec {p q : Fin boundaryGridSize11}
    (h : gridDistance11 p q < boundaryGridDiameter11) :
    (gridClockwise11 p q < boundaryGridDiameter11 ∧
        gridSignedOffset11 p q = (gridClockwise11 p q : ℤ)) ∨
    (¬ gridClockwise11 p q < boundaryGridDiameter11 ∧
        gridClockwise11 q p < boundaryGridDiameter11 ∧
        gridSignedOffset11 p q = -(gridClockwise11 q p : ℤ)) := by
  by_cases hcw : gridClockwise11 p q < boundaryGridDiameter11
  · left
    exact ⟨hcw, by simp [gridSignedOffset11, hcw]⟩
  · right
    have hrev : gridClockwise11 q p < boundaryGridDiameter11 := by
      have hmin : gridClockwise11 p q < boundaryGridDiameter11 ∨
          gridClockwise11 q p < boundaryGridDiameter11 := by
        simpa [gridDistance11, min_lt_iff] using h
      exact hmin.resolve_left hcw
    exact ⟨hcw, hrev, by simp [gridSignedOffset11, hcw]⟩

theorem gridSignedOffset11_mixed_separation {p q r : Fin boundaryGridSize11}
    (hqf : gridClockwise11 p q < boundaryGridDiameter11)
    (hrb : gridClockwise11 r p < boundaryGridDiameter11)
    (hrlarge : ¬ gridClockwise11 p r < boundaryGridDiameter11)
    (hqr : gridDistance11 q r < boundaryGridDiameter11) :
    |gridSignedOffset11 p q - gridSignedOffset11 p r| < boundaryGridDiameter11 := by
  have hprne : p ≠ r := by
    intro heq
    subst r
    norm_num [gridClockwise11, boundaryGridDiameter11] at hrlarge
  have hprsum := gridClockwise11_add_reverse p r
  simp [hprne] at hprsum
  have hprlarge : boundaryGridDiameter11 ≤ gridClockwise11 p r := by omega
  have hxle : gridClockwise11 p q ≤ gridClockwise11 p r := by omega
  have hqrne : q ≠ r := by
    intro heq
    subst r
    exact hrlarge hqf
  have hrotate := gridClockwise11_rotate p q r
  have hcwqr : gridClockwise11 q r = gridClockwise11 p r - gridClockwise11 p q := by
    rw [hrotate, ite_eq_left hxle]
  have hsumcoord : gridClockwise11 p r + gridClockwise11 r p = boundaryGridSize11 := hprsum
  have hcwqr' : gridClockwise11 q r = boundaryGridSize11 -
      (gridClockwise11 p q + gridClockwise11 r p) := by omega
  have hqrrev := gridClockwise11_add_reverse q r
  simp [hqrne, hcwqr'] at hqrrev
  have hcwrrq : gridClockwise11 r q =
      gridClockwise11 p q + gridClockwise11 r p := by omega
  have hsumSmall : gridClockwise11 p q + gridClockwise11 r p <
      2 * boundaryGridDiameter11 := by omega
  have hsmallM : gridClockwise11 p q + gridClockwise11 r p <
      boundaryGridSize11 - (gridClockwise11 p q + gridClockwise11 r p) := by
    norm_num [boundaryGridSize11, boundaryGridDiameter11] at hsumSmall ⊢
    omega
  have hmin : gridDistance11 q r =
      gridClockwise11 p q + gridClockwise11 r p := by
    simp [gridDistance11, hcwqr', hcwrrq, min_eq_right (le_of_lt hsmallM)]
  have hsumLt : gridClockwise11 p q + gridClockwise11 r p <
      boundaryGridDiameter11 := by
    rw [hmin] at hqr
    exact hqr
  rw [gridSignedOffset11, ite_eq_left hqf, gridSignedOffset11, ite_eq_right hrlarge]
  have hcast : (gridClockwise11 p q : ℤ) -
      -(gridClockwise11 r p : ℤ) =
      ((gridClockwise11 p q + gridClockwise11 r p : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast, abs_of_nonneg (by positivity)]
  exact_mod_cast hsumLt

theorem gridSignedOffset11_pair_separation {p q r : Fin boundaryGridSize11}
    (hpq : gridDistance11 p q < boundaryGridDiameter11)
    (hpr : gridDistance11 p r < boundaryGridDiameter11)
    (hqr : gridDistance11 q r < boundaryGridDiameter11) :
    |gridSignedOffset11 p q - gridSignedOffset11 p r| < boundaryGridDiameter11 := by
  rcases gridSignedOffset11_spec hpq with ⟨hqf, hq⟩ | ⟨hqlarge, hqb, hq⟩
  · rcases gridSignedOffset11_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · rw [hq, hr]
      have hx : (gridClockwise11 p q : ℤ) < boundaryGridDiameter11 := by exact_mod_cast hqf
      have hy : (gridClockwise11 p r : ℤ) < boundaryGridDiameter11 := by exact_mod_cast hrf
      rw [abs_lt]
      constructor <;> omega
    · exact gridSignedOffset11_mixed_separation hqf hrb hrlarge hqr
  · rcases gridSignedOffset11_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · have hswap := gridSignedOffset11_mixed_separation hrf hqb hqlarge
        (by simpa [gridDistance11, Nat.min_comm] using hqr)
      simpa [abs_sub_comm] using hswap
    · rw [hq, hr]
      have hx : (gridClockwise11 q p : ℤ) < boundaryGridDiameter11 := by exact_mod_cast hqb
      have hy : (gridClockwise11 r p : ℤ) < boundaryGridDiameter11 := by exact_mod_cast hrb
      rw [abs_lt]
      constructor <;> omega

theorem gridClockwise11_backward_coordinate {p q : Fin boundaryGridSize11}
    (hlarge : ¬ gridClockwise11 p q < boundaryGridDiameter11)
    (hback : gridClockwise11 q p < boundaryGridDiameter11) :
    gridClockwise11 p q = boundaryGridSize11 - gridClockwise11 q p := by
  have hne : p ≠ q := by
    intro he
    subst q
    norm_num [gridClockwise11, boundaryGridDiameter11] at hlarge
  have hsum := gridClockwise11_add_reverse p q
  simp [hne] at hsum
  omega

theorem gridClockwise11_eq_signed_offset_difference {p q r : Fin boundaryGridSize11}
    (hpq : gridDistance11 p q < boundaryGridDiameter11)
    (hpr : gridDistance11 p r < boundaryGridDiameter11)
    (horder : gridSignedOffset11 p q ≤ gridSignedOffset11 p r) :
    (gridClockwise11 q r : ℤ) =
      gridSignedOffset11 p r-gridSignedOffset11 p q := by
  rcases gridSignedOffset11_spec hpq with ⟨hqf, hq⟩ | ⟨hqlarge, hqb, hq⟩
  · rcases gridSignedOffset11_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · have horder' := horder
      rw [hq, hr] at horder'
      have hxle : gridClockwise11 p q ≤ gridClockwise11 p r := by exact_mod_cast horder'
      have hrotate := gridClockwise11_rotate p q r
      have hcw : gridClockwise11 q r =
          gridClockwise11 p r-gridClockwise11 p q := by
        rw [hrotate, ite_eq_left hxle]
      have hcwZ : (gridClockwise11 q r : ℤ) =
          (gridClockwise11 p r : ℤ)-(gridClockwise11 p q : ℤ) := by
        rw [← Nat.cast_sub hxle]
        exact_mod_cast hcw
      rw [hcwZ, hr, hq]
    · have hlarge' : ¬ gridClockwise11 p r < boundaryGridDiameter11 := hrlarge
      have hbackPos : 0 < gridClockwise11 r p := by
        by_contra! hzero
        have hz : gridClockwise11 r p = 0 := by omega
        have hrp : r = p := gridClockwise11_eq_zero_iff.mp hz
        subst r
        exact hlarge' (by norm_num [gridClockwise11, boundaryGridDiameter11])
      have horder' := horder
      rw [hq, hr] at horder'
      have hfalse : False := by
        have hqnonneg : 0 ≤ (gridClockwise11 p q : ℤ) := Int.natCast_nonneg _
        have hrpos : (gridClockwise11 r p : ℤ) > 0 := by exact_mod_cast hbackPos
        have hrneg : -(gridClockwise11 r p : ℤ) < 0 := neg_lt_zero.mpr hrpos
        omega
      exact hfalse.elim
  · rcases gridSignedOffset11_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · have hqbackCoord := gridClockwise11_backward_coordinate hqlarge hqb
      have horder' := horder
      rw [hq, hr] at horder'
      have hsumSmall : gridClockwise11 q p + gridClockwise11 p r <
          2*boundaryGridDiameter11 := by omega
      have hxgt : gridClockwise11 p r < gridClockwise11 p q := by omega
      have hrotate := gridClockwise11_rotate p q r
      have hcw : gridClockwise11 q r =
          boundaryGridSize11-(gridClockwise11 p q-gridClockwise11 p r) := by
        rw [hrotate, ite_eq_right (by omega)]
      have hcw' : gridClockwise11 q r =
          gridClockwise11 q p+gridClockwise11 p r := by
        omega
      rw [hcw', hq, hr]
      push_cast
      ring
    · have hqbPos : 0 < gridClockwise11 q p := by
        by_contra! hzero
        have hz : gridClockwise11 q p = 0 := by omega
        have hqp : q = p := gridClockwise11_eq_zero_iff.mp hz
        subst q
        exact hqlarge (by norm_num [gridClockwise11, boundaryGridDiameter11])
      have hrpPos : 0 < gridClockwise11 r p := by
        by_contra! hzero
        have hz : gridClockwise11 r p = 0 := by omega
        have hrp : r = p := gridClockwise11_eq_zero_iff.mp hz
        subst r
        exact hrlarge (by norm_num [gridClockwise11, boundaryGridDiameter11])
      have horder' := horder
      rw [hq, hr] at horder'
      have hbrleZ : (gridClockwise11 r p : ℤ) ≤
          (gridClockwise11 q p : ℤ) := by omega
      have hbrle : gridClockwise11 r p ≤ gridClockwise11 q p := by exact_mod_cast hbrleZ
      have hxle : gridClockwise11 p q ≤ gridClockwise11 p r := by
        rw [gridClockwise11_backward_coordinate hqlarge hqb,
          gridClockwise11_backward_coordinate hrlarge hrb]
        omega
      have hrotate := gridClockwise11_rotate p q r
      have hcw : gridClockwise11 q r =
          gridClockwise11 p r-gridClockwise11 p q := by
        rw [hrotate, ite_eq_left hxle]
      have hcwZ : (gridClockwise11 q r : ℤ) =
          (gridClockwise11 p r : ℤ)-(gridClockwise11 p q : ℤ) := by
        rw [← Nat.cast_sub hxle]
        exact_mod_cast hcw
      have hcoordqZ : (gridClockwise11 p q : ℤ) =
          (boundaryGridSize11 : ℤ)-(gridClockwise11 q p : ℤ) := by
        rw [← Nat.cast_sub (Nat.le_of_lt (gridClockwise11_lt q p))]
        exact_mod_cast gridClockwise11_backward_coordinate hqlarge hqb
      have hcoordrZ : (gridClockwise11 p r : ℤ) =
          (boundaryGridSize11 : ℤ)-(gridClockwise11 r p : ℤ) := by
        rw [← Nat.cast_sub (Nat.le_of_lt (gridClockwise11_lt r p))]
        exact_mod_cast gridClockwise11_backward_coordinate hrlarge hrb
      rw [hcwZ, hcoordqZ, hcoordrZ, hq, hr]
      ring

theorem gridClockwisePath11_of_signed_order {p q j l : Fin boundaryGridSize11}
    (hpq : gridDistance11 p q < boundaryGridDiameter11)
    (hpj : gridDistance11 p j < boundaryGridDiameter11)
    (hpl : gridDistance11 p l < boundaryGridDiameter11)
    (hql : gridDistance11 q l < boundaryGridDiameter11)
    (hqj : gridSignedOffset11 p q ≤ gridSignedOffset11 p j)
    (hjl : gridSignedOffset11 p j ≤ gridSignedOffset11 p l) :
    GridClockwisePath11 q j l ∧
      gridClockwise11 q l < boundaryGridDiameter11 := by
  have hqjEq := gridClockwise11_eq_signed_offset_difference hpq hpj hqj
  have hjlEq := gridClockwise11_eq_signed_offset_difference hpj hpl hjl
  have hqlEq := gridClockwise11_eq_signed_offset_difference hpq hpl
    (hqj.trans hjl)
  have hpathZ : (gridClockwise11 q j : ℤ) +
      (gridClockwise11 j l : ℤ) = (gridClockwise11 q l : ℤ) := by
    rw [hqjEq, hjlEq, hqlEq]
    ring
  have hpathNat : gridClockwise11 q j+gridClockwise11 j l=
      gridClockwise11 q l := by exact_mod_cast hpathZ
  have hsep := gridSignedOffset11_pair_separation hpq hpl hql
  have hsep' : |gridSignedOffset11 p l-gridSignedOffset11 p q| <
      boundaryGridDiameter11 := by simpa [abs_sub_comm] using hsep
  have hnonneg : 0 ≤ gridSignedOffset11 p l-gridSignedOffset11 p q :=
    sub_nonneg.mpr (hqj.trans hjl)
  rw [abs_of_nonneg hnonneg] at hsep'
  have hshortZ : (gridClockwise11 q l : ℤ) < boundaryGridDiameter11 := by
    rw [hqlEq]
    exact hsep'
  have hshortNat : gridClockwise11 q l < boundaryGridDiameter11 := by exact_mod_cast hshortZ
  exact ⟨hpathNat, hshortNat⟩

theorem gridSignedOffset11_injective_on {p q r : Fin boundaryGridSize11}
    (hpq : gridDistance11 p q < boundaryGridDiameter11)
    (hpr : gridDistance11 p r < boundaryGridDiameter11)
    (heq : gridSignedOffset11 p q = gridSignedOffset11 p r) : q = r := by
  rcases gridSignedOffset11_spec hpq with ⟨hqf, hq⟩ | ⟨hqlarge, hqb, hq⟩
  · rcases gridSignedOffset11_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · have hnat : gridClockwise11 p q = gridClockwise11 p r := by
        exact_mod_cast (hq.symm.trans (heq.trans hr))
      exact gridClockwise11_injective_left p hnat
    · rw [hq, hr] at heq
      have hq0 : 0 ≤ (gridClockwise11 p q : ℤ) := Int.natCast_nonneg _
      have hr0 : 0 ≤ (gridClockwise11 r p : ℤ) := Int.natCast_nonneg _
      have hsum : (gridClockwise11 p q : ℤ) +
          (gridClockwise11 r p : ℤ) = 0 := by omega
      have hqzero : gridClockwise11 p q = 0 := by exact_mod_cast (by omega :
        (gridClockwise11 p q : ℤ) = 0)
      have hrzero : gridClockwise11 r p = 0 := by exact_mod_cast (by omega :
        (gridClockwise11 r p : ℤ) = 0)
      have hpq' : p = q := gridClockwise11_eq_zero_iff.mp hqzero
      have hpr' : r = p := gridClockwise11_eq_zero_iff.mp hrzero
      exact hpq'.symm.trans hpr'.symm
  · rcases gridSignedOffset11_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · rw [hq, hr] at heq
      have hq0 : 0 ≤ (gridClockwise11 q p : ℤ) := Int.natCast_nonneg _
      have hr0 : 0 ≤ (gridClockwise11 p r : ℤ) := Int.natCast_nonneg _
      have hsum : (gridClockwise11 q p : ℤ) +
          (gridClockwise11 p r : ℤ) = 0 := by omega
      have hqzero : gridClockwise11 q p = 0 := by exact_mod_cast (by omega :
        (gridClockwise11 q p : ℤ) = 0)
      have hrzero : gridClockwise11 p r = 0 := by exact_mod_cast (by omega :
        (gridClockwise11 p r : ℤ) = 0)
      have hpq' : q = p := gridClockwise11_eq_zero_iff.mp hqzero
      have hpr' : p = r := gridClockwise11_eq_zero_iff.mp hrzero
      exact hpq'.trans hpr'
    · have hnat : gridClockwise11 q p = gridClockwise11 r p := by
        have hneg : -(gridClockwise11 q p : ℤ) =
            -(gridClockwise11 r p : ℤ) := hq.symm.trans (heq.trans hr)
        exact_mod_cast (neg_inj.mp hneg)
      have hqpne : p ≠ q := by
        intro he
        subst q
        exact hqlarge (by norm_num [gridClockwise11, boundaryGridDiameter11])
      have hrpne : p ≠ r := by
        intro he
        subst r
        exact hrlarge (by norm_num [gridClockwise11, boundaryGridDiameter11])
      have hsumq := gridClockwise11_add_reverse p q
      have hsumr := gridClockwise11_add_reverse p r
      simp [hqpne, hrpne] at hsumq hsumr
      have hcw : gridClockwise11 p q = gridClockwise11 p r := by omega
      exact gridClockwise11_injective_left p hcw

theorem finite_grid_diameter_card_le (A : Finset (Fin boundaryGridSize11))
    (hdiam : ∀ i ∈ A, ∀ j ∈ A,
      gridDistance11 i j < boundaryGridDiameter11) : A.card ≤ boundaryGridDiameter11 := by
  classical
  by_cases hA : A.Nonempty
  · let p : Fin boundaryGridSize11 := A.min' hA
    have hp : p ∈ A := by simpa [p] using Finset.min'_mem A hA
    let B : Finset ℤ := A.image (gridSignedOffset11 p)
    have hinj : Set.InjOn (gridSignedOffset11 p) A := by
      intro q hq r hr heq
      exact gridSignedOffset11_injective_on (hdiam p hp q hq) (hdiam p hp r hr) heq
    have hcard : B.card = A.card := by
      exact Finset.card_image_of_injOn hinj
    have hB : B.Nonempty := by
      exact ⟨gridSignedOffset11 p p,
        Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    let lo : ℤ := B.min' hB
    let hi : ℤ := B.max' hB
    have hloMem : lo ∈ B := by simpa [lo] using Finset.min'_mem B hB
    have hhiMem : hi ∈ B := by simpa [hi] using Finset.max'_mem B hB
    have hloLe : lo ≤ hi := by
      exact Finset.min'_le B hi hhiMem
    obtain ⟨q, hqA, hqEq⟩ := Finset.mem_image.mp hhiMem
    obtain ⟨r, hrA, hrEq⟩ := Finset.mem_image.mp hloMem
    have hsep := gridSignedOffset11_pair_separation
      (hdiam p hp q hqA) (hdiam p hp r hrA) (hdiam q hqA r hrA)
    rw [hqEq, hrEq] at hsep
    have hwidth : hi - lo < boundaryGridDiameter11 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hloLe)] at hsep
      exact hsep
    have hsubset : B ⊆ Finset.Icc lo hi := by
      intro x hx
      rw [Finset.mem_Icc]
      constructor
      · simpa [lo] using Finset.min'_le B x hx
      · simpa [hi] using Finset.le_max' B x hx
    have hcardIcc : (Finset.Icc lo hi).card ≤ boundaryGridDiameter11 := by
      rw [Int.card_Icc]
      have hnonneg : 0 ≤ hi + 1 - lo := by omega
      have hcast : ((hi + 1 - lo).toNat : ℤ) ≤ boundaryGridDiameter11 := by
        rw [Int.toNat_of_nonneg hnonneg]
        omega
      exact_mod_cast hcast
    have : B.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsubset
    omega
  · have hEmpty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [hEmpty]

theorem boundaryGridCell11_pair_distance_lt {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) (i : Fin n)
    {k l : Fin boundaryGridSize11}
    (hk : k ∈ boundaryGridCell11 centers i)
    (hl : l ∈ boundaryGridCell11 centers i) :
    gridDistance11 k l < boundaryGridDiameter11 := by
  classical
  have hkCell : VoronoiCell centers i (boundaryGridPoint11 k) :=
    (Finset.mem_filter.mp hk).2
  have hlCell : VoronoiCell centers i (boundaryGridPoint11 l) :=
    (Finset.mem_filter.mp hl).2
  have hgap := boundary_cell_turn_diameter11 hcover hr i
    ((k.val : ℝ) / boundaryGridSize11) ((l.val : ℝ) / boundaryGridSize11)
    (boundaryGridTurn_mem_unit_interval k) (boundaryGridTurn_mem_unit_interval l)
    (by simpa [boundaryGridPoint11] using hkCell)
    (by simpa [boundaryGridPoint11] using hlCell)
  rw [gridTurnDistance11_eq k l] at hgap
  have hcap : (boundaryTurnCap11 : ℝ) <
      (boundaryGridDiameter11 : ℝ) / boundaryGridSize11 := by
    norm_num [boundaryTurnCap11, boundaryGridDiameter11, boundaryGridSize11]
  have hgridGap : (gridDistance11 k l : ℝ) / boundaryGridSize11 <
      (boundaryGridDiameter11 : ℝ) / boundaryGridSize11 := hgap.trans hcap
  have hnatReal : (gridDistance11 k l : ℝ) < boundaryGridDiameter11 :=
    (div_lt_div_iff_of_pos_right (by norm_num [boundaryGridSize11] :
      (0 : ℝ) < boundaryGridSize11)).mp hgridGap
  exact_mod_cast hnatReal

theorem boundaryGridCell11_card_le {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) (i : Fin n) :
    (boundaryGridCell11 centers i).card ≤ boundaryGridDiameter11 := by
  apply finite_grid_diameter_card_le
  intro k hk l hl
  exact boundaryGridCell11_pair_distance_lt centers hcover hr i hk hl

theorem boundary_cells_card_ge_nine {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) :
    9 ≤ (unitBoundaryCells centers).card := by
  classical
  let cells : Finset (Fin n) := unitBoundaryCells centers
  have hgridCover : (Finset.univ : Finset (Fin boundaryGridSize11)) ⊆
      cells.biUnion (boundaryGridCell11 centers) := by
    intro k hk
    have hp : inUnitDisk (boundaryGridPoint11 k) := by
      apply (unitDisk_iff _).2
      rw [boundaryGridPoint11_sqNorm]
    obtain ⟨i, hi⟩ := closest_cell_exists centers (boundaryGridPoint11 k) hp
    have hiBoundary : i ∈ cells := by
      change i ∈ unitBoundaryCells centers
      simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨boundaryGridPoint11 k, boundaryGridPoint11_sqNorm k, hi⟩
    have hkCell : k ∈ boundaryGridCell11 centers i := by
      simp [boundaryGridCell11, hi]
    exact Finset.mem_biUnion.mpr ⟨i, hiBoundary, hkCell⟩
  have hcardUnion :=
    (Finset.card_le_card hgridCover).trans (Finset.card_biUnion_le)
  have hsum : (∑ i ∈ cells, (boundaryGridCell11 centers i).card) ≤
      cells.card * boundaryGridDiameter11 := by
    calc
      (∑ i ∈ cells, (boundaryGridCell11 centers i).card) ≤
          ∑ i ∈ cells, boundaryGridDiameter11 := by
        apply Finset.sum_le_sum
        intro i hi
        exact boundaryGridCell11_card_le centers hcover hr i
      _ = cells.card * boundaryGridDiameter11 := by simp
  have hmain : boundaryGridSize11 ≤ cells.card * boundaryGridDiameter11 := by
    have hcard := hcardUnion.trans hsum
    have hUniv : (Finset.univ : Finset (Fin boundaryGridSize11)).card =
        boundaryGridSize11 := by
      rw [Finset.card_univ]
      simpa [boundaryGridSize11] using Fintype.card_fin boundaryGridSize11
    calc
      boundaryGridSize11 = (Finset.univ : Finset (Fin boundaryGridSize11)).card := hUniv.symm
      _ ≤ cells.card * boundaryGridDiameter11 := hcard
  norm_num [boundaryGridSize11, boundaryGridDiameter11] at hmain
  by_contra! hnot
  dsimp [cells] at hmain hnot
  have hle : (unitBoundaryCells centers).card ≤ 8 := by omega
  have hprod : (unitBoundaryCells centers).card * 497 ≤ 8 * 497 :=
    Nat.mul_le_mul_right 497 hle
  norm_num at hprod
  omega


/-- Main parameterized geometric reduction. From an arbitrary strict 11-cover
we obtain a slack-radius irredundant subcover, all clipped Voronoi cells are
full-dimensional, every cell satisfies short-cap no-return, and the number
of boundary cells lies in the range 9 through m-1. -/
theorem cover11_geometric_reduction {centers : Fin 11 → Point} {r : ℝ}
    (hc : covers 11 centers r) (hradius : r < radius) :
    ∃ (ρ : ℝ) (m : ℕ) (d : Fin m → Point),
      r < ρ ∧ ρ < radius ∧ 0 < m ∧ m ≤ 11 ∧
      covers m d ρ ∧ PrivateWitnesses d ρ ∧
      (∀ i, inUnitDisk (d i)) ∧ Function.Injective d ∧
      (∀ i, FullDimensionalCell d i) ∧
      (∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
        VoronoiCell d i a → VoronoiCell d i b →
        ∀ x, CircularCap a b x → VoronoiCell d i x) ∧
      9 ≤ (unitBoundaryCells d).card ∧
      (unitBoundaryCells d).card < m := by
  have hr0 : 0 ≤ r := hc.1
  let ρ := slackRadius r
  have hbetween := slackRadius_between hr0 hradius
  have hsame : CentersWithin centers centers 0 := by
    intro i
    simp [vsub, length, sqNorm]
  have hcρ : covers 11 centers ρ :=
    covers_after_center_moves hc hsame (by norm_num)
      (by dsimp [ρ, slackRadius]; linarith [hbetween.1])
  have hsmall : ρ^2 < 1 := by
    have hrsmall := radius_lt_half
    have hrpos := radius_positive
    dsimp [ρ, slackRadius] at hbetween ⊢
    have hρnonneg : 0 ≤ (r + radius) / 2 := by nlinarith
    nlinarith [hbetween.2, hr0, hrsmall]
  obtain ⟨m, hm, hmn, d, hd, hprivate, hunit, hnoReturn⟩ :=
    normalize_cover_with_caps hcρ hsmall
  have hinj : Function.Injective d := private_centers_injective hprivate
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hhalf : 2 * ρ < 1 := by
    have hρlt : ρ < radius := hbetween.2
    nlinarith [radius_lt_half]
  have hboundary := unitBoundaryCells_card_lt d hd hhalf
  have hboundaryLower := boundary_cells_card_ge_nine d hd hbetween.2
  refine ⟨ρ, m, d, hbetween.1, hbetween.2, hm, hmn, hd, hprivate,
    hunit, hinj, ?_, hnoReturn, hboundaryLower, hboundary⟩
  intro i
  exact private_point_gives_full_dimensional_cell hprivate i

/-- For the normalized cover, the complementary interior-cell count is
positive and the total number of cells is at most eleven; the exact angular
mesh bound narrows `(B,I)` to the three remaining possibilities. -/
theorem cover11_cell_count_bounds {centers : Fin 11 → Point} {r : ℝ}
    (hc : covers 11 centers r) (hradius : r < radius) :
    ∃ (ρ : ℝ) (m B I : ℕ) (d : Fin m → Point),
      r < ρ ∧ ρ < radius ∧ covers m d ρ ∧
      B = (unitBoundaryCells d).card ∧ B + I = m ∧
      9 ≤ B ∧ 0 < I ∧ B + I ≤ 11 ∧
      (B = 9 ∧ I = 1 ∨ B = 9 ∧ I = 2 ∨ B = 10 ∧ I = 1) := by
  obtain ⟨ρ, m, d, hρlo, hρhi, hm, hmn, hd, hprivate, hunit,
    hinj, hfull, hnoReturn, hBge, hBlt⟩ := cover11_geometric_reduction hc hradius
  let B := (unitBoundaryCells d).card
  let I := m - B
  refine ⟨ρ, m, B, I, d, hρlo, hρhi, hd, rfl, ?_, ?_, ?_, ?_⟩
  · dsimp [I]
    have hB : B < m := by simpa [B] using hBlt
    omega
  · have hB' : 9 ≤ B := by simpa [B] using hBge
    exact hB'
  · dsimp [I]
    have hB : B < m := by simpa [B] using hBlt
    omega
  · have hB' : 9 ≤ B := by simpa [B] using hBge
    have hI' : 0 < I := by
      dsimp [I]
      have hBlt' : B < m := by simpa [B] using hBlt
      omega
    have hsum : B + I ≤ 11 := by
      dsimp [I]
      have hBlt' : B < m := by simpa [B] using hBlt
      omega
    have hcases : B = 9 ∧ I = 1 ∨ B = 9 ∧ I = 2 ∨ B = 10 ∧ I = 1 := by
      omega
    exact ⟨hsum, hcases⟩

/-- Exact finite general-position conditions used for the N11 Voronoi dual:
distinct sites, no three collinear sites, no four cocircular sites, and no
triple circumcenter on the clipping circle. The predicates are reused from a
radius-free avoidance predicate. -/
def GeneralPosition11 {n : ℕ} (centers : Fin n → Point) : Prop :=
  Function.Injective centers ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation
        (centers i) (centers j) (centers k) ≠ 0) ∧
    (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ Geometry.Basic.FourPointCocircular
        (centers i) (centers j) (centers k) (centers l)) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ Geometry.Basic.BoundaryCircumcenter
        (centers i) (centers j) (centers k))

/-- The open angular sector owned by boundary site `b`; the last sector ends
at turn one, using `ResidualGeometry.gap`'s cyclic convention. -/
def boundarySector11 (data : Residual.ResidualGeometry.CaseData)
    (hB : data.boundaryCount ≤ 10) (angles : Residual.ResidualGeometry.Angle)
    (b : Fin data.boundaryCount) : Set ℝ :=
  let i : Fin 10 := ⟨b.val, Nat.lt_of_lt_of_le b.isLt hB⟩
  Set.Ioo (angles i / (2 * Real.pi))
    ((angles i + Residual.ResidualGeometry.gap data angles i) / (2 * Real.pi))

/-- Finite unordered triples whose clipped Voronoi cells have a common point.
Under `GeneralPosition11`, these are exactly the interior trivalent vertices
of the disk Voronoi diagram. -/
noncomputable def VoronoiFaceSets11 {n : ℕ} (centers : Fin n → Point) :
    Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.powersetCard 3).filter
    (fun s => ∃ p, ∀ i ∈ s, VoronoiCell centers i p)

theorem mem_VoronoiFaceSets11_iff {n : ℕ} (centers : Fin n → Point)
    (s : Finset (Fin n)) :
    s ∈ VoronoiFaceSets11 centers ↔
      s.card = 3 ∧ ∃ p, ∀ i ∈ s, VoronoiCell centers i p := by
  classical
  simp [VoronoiFaceSets11, Finset.mem_powersetCard]

abbrev VoronoiFace11 {n : ℕ} (centers : Fin n → Point) :=
  {s : Finset (Fin n) // s ∈ VoronoiFaceSets11 centers}

theorem caseDataFaceVerticesBound11 (data : Residual.ResidualGeometry.CaseData)
    (hshape : Residual.ResidualGeometry.checkShape data = true)
    (k : Fin data.faces.length) :
    (data.faces.get k).1 < data.boundaryCount + data.interiorCount ∧
      (data.faces.get k).2.1 < data.boundaryCount + data.interiorCount ∧
      (data.faces.get k).2.2 < data.boundaryCount + data.interiorCount := by
  have hfaces : data.faces.all (fun f => decide
      (f.1 < data.boundaryCount + data.interiorCount ∧
       f.2.1 < data.boundaryCount + data.interiorCount ∧
       f.2.2 < data.boundaryCount + data.interiorCount ∧
       f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2)) = true := by
    have hparts := hshape
    simp only [Residual.ResidualGeometry.checkShape, Bool.and_eq_true, and_assoc] at hparts
    exact hparts.2.1
  have hface := (List.all_eq_true.mp hfaces) (data.faces.get k)
    (List.get_mem data.faces k)
  have hbounds := of_decide_eq_true hface
  exact ⟨hbounds.1, hbounds.2.1, hbounds.2.2.1⟩

noncomputable def caseDataFaceSiteSet11 {n : ℕ}
    (data : Residual.ResidualGeometry.CaseData)
    (hshape : Residual.ResidualGeometry.checkShape data = true)
    (site : Fin (data.boundaryCount + data.interiorCount) → Fin n)
    (k : Fin data.faces.length) : Finset (Fin n) := by
  let f := data.faces.get k
  obtain ⟨ha, hb, hc⟩ := caseDataFaceVerticesBound11 data hshape k
  exact {site ⟨f.1, ha⟩, site ⟨f.2.1, hb⟩, site ⟨f.2.2, hc⟩}

noncomputable def caseDataVoronoiFaceMap11 {n : ℕ}
    (data : Residual.ResidualGeometry.CaseData)
    (hshape : Residual.ResidualGeometry.checkShape data = true)
    (site : Fin (data.boundaryCount + data.interiorCount) → Fin n)
    (centers : Fin n → Point)
    (hRows : ∀ k : Fin data.faces.length,
      caseDataFaceSiteSet11 data hshape site k ∈ VoronoiFaceSets11 centers) :
    Fin data.faces.length → VoronoiFace11 centers :=
  fun k => ⟨caseDataFaceSiteSet11 data hshape site k, hRows k⟩

/-- Any strict 11-cover has a nearby irredundant subcover in this finite
general position, while retaining radius slack, full-dimensional cells, the
boundary-cell count trichotomy, and no-return. This theorem removes GP as a
premise; it does not yet construct the simple disk dual or its face list. -/
theorem arbitrary_strict_cover_has_general_position_subcover11
    {centers : Fin 11 → Point} {r : ℝ}
    (hcover : covers 11 centers r) (hradius : r < radius) :
    ∃ (ρ : ℝ) (m : ℕ) (moved : Fin m → Point),
      r < ρ ∧ ρ < radius ∧ 0 < m ∧ m ≤ 11 ∧
      covers m moved ρ ∧ PrivateWitnesses moved ρ ∧
      (∀ i, inUnitDisk (moved i)) ∧ GeneralPosition11 moved ∧
      (∃ B I, B = (unitBoundaryCells moved).card ∧ B + I = m ∧
        9 ≤ B ∧ 0 < I ∧ B + I ≤ 11 ∧
        (B = 9 ∧ I = 1 ∨ B = 9 ∧ I = 2 ∨ B = 10 ∧ I = 1)) ∧
      (∀ i, FullDimensionalCell moved i) ∧
      (∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
        VoronoiCell moved i a → VoronoiCell moved i b →
        ∀ x, CircularCap a b x → VoronoiCell moved i x) := by
  obtain ⟨ρ₀, m, d, hρ₀lower, hρ₀upper, hm, hmn, hd, hprivate, hunit,
    _hinjective, _hfull, _hnoReturn, _hBge, _hBlt⟩ :=
      cover11_geometric_reduction hcover hradius
  obtain ⟨δ, ρ, hδ, hρlower, hρupper, hstable⟩ :=
    strict_cover_perturbation_slack11 hd hprivate hρ₀upper
  obtain ⟨moved, hmovedUnit, hmove, hmovedInjective, hnoThree,
    hnoFour, hnoBoundary⟩ :=
    Geometry.Basic.exists_finite_general_position_perturbation
      d hunit δ hδ
  have hmoveLe : CentersWithin d moved δ := fun i => (hmove i).le
  obtain ⟨hmovedCover, hmovedPrivate, _hmovedStableInjective⟩ :=
    hstable moved hmoveLe hmovedUnit
  have hmovedInjective' : Function.Injective moved := hmovedInjective
  have hGP : GeneralPosition11 moved :=
    ⟨hmovedInjective', hnoThree, hnoFour, hnoBoundary⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hBge := boundary_cells_card_ge_nine moved hmovedCover hρupper
  have hhalf : 2*ρ < 1 := by nlinarith [radius_lt_half, hρupper]
  have hBlt := unitBoundaryCells_card_lt moved hmovedCover hhalf
  let B := (unitBoundaryCells moved).card
  let I := m-B
  have hBI : B+I=m := by
    dsimp [I]
    omega
  have hBge' : 9 ≤ B := by simpa [B] using hBge
  have hIpos : 0 < I := by
    dsimp [I]
    omega
  have hsum : B+I ≤ 11 := by
    dsimp [I]
    omega
  have hcases : B=9 ∧ I=1 ∨ B=9 ∧ I=2 ∨ B=10 ∧ I=1 := by
    omega
  have hρsmall : ρ^2 < 1 := by
    nlinarith [radius_lt_half, hρupper, hmovedCover.1]
  have hnoReturn : ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell moved i a → VoronoiCell moved i b →
      ∀ x, CircularCap a b x → VoronoiCell moved i x := by
    intro i a b ha hb hai hbi x hx
    exact irredundant_cell_contains_cap hmovedCover hmovedPrivate hmovedUnit
      hρsmall i a b ha hb hai hbi x hx
  refine ⟨ρ, m, moved, hρ₀lower.trans hρlower, hρupper, hm, hmn,
    hmovedCover, hmovedPrivate, hmovedUnit, hGP,
    ⟨B, I, rfl, hBI, hBge', hIpos, hsum, hcases⟩, ?_, hnoReturn⟩
  intro i
  exact private_point_gives_full_dimensional_cell hmovedPrivate i

private theorem length_vsub_le_of_sqDist11 {a b : Point} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hdist : sqDist a b ≤ ρ^2) :
    length (vsub a b) ≤ ρ := by
  have hlenSq := length_vsub_sqDist a b
  have hlenNonneg := length_nonneg (vsub a b)
  nlinarith

/-! This record binds an arbitrary finite clipped disk-Voronoi state to the
perturbed sites, ordered boundary-owner sectors, complete face set and rod
witnesses. Its state is not assumed to be the candidate or a residual table;
this stronger record is a conditional interface, and the unconditional
N11 lower bound is instead completed via `WeakCensus11` in
`DiskCovering/N11/Lower/Classification/GlobalLower.lean`. -/
structure VoronoiDiskRodInput11 {n : ℕ} (centers : Fin n → Point) (ρ : ℝ) where
  data : Residual.ResidualGeometry.CaseData
  shape : Residual.ResidualGeometry.checkShape data = true
  boundary_le_ten : data.boundaryCount ≤ 10
  angles : Residual.ResidualGeometry.Angle
  ordered : Residual.ResidualGeometry.OrderedDomain data angles
  nodePoint : ℕ → Point
  anchor_binding : ∀ i : Fin 10, i.val < data.boundaryCount →
    nodePoint i.val = (Real.cos (angles i), Real.sin (angles i))
  site : Fin (data.boundaryCount + data.interiorCount) → Fin n
  site_bijective : Function.Bijective site
  sites_in_unit_disk : ∀ i, inUnitDisk (centers i)
  site_binding : ∀ i : Fin (data.boundaryCount + data.interiorCount),
    nodePoint (data.boundaryCount + i.val) = centers (site i)
  boundary_site_exact : ∀ j, j ∈ unitBoundaryCells centers ↔
    ∃ b : Fin data.boundaryCount,
      site (Fin.castAdd data.interiorCount b) = j
  boundary_sector_positive : ∀ b : Fin data.boundaryCount,
    0 < Residual.ResidualGeometry.gap data angles
      ⟨b.val, Nat.lt_of_lt_of_le b.isLt boundary_le_ten⟩
  boundary_sector_partition : ∀ u, u ∈ Set.Ioo (0 : ℝ) 1 →
    ∃! b : Fin data.boundaryCount,
      u ∈ boundarySector11 data boundary_le_ten angles b
  /-- On every open boundary arc, the Voronoi owner is exactly the owner
  assigned by the positive cyclic sector partition. In particular this rules
  out an unassigned isolated two-site tangency inside a sector. -/
  boundary_contact_exact : ∀ i u, u ∈ Set.Ioo (0 : ℝ) 1 →
    (VoronoiCell centers i (boundaryPoint11 u) ↔
      ∃ b : Fin data.boundaryCount,
        site (Fin.castAdd data.interiorCount b) = i ∧
          u ∈ boundarySector11 data boundary_le_ten angles b)
  boundary_sector_owner : ∀ b u,
    u ∈ boundarySector11 data boundary_le_ten angles b →
      VoronoiCell centers (site (Fin.castAdd data.interiorCount b))
        (boundaryPoint11 u)
  facePoint : Fin data.faces.length → Point
  face_binding : ∀ k : Fin data.faces.length,
    nodePoint (2 * data.boundaryCount + data.interiorCount + k.val) = facePoint k
  face_rows_are_disk_faces : ∀ k : Fin data.faces.length,
    caseDataFaceSiteSet11 data shape site k ∈ VoronoiFaceSets11 centers
  /-- The listed CaseData faces are in one-to-one correspondence with all
  clipped Voronoi vertices, represented by their unordered triple of sites. -/
  face_rows_bijective : Function.Bijective
    (caseDataVoronoiFaceMap11 data shape site centers face_rows_are_disk_faces)
  face_point_cells : ∀ k : Fin data.faces.length,
    ∀ i ∈ caseDataFaceSiteSet11 data shape site k,
      VoronoiCell centers i (facePoint k)
  cover : covers n centers ρ
  private_witnesses : PrivateWitnesses centers ρ
  general_position : GeneralPosition11 centers
  edge_shared_cell : ∀ e, e ∈ Residual.ResidualGeometry.completeEdges data →
    ∃ i : Fin n, nodePoint e.2 = centers i ∧
      VoronoiCell centers i (nodePoint e.1)

/-- Exact open exit from the arbitrary-cover geometry to the rod semantics.
`cover11_geometric_reduction` supplies the slack subcover and the three cell
counts, but no theorem currently constructs this record from those facts. -/
def cover11_voronoi_disk_rod_exit_goal : Prop :=
  ∀ {centers : Fin 11 → Point} {r : ℝ},
    covers 11 centers r → r < radius →
    ∃ (ρ : ℝ) (m : ℕ) (moved : Fin m → Point),
      r < ρ ∧ ρ < radius ∧ covers m moved ρ ∧
        Nonempty (VoronoiDiskRodInput11 moved ρ)

/-- Shared Voronoi-cell witnesses give the exact rod bounds required by
`ResidualGeometry.Realization`. This adapter does not construct the input
record or its Voronoi dual. -/
theorem VoronoiDiskRodInput11.toRealization
    {n : ℕ} {centers : Fin n → Point} {ρ : ℝ}
    (input : VoronoiDiskRodInput11 centers ρ) :
    Residual.ResidualGeometry.Realization input.data input.angles input.nodePoint ρ := by
  refine ⟨input.cover.1, input.ordered, input.anchor_binding, ?_⟩
  intro e he
  obtain ⟨i, hcenter, hcell⟩ := input.edge_shared_cell e he
  have hdist := cell_distance_le input.cover hcell
  rw [← hcenter] at hdist
  exact length_vsub_le_of_sqDist11 input.cover.1 hdist

/-- The finite census layer must identify the arbitrary disk-dual state with
the candidate or a checked residual row. Only after that separate bridge is
provided can the geometric exit be composed into concrete classification. -/
theorem concrete_classification_of_voronoi_disk_rod_exit_of_finite_bridge
    (hExit : cover11_voronoi_disk_rod_exit_goal)
    (hFiniteBridge : ∀ {n : ℕ} {centers : Fin n → Point} {ρ : ℝ}
      (input : VoronoiDiskRodInput11 centers ρ),
        input.data = Residual.ResidualGeometry.candidateCase ∨
          ∃ k : Fin 54, input.data = Residual.ResidualGeometry.actualCases k) :
    DiskCovering.N11.Lower.Classification.LowerTargets.ConcreteClassificationGoal := by
  intro centers r hcover hradius
  obtain ⟨ρ, m, moved, hρlower, hρupper, hcoverMoved, hInput⟩ :=
    hExit hcover hradius
  let input : VoronoiDiskRodInput11 moved ρ := Classical.choice hInput
  have hreal := input.toRealization
  rcases hFiniteBridge input with hcandidate | ⟨k, hactual⟩
  · have hcandidateReal : Residual.ResidualGeometry.Realization
        Residual.ResidualGeometry.candidateCase input.angles input.nodePoint ρ :=
      hcandidate ▸ hreal
    obtain ⟨θc, zc, hθc, hanchors, hrods⟩ :=
      DiskCovering.N11.Lower.Classification.CandidateCaseBridge11.candidateCoreBridgeGoal
        input.angles input.nodePoint ρ hcandidateReal
    left
    exact ⟨hcover.1, ρ, θc, zc, hρlower, hρupper, hθc, hanchors, hrods⟩
  · right
    refine ⟨ρ, k, hcoverMoved.1, hρlower, hρupper, ?_⟩
    exact ⟨k, rfl, input.angles, input.nodePoint, hactual ▸ hreal⟩


end
end DiskCovering.N11.Lower.Classification.Classification11
