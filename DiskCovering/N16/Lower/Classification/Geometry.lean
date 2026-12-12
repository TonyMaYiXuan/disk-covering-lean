module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Geometry.Basic.CoverStability
public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Root.Radius
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! First geometric reduction for an arbitrary strict N=16 counterexample.
This closes center normalization, irredundancy, the Voronoi no-return property,
and the upper bound on the number of boundary-touching cells. The angular
lower bound and the planar triangulation/census reduction remain separate. -/

namespace DiskCovering.N16.Lower.Classification
open Root (exactRoot radius)
open Geometry.Basic (dot length normalize_cover_with_caps sqNorm sqNorm_nonneg vadd vsub)
open Geometry.Circle (CircularCap)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell cell_distance_le private_centers_injective unitBoundaryCells unitBoundaryCells_card_lt)

open DiskCovering.N16.Root

def boundaryArcTurns : ℚ := 9974/100000

/-- The general-cover contact diameter and the certified case-table gap use
the same exact rational turn cap. -/
theorem boundary_arc_matches_case_gap_cap :
    boundaryArcTurns = Input.gapCapTurns := by
  norm_num [boundaryArcTurns, Input.gapCapTurns]

theorem radius_twice_lt_one : 2*radius < 1 := by
  change 2*exactRoot.radius < 1
  have h := exactRoot.radius_lt_force_upper
  norm_num at h ⊢
  nlinarith

/-- The exact N=16 radius is below the ten-arc threshold used to force at
least eleven boundary-touching cells. -/
theorem radius_lt_sin_pi_tenth : radius < Real.sin (Real.pi/10) := by
  have hpiLo : (314 : ℝ)/1000 < Real.pi/10 := by
    have hp := Real.pi_gt_d2
    nlinarith
  have hpiHi : Real.pi/10 < (315 : ℝ)/1000 := by
    have hp := Real.pi_lt_d2
    nlinarith
  let x : ℝ := Real.pi/10
  have hnonneg : 0 ≤ x := by positivity
  have hpiLoX : (314 : ℝ)/1000 < x := by simpa [x] using hpiLo
  have hpiHiX : x < (315 : ℝ)/1000 := by simpa [x] using hpiHi
  have hdiff : 0 ≤ (315 : ℝ)/1000-x := by linarith
  have hcube : x^3 ≤ ((315 : ℝ)/1000)^3 := by
    have hfactor : ((315 : ℝ)/1000)^3-x^3 =
        ((315 : ℝ)/1000-x) *
          (((315 : ℝ)/1000)^2+((315 : ℝ)/1000)*x+x^2) := by ring
    have hproduct : 0 ≤ ((315 : ℝ)/1000-x) *
        (((315 : ℝ)/1000)^2+((315 : ℝ)/1000)*x+x^2) :=
      mul_nonneg hdiff (by positivity)
    nlinarith
  have hsin : x-x^3/6 ≤ Real.sin x := Real.sin_ge_sub_cube hnonneg
  have hforce : (30821980189863 : ℝ)/10^14 < Real.sin x := by
    have hrat : (30821980189863 : ℝ)/10^14 <
        (314 : ℝ)/1000-((315 : ℝ)/1000)^3/6 := by norm_num
    calc
      (30821980189863 : ℝ)/10^14 <
          (314 : ℝ)/1000-((315 : ℝ)/1000)^3/6 := hrat
      _ ≤ x-x^3/6 := by nlinarith [hpiLoX,hcube]
      _ ≤ Real.sin x := hsin
  have hrad := exactRoot.radius_lt_force_upper
  change exactRoot.radius < Real.sin x
  dsimp [x]
  exact hrad.trans hforce

/-- The stress-derived radius is below the sine of the exact cap used by the
176-case angular input. The cubic sine bound alone is slightly too weak here;
the double-angle identity combines it with the quadratic cosine bound. -/
theorem force_upper_lt_sin_boundary_arc :
    (30821980189863 : ℝ)/10^14 <
      Real.sin (Real.pi*(boundaryArcTurns : ℝ)) := by
  let y : ℝ := Real.pi*(boundaryArcTurns : ℝ)/2
  let lo : ℝ := (314159265358979323846 : ℝ)/10^20 * (9974/200000)
  let hi : ℝ := (314159265358979323847 : ℝ)/10^20 * (9974/200000)
  have hpiLo : (314159265358979323846 : ℝ)/10^20 < Real.pi := by
    have hp := Real.pi_gt_d20
    norm_num at hp ⊢
    linarith
  have hpiHi : Real.pi < (314159265358979323847 : ℝ)/10^20 := by
    have hp := Real.pi_lt_d20
    norm_num at hp ⊢
    linarith
  have hgapLo : lo < y := by
    dsimp [lo, y, boundaryArcTurns]
    nlinarith [hpiLo]
  have hgapHi : y < hi := by
    dsimp [hi, y, boundaryArcTurns]
    nlinarith [hpiHi]
  have hypos : 0 < y := lt_trans (by positivity) hgapLo
  have hcubeHi : y^3 ≤ hi^3 := by
    have hdiff : 0 ≤ hi-y := by linarith
    have hfactor : hi^3-y^3 = (hi-y)*(hi^2+hi*y+y^2) := by ring
    have hprod : 0 ≤ (hi-y)*(hi^2+hi*y+y^2) :=
      mul_nonneg hdiff (by positivity)
    nlinarith
  have hsqHi : y^2 ≤ hi^2 := by nlinarith [sq_nonneg (hi-y)]
  have hsin : y-y^3/6 < Real.sin y := Real.sin_gt_sub_cube hypos
  have hcos : 1-y^2/2 ≤ Real.cos y := Real.one_sub_sq_div_two_le_cos
  have hApos : 0 < lo-hi^3/6 := by norm_num [lo, hi]
  have hBpos : 0 < 1-hi^2/2 := by norm_num [hi]
  have hcubeDiv : y^3/6 ≤ hi^3/6 :=
    div_le_div_of_nonneg_right hcubeHi (by norm_num)
  have hApre : lo-hi^3/6 ≤ y-y^3/6 := by
    calc
      lo-hi^3/6 = lo + -(hi^3/6) := by ring
      _ ≤ y + -(y^3/6) := add_le_add hgapLo.le (neg_le_neg hcubeDiv)
      _ = y-y^3/6 := by ring
  have hA : lo-hi^3/6 ≤ Real.sin y := hApre.trans hsin.le
  have hsqDiv : y^2/2 ≤ hi^2/2 :=
    div_le_div_of_nonneg_right hsqHi (by norm_num)
  have hBpre : 1-hi^2/2 ≤ 1-y^2/2 := by
    linarith [hsqDiv]
  have hB : 1-hi^2/2 ≤ Real.cos y := by
    calc
      1-hi^2/2 ≤ 1-y^2/2 := hBpre
      _ ≤ Real.cos y := hcos
  have hcospos : 0 < Real.cos y := by
    have hhiHalf : hi < 1/2 := by norm_num [hi]
    have hyHalf : y < 1/2 := hgapHi.trans hhiHalf
    have hySq : y^2 < (1/2)^2 :=
      (sq_lt_sq₀ hypos.le (by norm_num)).2 hyHalf
    have hcosLower : 0 < 1-y^2/2 := by nlinarith [hySq]
    exact hcosLower.trans_le hcos
  have hprod : (lo-hi^3/6)*(1-hi^2/2) ≤ Real.sin y*Real.cos y := by
    calc
      (lo-hi^3/6)*(1-hi^2/2) ≤ (lo-hi^3/6)*Real.cos y :=
        mul_le_mul_of_nonneg_left hB hApos.le
      _ ≤ Real.sin y*Real.cos y :=
        mul_le_mul_of_nonneg_right hA hcospos.le
  have hdouble : Real.sin (2*y) = 2*Real.sin y*Real.cos y := by
    rw [Real.sin_two_mul]
  have hangle : 2*y = Real.pi*(boundaryArcTurns : ℝ) := by
    dsimp [y]
    ring
  have hrat : (30821980189863 : ℝ)/10^14 <
      2*(lo-hi^3/6)*(1-hi^2/2) := by
    norm_num [lo, hi]
  calc
    (30821980189863 : ℝ)/10^14 <
        2*(lo-hi^3/6)*(1-hi^2/2) := hrat
    _ ≤ 2*(Real.sin y*Real.cos y) := by nlinarith [hprod]
    _ = Real.sin (2*y) := by simpa [mul_assoc] using hdouble.symm
    _ = Real.sin (Real.pi*(boundaryArcTurns : ℝ)) := by rw [hangle]

theorem radius_lt_sin_boundary_arc :
    radius < Real.sin (Real.pi*(boundaryArcTurns : ℝ)) := by
  have hrad := exactRoot.radius_lt_force_upper
  change exactRoot.radius < Real.sin (Real.pi*(boundaryArcTurns : ℝ))
  exact hrad.trans force_upper_lt_sin_boundary_arc

noncomputable abbrev boundaryPoint (u : ℝ) : Point :=
  Geometry.UnitDiskVoronoi.boundaryPoint (u := u)

theorem boundaryPoint_sqNorm (u : ℝ) : sqNorm (boundaryPoint u) = 1 := by
  exact Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm
     (u := u)

theorem boundaryPoint_period_one (u : ℝ) :
    boundaryPoint (u+1) = boundaryPoint u := by
  exact Geometry.UnitDiskVoronoi.boundaryPoint_period_one
     (u := u)

theorem boundaryPoint_chord_sq (u v : ℝ) :
    sqDist (boundaryPoint u) (boundaryPoint v) =
      4*(Real.sin (Real.pi*(u-v)))^2 := by
  exact Geometry.UnitDiskVoronoi.boundaryPoint_chord_sq
     (u := u) (v := v)

theorem boundaryPoint_dot (u v : ℝ) :
    dot (boundaryPoint u) (boundaryPoint v) =
      Real.cos (2*Real.pi*(u-v)) := by
  exact Geometry.UnitDiskVoronoi.boundaryPoint_dot
     (u := u) (v := v)

/-- A boundary point between two endpoints on a short circular arc lies in
their exact chord cap. -/
theorem boundaryPoint_short_arc_cap {u v w : ℝ}
    (huw : u ≤ w) (hwv : w ≤ v) (hspan : v-u ≤ 1/2) :
    CircularCap (boundaryPoint u) (boundaryPoint v) (boundaryPoint w) := by
  exact Geometry.UnitDiskVoronoi.boundaryPoint_short_arc_cap
     (u := u) (v := v) (w := w) (huw := huw) (hwv := hwv) (hspan := hspan)

theorem sqDist_le_four_of_common_center {p q c : Point} {r : ℝ}
    (hp : sqDist p c ≤ r^2) (hq : sqDist q c ≤ r^2) :
    sqDist p q ≤ 4*r^2 := by
  have hnonneg := sqNorm_nonneg (vadd (vsub p c) (vsub q c))
  unfold sqNorm vadd vsub at hnonneg
  unfold sqDist at hp hq ⊢
  nlinarith

/-- Two unit-circle points in one cell of a strict counterexample have
circular separation below the fixed rational turn cap. -/
theorem boundary_voronoi_cell_turn_diameter_lt
    {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) (i : Fin n)
    (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (huCell : VoronoiCell centers i (boundaryPoint u))
    (hvCell : VoronoiCell centers i (boundaryPoint v)) :
    min |u-v| (1-|u-v|) < (boundaryArcTurns : ℝ) := by
  let d : ℝ := |u-v|
  let τ : ℝ := min d (1-d)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    rw [abs_le]
    constructor <;> linarith
  have ht0 : 0 ≤ τ := by
    by_cases hhalf : d ≤ 1-d
    · have hmin : τ = d := by
        dsimp [τ]
        exact min_eq_left hhalf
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
      (Real.sin (Real.pi*(u-v)))^2 = (Real.sin (Real.pi*d))^2 := by
    by_cases h : 0 ≤ u-v
    · have hd : d = u-v := by simp [d, abs_of_nonneg h]
      rw [hd]
    · have hd : d = -(u-v) := by
        simp [d, abs_of_neg (lt_of_not_ge h)]
      rw [hd, mul_neg, Real.sin_neg]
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
  have hchord := sqDist_le_four_of_common_center huDist hvDist
  have hchordEq := boundaryPoint_chord_sq u v
  have hchordTau : sqDist (boundaryPoint u) (boundaryPoint v) =
      4*(Real.sin (Real.pi*τ))^2 := by
    rw [hchordEq, hsinAbs, hsinTau]
  have hsinSq : (Real.sin (Real.pi*τ))^2 ≤ r^2 := by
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
  have hsinLe : Real.sin (Real.pi*τ) ≤ r := by
    nlinarith [hsinSq, hcover.1]
  by_contra hnot
  have hcap : (boundaryArcTurns : ℝ) ≤ τ := by
    simpa [τ, d] using (le_of_not_gt hnot)
  have hA0 : 0 ≤ (boundaryArcTurns : ℝ) := by
    norm_num [boundaryArcTurns]
  have hAh : (boundaryArcTurns : ℝ) ≤ 1/2 := by
    norm_num [boundaryArcTurns]
  have hmemA : Real.pi*(boundaryArcTurns : ℝ) ∈
      Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi*(boundaryArcTurns : ℝ) :=
        mul_nonneg (le_of_lt Real.pi_pos) hA0
      linarith [Real.pi_pos]
    · calc
        Real.pi*(boundaryArcTurns : ℝ) ≤ Real.pi*(1/2) :=
          mul_le_mul_of_nonneg_left hAh (le_of_lt Real.pi_pos)
        _ = Real.pi/2 := by ring
  have hmemτ : Real.pi*τ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi*τ := mul_nonneg (le_of_lt Real.pi_pos) ht0
      linarith [Real.pi_pos]
    · calc
        Real.pi*τ ≤ Real.pi*(1/2) :=
          mul_le_mul_of_nonneg_left ht1 (le_of_lt Real.pi_pos)
        _ = Real.pi/2 := by ring
  have hangle : Real.pi*(boundaryArcTurns : ℝ) ≤ Real.pi*τ :=
    mul_le_mul_of_nonneg_left hcap (le_of_lt Real.pi_pos)
  have hsinMono := Real.monotoneOn_sin hmemA hmemτ hangle
  have hrSin := hr.trans radius_lt_sin_boundary_arc
  linarith

theorem small_cover_reduces_with_boundary_bound
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧
      (∀ i, inUnitDisk (d i)) ∧ Function.Injective d ∧
      (unitBoundaryCells d).card ≤ 15 ∧
      (∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
        VoronoiCell d i a → VoronoiCell d i b →
        ∀ x, CircularCap a b x → VoronoiCell d i x) := by
  have hhalf : 2*r < 1 := by
    have hrhalf := radius_twice_lt_one
    nlinarith
  have hsmall : r^2 < 1 := by nlinarith [hcover.1]
  obtain ⟨m, hm, hmn, d, hd, hprivate, hunit,
      hnoReturn⟩ := normalize_cover_with_caps hcover hsmall
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hboundary := unitBoundaryCells_card_lt d hd hhalf
  have hinjective := private_centers_injective hprivate
  have hboundary16 : (unitBoundaryCells d).card ≤ 15 := by omega
  exact ⟨m, hm, hmn, d, hd, hprivate, hunit, hinjective,
    hboundary16, hnoReturn⟩

theorem strict_cover_perturbation_slack
    {n : ℕ} {old : Fin n → Point} {r : ℝ}
    (hcover : covers n old r) (hprivate : PrivateWitnesses old r)
    (hradius : r < radius) :
    ∃ δ ρ, 0 < δ ∧ r < ρ ∧ ρ < radius ∧
      ∀ new : Fin n → Point,
        (∀ i, length (vsub (old i) (new i)) ≤ δ) →
        (∀ i, inUnitDisk (new i)) →
        covers n new ρ ∧ PrivateWitnesses new ρ ∧ Function.Injective new ∧
          (∀ i, inUnitDisk (new i)) :=
  Geometry.Basic.strict_cover_perturbation_slack hcover hprivate hradius





theorem force_upper_of_below_radius {ρ : ℝ} (hρ : ρ < radius) :
    ρ ≤ (Input.forceUpper : ℝ) := by
  have hr := exactRoot.radius_lt_force_upper
  have hforce : radius < (Input.forceUpper : ℝ) := by
    simpa [radius, Input.forceUpper] using hr
  exact le_of_lt (hρ.trans hforce)

end DiskCovering.N16.Lower.Classification
