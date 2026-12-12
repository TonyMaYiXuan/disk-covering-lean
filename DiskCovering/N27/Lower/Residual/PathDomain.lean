module

public import DiskCovering.N27.Lower.Residual.PhysicalNetwork
meta import DiskCovering.N27.Lower.Residual.PhysicalNetwork
public import DiskCovering.N27.Lower.Classification.Bundle00
meta import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.Exact.Bundle00
meta import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.Radial.BoundaryArcCapacity
meta import DiskCovering.Geometry.Radial.BoundaryArcCapacity
public import DiskCovering.Geometry.Basic.CoverStability
meta import DiskCovering.Geometry.Basic.CoverStability
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
meta import DiskCovering.Geometry.FiniteComplex.FiniteRodArc

@[expose] public section


/-!
# Actual rod paths and the continuous phase domain

The constants in this file are the literal turn constants of
the offline certificate generator.  Every path is checked against
required arms of ONE source and is interpreted by ONE physical placement.
Full-scope zero-price arms and positive-scope omitted arms are distinguished.

This provides the analytic part of the base-domain construction: actual
path lengths, sharp short-side angle inequalities, and a common angular
cap for all anchors reached from a single physical node.  It does not
assert that a generated list of rows has been supplied with all its path
witnesses. The generic cyclic transport to the selected complementary
gap is proved below; each actual source still needs its finite subset,
paths, and ordering instance. In particular, the `clique_faces` augmentation in the original generator also
needs the actual empty-three-cycle theorem; arbitrary rod realizations do
not supply that theorem.
-/
namespace DiskCovering.N27.Lower.Residual.PathDomain
open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius)
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq vsub)

open scoped BigOperators
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance

def scale : ℚ := 1000000000000

/-- `pairCap j` is the turn cap for an actual path of j+1 rods. -/
def pairCap (j : Fin 8) : ℚ :=
  (![36814276552, 74132866501, 112525896954, 152721284398,
     195772448078, 243440781218, 299333548600, 374421372547] j : ℚ) / scale

def gapCap : ℚ := 74132866501 / scale

def ballCap (j : Fin 4) : ℚ := pairCap ⟨2*j.val+1, by omega⟩

def halfPathRadius (j : Fin 8) : ℚ := ((j.val+1 : ℕ) : ℚ)*upperRadiusQ/2

def piLo : ℚ := 314159265358979323846 / 100000000000000000000

theorem actual_scalar_check :
    (∀ j : Fin 8, 0 < pairCap j ∧ pairCap j < 1/2 ∧
      0 < halfPathRadius j ∧ halfPathRadius j < 1 ∧
      DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (piLo*pairCap j) (halfPathRadius j) 1 = true) ∧
    pairCap 1 = gapCap := by native_decide

theorem piLo_pos : (0 : ℝ) < piLo := by norm_num [piLo]

theorem piLo_le_pi : (piLo : ℝ) ≤ Real.pi := by
  have h := Real.pi_gt_d20
  norm_num [piLo] at h ⊢
  linarith

/-- All eight inverse-sine caps are proved by exact sine checks and
monotonicity, without trusting an externally evaluated inverse function. -/
theorem arcsin_halfPathRadius_le (j : Fin 8) :
    Real.arcsin (halfPathRadius j : ℝ) ≤ Real.pi*(pairCap j : ℝ) := by
  have hc0 : (0 : ℝ) < pairCap j := by exact_mod_cast (actual_scalar_check.1 j).1
  have hc1 : (pairCap j : ℝ) < 1/2 := by
    have hq : pairCap j * 2 < 1 := by linarith [(actual_scalar_check.1 j).2.1]
    have hr : (pairCap j : ℝ) * 2 < 1 := by exact_mod_cast hq
    linarith
  have hr0 : (0 : ℝ) < halfPathRadius j := by exact_mod_cast (actual_scalar_check.1 j).2.2.1
  have hr1 : (halfPathRadius j : ℝ) < 1 := by exact_mod_cast (actual_scalar_check.1 j).2.2.2.1
  have hs := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _
    (actual_scalar_check.1 j).2.2.2.2).1
  have hleft : (piLo : ℝ)*(pairCap j : ℝ) ∈
      Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    have hnonneg := mul_nonneg piLo_pos.le hc0.le
    have hle := mul_le_mul_of_nonneg_right piLo_le_pi hc0.le
    have hright := mul_lt_mul_of_pos_left hc1 Real.pi_pos
    constructor <;> linarith [Real.pi_pos]
  have hright : Real.pi*(pairCap j : ℝ) ∈
      Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    have hnonneg := mul_nonneg Real.pi_pos.le hc0.le
    have hle := mul_lt_mul_of_pos_left hc1 Real.pi_pos
    constructor <;> linarith [Real.pi_pos]
  have hsin := Real.monotoneOn_sin hleft hright
    (mul_le_mul_of_nonneg_right piLo_le_pi hc0.le)
  apply (Real.arcsin_le_iff_le_sin
    (show (halfPathRadius j : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by
      exact ⟨by linarith, hr1.le⟩) hright).2
  have hsin_lower : (halfPathRadius j : ℝ) ≤ Real.sin ((piLo : ℝ)*(pairCap j : ℝ)) := by
    simpa only [Rat.cast_mul] using hs
  exact hsin_lower.trans hsin

theorem arcsin_upperRadius_le_gap :
    Real.arcsin upperRadius ≤ Real.pi*(gapCap : ℝ) := by
  have h := arcsin_halfPathRadius_le 1
  simpa [halfPathRadius, actual_scalar_check.2, upperRadius, upperRadiusQ] using h

theorem arcsin_ballRadius_le (j : Fin 4) :
    Real.arcsin ((j.val+1 : ℕ)*upperRadius) ≤ Real.pi*(ballCap j : ℝ) := by
  have h := arcsin_halfPathRadius_le ⟨2*j.val+1, by omega⟩
  have hid : (halfPathRadius ⟨2*j.val+1, by omega⟩ : ℝ) =
      (j.val+1 : ℕ)*upperRadius := by
    simp only [halfPathRadius, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
    norm_num [upperRadius, upperRadiusQ]
    ring
  rw [hid] at h
  exact h

/-- The sharper GAP used by the actual phase library follows from the
responsibility arc of the same actual owner, without a regular-polygon
assumption. -/
theorem actual_responsibility_turn_cap {R : ℝ}
    (C : DiskCovering.N27.Lower.Classification.ActualCompetitor R) (i : Fin C.ownerCycle.count) :
    C.responsibilityAngle i / (2*Real.pi) ≤ (gapCap : ℝ) := by
  have ha := (Real.arcsin_le_arcsin C.below_upper.le).trans
    arcsin_upperRadius_le_gap
  apply (div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).2
  nlinarith [C.responsibilityAngle_le i]

abbrev Vertex := Hub ⊕ ℕ

/-- A finite path has actual source arm IDs, not merely a claimed length.
Orientation may change along the path; no physical node is reselected. -/
structure Path (d : Data) where
  steps : ℕ
  node : Fin (steps+1) → Vertex
  arm : Fin steps → d.Rod
  reversed : Fin steps → Bool

namespace Path

def start {d : Data} (p : Path d) : Vertex := p.node 0
def finish {d : Data} (p : Path d) : Vertex := p.node (Fin.last p.steps)

def directedArm {d : Data} (p : Path d) (i : Fin p.steps) : Vertex × Vertex :=
  if p.reversed i then (d.geometry.endpoints (p.arm i)).swap
  else d.geometry.endpoints (p.arm i)

def check {d : Data} (p : Path d) : Bool :=
  decide (∀ i, d.Required (p.arm i) ∧
    p.directedArm i = (p.node i.castSucc, p.node i.succ))

theorem squared_step {d : Data} (p : Path d) (hp : p.check = true)
    {n : ℕ} (placement : Placement n) (C : Fin n → Point) (s : ℝ)
    (hrods : placement.Premises d C s) (i : Fin p.steps) :
    sqDist (placement.position C (p.node i.castSucc))
      (placement.position C (p.node i.succ)) ≤ s^2 := by
  have hh : ∀ i, d.Required (p.arm i) ∧
      p.directedArm i = (p.node i.castSucc, p.node i.succ) := by
    simpa only [check, decide_eq_true_eq] using hp
  have he := hrods (p.arm i) (hh i).1
  have hx := congrArg Prod.fst (hh i).2
  have hy := congrArg Prod.snd (hh i).2
  cases hrev : p.reversed i <;>
    simp only [directedArm, hrev, Bool.false_eq_true, ite_false, ite_true,
      Prod.fst_swap, Prod.snd_swap, ] at hx hy
  · simpa only [← hx, ← hy] using he
  · rw [← hx, ← hy]
    convert he using 1 ; unfold sqDist ; ring

/-- A checked path through the same physical nodes has the expected
Euclidean length bound. In particular a BFS distance can only be consumed
after its actual path has been checked. -/
theorem distance_le {d : Data} (p : Path d) (hp : p.check = true)
    {n : ℕ} (placement : Placement n) (C : Fin n → Point) (s : ℝ)
    (hs : 0 ≤ s) (hrods : placement.Premises d C s) :
    length (vsub (placement.position C p.start)
      (placement.position C p.finish)) ≤ (p.steps : ℝ)*s := by
  apply DiskCovering.Geometry.FiniteComplex.FiniteRodArc.fin_rodPath_distance (fun i => placement.position C (p.node i)) s
  intro i
  exact length_le_of_sq_le hs (p.squared_step hp placement C s hrods i)

theorem sq_distance_le {d : Data} (p : Path d) (hp : p.check = true)
    {n : ℕ} (placement : Placement n) (C : Fin n → Point) (s : ℝ)
    (hs : 0 ≤ s) (hrods : placement.Premises d C s) :
    sqDist (placement.position C p.start) (placement.position C p.finish) ≤
      ((p.steps : ℝ)*s)^2 := by
  have h := p.distance_le hp placement C s hs hrods
  have hnonneg := length_nonneg (vsub (placement.position C p.start)
    (placement.position C p.finish))
  have hid := length_sq (vsub (placement.position C p.start)
    (placement.position C p.finish))
  change _ = sqDist _ _ at hid
  have hscale : 0 ≤ (p.steps : ℝ)*s := mul_nonneg (Nat.cast_nonneg _) hs
  have hproduct := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hscale hnonneg)
  nlinarith [hproduct]

end Path

private noncomputable def midpoint (a b : Point) : Point := ((a.1+b.1)/2, (a.2+b.2)/2)

private theorem midpoint_distances (a b : Point) :
    sqDist (midpoint a b) a = sqDist a b/4 ∧
    sqDist (midpoint a b) b = sqDist a b/4 := by
  constructor <;> unfold sqDist midpoint <;> ring

/-- A unit-circle pair joined by at most j+1 rods chooses the short side
whenever its already known oriented span is below the complementary cap.
The strict branch test is exactly the one used by `short_paths.constraints`.
No inverse sine is evaluated outside the real unit interval. -/
theorem pair_span_le {lo hi : ℝ} (j : Fin 8)
    (hord : lo ≤ hi)
    (hshort : hi-lo < 2*Real.pi*(1-(pairCap j : ℝ)))
    (hrod : sqDist (unitPoint lo) (unitPoint hi) ≤
      (((j.val+1 : ℕ) : ℝ)*upperRadius)^2) :
    hi-lo ≤ 2*Real.pi*(pairCap j : ℝ) := by
  let a : ℝ := halfPathRadius j
  have ha0 : 0 < a := by
    dsimp only [a]
    exact_mod_cast (actual_scalar_check.1 j).2.2.1
  have ha1 : a < 1 := by
    dsimp only [a]
    exact_mod_cast (actual_scalar_check.1 j).2.2.2.1
  have hid : (((j.val+1 : ℕ) : ℝ)*upperRadius) = 2*a := by
    dsimp [a, halfPathRadius, upperRadius]
    push_cast
    ring
  have hm := midpoint_distances (unitPoint lo) (unitPoint hi)
  have hlo : sqDist (midpoint (unitPoint lo) (unitPoint hi)) (unitPoint lo) ≤
      4*(a/2)^2 := by
    rw [hm.1]
    rw [hid] at hrod
    nlinarith
  have hhi : sqDist (midpoint (unitPoint lo) (unitPoint hi)) (unitPoint hi) ≤
      4*(a/2)^2 := by
    rw [hm.2]
    rw [hid] at hrod
    nlinarith
  have hasin : Real.arcsin a ≤ Real.pi*(pairCap j : ℝ) := arcsin_halfPathRadius_le j
  have hcomp : hi-lo < 2*Real.pi-2*Real.arcsin (2*(a/2)) := by
    rw [show 2*(a/2) = a by ring]
    nlinarith
  have h := DiskCovering.Geometry.Radial.BoundaryArcCapacity.span_le_cap_of_lt_complement
    (show 0 ≤ a/2 by linarith) (show a/2 < 1/2 by linarith)
    hord hcomp hlo hhi
  rw [show 2*(a/2) = a by ring] at h
  nlinarith

def wrap {B : ℕ} (a b : Fin B) : ℚ := if b.val < a.val then 1 else 0

def forwardSpan {B : ℕ} (turn : Fin B → ℝ) (a b : Fin B) : ℝ :=
  turn b-turn a+(wrap a b : ℝ)

def pairRow {B : ℕ} (a b : Fin B) (j : Fin 8) : DiskCovering.N27.Lower.Exact.PhaseDifference.Difference B :=
  ⟨a, b, pairCap j-wrap a b⟩

private theorem unitPoint_turn_wrap {B : ℕ} (turn : Fin B → ℝ) (a b : Fin B) :
    unitPoint (2*Real.pi*(turn b+(wrap a b : ℝ))) = unitPoint (2*Real.pi*turn b) := by
  by_cases h : b.val < a.val
  · simp only [wrap, ite_eq_left h, Rat.cast_one]
    rw [show 2*Real.pi*(turn b+1) = 2*Real.pi*turn b+2*Real.pi by ring]
    exact unitPoint_add_two_pi _
  · simp [wrap, h]

/-- Actual checked path → the literal signed turn-difference row.
`hspan` is the sum of the actual successive owner gaps, not an independent
copy of the angular variables. -/
theorem pairRow_of_actual_path {d : Data} (path : Path d) (hp : path.check = true)
    {n B : ℕ} (placement : Placement n) (C : Fin n → Point) (s : ℝ)
    (hs : 0 ≤ s) (hsU : s ≤ upperRadius) (hrods : placement.Premises d C s)
    (turn : Fin B → ℝ) (a b : Fin B) (j : Fin 8)
    (hsteps : path.steps ≤ j.val+1)
    (hstart : placement.position C path.start = unitPoint (2*Real.pi*turn a))
    (hfinish : placement.position C path.finish = unitPoint (2*Real.pi*turn b))
    (hspan0 : 0 ≤ forwardSpan turn a b) (gapSteps : ℕ)
    (hspan : forwardSpan turn a b ≤ (gapSteps : ℝ)*(gapCap : ℝ))
    (hbranch : (gapSteps : ℚ)*gapCap < 1-pairCap j) :
    (pairRow a b j).Holds turn := by
  have hlen := path.distance_le hp placement C s hs hrods
  have hstepsR : (path.steps : ℝ) ≤ (j.val+1 : ℕ) := by exact_mod_cast hsteps
  have hrad : (path.steps : ℝ)*s ≤ ((j.val+1 : ℕ) : ℝ)*upperRadius :=
    (mul_le_mul_of_nonneg_left hsU (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hstepsR upperRadius_pos.le)
  rw [hstart, hfinish] at hlen
  have hsq := length_sq (vsub (unitPoint (2*Real.pi*turn a))
    (unitPoint (2*Real.pi*turn b)))
  change _ = sqDist _ _ at hsq
  have hn := length_nonneg (vsub (unitPoint (2*Real.pi*turn a))
    (unitPoint (2*Real.pi*turn b)))
  have hdist : sqDist (unitPoint (2*Real.pi*turn a))
      (unitPoint (2*Real.pi*(turn b+(wrap a b : ℝ)))) ≤
      (((j.val+1 : ℕ) : ℝ)*upperRadius)^2 := by
    rw [unitPoint_turn_wrap]
    have hscale : 0 ≤ ((j.val+1 : ℕ) : ℝ)*upperRadius :=
      mul_nonneg (Nat.cast_nonneg _) upperRadius_pos.le
    have hproduct := mul_nonneg (sub_nonneg.mpr (hlen.trans hrad)) (add_nonneg hscale hn)
    nlinarith [hproduct]
  have hbranchR : (gapSteps : ℝ)*(gapCap : ℝ) < 1-(pairCap j : ℝ) := by
    exact_mod_cast hbranch
  have hspanlt := hspan.trans_lt hbranchR
  have hscale := mul_lt_mul_of_pos_left hspanlt
    (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  have hlift : 2*Real.pi*(turn b+(wrap a b : ℝ))-2*Real.pi*turn a =
      2*Real.pi*forwardSpan turn a b := by unfold forwardSpan; ring
  have h := pair_span_le j (by rw [← sub_nonneg, hlift]; positivity)
    (by rw [hlift]; exact hscale) hdist
  rw [hlift] at h
  have hturn : forwardSpan turn a b ≤ (pairCap j : ℝ) :=
    le_of_mul_le_mul_left h (mul_pos (by norm_num) Real.pi_pos)
  dsimp [pairRow, DiskCovering.N27.Lower.Exact.PhaseDifference.Difference.Holds]
  push_cast
  dsimp [forwardSpan] at hturn
  linarith

private theorem unitPoint_eq_of_polar_eq {p : Point} {u v : ℝ}
    (hp : 0 < length p)
    (hu : p = polarPoint (length p) u) (hv : p = polarPoint (length p) v) :
    unitPoint u = unitPoint v := by
  have h := hu.symm.trans hv
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change length p*Real.cos u = length p*Real.cos v at hx
  change length p*Real.sin u = length p*Real.sin v at hy
  have hc := mul_left_cancel₀ (ne_of_gt hp) hx
  have hs := mul_left_cancel₀ (ne_of_gt hp) hy
  exact Prod.ext (by simpa [unitPoint, polarPoint] using hc)
    (by simpa [unitPoint, polarPoint] using hs)

private theorem unitPoint_translate {a b : ℝ} (hab : unitPoint a = unitPoint b) (t : ℝ) :
    unitPoint (a+t) = unitPoint (b+t) := by
  have hc := congrArg Prod.fst hab
  have hs := congrArg Prod.snd hab
  simp only [unitPoint, polarPoint, one_mul] at hc hs
  apply Prod.ext <;> simp [unitPoint, polarPoint, Real.cos_add, Real.sin_add, hc, hs]

/-- A common physical ball of radius R<1 gives ONE common cap for all
its unit-circle anchors.  Each returned lift is tied by exact point
equality to its original anchor. Pairwise distance bounds alone would not
justify this statement. -/
theorem common_ball_cap {ι : Type*} (base : ι) (angle : ι → ℝ) (p : Point)
    (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hdist : ∀ i, sqDist p (unitPoint (angle i)) ≤ R^2) :
    ∃ phi : ℝ, ∃ lifted : ι → ℝ, ∀ i,
      unitPoint (lifted i) = unitPoint (angle i) ∧
      phi-Real.arcsin R ≤ lifted i ∧ lifted i ≤ phi+Real.arcsin R := by
  let phi := angleLift p (angle base)
  have hclose (i : ι) : sqDist p (unitPoint (angle i)) ≤ 4*(R/2)^2 := by
    nlinarith [hdist i]
  have hproj (i : ι) : 0 < dot (unitPoint (angle i)) p :=
    projection_pos_of_close (by linarith : 0 ≤ R/2) (by linarith : R/2 < 1/2) (hclose i)
  have hlen := length_pos_of_projection (hproj base)
  have hrep (i : ι) : p = polarPoint (length p) (angleLift p (angle i)) :=
    angleLift_represents (hproj i)
  let lifted : ι → ℝ := fun i => phi+(angle i-angleLift p (angle i))
  refine ⟨phi, lifted, ?_⟩
  intro i
  have heq := unitPoint_eq_of_polar_eq hlen (hrep base) (hrep i)
  have hcap := angleLift_cap (by linarith : 0 ≤ R/2) (by linarith : R/2 < 1/2) (hclose i)
  rw [show 2*(R/2) = R by ring] at hcap
  have hboth := abs_le.mp hcap
  refine ⟨?_, ?_, ?_⟩
  · have ht := unitPoint_translate heq (angle i-angleLift p (angle i))
    have hid : angleLift p (angle i)+(angle i-angleLift p (angle i)) = angle i := by ring
    simpa only [lifted, phi, hid] using ht
  · dsimp [lifted]
    linarith
  · dsimp [lifted]
    linarith

/-- Actual short paths from a single shared node imply the common-ball
cap with the literal BALL[m] bound. The proof retains the same node,
placement, and source-arm identities for all paths. -/
theorem common_path_cap {d : Data} {n : ℕ} {ι : Type*}
    (base : ι) (paths : ι → Path d) (checks : ∀ i, (paths i).check = true)
    (placement : Placement n) (C : Fin n → Point) (s : ℝ)
    (hs : 0 ≤ s) (hsU : s ≤ upperRadius) (hrods : placement.Premises d C s)
    (node : Vertex) (angle : ι → ℝ) (j : Fin 4)
    (hstart : ∀ i, (paths i).start = node)
    (hfinish : ∀ i, placement.position C (paths i).finish = unitPoint (angle i))
    (hsteps : ∀ i, (paths i).steps ≤ j.val+1) :
    ∃ phi : ℝ, ∃ lifted : ι → ℝ, ∀ i,
      unitPoint (lifted i) = unitPoint (angle i) ∧
      phi-Real.pi*(ballCap j : ℝ) ≤ lifted i ∧
        lifted i ≤ phi+Real.pi*(ballCap j : ℝ) := by
  let R : ℝ := (j.val+1 : ℕ)*upperRadius
  have hR0 : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) upperRadius_pos.le
  have hR1 : R < 1 := by
    have hj : ((j.val+1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : j.val+1 ≤ 4)
    have hu : (4 : ℝ)*upperRadius < 1 := by norm_num [upperRadius, upperRadiusQ]
    exact (mul_le_mul_of_nonneg_right hj upperRadius_pos.le).trans_lt hu
  have hd (i : ι) : sqDist (placement.position C node) (unitPoint (angle i)) ≤ R^2 := by
    have hl := (paths i).distance_le (checks i) placement C s hs hrods
    rw [hstart i, hfinish i] at hl
    have hstepsR : ((paths i).steps : ℝ) ≤ ((j.val+1 : ℕ) : ℝ) := by
      exact_mod_cast hsteps i
    have hrad : ((paths i).steps : ℝ)*s ≤ R :=
      (mul_le_mul_of_nonneg_left hsU (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hstepsR upperRadius_pos.le)
    have hid := length_sq (vsub (placement.position C node) (unitPoint (angle i)))
    change _ = sqDist _ _ at hid
    have hn := length_nonneg (vsub (placement.position C node) (unitPoint (angle i)))
    have hproduct := mul_nonneg (sub_nonneg.mpr (hl.trans hrad)) (add_nonneg hR0 hn)
    nlinarith [hproduct]
  obtain ⟨phi, lifted, h⟩ := common_ball_cap base angle (placement.position C node) R hR0 hR1 hd
  have hc : Real.arcsin R ≤ Real.pi*(ballCap j : ℝ) := arcsin_ballRadius_le j
  refine ⟨phi, lifted, fun i => ⟨(h i).1, ?_, ?_⟩⟩ <;> linarith [(h i).2.1, (h i).2.2]

/-- Finite cyclic transport of a single physical cap. Each circular gap
differs from the corresponding difference of cap lifts by an integer.
Every nonselected gap is too short to contain the complementary arc, so
its integer is zero. Telescoping forces the selected integer to be one.

This proves precisely the complementary-gap branch of the common-ball
algorithm, including the cap endpoints. It is not the false claim that
pairwise small circular distances always give a common cap. -/
theorem cap_complement_bound {k : ℕ}
    (next : Fin k → Fin k) (hnext : Function.Bijective next)
    (turn lifted gap : Fin k → ℝ) (integerWrap : Fin k → ℤ)
    (phi cap : ℝ) (_hcap0 : 0 ≤ cap) (hcap1 : cap < 1)
    (hpoints : ∀ i, unitPoint (lifted i) = unitPoint (2*Real.pi*turn i))
    (hcap : ∀ i, phi-Real.pi*cap ≤ lifted i ∧ lifted i ≤ phi+Real.pi*cap)
    (hgap : ∀ i, gap i = turn (next i)-turn i+(integerWrap i : ℝ))
    (hgap0 : ∀ i, 0 ≤ gap i) (hsum : ∑ i, gap i = 1)
    (selected : Fin k) (hother : ∀ i, i ≠ selected → gap i < 1-cap) :
    1-gap selected ≤ cap := by
  classical
  let t : Fin k → ℝ := fun i => lifted i/(2*Real.pi)
  have hpi : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hperiod (i : Fin k) : ∃ z : ℤ, t i-turn i = (z : ℝ) := by
    apply DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity.boundaryPoint_eq_implies_int_turn
    have hid : 2*Real.pi*t i = lifted i := by
      dsimp [t]
      field_simp [ne_of_gt hpi]
    simpa only [DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint, unitPoint, polarPoint, one_mul, hid]
      using hpoints i
  choose offset hoff using hperiod
  have hdiff (i : Fin k) : -cap ≤ t (next i)-t i ∧ t (next i)-t i ≤ cap := by
    have hid : t (next i)-t i = (lifted (next i)-lifted i)/(2*Real.pi) := by
      dsimp [t]
      rw [sub_div]
    rw [hid]
    constructor
    · apply (le_div_iff₀ hpi).2
      nlinarith [(hcap (next i)).1, (hcap i).2]
    · apply (div_le_iff₀ hpi).2
      nlinarith [(hcap (next i)).2, (hcap i).1]
  let winding : Fin k → ℤ := fun i => integerWrap i-offset (next i)+offset i
  have hwinding (i : Fin k) : gap i-(t (next i)-t i) = (winding i : ℝ) := by
    dsimp [winding]
    push_cast
    rw [hgap i]
    linarith [hoff i, hoff (next i)]
  have hzero (i : Fin k) (hi : i ≠ selected) : gap i-(t (next i)-t i) = 0 := by
    have hlow : (-1 : ℝ) < (winding i : ℝ) := by
      rw [← hwinding]
      linarith [(hdiff i).2, hgap0 i]
    have hhigh : (winding i : ℝ) < 1 := by
      rw [← hwinding]
      linarith [(hdiff i).1, hother i hi]
    have hlowZ : (-1 : ℤ) < winding i := by exact_mod_cast hlow
    have hhighZ : winding i < 1 := by exact_mod_cast hhigh
    have hz : winding i = 0 := by omega
    rw [hwinding, hz, Int.cast_zero]
  have hdiffsum : (∑ i : Fin k, (t (next i)-t i)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hperm := Equiv.sum_comp (Equiv.ofBijective next hnext) t
    change (∑ i : Fin k, t (next i)) = ∑ i : Fin k, t i at hperm
    rw [hperm, sub_self]
  have hwindsum : (∑ i : Fin k, (gap i-(t (next i)-t i))) = 1 := by
    rw [Finset.sum_sub_distrib, hsum, hdiffsum, sub_zero]
  have hsingle : (∑ i : Fin k, (gap i-(t (next i)-t i))) =
      gap selected-(t (next selected)-t selected) := by
    apply Finset.sum_eq_single selected
    · intro i _ hi
      exact hzero i hi
    · simp
  rw [hsingle] at hwindsum
  linarith [(hdiff selected).1]

theorem forwardSpan_reverse {B : ℕ} (turn : Fin B → ℝ) (a b : Fin B) (hab : a ≠ b) :
    forwardSpan turn b a = 1-forwardSpan turn a b := by
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hab' with h | h
  · simp only [forwardSpan, wrap, ite_eq_left h, ite_eq_right (not_lt.mpr h.le),
      Rat.cast_one, Rat.cast_zero]
    ring
  · simp only [forwardSpan, wrap, ite_eq_left h, ite_eq_right (not_lt.mpr h.le),
      Rat.cast_one, Rat.cast_zero]
    ring

/-- Source row for the arc complementary to the selected large gap. -/
def ballRow {B : ℕ} (a b : Fin B) (j : Fin 4) : DiskCovering.N27.Lower.Exact.PhaseDifference.Difference B :=
  ⟨b, a, ballCap j-wrap b a⟩

/-- The complete analytic common-ball row. The selected-anchor cycle is
one finite subset of the actual owner order, and its gaps use the same
turn vector as the physical anchors. The finite branch check is the
literal condition `(gapSteps i)*GAP+BALL < 1` for every other gap. -/
theorem ballRow_of_actual_paths {d : Data} {n B k : ℕ}
    (paths : Fin k → Path d) (checks : ∀ i, (paths i).check = true)
    (placement : Placement n) (C : Fin n → Point) (s : ℝ)
    (hs : 0 ≤ s) (hsU : s ≤ upperRadius) (hrods : placement.Premises d C s)
    (node : Vertex) (turn : Fin B → ℝ) (index : Fin k → Fin B)
    (next : Fin k → Fin k) (hnext : Function.Bijective next)
    (j : Fin 4) (selected : Fin k)
    (hdistinct : index selected ≠ index (next selected))
    (hstart : ∀ i, (paths i).start = node)
    (hfinish : ∀ i, placement.position C (paths i).finish =
      unitPoint (2*Real.pi*turn (index i)))
    (hsteps : ∀ i, (paths i).steps ≤ j.val+1)
    (hgap0 : ∀ i, 0 ≤ forwardSpan turn (index i) (index (next i)))
    (hsum : ∑ i, forwardSpan turn (index i) (index (next i)) = 1)
    (gapSteps : Fin k → ℕ)
    (hgap : ∀ i, forwardSpan turn (index i) (index (next i)) ≤
      (gapSteps i : ℝ)*(gapCap : ℝ))
    (hbranch : ∀ i, i ≠ selected → (gapSteps i : ℚ)*gapCap+ballCap j < 1) :
    (ballRow (index selected) (index (next selected)) j).Holds turn := by
  obtain ⟨phi, lifted, hcap⟩ := common_path_cap selected paths checks placement C s hs hsU hrods
    node (fun i => 2*Real.pi*turn (index i)) j hstart hfinish hsteps
  let integerWrap : Fin k → ℤ := fun i =>
    if (index (next i)).val < (index i).val then 1 else 0
  have hcap0 : (0 : ℝ) ≤ ballCap j := by
    exact_mod_cast (actual_scalar_check.1 ⟨2*j.val+1, by omega⟩).1.le
  have hcap1 : (ballCap j : ℝ) < 1 := by
    have h : (ballCap j : ℝ) < 1/2 := by
      have hq : ballCap j * 2 < 1 := by
        dsimp only [ballCap]
        linarith [(actual_scalar_check.1 ⟨2*j.val+1, by omega⟩).2.1]
      have hr : (ballCap j : ℝ) * 2 < 1 := by exact_mod_cast hq
      linarith
    linarith
  have hwrap (i : Fin k) : (wrap (index i) (index (next i)) : ℝ) = integerWrap i := by
    dsimp [wrap, integerWrap]
    split_ifs <;> norm_num
  have hb := cap_complement_bound next hnext (fun i => turn (index i)) lifted
    (fun i => forwardSpan turn (index i) (index (next i))) integerWrap phi (ballCap j)
    hcap0 hcap1 (fun i => (hcap i).1) (fun i => (hcap i).2)
    (fun i => by dsimp [forwardSpan]; rw [hwrap]) hgap0 hsum selected (by
      intro i hi
      have ht : (gapSteps i : ℝ)*(gapCap : ℝ)+(ballCap j : ℝ) < 1 := by
        exact_mod_cast hbranch i hi
      linarith [hgap i])
  rw [← forwardSpan_reverse turn (index selected) (index (next selected)) hdistinct] at hb
  dsimp [ballRow, DiskCovering.N27.Lower.Exact.PhaseDifference.Difference.Holds]
  push_cast
  dsimp [forwardSpan] at hb
  linarith









end DiskCovering.N27.Lower.Residual.PathDomain
