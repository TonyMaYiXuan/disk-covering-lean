module

public import DiskCovering.N19.Lower.Residual.SourceModel
public import DiskCovering.N19.Lower.Residual.EmptyHalf
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Geometry.Circle.FixedChordLune
public import DiskCovering.N19.Lower.Geometry.PolarSector

@[expose] public section

/-!
Actual interval semantics for the original half-model geometry records.
The angle is in FULL TURNS.  The signed sine is retained on both sides of
the half-turn seam.  The fixed-chord center is the real lower unit-circle
center, not a free point satisfying a numerical box.

All certificate fields are rational.  The proof below covers every real
(r,s,phi) in the source box for which the actual chord has length at most
two.  The source's `min 4` and `max 0` operations are justified by that
physical chord restriction and the nonnegativity of a true squared norm.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate
open DiskCovering.Geometry.Basic (dot sqNorm sqNorm_nonneg)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.Exact.Interval DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.Hexagon.SourceModel

structure TrigPoint where
  cosine : Bounds
  sine : Bounds
  deriving DecidableEq, Repr

def checkPoint (a : ℚ) (c : TrigPoint) : Bool :=
  DiskCovering.Exact.Interval.RationalTrig.checkCosTurn a c.cosine.lo c.cosine.hi &&
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn a c.sine.lo c.sine.hi

theorem point_sound {a : ℚ} {c : TrigPoint} (hc : checkPoint a c = true) :
    Contains c.cosine (Real.cos (2 * Real.pi * (a : ℝ))) ∧
      Contains c.sine (Real.sin (2 * Real.pi * (a : ℝ))) := by
  obtain ⟨hcos, hsin⟩ := Bool.and_eq_true_iff.mp hc
  exact ⟨DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos,
    DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin⟩

structure TrigRange where
  first : TrigPoint
  last : TrigPoint
  cosine : Bounds
  sine : Bounds
  deriving DecidableEq, Repr

def TrigFacts (lo hi : ℚ) (c : TrigRange) : Prop :=
  1 / 4 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 3 / 4 ∧
  checkPoint lo c.first = true ∧ checkPoint hi c.last = true ∧
  c.cosine.lo ≤ (if hi ≤ 1 / 2 then c.last.cosine.lo
    else if 1 / 2 ≤ lo then c.first.cosine.lo else -1) ∧
  c.first.cosine.hi ≤ c.cosine.hi ∧ c.last.cosine.hi ≤ c.cosine.hi ∧
  c.sine.lo ≤ c.last.sine.lo ∧ c.first.sine.hi ≤ c.sine.hi

instance (lo hi : ℚ) (c : TrigRange) : Decidable (TrigFacts lo hi c) := by
  unfold TrigFacts
  infer_instance

def checkTrig (lo hi : ℚ) (c : TrigRange) : Bool := decide (TrigFacts lo hi c)

private theorem cosine_left {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1 / 2) (hxy : x ≤ y) :
    Real.cos (2 * Real.pi * y) ≤ Real.cos (2 * Real.pi * x) := by
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · nlinarith [Real.pi_pos]
  · exact mul_le_mul_of_nonneg_left hxy (by positivity)

private theorem cosine_right {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    Real.cos (2 * Real.pi * x) ≤ Real.cos (2 * Real.pi * y) := by
  have h := cosine_left (x := 1 - y) (y := 1 - x) (by linarith) (by linarith) (by linarith)
  have he (t : ℝ) : 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t := by ring
  simpa only [he, Real.cos_two_pi_sub] using h

private theorem sine_middle {x y : ℝ} (hx : 1 / 4 ≤ x) (hy : y ≤ 3 / 4) (hxy : x ≤ y) :
    Real.sin (2 * Real.pi * y) ≤ Real.sin (2 * Real.pi * x) := by
  rw [← Real.cos_sub_pi_div_two, ← Real.cos_sub_pi_div_two]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

theorem trig_sound {lo hi : ℚ} {c : TrigRange} (hc : checkTrig lo hi c = true)
    {a : ℝ} (ha : (lo : ℝ) ≤ a ∧ a ≤ (hi : ℝ)) :
    Contains c.cosine (Real.cos (2 * Real.pi * a)) ∧
      Contains c.sine (Real.sin (2 * Real.pi * a)) := by
  obtain ⟨hlo, horder, hhi, hf, hl, hcl, hcf, hct, hsl, hsu⟩ :=
    (of_decide_eq_true hc : TrigFacts lo hi c)
  have hloR : (1 / 4 : ℝ) ≤ lo := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (show ((1 / 4 : ℚ) : ℝ) ≤ (lo : ℝ) from Rat.cast_le.mpr hlo)
  have hhiR : (hi : ℝ) ≤ 3 / 4 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (show (hi : ℝ) ≤ ((3 / 4 : ℚ) : ℝ) from Rat.cast_le.mpr hhi)
  have hp := point_sound hf
  have hq := point_sound hl
  have hcLower : (c.cosine.lo : ℝ) ≤ Real.cos (2 * Real.pi * a) := by
    by_cases hleft : hi ≤ 1 / 2
    · simp only [hleft, ite_true] at hcl
      have hcr : (c.cosine.lo : ℝ) ≤ c.last.cosine.lo := by exact_mod_cast hcl
      have hleftR : (hi : ℝ) ≤ 1 / 2 := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          (show (hi : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) from Rat.cast_le.mpr hleft)
      exact hcr.trans (hq.1.1.trans (cosine_left (by linarith [ha.1]) hleftR ha.2))
    · simp only [hleft, ite_false] at hcl
      by_cases hright : 1 / 2 ≤ lo
      · simp only [hright, ite_true] at hcl
        have hcr : (c.cosine.lo : ℝ) ≤ c.first.cosine.lo := by exact_mod_cast hcl
        have hrightR : (1 / 2 : ℝ) ≤ lo := by
          simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
            (show ((1 / 2 : ℚ) : ℝ) ≤ (lo : ℝ) from Rat.cast_le.mpr hright)
        exact hcr.trans (hp.1.1.trans (cosine_right hrightR
          (by linarith [ha.2]) ha.1))
      · simp only [hright, ite_false] at hcl
        have hcr : (c.cosine.lo : ℝ) ≤ -1 := by exact_mod_cast hcl
        exact hcr.trans (Real.neg_one_le_cos _)
  have hcUpper : Real.cos (2 * Real.pi * a) ≤ (c.cosine.hi : ℝ) := by
    by_cases hleft : a ≤ 1 / 2
    · exact (cosine_left (by linarith) hleft ha.1).trans
        (hp.1.2.trans (by exact_mod_cast hcf))
    · exact (cosine_right (le_of_not_ge hleft) (by linarith) ha.2).trans
        (hq.1.2.trans (by exact_mod_cast hct))
  refine ⟨⟨hcLower, hcUpper⟩, ?_⟩
  exact ⟨(show (c.sine.lo : ℝ) ≤ c.last.sine.lo by exact_mod_cast hsl).trans
      (hq.2.1.trans (sine_middle (by linarith [ha.1]) hhiR ha.2)),
    (sine_middle hloR (by linarith [ha.2]) ha.1).trans
      (hp.2.2.trans (by exact_mod_cast hsu))⟩

def rBox (input : Input) : Bounds := ⟨input.boxLower 0, input.boxUpper 0⟩
def sBox (input : Input) : Bounds := ⟨input.boxLower 1, input.boxUpper 1⟩
def coordinateBox (g : GeometryData) (j : Fin 3) (axis : Fin 2) : Bounds :=
  ⟨g.coordinateLower j axis, g.coordinateUpper j axis⟩
def normBox (g : GeometryData) (j : Fin 3) : Bounds := ⟨g.normLower j, g.normUpper j⟩
def uwBox (g : GeometryData) : Bounds := ⟨g.uwLower, g.uwUpper⟩

def chordBox (input : Input) (c : TrigRange) : Bounds :=
  let rl := input.boxLower 0
  let ru := input.boxUpper 0
  let sl := input.boxLower 1
  let su := input.boxUpper 1
  ⟨rl ^ 2 + sl ^ 2 - 2 * rl * sl * c.cosine.hi,
    ru ^ 2 + su ^ 2 - 2 * ru * su * c.cosine.lo⟩

def clippedChord (input : Input) (c : TrigRange) : Bounds :=
  ⟨(chordBox input c).lo, min 4 (chordBox input c).hi⟩

def inverseChord (input : Input) (c : TrigRange) : Bounds :=
  ⟨(clippedChord input c).hi⁻¹, (clippedChord input c).lo⁻¹⟩

def sectorLower (input : Input) : ℚ := max 0 (input.boxLower 2 - 43 / 200)
def sectorUpper (input : Input) : ℚ := min (input.boxUpper 2) (43 / 100)

structure Certificate where
  trig : TrigRange
  offset : Bounds
  sectorFirst : TrigPoint
  sectorLast : TrigPoint
  deriving DecidableEq, Repr

def wxBox (input : Input) (c : Certificate) : Bounds := mulBounds (sBox input) c.trig.cosine
def wyBox (input : Input) (c : Certificate) : Bounds := mulBounds (sBox input) c.trig.sine
def zxBox (input : Input) (c : Certificate) : Bounds :=
  addBounds (scaleBounds (addBounds (rBox input) (wxBox input c)) (1 / 2))
    (mulBounds c.offset (wyBox input c))
def zyBox (input : Input) (c : Certificate) : Bounds :=
  subBounds (scaleBounds (wyBox input c) (1 / 2))
    (mulBounds c.offset (subBounds (wxBox input c) (rBox input)))
def rawUwBox (input : Input) (c : Certificate) : Bounds :=
  mulBounds (mulBounds (rBox input) (sBox input)) c.trig.cosine
def rawNormBox (input : Input) (c : Certificate) : Bounds :=
  addBounds (addBounds (pointBounds 1) (rawUwBox input c))
    (scaleBounds (mulBounds
      (mulBounds (mulBounds (rBox input) (sBox input)) c.trig.sine) c.offset) 2)
def projectionBox (g : GeometryData) (x y : Bounds) : Bounds :=
  addBounds (scaleBounds x (g.normal 0)) (scaleBounds y (g.normal 1))

def Facts (input : Input) (g : GeometryData) (c : Certificate) : Prop :=
  checkBox g input = true ∧ checkGeometry g = true ∧
  0 ≤ input.boxLower 0 ∧ 0 ≤ input.boxLower 1 ∧
  checkTrig (input.boxLower 2) (input.boxUpper 2) c.trig = true ∧ c.trig.cosine.hi < 0 ∧
  0 < (clippedChord input c.trig).lo ∧
  (clippedChord input c.trig).lo ≤ (clippedChord input c.trig).hi ∧
  CheckSqrt (subBounds (inverseChord input c.trig) (pointBounds (1 / 4))) c.offset ∧
  CheckSubset (wxBox input c) (coordinateBox g 1 0) ∧
  CheckSubset (wyBox input c) (coordinateBox g 1 1) ∧
  CheckSubset (zxBox input c) (coordinateBox g 2 0) ∧
  CheckSubset (zyBox input c) (coordinateBox g 2 1) ∧
  CheckSubset (rawUwBox input c) (uwBox g) ∧
  g.normLower 2 ≤ max 0 (rawNormBox input c).lo ∧
  (rawNormBox input c).hi ≤ g.normUpper 2 ∧
  sectorLower input ≤ sectorUpper input ∧ sectorUpper input - sectorLower input < 1 / 2 ∧
  checkPoint (sectorLower input) c.sectorFirst = true ∧
  checkPoint (sectorUpper input) c.sectorLast = true ∧
  g.cosineLower ≤ (projectionBox g c.sectorFirst.cosine c.sectorFirst.sine).lo ∧
  g.cosineLower ≤ (projectionBox g c.sectorLast.cosine c.sectorLast.sine).lo ∧
  1 + (projectionBox g (coordinateBox g 2 0) (coordinateBox g 2 1)).hi ≤ g.projectionUpper

instance (input : Input) (g : GeometryData) (c : Certificate) : Decidable (Facts input g c) := by
  unfold Facts
  infer_instance

def check (input : Input) (g : GeometryData) (c : Certificate) : Bool := decide (Facts input g c)

noncomputable section

def u (r : ℝ) : Point := (r, 0)
def w (s phi : ℝ) : Point := DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.endpoint s phi
def z (r s phi : ℝ) : Point := DiskCovering.Geometry.Circle.FixedChordLune.lower (u r) (w s phi)
def normal (g : GeometryData) : Point := ((g.normal 0 : ℝ), (g.normal 1 : ℝ))

def coordinates (r s phi : ℝ) : Fin 3 → Point := ![u r, w s phi, z r s phi]

structure GeometrySound (input : Input) (g : GeometryData) (r s phi : ℝ) : Prop where
  coordinate : ∀ j axis, Contains (coordinateBox g j axis)
    (if axis = 0 then (coordinates r s phi j).1 else (coordinates r s phi j).2)
  norm : ∀ j, Contains (normBox g j) (sqNorm (coordinates r s phi j))
  uw : Contains (uwBox g) (dot (u r) (w s phi))
  chordPositive : 0 < sqDist (w s phi) (u r)
  unitNormal : sqNorm (normal g) = 1
  sector : ∀ theta, (sectorLower input : ℝ) ≤ theta → theta ≤ (sectorUpper input : ℝ) →
    (g.cosineLower : ℝ) ≤ dot (normal g) (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint theta)
  projectionUpper : 1 + dot (normal g) (z r s phi) ≤ (g.projectionUpper : ℝ)

theorem projection_contains {g : GeometryData} {x y : Bounds} {v : Point}
    (hx : Contains x v.1) (hy : Contains y v.2) :
    Contains (projectionBox g x y) (dot (normal g) v) := by
  have h := addBounds_contains (scaleBounds_contains hx (g.normal 0))
    (scaleBounds_contains hy (g.normal 1))
  simpa only [projectionBox, normal, dot, mul_comm] using h

theorem chord_contains {input : Input} {c : TrigRange} {r s phi : ℝ}
    (hr : Contains (rBox input) r) (hs : Contains (sBox input) s)
    (hr0 : 0 ≤ input.boxLower 0) (hs0 : 0 ≤ input.boxLower 1)
    (hcneg : c.cosine.hi < 0)
    (hc : Contains c.cosine (Real.cos (2 * Real.pi * phi))) :
    Contains (chordBox input c) (sqDist (w s phi) (u r)) := by
  have hr0R : (0 : ℝ) ≤ input.boxLower 0 := by exact_mod_cast hr0
  have hs0R : (0 : ℝ) ≤ input.boxLower 1 := by exact_mod_cast hs0
  have hcnegR : (c.cosine.hi : ℝ) < 0 := by exact_mod_cast hcneg
  have hlow := DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.distance_lower hr0R hs0R hr.1 hs.1 hcnegR.le hc.2
  have hhigh := DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.distance_lower (hr0R.trans hr.1) (hs0R.trans hs.1)
    hr.2 hs.2 (hc.2.trans hcnegR.le) hc.1
  rw [sqDist_swap]
  simp only [u, w, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.endpoint_distance]
  constructor
  · simpa only [chordBox, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_ofNat, rBox, sBox] using hlow
  · simpa only [chordBox, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_ofNat, rBox, sBox] using hhigh

theorem geometry_sound {input : Input} {g : GeometryData} {c : Certificate}
    (hc : check input g c = true) {r s phi : ℝ}
    (hr : Contains (rBox input) r) (hs : Contains (sBox input) s)
    (hphi : (input.boxLower 2 : ℝ) ≤ phi ∧ phi ≤ (input.boxUpper 2 : ℝ))
    (hchord : sqDist (w s phi) (u r) ≤ 4) : GeometrySound input g r s phi := by
  obtain ⟨hbox, hg, hr0, hs0, htrig, hcneg, hcl, hcu, hroot,
    hwx, hwy, hzx, hzy, huw, hnormlo, hnormhi,
    hsector, hwidth, hfirst, hlast, hdotfirst, hdotlast, hproj⟩ :=
    (of_decide_eq_true hc : Facts input g c)
  have hg' := DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.geometry_sound g hg
  obtain ⟨hrU, hsU, huxL, huxU, huyL, huyU, hunL, hunU, hwnL, hwnU⟩ :=
    (of_decide_eq_true hbox :
      g.rUpper = input.boxUpper 0 ∧ g.sUpper = input.boxUpper 1 ∧
      g.coordinateLower 0 0 = input.boxLower 0 ∧ g.coordinateUpper 0 0 = input.boxUpper 0 ∧
      g.coordinateLower 0 1 = 0 ∧ g.coordinateUpper 0 1 = 0 ∧
      g.normLower 0 = (input.boxLower 0) ^ 2 ∧ g.normUpper 0 = (input.boxUpper 0) ^ 2 ∧
      g.normLower 1 = (input.boxLower 1) ^ 2 ∧ g.normUpper 1 = (input.boxUpper 1) ^ 2)
  have htr := trig_sound htrig hphi
  have hell := chord_contains hr hs hr0 hs0 hcneg htr.1
  have hclip : Contains (clippedChord input c.trig) (sqDist (w s phi) (u r)) := by
    refine ⟨hell.1, ?_⟩
    change _ ≤ ((min 4 (chordBox input c.trig).hi : ℚ) : ℝ)
    rw [Rat.cast_min, Rat.cast_ofNat]
    exact le_min hchord hell.2
  have hellpos : 0 < sqDist (w s phi) (u r) :=
    (show (0 : ℝ) < (clippedChord input c.trig).lo by exact_mod_cast hcl).trans_le hclip.1
  have hinvcheck : CheckInv (clippedChord input c.trig) (inverseChord input c.trig) :=
    ⟨Or.inl hcl, le_rfl, le_rfl⟩
  have hoff : Contains c.offset (DiskCovering.Geometry.Circle.FixedChordLune.offset (u r) (w s phi)) := by
    have h := DiskCovering.Exact.Interval.sqrt hroot (subBounds_contains
      (DiskCovering.Exact.Interval.inv hinvcheck hclip) (pointBounds_contains (1 / 4)))
    simpa only [DiskCovering.Geometry.Circle.FixedChordLune.offset, one_div, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_inv] using h
  have hrawx := mulBounds_contains hs htr.1
  have hrawy := mulBounds_contains hs htr.2
  have hwX : Contains (coordinateBox g 1 0) (w s phi).1 := DiskCovering.Exact.Interval.subset hwx hrawx
  have hwY : Contains (coordinateBox g 1 1) (w s phi).2 := DiskCovering.Exact.Interval.subset hwy hrawy
  have hxy := DiskCovering.Geometry.Circle.FixedChordLune.lower_coordinates r s (2 * Real.pi * phi)
  have hzX : Contains (coordinateBox g 2 0) (z r s phi).1 := by
    have h := DiskCovering.Exact.Interval.subset hzx (addBounds_contains
      (scaleBounds_contains (addBounds_contains hr hrawx) (1 / 2))
      (mulBounds_contains hoff hrawy))
    rw [show (z r s phi).1 = (r + s * Real.cos (2 * Real.pi * phi)) / 2 +
      DiskCovering.Geometry.Circle.FixedChordLune.offset (u r) (w s phi) * s * Real.sin (2 * Real.pi * phi) from hxy.1]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv,
      one_mul, div_eq_mul_inv, mul_assoc] using h
  have hzY : Contains (coordinateBox g 2 1) (z r s phi).2 := by
    have h := DiskCovering.Exact.Interval.subset hzy (subBounds_contains (scaleBounds_contains hrawy (1 / 2))
      (mulBounds_contains hoff (subBounds_contains hrawx hr)))
    rw [show (z r s phi).2 = s * Real.sin (2 * Real.pi * phi) / 2 -
      DiskCovering.Geometry.Circle.FixedChordLune.offset (u r) (w s phi) * (s * Real.cos (2 * Real.pi * phi) - r) from hxy.2]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv,
      one_mul, div_eq_mul_inv] using h
  have huX : Contains (coordinateBox g 0 0) (u r).1 := by
    simpa only [coordinateBox, huxL, huxU, u, rBox] using hr
  have huY : Contains (coordinateBox g 0 1) (u r).2 := by
    norm_num [coordinateBox, huyL, huyU, u, Contains]
  have huN : Contains (normBox g 0) (sqNorm (u r)) := by
    have h := nonnegativePowBounds_contains hr0 hr 2
    simpa [nonnegativePowBounds, normBox, hunL, hunU, u, sqNorm, rBox] using h
  have hwN : Contains (normBox g 1) (sqNorm (w s phi)) := by
    have hid : sqNorm (w s phi) = s ^ 2 := by
      have h := congrArg (fun x : ℝ => s ^ 2 * x) (Real.cos_sq_add_sin_sq (2 * Real.pi * phi))
      dsimp [w, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.endpoint, sqNorm]
      nlinarith [h]
    rw [hid]
    simpa only [nonnegativePowBounds, normBox, hwnL, hwnU, sBox] using
      nonnegativePowBounds_contains hs0 hs 2
  have huws := mulBounds_contains (mulBounds_contains hr hs) htr.1
  have huwr : Contains (uwBox g) (dot (u r) (w s phi)) := by
    have h := DiskCovering.Exact.Interval.subset huw huws
    simpa only [u, w, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.endpoint, dot, zero_mul, add_zero, mul_assoc] using h
  have hznraw := addBounds_contains (addBounds_contains (pointBounds_contains 1) huws)
    (scaleBounds_contains
      (mulBounds_contains (mulBounds_contains (mulBounds_contains hr hs) htr.2) hoff) 2)
  have hzNraw : Contains (rawNormBox input c) (sqNorm (z r s phi)) := by
    rw [show sqNorm (z r s phi) = 1 + r * s * Real.cos (2 * Real.pi * phi) +
      2 * r * s * Real.sin (2 * Real.pi * phi) * DiskCovering.Geometry.Circle.FixedChordLune.offset (u r) (w s phi) from
      DiskCovering.Geometry.Circle.FixedChordLune.lower_norm r s (2 * Real.pi * phi) hellpos hchord]
    have he : 1 + r * s * Real.cos (2 * Real.pi * phi) +
        ((r * s * Real.sin (2 * Real.pi * phi)) * DiskCovering.Geometry.Circle.FixedChordLune.offset (u r) (w s phi)) * 2 =
        1 + r * s * Real.cos (2 * Real.pi * phi) +
          2 * r * s * Real.sin (2 * Real.pi * phi) * DiskCovering.Geometry.Circle.FixedChordLune.offset (u r) (w s phi) := by ring
    simpa only [rawNormBox, rawUwBox, Rat.cast_one, Rat.cast_ofNat, he] using hznraw
  have hzN : Contains (normBox g 2) (sqNorm (z r s phi)) := by
    constructor
    · have hloR : (g.normLower 2 : ℝ) ≤ max 0 ((rawNormBox input c).lo : ℝ) := by
        exact_mod_cast hnormlo
      exact hloR.trans (max_le (sqNorm_nonneg _) hzNraw.1)
    · exact hzNraw.2.trans (by exact_mod_cast hnormhi)
  have hn : sqNorm (normal g) = 1 := by
    change (g.normal 0 : ℝ) ^ 2 + (g.normal 1 : ℝ) ^ 2 = 1
    exact_mod_cast hg'.2.2.1
  have hcf := point_sound hfirst
  have hclast := point_sound hlast
  have hdf := projection_contains (g := g)
    (v := DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (sectorLower input : ℝ)) hcf.1 hcf.2
  have hdl := projection_contains (g := g)
    (v := DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (sectorUpper input : ℝ)) hclast.1 hclast.2
  have hfR : (g.cosineLower : ℝ) ≤ dot (normal g)
      (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (sectorLower input : ℝ)) :=
    (show (g.cosineLower : ℝ) ≤ (projectionBox g c.sectorFirst.cosine c.sectorFirst.sine).lo
      by exact_mod_cast hdotfirst).trans hdf.1
  have hlR : (g.cosineLower : ℝ) ≤ dot (normal g)
      (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (sectorUpper input : ℝ)) :=
    (show (g.cosineLower : ℝ) ≤ (projectionBox g c.sectorLast.cosine c.sectorLast.sine).lo
      by exact_mod_cast hdotlast).trans hdl.1
  have hzp := (projection_contains (g := g) (v := z r s phi) hzX hzY).2
  refine ⟨?_, ?_, huwr, hellpos, hn, ?_, ?_⟩
  · intro j axis
    fin_cases j <;> fin_cases axis
    · simpa [coordinates] using huX
    · simpa [coordinates] using huY
    · simpa [coordinates] using hwX
    · simpa [coordinates] using hwY
    · simpa [coordinates] using hzX
    · simpa [coordinates] using hzY
  · intro j
    fin_cases j
    · simpa [coordinates] using huN
    · simpa [coordinates] using hwN
    · simpa [coordinates] using hzN
  · intro theta hlo hhi
    have hwidthR : (sectorUpper input : ℝ) - sectorLower input < 1 / 2 := by
      simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (show ((sectorUpper input - sectorLower input : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) from
          Rat.cast_lt.mpr hwidth)
    exact DiskCovering.N19.Lower.Geometry.PolarSector.short_turn_dot hlo hhi hwidthR
      (show (0 : ℝ) ≤ g.cosineLower by exact_mod_cast hg'.2.2.2.1.le) hfR hlR
  · have hpr : (1 : ℝ) + (projectionBox g (coordinateBox g 2 0) (coordinateBox g 2 1)).hi ≤
        g.projectionUpper := by exact_mod_cast hproj
    linarith

end
end DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate
