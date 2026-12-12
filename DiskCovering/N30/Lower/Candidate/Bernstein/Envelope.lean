module

public import DiskCovering.N30.Lower.Candidate.Bernstein.Phase
public import DiskCovering.Energy.Simplex.CubicSimplex
meta import DiskCovering.N30.Lower.Candidate.Bernstein.Phase
meta import DiskCovering.Energy.Simplex.CubicSimplex

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Bernstein
open Root (radius)

open DiskCovering.N30.Lower.Candidate.Stress DiskCovering.Exact.Interval
open scoped BigOperators

abbrev Kind := Fin 3
abbrev Pattern := Kind × Kind × Kind

def signOf (k : Kind) : ℚ := (k.val : ℚ)-1
def kind (m : Bucket) (j : Anchor) : Kind :=
  if (modeAt m).masks.plus.testBit j.val then 2 else if (modeAt m).masks.minus.testBit j.val then 0 else 1

def positiveCount (s : Pattern) : Nat := (decide (s.1.val=2)).toNat+
  (decide (s.2.1.val=2)).toNat+(decide (s.2.2.val=2)).toNat
def negativeCount (s : Pattern) : Nat := (decide (s.1.val=0)).toNat+
  (decide (s.2.1.val=0)).toNat+(decide (s.2.2.val=0)).toNat
def patternTable (r : Nat) (s : Pattern) :=
  roundedModes.table.getD (16*r+4*positiveCount s+negativeCount s) (0,0)

theorem masks_checked : ∀ (m : Bucket) (j : Anchor),
    signOf (kind m j)=(mark m j : ℚ) ∧
    (decide ((kind m j).val=2)).toNat=((modeAt m).masks.plus.testBit j.val).toNat ∧
    (decide ((kind m j).val=0)).toNat=((modeAt m).masks.minus.testBit j.val).toNat := by native_decide

theorem weights_pattern (m : Bucket) (i j k : Anchor) :
    weights roundedModes (modeAt m).masks (i.val,j.val,k.val) =
      patternTable (modeAt m).masks.radius (kind m i,kind m j,kind m k) := by
  simp only [weights,count,patternTable,positiveCount,negativeCount,(masks_checked _ _).2.1,
    (masks_checked _ _).2.2]

def surplusBox : Bounds :=
  ⟨16*originalCap-2*(314159265358979323847/10^20),
    16*originalCap-2*(314159265358979323846/10^20)⟩

theorem surplus_contains : Contains surplusBox surplus := by
  constructor <;> norm_num [surplusBox,surplus,originalCap] <;>
    linarith [Real.pi_gt_d20,Real.pi_lt_d20]

def rBox (r : Nat) : Bounds := scaleBounds surplusBox ((r : ℚ)/2)
def zBox (r : Nat) (s : Kind) := scaleBounds (rBox r) (signOf s)

theorem z_contains (m : Bucket) (j : Anchor) :
    Contains (zBox (modeAt m).masks.radius (kind m j)) (vertexPhase m j) := by
  have h := scaleBounds_contains (scaleBounds_contains surplus_contains (((modeAt m).masks.radius : ℚ)/2)) (signOf (kind m j))
  rw [(masks_checked _ _).1] at h
  have value : vertexPhase m j =
      surplus * ((((modeAt m).masks.radius : ℚ)/2 : ℚ) : ℝ) * ((mark m j : ℚ) : ℝ) := by
    simp only [vertexPhase, modulus, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, Int.cast_natCast, Rat.cast_ofNat]
    ring
  change Contains (scaleBounds (scaleBounds surplusBox ((modeAt m).masks.radius / 2 : ℚ))
    (signOf (kind m j))) (vertexPhase m j)
  rw [(masks_checked _ _).1, value]
  exact h

def maxRadiusQ (m : Bucket) : ℚ := (rBox (modeAt m).masks.radius).hi

theorem vertex_bounded (m : Bucket) (j : Anchor) : |vertexPhase m j| ≤ (maxRadiusQ m : ℝ) := by
  have h := absUpper_sound (z_contains m j)
  have hh : ∀ (r : Fin 3) (t : Kind), absUpper (zBox r.val t) ≤ (rBox r.val).hi := by native_decide
  have hr : (modeAt m).masks.radius < 3 := by
    have h := (phase_checks.2.2.2.2 m).2.2.2
    dsimp [modulus] at h
    omega
  exact h.trans (by exact_mod_cast hh ⟨_,hr⟩ (kind m j))

def trigA (m : Bucket) (a : ℚ) : Bounds :=
  scaleBounds (scaleBounds (trigBox (sample m) false) (parity m)) a
def trigB (m : Bucket) (a : ℚ) : Bounds :=
  scaleBounds (scaleBounds (trigBox (sample m) true) (parity m)) (-a)

def polarBox (m : Bucket) (a : ℚ) (s : Pattern) : Bounds :=
  let r := (modeAt m).masks.radius
  let u := zBox r s.1
  let v := zBox r s.2.1
  let w := zBox r s.2.2
  let A := trigA m a
  let B := trigB m a
  addBounds (addBounds (addBounds A
    (mulBounds (scaleBounds B (1/3)) (addBounds (addBounds u v) w)))
    (mulBounds (scaleBounds A (-1/6)) (addBounds (addBounds (mulBounds u v) (mulBounds u w)) (mulBounds v w))))
    (mulBounds (scaleBounds B (-1/6)) (mulBounds (mulBounds u v) w))

theorem polar_contains (m : Bucket) (a : ℚ) (i j k : Anchor) :
    Contains (polarBox m a (kind m i,kind m j,kind m k))
      (Energy.Simplex.CubicSimplex.polar (vertexPhase m) ((a : ℝ)*Real.cos (centerPhase m))
      (-(a : ℝ)*Real.sin (centerPhase m)) (-(a : ℝ)*Real.cos (centerPhase m)/2)
      ((a : ℝ)*Real.sin (centerPhase m)/6) i j k) := by
  have ha := scaleBounds_contains (center_cos m) a
  have hb := scaleBounds_contains (center_sin m) (-a)
  have u := z_contains m i
  have v := z_contains m j
  have w := z_contains m k
  have hh := addBounds_contains (addBounds_contains (addBounds_contains ha
    (mulBounds_contains (scaleBounds_contains hb (1/3)) (addBounds_contains (addBounds_contains u v) w)))
    (mulBounds_contains (scaleBounds_contains ha (-1/6))
      (addBounds_contains (addBounds_contains (mulBounds_contains u v) (mulBounds_contains u w))
        (mulBounds_contains v w))))
    (mulBounds_contains (scaleBounds_contains hb (-1/6)) (mulBounds_contains (mulBounds_contains u v) w))
  unfold polarBox trigA trigB
  convert hh using 1
  push_cast
  unfold Energy.Simplex.CubicSimplex.polar
  ring

def roundedQ (m : Bucket) (c : Triple) (p : Pattern) : ℚ :=
  let t := patternTable (modeAt m).masks.radius p
  ((c.1*t.1+c.2.1*t.2 : Int) : ℚ)/10^18
def remQ (t : Triple) : ℚ := (t.2.2 : ℚ)/10^10
def ampTable : Vector ℚ 7381 := Vector.ofFn (fun m => -grouped m)
def amplitude (m : Bucket) : ℚ := ampTable.get m
theorem amplitude_eq (m : Bucket) : amplitude m = -grouped m :=
  congrFun (DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn (fun m => -grouped m)) m

def extrema (r : Nat) (sine : Bool) : Int :=
  (List.finRange 16).foldl (fun n i =>
    let t := roundedModes.table.getD (16*r+i.val) (0,0)
    max n (if sine then |t.2| else |t.1|)) 0

def epsilon (m : Bucket) (c : Triple) : ℚ :=
  let r := (modeAt m).masks.radius
  ((extrema r false+extrema r true+3+|c.1|+|c.2.1| : Int) : ℚ)/10^18

def envelopeCheck (m : Bucket) (a : ℚ) (c : Triple) : Bool :=
  decide (0 ≤ epsilon m c ∧ |a| * (maxRadiusQ m)^4/24 ≤ remQ c ∧
    ∀ s : Pattern, absUpper (subBounds (pointBounds (roundedQ m c s)) (polarBox m a s)) ≤ epsilon m c)

theorem envelope_sound (m : Bucket) (a : ℚ) (c : Triple) (hc : envelopeCheck m a c = true)
    (i j k : Anchor) :
    |(roundedQ m c (kind m i,kind m j,kind m k) : ℝ) -
      Energy.Simplex.CubicSimplex.polar (vertexPhase m) ((a : ℝ)*Real.cos (centerPhase m))
        (-(a : ℝ)*Real.sin (centerPhase m)) (-(a : ℝ)*Real.cos (centerPhase m)/2)
        ((a : ℝ)*Real.sin (centerPhase m)/6) i j k| ≤ (epsilon m c : ℝ) := by
  unfold envelopeCheck at hc
  have hh := (of_decide_eq_true hc).2.2
  have h := absUpper_sound (subBounds_contains (pointBounds_contains (roundedQ m c (kind m i,kind m j,kind m k))) (polar_contains m a i j k))
  exact h.trans (Rat.cast_le.mpr (hh (kind m i,kind m j,kind m k)))

theorem mode_envelopes : ∀ m : Bucket, envelopeCheck m (amplitude m) (modeAt m).factor = true := by
  native_decide

theorem total_angular_error :
    (∑ m : Bucket, epsilon m (modeAt m).factor *
      ∑ d : I15, (freqTable.get m d.succ : ℚ)^2) ≤ 5999/10^9 := by native_decide

end DiskCovering.N30.Lower.Candidate.Bernstein
