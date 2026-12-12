module

public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
A genuine compact maximization problem for two circles
through p, formulated in seven ordinary real coordinates. It is the actual
existence theorem used by the two-footprint argument, not an extremal
configuration supplied as an input.

The three unit-circle angles lie in one principal half-turn. The join point
belongs to both radius-r disks; the left and right endpoints belong to their
respective disks. CircleArcConvexity proves that these endpoint conditions
cover both intervening arcs, so no unverified continuous-coverage field is
hidden in Valid. All centers remain on the actual radius-r circle about p.
-/

namespace DiskCovering.N10.Lower.Geometry.TwoCircleCompactMaximum

open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
noncomputable section

structure Config where
  left : Point
  right : Point
  lo : ℝ
  join : ℝ
  hi : ℝ

def width (S : Config) : ℝ := S.hi-S.lo

structure Valid (p : Point) (r : ℝ) (S : Config) : Prop where
  point_left : sqDist p S.left = r^2
  point_right : sqDist p S.right = r^2
  lo_lower : -(Real.pi/2) ≤ S.lo
  hi_upper : S.hi ≤ Real.pi/2
  lo_join : S.lo ≤ S.join
  join_hi : S.join ≤ S.hi
  endpoint_left : sqDist (unitPoint S.lo) S.left ≤ r^2
  join_left : sqDist (unitPoint S.join) S.left ≤ r^2
  join_right : sqDist (unitPoint S.join) S.right ≤ r^2
  endpoint_right : sqDist (unitPoint S.hi) S.right ≤ r^2

def encode (S : Config) : Fin 7 → ℝ :=
  ![S.left.1,S.left.2,S.right.1,S.right.2,S.lo,S.join,S.hi]

def decode (z : Fin 7 → ℝ) : Config :=
  ⟨(z 0,z 1),(z 2,z 3),z 4,z 5,z 6⟩

theorem decode_encode (S : Config) : decode (encode S) = S := by cases S; rfl

def lower (p : Point) (r : ℝ) : Fin 7 → ℝ :=
  ![p.1-r,p.2-r,p.1-r,p.2-r,-(Real.pi/2),-(Real.pi/2),-(Real.pi/2)]

def upper (p : Point) (r : ℝ) : Fin 7 → ℝ :=
  ![p.1+r,p.2+r,p.1+r,p.2+r,Real.pi/2,Real.pi/2,Real.pi/2]

def feasible (p : Point) (r : ℝ) : Set (Fin 7 → ℝ) :=
  Set.Icc (lower p r) (upper p r) ∩ {z | Valid p r (decode z)}

theorem center_coordinate_bounds {p c : Point} {r : ℝ}
    (hr : 0 ≤ r) (h : sqDist p c = r^2) :
    p.1-r ≤ c.1 ∧ c.1 ≤ p.1+r ∧ p.2-r ≤ c.2 ∧ c.2 ≤ p.2+r := by
  unfold sqDist at h
  have hx : (p.1-c.1)^2 ≤ r^2 := by nlinarith [sq_nonneg (p.2-c.2)]
  have hy : (p.2-c.2)^2 ≤ r^2 := by nlinarith [sq_nonneg (p.1-c.1)]
  constructor
  · nlinarith [sq_nonneg (p.1-c.1+r)]
  constructor
  · nlinarith [sq_nonneg (p.1-c.1-r)]
  constructor <;> nlinarith [sq_nonneg (p.2-c.2+r),sq_nonneg (p.2-c.2-r)]

theorem encode_mem_feasible {p : Point} {r : ℝ} {S : Config}
    (hr : 0 ≤ r) (hS : Valid p r S) : encode S ∈ feasible p r := by
  obtain ⟨hLx0,hLx1,hLy0,hLy1⟩ := center_coordinate_bounds hr hS.point_left
  obtain ⟨hRx0,hRx1,hRy0,hRy1⟩ := center_coordinate_bounds hr hS.point_right
  have hj0 : -(Real.pi/2) ≤ S.join := hS.lo_lower.trans hS.lo_join
  have hj1 : S.join ≤ Real.pi/2 := hS.join_hi.trans hS.hi_upper
  have hl1 : S.lo ≤ Real.pi/2 := hS.lo_join.trans hj1
  have hh0 : -(Real.pi/2) ≤ S.hi := hj0.trans hS.join_hi
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num [encode,lower] <;> linarith [hS.lo_lower, hS.hi_upper]
  · intro i
    fin_cases i <;> norm_num [encode,upper] <;> linarith [hS.lo_lower, hS.hi_upper]
  · change Valid p r (decode (encode S))
    simpa only [decode_encode] using hS

theorem valid_closed (p : Point) (r : ℝ) :
    IsClosed {z : Fin 7 → ℝ | Valid p r (decode z)} := by
  have hset : {z : Fin 7 → ℝ | Valid p r (decode z)} =
      {z | sqDist p (decode z).left = r^2} ∩
      ({z | sqDist p (decode z).right = r^2} ∩
      ({z | -(Real.pi/2) ≤ (decode z).lo} ∩
      ({z | (decode z).hi ≤ Real.pi/2} ∩
      ({z | (decode z).lo ≤ (decode z).join} ∩
      ({z | (decode z).join ≤ (decode z).hi} ∩
      ({z | sqDist (unitPoint (decode z).lo) (decode z).left ≤ r^2} ∩
      ({z | sqDist (unitPoint (decode z).join) (decode z).left ≤ r^2} ∩
      ({z | sqDist (unitPoint (decode z).join) (decode z).right ≤ r^2} ∩
       {z | sqDist (unitPoint (decode z).hi) (decode z).right ≤ r^2})))))))) := by
    ext z
    constructor
    · intro h
      exact ⟨h.point_left,h.point_right,h.lo_lower,h.hi_upper,h.lo_join,h.join_hi,
        h.endpoint_left,h.join_left,h.join_right,h.endpoint_right⟩
    · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
      exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  rw [hset]
  repeat' apply IsClosed.inter
  all_goals first
    | exact isClosed_eq (by fun_prop [decode,sqDist]) continuous_const
    | exact isClosed_le continuous_const (by fun_prop [decode])
    | exact isClosed_le (by fun_prop [decode]) continuous_const
    | exact isClosed_le (by fun_prop [decode]) (by fun_prop [decode])
    | exact isClosed_le (by fun_prop [decode,sqDist,unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint]) continuous_const

theorem feasible_compact (p : Point) (r : ℝ) : IsCompact (feasible p r) :=
  isCompact_Icc.inter_right (valid_closed p r)

/-- Maximal span is obtained from an actual supplied feasible pair. The
result dominates every feasible pair of actual circles through the same p. -/
theorem exists_maximum {p : Point} {r : ℝ} (hr : 0 ≤ r)
    (initial : Config) (hinitial : Valid p r initial) :
    ∃ S : Config, Valid p r S ∧
      ∀ T : Config, Valid p r T → width T ≤ width S := by
  have hnonempty : (feasible p r).Nonempty :=
    ⟨encode initial,encode_mem_feasible hr hinitial⟩
  have hobjective : Continuous (fun z : Fin 7 → ℝ => width (decode z)) := by
    fun_prop [width,decode]
  obtain ⟨z,hz,hmax⟩ := (feasible_compact p r).exists_isMaxOn
    hnonempty hobjective.continuousOn
  refine ⟨decode z,hz.2,?_⟩
  intro T hT
  have h := (isMaxOn_iff.mp hmax) (encode T) (encode_mem_feasible hr hT)
  simpa only [decode_encode] using h

end
end DiskCovering.N10.Lower.Geometry.TwoCircleCompactMaximum
