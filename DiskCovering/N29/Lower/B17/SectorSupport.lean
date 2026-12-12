module

public import DiskCovering.N29.Lower.B17.ChordWalk
public import DiskCovering.Exact.Interval.UnitTurnCosineBounds
public import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

/-! The primitive rows of the original B17 affine sector certificates.
One rotation positions the endpoints of the same lifted real anchor
arc at opposite turn coordinates. Each checked row bounds a projection of a
real rod or a real intermediate anchor in that frame. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk

def scale : ℚ := 10^8

def bandLo (s k : Nat) (lo hi : ℚ) : ℚ :=
  max (-hi/2) (lo/2-(k-s : Nat)*turnCap)

def bandHi (s : Nat) (lo hi : ℚ) : ℚ :=
  min (hi/2) (-lo/2+s*turnCap)

noncomputable def mid (u : Nat → ℝ) (start k : Nat) : ℝ := (u start + u (start+k))/2

noncomputable def frame (p : Nat → Point) (u : Nat → ℝ) (start k j : Nat) : Point :=
  rotatePoint (-(mid u start k)) (p j)

theorem relative_anchor {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (start k j : Nat) :
    frame p u start k ((start+j)%17) = boundaryPoint (u (start+j)-mid u start k) := by
  rw [frame,h.point,Geometry.Radial.BoundaryPhase.rotate_to_origin]

theorem relative_band {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (start k j : Nat)
    (hj : j ≤ k) {lo hi : ℚ}
    (span : (lo : ℝ) ≤ u (start+k)-u start ∧ u (start+k)-u start ≤ (hi : ℝ)) :
    (bandLo j k lo hi : ℝ) ≤ u (start+j)-mid u start k ∧
      u (start+j)-mid u start k ≤ (bandHi j lo hi : ℝ) := by
  have l := lift_span h start j
  have r := lift_span h (start+j) (k-j)
  rw [show start+j+(k-j)=start+k by omega] at r
  simp only [bandLo,bandHi,mid,Rat.cast_max,Rat.cast_min,Rat.cast_neg,Rat.cast_div,
    Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,max_le_iff,le_min_iff]
  constructor <;> constructor <;> linarith [span.1,span.2,l.1,l.2,r.1,r.2]

theorem frame_rod {p : Nat → Point} (u : Nat → ℝ) (start k a b : Nat) :
    length (vsub (frame p u start k a) (frame p u start k b)) = length (vsub (p a) (p b)) :=
  Geometry.Radial.BoundaryPhase.length_vsub_eq_of_sqDist_eq (Geometry.Radial.BoundaryPhase.sqDist_rotatePoint _ _ _)

theorem endpoint_conjugate {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (start k : Nat) :
    (frame p u start k (start%17)).1 = (frame p u start k ((start+k)%17)).1 ∧
    (frame p u start k (start%17)).2 = -(frame p u start k ((start+k)%17)).2 := by
  have zero := relative_anchor h start k 0
  simp only [Nat.add_zero] at zero
  rw [zero,relative_anchor h start k k]
  have neg : u start-mid u start k = -(u (start+k)-mid u start k) := by dsimp [mid]; ring
  rw [neg]
  simp only [boundaryPoint, mul_neg, Real.cos_neg, Real.sin_neg, and_self]

def rodCheck (a b c : ℚ) : Bool :=
  decide (0 ≤ c ∧ (a^2+b^2)*upperBound^2 ≤ c^2)

theorem rod_projection (a b c : ℚ) (h : rodCheck a b c = true) {p q : Point}
    (close : length (vsub p q) ≤ (upperBound : ℝ)) :
    (a : ℝ)*(p.1-q.1)+(b : ℝ)*(p.2-q.2) ≤ (c : ℝ) := by
  obtain ⟨hc,hs⟩ := of_decide_eq_true h
  let v : Point := (a,b)
  have hlen := length_sq v
  change length v ^ 2 = (a : ℝ)^2 + (b : ℝ)^2 at hlen
  have hp : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have upper : ((a : ℝ)^2 + (b : ℝ)^2)*(upperBound : ℝ)^2 ≤ (c : ℝ)^2 := by exact_mod_cast hs
  have prod : length v*(upperBound : ℝ) ≤ c := by
    apply (sq_le_sq₀ (mul_nonneg (length_nonneg _) (by norm_num [upperBound])) hp).mp
    rwa [mul_pow,hlen]
  exact (dot_le_length_mul v (vsub p q)).trans
    ((mul_le_mul_of_nonneg_left close (length_nonneg v)).trans prod)

def anchorCheck (t a b lo hi c : ℚ) (shift : Int) : Bool :=
  Exact.Interval.RationalTrig.checkCosTurn t ((a-2)/scale) ((a+2)/scale) &&
  Exact.Interval.RationalTrig.checkSinTurn t ((b-2)/scale) ((b+2)/scale) &&
  (decide (scale+4 ≤ c) || Exact.Interval.UnitTurnCosine.check (lo-t+shift) (hi-t+shift) (-2) ((c-4)/scale))

private theorem error_term {x z : ℝ} (hx : |x| ≤ 2) (hz : |z| ≤ 1) : x*z ≤ 2 := by
  calc
    x*z ≤ |x*z| := le_abs_self _
    _ = |x| * |z| := abs_mul _ _
    _ ≤ 2*1 := mul_le_mul hx hz (abs_nonneg _) (by norm_num)
    _ = 2 := by norm_num

theorem anchor_projection (t a b lo hi c : ℚ) (shift : Int)
    (ok : anchorCheck t a b lo hi c shift = true) {x : ℝ}
    (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    (a : ℝ)*(boundaryPoint x).1 + (b : ℝ)*(boundaryPoint x).2 ≤ (c : ℝ) := by
  obtain ⟨normal,arc⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ct,st⟩ := Bool.and_eq_true_iff.mp normal
  have co := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ ct
  have si := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ st
  have ca : |(a : ℝ) - (scale : ℝ)*(boundaryPoint t).1| ≤ 2 := by
    norm_num [scale,boundaryPoint] at co ⊢
    rw [abs_le]
    constructor <;> linarith [co.1,co.2]
  have sa : |(b : ℝ) - (scale : ℝ)*(boundaryPoint t).2| ≤ 2 := by
    norm_num [scale,boundaryPoint] at si ⊢
    rw [abs_le]
    constructor <;> linarith [si.1,si.2]
  have ex := error_term ca (show |(boundaryPoint x).1| ≤ 1 from Real.abs_cos_le_one _)
  have ey := error_term sa (show |(boundaryPoint x).2| ≤ 1 from Real.abs_sin_le_one _)
  have lim : (scale : ℝ)*Real.cos (2*Real.pi*(x-(t:ℝ))) ≤ (c:ℝ)-4 := by
    rcases Bool.or_eq_true_iff.mp arc with large | wrapped
    · have lc : (scale:ℝ)+4 ≤ (c:ℝ) := by exact_mod_cast (of_decide_eq_true large : scale+4 ≤ c)
      have hb := mul_le_mul_of_nonneg_left (Real.cos_le_one (2*Real.pi*(x-(t:ℝ))))
        (by norm_num [scale] : 0 ≤ (scale:ℝ))
      linarith
    · have domain : ((lo-t+shift : ℚ) : ℝ) ≤ x-(t:ℝ)+shift ∧ x-(t:ℝ)+shift ≤ ((hi-t+shift : ℚ) : ℝ) := by
        push_cast
        constructor <;> linarith [hx.1,hx.2]
      have ub := (Exact.Interval.UnitTurnCosine.sound _ _ _ _ wrapped _ domain).2
      rw [show 2*Real.pi*(x-(t:ℝ)+shift) = 2*Real.pi*(x-(t:ℝ))+(shift:ℝ)*(2*Real.pi) by ring,
        Real.cos_add_int_mul_two_pi] at ub
      norm_num [scale] at ub ⊢
      linarith
  rw [← boundaryPoint_dot] at lim
  dsimp [dot] at lim
  nlinarith only [ex,ey,lim]

end DiskCovering.N29.Lower.B17.B17Unit22.Sector
