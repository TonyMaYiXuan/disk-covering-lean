module

public import DiskCovering.N29.Lower.B17.SecondFrontierTurn
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.Radial.DiskRadialShadow

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
open Geometry.Basic (length length_nonneg length_sq sqDist_eq vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
noncomputable section
def outerRadius : ℚ := 3609/800
def innerRadius : ℚ := 2009/800
def radiusOf (inner : Bool) : ℚ := if inner then innerRadius else outerRadius
def maxLeg : ℚ := outerRadius*upperBound
def gapPrice : ℚ := 71151/1000000
def eps (inner : Bool) : ℚ := if inner then 172059/1000000 else 0

private theorem radius_pos (i : Bool) : 0<(radiusOf i:ℝ) := by cases i <;> norm_num [radiusOf,outerRadius,innerRadius]
theorem leg_nonnegative : 0≤(maxLeg:ℝ) := by norm_num [maxLeg,upperBound,outerRadius]

def cosLimit (i j : Bool) (k : Nat) : ℚ :=
  (radiusOf i^2+radiusOf j^2-(k*maxLeg)^2)/(2*radiusOf i*radiusOf j)
def arcTest (i j : Bool) (k : Nat) (t : ℚ) :=
  decide (0≤t ∧ t≤1/2) && Exact.Interval.RationalTrig.checkCosTurn t (-2) (cosLimit i j k-1/10^16)

theorem principal_bound {i j : Bool} {k : Nat} {t : ℚ} {α β : ℝ} {x y : Point}
    (check : arcTest i j k t=true)
    (left : x=vsmul (radiusOf i:ℝ) (boundaryPoint α)) (right : y=vsmul (radiusOf j:ℝ) (boundaryPoint β))
    (short : length (vsub x y)≤(k:ℝ)*(maxLeg:ℝ)) (principal : |β-α|≤1/2) : |β-α|≤(t:ℝ) := by
  obtain ⟨bounds,ok⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨t0,_⟩ := of_decide_eq_true bounds
  have pos := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (radius_pos i)) (radius_pos j)
  have price := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ ok).2
  have limit : Real.cos (2*Real.pi*t)<(cosLimit i j k:ℝ) := by push_cast at price;linarith only [price]
  have valid := (lt_div_iff₀ pos).mp (show Real.cos (2*Real.pi*t)<
      ((radiusOf i:ℝ)^2+(radiusOf j:ℝ)^2-((k:ℝ)*(maxLeg:ℝ))^2)/(2*(radiusOf i:ℝ)*(radiusOf j:ℝ)) by
    simpa only [cosLimit,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_pow,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat] using limit)
  have sq := (sq_le_sq₀ (length_nonneg _) (mul_nonneg (Nat.cast_nonneg _) leg_nonnegative)).mpr short
  rw [length_sq] at sq
  change sqDist x y≤_ at sq
  have law : sqDist x y=(radiusOf i:ℝ)^2+(radiusOf j:ℝ)^2-
      2*(radiusOf i:ℝ)*(radiusOf j:ℝ)*Real.cos (2*Real.pi*(β-α)) := by
    change x=Geometry.Wheel.PolarChordDistance.polarPoint (radiusOf i) (2*Real.pi*α) at left
    change y=Geometry.Wheel.PolarChordDistance.polarPoint (radiusOf j) (2*Real.pi*β) at right
    rw [left,right,sqDist_eq,Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint,Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint,
      Geometry.Wheel.PolarChordDistance.dot_polarPoint,show 2*Real.pi*β-2*Real.pi*α=2*Real.pi*(β-α) by ring];ring
  rw [law] at sq
  by_contra! far
  have mul0 : 0≤2*Real.pi := by positivity
  have monotone := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg mul0 (show 0≤(t:ℝ) by exact_mod_cast t0))
      (show 2*Real.pi*|β-α|≤Real.pi by nlinarith only [mul_le_mul_of_nonneg_left principal mul0])
      (mul_le_mul_of_nonneg_left far.le mul0)
  have absarg : 2*Real.pi*|β-α|=|2*Real.pi*(β-α)| := by rw [abs_mul,abs_of_nonneg mul0]
  rw [absarg,Real.cos_abs] at monotone
  have scaled := mul_le_mul_of_nonneg_left monotone pos.le
  nlinarith only [sq,valid,scaled]

theorem nearest_integer (v : ℝ) : ∃ k : ℤ, |v-(k:ℝ)|≤1/2 := by
  let k : ℤ := ⌊v+1/2⌋
  have l := Int.floor_le (v+1/2)
  have h := Int.lt_floor_add_one (v+1/2)
  refine ⟨k,abs_le.mpr ⟨?_,?_⟩⟩ <;> dsimp only [k] <;> linarith only [l,h]

theorem modulo_bound {i j : Bool} {k : Nat} {t : ℚ} {α β : ℝ} {x y : Point}
    (check : arcTest i j k t=true)
    (left : x=vsmul (radiusOf i:ℝ) (boundaryPoint α)) (right : y=vsmul (radiusOf j:ℝ) (boundaryPoint β))
    (short : length (vsub x y)≤(k:ℝ)*(maxLeg:ℝ)) : ∃ m : ℤ, |β-α-(m:ℝ)|≤(t:ℝ) := by
  obtain ⟨m,small⟩ := nearest_integer (β-α)
  have shift : boundaryPoint (β-(m:ℝ))=boundaryPoint β := by
    simpa only [Int.cast_neg,sub_eq_add_neg] using Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift β (-m)
  have h := principal_bound (α:=α) (β:=β-m) check left (by rwa [shift]) short
      (by rw [show β-(m:ℝ)-α=β-α-m by ring];exact small)
  exact ⟨m,by simpa only [show β-(m:ℝ)-α=β-α-m by ring] using h⟩

theorem lifted_bound {s t charge : ℚ} {θ : ℝ} (m : ℤ)
    (peak : θ≤(s:ℝ)) (short : ∃ j : ℤ, |θ-(j:ℝ)|≤(t:ℝ))
    (base : s+t<(m:ℚ)+1) (paid : min s (t+(m:ℚ))≤charge) : θ≤(charge:ℝ) := by
  obtain ⟨j,hj⟩ := short
  obtain ⟨lo,hi⟩ := abs_le.mp hj
  have top : (s:ℝ)+(t:ℝ)<(m:ℝ)+1 := by exact_mod_cast base
  have jsmall : j<m+1 := by exact_mod_cast (show (j:ℝ)<(m:ℝ)+1 by linarith only [lo,peak,top])
  have jm : (j:ℝ)≤(m:ℝ) := by exact_mod_cast (show j≤m by omega)
  have cap : θ≤(t:ℝ)+(m:ℝ) := by linarith only [hi,jm]
  exact (le_min peak cap).trans (by exact_mod_cast paid)

def coarse (s t : Nat) : ℚ := ((t/17:Nat):ℚ)-((s/17:Nat):ℚ)-
    (if t%17<s%17 then 1 else 0)+min 1 ((((t%17+17-s%17)%17:Nat):ℚ)*gapPrice)

private theorem reduce_lift {p : Nat→Point} {u : Nat→ℝ} (H : DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk.Lift p u) (n : Nat) :
    u n=u (n%17)+(n/17:Nat) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n<17
    · simp [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
    have lt : n-17<n := by omega
    have periodic := H.period (n-17)
    rw [show n-17+17=n by omega,ih _ lt] at periodic
    rw [show (n-17)%17=n%17 by omega] at periodic
    rw [show n/17=(n-17)/17+1 by omega];push_cast;linarith only [periodic]

theorem reference_bound {p : Nat→Point} {u : Nat→ℝ} (H : DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk.Lift p u) (s t : Nat) :
    u t-u s≤(coarse s t:ℝ) := by
  let i := s%17;let j := t%17
  have i0 : i<17 := Nat.mod_lt _ (by decide)
  have j0 : j<17 := Nat.mod_lt _ (by decide)
  have cap (k : Nat) : u (k+1)-u k≤(gapPrice:ℝ) := (H.gap k).2.trans (by norm_num [turnCap,gapPrice])
  have period : u 17=u 0+1 := H.period 0
  have h := Geometry.FiniteComplex.FiniteRodArc.lift_forward_upper u 17 (gapPrice:ℝ) (by decide) period (fun k _=>cap k) i j i0 j0
  have monotone : Monotone u := monotone_nat_of_le_succ (fun k=>by linarith only [(H.gap k).1])
  have once : u j-u i+(if j< i then 1 else 0)≤1 := by
    split
    next l => linarith only [monotone l.le]
    next _ => linarith only [monotone (show j≤17 by omega),monotone (show 0≤ i by omega),period]
  have both := le_min once h
  unfold coarse;push_cast
  rw [reduce_lift H t,reduce_lift H s]
  change u j+((t/17:ℕ):ℝ)-(u i+((s/17:ℕ):ℝ)) ≤ _
  by_cases order : (j < i)
  · have original : t%17<s%17 := order
    rw [ite_eq_left order] at both
    rw [ite_eq_left original]
    norm_num only [Rat.cast_one,Nat.cast_one]
    linarith only [both]
  · have original : ¬(t%17<s%17) := order
    rw [ite_eq_right order] at both
    rw [ite_eq_right original]
    norm_num only [Rat.cast_zero,Nat.cast_zero]
    linarith only [both]
end
end DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
