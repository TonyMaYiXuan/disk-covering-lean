module

public import DiskCovering.N20.Lower.Classification.ActualEntrance
public import DiskCovering.N20.Lower.Residual.Transport
public import DiskCovering.Geometry.Wheel.PolarChordDistance

@[expose] public section

/-! Real responsibility angles and the actual two-, four- and six-rod
paths.  Every path uses the same centers and the same face witnesses of a
single network realization.  Rational angle constants are outward bounds
proved by the existing exact sine certificates. -/

namespace DiskCovering.N20.Lower.Classification.AngularGeometry
open Geometry.Basic (Rotation length length_le_of_sq_le length_nonneg length_sq vsub)

open Geometry.UnitDiskVoronoi Residual.Forest DiskCovering.N20.Lower.Classification.LiteralTransport Geometry.Radial.RadialNormalization

def denominator : ℤ := 10000000
def oneArc : ℤ := 873043

def capNumerator (hops : ℕ) : ℤ :=
  if hops = 0 then 873043 else if hops = 1 then 1822179 else 3019184

def capQ (hops : ℕ) : ℚ := (capNumerator hops : ℚ) / denominator

noncomputable def cap (hops : ℕ) : ℝ := (capQ hops : ℝ)

theorem cap_bounds (k : ℕ) : 0 < cap k ∧ cap k < 1/2 := by
  unfold cap capQ capNumerator denominator
  split_ifs <;> norm_num

theorem cap_sine_margin {k : ℕ} (hk : k ≤ 2) :
    (k+1 : ℕ) * radiusUpper < Real.sin (Real.pi * cap k) := by
  have h := Bool.and_eq_true_iff.mp actual_angleChecks
  have h4 := (Exact.Interval.RationalTrig.sinTurnBounds_sound
    (fourRodUpperQ/2) (5416967/10^7) (5416969/10^7)
    (Bool.and_eq_true_iff.mp h.1).2).1
  have h6 := (Exact.Interval.RationalTrig.sinTurnBounds_sound
    (sixRodUpperQ/2) (8125447/10^7) (8125449/10^7) h.2).1
  have h4arg : 2*Real.pi*((fourRodUpperQ/2 : ℚ) : ℝ) =
      Real.pi * cap 1 := by
    norm_num [fourRodUpperQ, cap, capQ, capNumerator, denominator]
    ring
  have h6arg : 2*Real.pi*((sixRodUpperQ/2 : ℚ) : ℝ) =
      Real.pi * cap 2 := by
    norm_num [sixRodUpperQ, cap, capQ, capNumerator, denominator]
    ring
  rw [h4arg] at h4
  rw [h6arg] at h6
  have hkcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hkcases with rfl | rfl | rfl
  · have he : cap 0 = arcUpper := by
      norm_num [cap,capQ,capNumerator,denominator,arcUpper,arcUpperQ]
    rw [he]
    simpa using sin_arcUpper_gt_radiusUpper
  · have hlow : 2*radiusUpper < (5416967/10000000 : ℝ) := by
      norm_num [radiusUpper,radiusUpperQ]
    norm_num at h4 ⊢
    exact hlow.trans_le h4
  · have hlow : 3*radiusUpper < (8125447/10000000 : ℝ) := by
      norm_num [radiusUpper,radiusUpperQ]
    norm_num at h6 ⊢
    exact hlow.trans_le h6

/-- The lifted switches start at turn zero.  These are ordinary local arc
properties, not any of the domain matrix inequalities. -/
structure OrderedAngles {n : ℕ} (u : Fin n → ℝ) : Prop where
  monotone : Monotone (fullAngle u)
  last_le_one : fullAngle u (Fin.last n) ≤ 1
  successor : ∀ i : Fin n,
    fullAngle u i.succ - fullAngle u i.castSucc ≤ arcUpper
  closing : 1 - fullAngle u (Fin.last n) ≤ arcUpper

namespace OrderedAngles

variable {n : ℕ} {u : Fin n → ℝ} (h : OrderedAngles u)

include h in
theorem bounds (i : Fin (n+1)) : 0 ≤ fullAngle u i ∧ fullAngle u i ≤ 1 := by
  constructor
  · have hi := h.monotone (show (0 : Fin (n+1)) ≤ i by exact Fin.zero_le i)
    simpa [fullAngle] using hi
  · exact (h.monotone (Fin.le_last i)).trans h.last_le_one

include h in
theorem forward (i j : Fin (n+1)) (hij : i ≤ j) :
    fullAngle u j - fullAngle u i ≤ (j.val-i.val : ℕ)*arcUpper := by
  have aux : ∀ d : ℕ, ∀ a : ℕ, ∀ ha : a < n+1, ∀ had : a+d < n+1,
      fullAngle u ⟨a+d,had⟩ - fullAngle u ⟨a,ha⟩ ≤ (d : ℝ)*arcUpper := by
    intro d
    induction d with
    | zero => intro a ha had; simp
    | succ d ih =>
      intro a ha had
      have had' : a+d < n+1 := by omega
      have had'' : a+d < n := by omega
      have hp := ih a ha had'
      have hs := h.successor ⟨a+d,had''⟩
      have hs' : fullAngle u ⟨a+(d+1),had⟩ -
          fullAngle u ⟨a+d,had'⟩ ≤ arcUpper := by
        simpa only [Fin.succ_mk, Fin.castSucc_mk, Nat.add_assoc] using hs
      push_cast
      linarith
  have heq : i.val+(j.val-i.val) = j.val := Nat.add_sub_of_le hij
  have hx := aux (j.val-i.val) i.val i.isLt (by omega)
  simpa [heq] using hx

include h in
theorem backward (i j : Fin (n+1)) (hij : i ≤ j) :
    1 - (fullAngle u j - fullAngle u i) ≤
      (n+1-(j.val-i.val) : ℕ)*arcUpper := by
  have hi := h.forward 0 i (Fin.zero_le i)
  have hj := h.forward j (Fin.last n) (Fin.le_last j)
  have hc := h.closing
  have heq : n+1-(j.val-i.val) = (n-j.val)+1+i.val := by omega
  rw [heq]
  simp only [Fin.val_zero, Nat.sub_zero, fullAngle, Fin.cases_zero,
    sub_zero, Fin.val_last] at hi hj
  unfold fullAngle at hc ⊢
  push_cast
  linarith

include h in
theorem next_gap (i : Fin (n+1)) :
    fullAngle u (finRotate (n+1) i) - fullAngle u i ≤
      arcUpper - (if (finRotate (n+1) i).val = 0 then 1 else 0) := by
  have hv := Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i
  by_cases hi : i.val < n
  · have hnext : finRotate (n+1) i = (⟨i.val,hi⟩ : Fin n).succ := by
      apply Fin.ext
      rw [hv, Nat.mod_eq_of_lt (by omega)]
      rfl
    have hcast : (⟨i.val,hi⟩ : Fin n).castSucc = i := Fin.ext rfl
    rw [hnext]
    simpa [hcast] using h.successor ⟨i.val,hi⟩
  · have hi' : i = Fin.last n := Fin.ext (by simp; omega)
    have hnext : finRotate (n+1) i = 0 := by
      apply Fin.ext
      rw [hv]
      have hval : i.val = n := by omega
      simp [hval]
    rw [hnext,hi']
    simp only [fullAngle,Fin.cases_zero,Fin.val_zero,ite_true,zero_sub]
    have hc := h.closing
    unfold fullAngle at hc
    linarith

include h in
theorem next_reverse (i : Fin (n+1)) :
    fullAngle u i - fullAngle u (finRotate (n+1) i) ≤
      (if (finRotate (n+1) i).val = 0 then 1 else 0) := by
  have hv := Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i
  by_cases hi : i.val < n
  · have hval : (finRotate (n+1) i).val = i.val+1 := by
      rw [hv, Nat.mod_eq_of_lt (by omega)]
    have hm := h.monotone (show i ≤ finRotate (n+1) i by
      change i.val ≤ (finRotate (n+1) i).val
      omega)
    simp only [hval, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
    linarith
  · have hnext : finRotate (n+1) i = 0 := by
      apply Fin.ext
      rw [hv]
      have hval : i.val = n := by omega
      simp [hval]
    rw [hnext]
    simpa [fullAngle] using (h.bounds i).2

end OrderedAngles

/-- The first actual switch is the endpoint of responsibility arc zero.
Consequently normalization subtracts `turns 1`, not `turns 0`. -/
noncomputable def anglesOfTurns {n : ℕ} (t : Fin (n+2) → ℝ) : Fin n → ℝ :=
  fun i => t i.succ.succ-t (0 : Fin (n+1)).succ

theorem full_anglesOfTurns {n : ℕ} (t : Fin (n+2) → ℝ) (i : Fin (n+1)) :
    fullAngle (anglesOfTurns t) i = t i.succ-t (0 : Fin (n+1)).succ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [fullAngle]
  · rfl

theorem ordered_of_turns {n : ℕ} (t : Fin (n+2) → ℝ)
    (hmono : Monotone t) (hperiod : t (Fin.last (n+1)) = t 0+1)
    (hgap : ∀ i : Fin (n+1), t i.succ-t i.castSucc ≤ arcUpper) :
    OrderedAngles (anglesOfTurns t) := by
  have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext (by simp)
  have hzero : (0 : Fin (n+1)).castSucc = (0 : Fin (n+2)) := rfl
  have hbase : t (0 : Fin (n+2)) ≤ t (0 : Fin (n+1)).succ :=
    hmono (Fin.zero_le _)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    rw [full_anglesOfTurns,full_anglesOfTurns]
    apply sub_le_sub_right
    apply hmono
    change i.val+1 ≤ j.val+1
    exact Nat.add_le_add_right hij 1
  · rw [full_anglesOfTurns,hlast,hperiod]
    linarith
  · intro i
    rw [full_anglesOfTurns,full_anglesOfTurns]
    have heq : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
    rw [heq]
    linarith [hgap i.succ]
  · rw [full_anglesOfTurns,hlast,hperiod]
    have h := hgap 0
    rw [hzero] at h
    linarith

open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle in
noncomputable def cycleTurns {m : ℕ} {center : Fin m → Point}
    (C : BoundaryCycle center) (n : ℕ) (hcount : C.count = n+1) :
    Fin (n+2) → ℝ :=
  fun i => C.turns (Fin.cast (by omega) i)

open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle in
/-- The arc hypotheses above are derived from the actual prepared covering
and its actual cyclic responsibility decomposition. -/
theorem actual_cycle_ordered {m n : ℕ} {center : Fin m → Point} {r : ℝ}
    (C : BoundaryCycle center) (hcover : NormalizedCover center r)
    (hrU : r < radiusUpper) (hcount : C.count = n+1) :
    OrderedAngles (anglesOfTurns (cycleTurns C n hcount)) := by
  let t := cycleTurns C n hcount
  apply ordered_of_turns t
  · intro i j hij
    exact C.turns_strict.monotone (show
      Fin.cast (by omega : n+2 = C.count+1) i ≤
        Fin.cast (by omega : n+2 = C.count+1) j from hij)
  · have hl : Fin.cast (by omega : n+2 = C.count+1) (Fin.last (n+1)) =
        Fin.last C.count := Fin.ext (by simp)
    have hz : Fin.cast (by omega : n+2 = C.count+1) (0 : Fin (n+2)) =
        (0 : Fin (C.count+1)) := Fin.ext (by simp)
    simpa [t,cycleTurns,hl,hz] using C.period
  · intro i
    let k : Fin C.count := ⟨i.val,by have := i.isLt; omega⟩
    have hh := C.halfArc_le_arcsin hcover
      (hrU.trans radiusUpper_lt_half) k
    have hs := arcsin_le_pi_mul_arcUpper hcover.covering.1 hrU
    have he : C.halfArc k = Real.pi*(t i.succ-t i.castSucc) := by
      unfold BoundaryCycle.halfArc t cycleTurns
      congr 2
    rw [he] at hh
    nlinarith [Real.pi_pos]

noncomputable def turnRotation (a : ℝ) : Rotation :=
  ⟨Real.cos (2*Real.pi*a),-Real.sin (2*Real.pi*a),by
    simpa only [neg_sq] using Real.cos_sq_add_sin_sq (2*Real.pi*a)⟩

theorem turnRotation_boundaryPoint (a b : ℝ) :
    (turnRotation a).apply (boundaryPoint b) = boundaryPoint (b-a) := by
  have harg : 2*Real.pi*(b-a) = 2*Real.pi*b-2*Real.pi*a := by ring
  ext <;> simp [turnRotation,Geometry.Basic.Rotation.apply,boundaryPoint,harg,
    Real.cos_sub,Real.sin_sub] <;> ring

theorem normalized_turns {n : ℕ} (t : Fin (n+2) → ℝ) (i : Fin (n+1)) :
    (turnRotation (t (0 : Fin (n+1)).succ)).apply (boundaryPoint (t i.succ)) =
      boundaryPoint (fullAngle (anglesOfTurns t) i) := by
  rw [turnRotation_boundaryPoint,full_anglesOfTurns]

/-- The two endpoint sides name the actual left or right rod at each switch. -/
structure ShortPath (F : ℕ) where
  firstRight : Bool
  lastRight : Bool
  hops : List (Hop F)
  deriving DecidableEq, Repr

def endpoint {B F : ℕ} (G : Network 20 B F) (i : Fin B) (right : Bool) : Fin 20 :=
  G.owner (if right then finRotate B i else i)

def ShortPath.check {B F : ℕ} (G : Network 20 B F) (i j : Fin B)
    (p : ShortPath F) : Bool :=
  decide (p.hops.length ≤ 2) &&
    walkCheck G (endpoint G i p.firstRight) (endpoint G j p.lastRight) p.hops

theorem endpoint_rod {B F : ℕ} {G : Network 20 B F} {r : ℝ}
    (x : Realization G r) (hr : 0 ≤ r) (i : Fin B) (right : Bool) :
    length (vsub (x.anchor i) (x.center (endpoint G i right))) ≤ r := by
  apply length_le_of_sq_le hr
  cases right <;> simp only [endpoint, Bool.false_eq_true, ite_false, ite_true]
  · exact x.left_rod i
  · exact x.right_rod i

theorem ShortPath.distance {B F : ℕ} {G : Network 20 B F} {r : ℝ}
    (x : Realization G r) (hr : 0 ≤ r) (i j : Fin B) (p : ShortPath F)
    (hp : p.check G i j = true) :
    length (vsub (x.anchor i) (x.anchor j)) ≤
      (2*(p.hops.length+1) : ℕ)*r := by
  have hw := (Bool.and_eq_true_iff.mp hp).2
  have hleft := endpoint_rod x hr i p.firstRight
  have hright := endpoint_rod x hr j p.lastRight
  have hpath := walkCheck_sound x hr _ _ p.hops hw
  have ht₁ := point_distance_triangle (x.anchor i)
    (x.center (endpoint G i p.firstRight)) (x.anchor j)
  have ht₂ := point_distance_triangle (x.center (endpoint G i p.firstRight))
    (x.center (endpoint G j p.lastRight)) (x.anchor j)
  rw [point_distance_comm (x.center (endpoint G j p.lastRight)) (x.anchor j)] at ht₂
  push_cast at hpath ⊢
  nlinarith

/-- A path of at most six actual rods leaves only the forward or backward
short arc.  No branch is selected until an independent cyclic arc bound
rules out the other branch. -/
theorem short_chord {a b r : ℝ} {k : ℕ} (hk : k ≤ 2)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (hd : length (vsub (boundaryPoint a) (boundaryPoint b)) ≤
      (2*(k+1) : ℕ)*r) :
    b-a ≤ cap k ∨ 1-cap k ≤ b-a := by
  by_contra hnot
  have hmid : cap k < b-a ∧ b-a < 1-cap k := by
    push Not at hnot
    exact hnot
  have hc := cap_bounds k
  have hs := Geometry.Wheel.PolarChordDistance.sin_half_lower
    (v := 2*Real.pi*cap k) (eta := 2*Real.pi*(b-a))
    (by have := hc.1; positivity) (by nlinarith [Real.pi_pos,hc.2])
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hs' : Real.sin (Real.pi*cap k) ≤ Real.sin (Real.pi*(b-a)) := by
    convert hs using 1 <;> congr 1 <;> ring
  have hm := cap_sine_margin hk
  have hrm : (k+1 : ℕ)*r ≤ (k+1 : ℕ)*radiusUpper :=
    mul_le_mul_of_nonneg_left hrU (by positivity)
  have hstrict : (k+1 : ℕ)*r < Real.sin (Real.pi*(b-a)) :=
    (hrm.trans_lt hm).trans_le hs'
  rw [point_distance_comm] at hd
  have hsq := length_sq (vsub (boundaryPoint b) (boundaryPoint a))
  change length (vsub (boundaryPoint b) (boundaryPoint a))^2 =
    sqDist (boundaryPoint b) (boundaryPoint a) at hsq
  rw [boundaryPoint_chord_sq] at hsq
  have hn := length_nonneg (vsub (boundaryPoint b) (boundaryPoint a))
  have hp : 0 ≤ (k+1 : ℕ)*r := mul_nonneg (by positivity) hr
  have hprod := mul_pos (sub_pos.mpr hstrict)
    (show 0 < Real.sin (Real.pi*(b-a)) + (k+1 : ℕ)*r by linarith)
  simp only [Nat.cast_add,Nat.cast_one] at hprod hp
  push_cast at hd
  have hnonneg : 0 ≤ 2 * ((k : ℝ) + 1) * r := by positivity
  have hu := (sq_le_sq₀ hn hnonneg).mpr hd
  nlinarith only [hsq,hu,hprod]

theorem ShortPath.short_arc {n F : ℕ} {G : Network 20 (n+1) F} {r : ℝ}
    (x : Realization G r) (u : Fin n → ℝ) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (ha : ∀ i, x.anchor i = boundaryPoint (fullAngle u i))
    (i j : Fin (n+1)) (p : ShortPath F) (hp : p.check G i j = true) :
    fullAngle u j-fullAngle u i ≤ cap p.hops.length ∨
      1-cap p.hops.length ≤ fullAngle u j-fullAngle u i := by
  have hchecked := hp
  unfold ShortPath.check at hchecked
  have hk : p.hops.length ≤ 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hchecked).1
  have hd := p.distance x hr i j hp
  rw [ha i,ha j] at hd
  exact short_chord hk hr hrU hd

/-- The separate anchor-zero and remaining-angle interface used by every
forest theorem is definitionally the full angle interface above. -/
theorem full_anchor_angles {n F : ℕ} {G : Network 20 (n+1) F} {r : ℝ}
    (x : Realization G r) (u : Fin n → ℝ)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i)) :
    ∀ i, x.anchor i = boundaryPoint (fullAngle u i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [fullAngle,boundaryPoint] using hbase
  · simpa [fullAngle] using hangle j

end DiskCovering.N20.Lower.Classification.AngularGeometry
