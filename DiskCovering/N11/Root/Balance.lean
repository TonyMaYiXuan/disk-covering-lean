module

public import DiskCovering.N11.Lower.Candidate.BridgeContracts

@[expose] public section

/-! The exact KKT semantics for the fixed 57+53 variable system.

The finite root checker supplies a point satisfying these equations.  This
module records the fixed coordinate and multiplier ordering and derives the
candidate-flow facts from KKT stationarity; none of those facts is a field of
the finite certificate.
-/

namespace DiskCovering.N11.Root.RootBalance11
open Geometry.Basic (dot sqNorm vsmul vsub)
open Energy.Graph (divergence force_work_identity scalarDivergence weightedForce)

open scoped BigOperators
open Lower.Candidate Lower.Candidate.CandidateBridgeContracts11
noncomputable section

abbrev Node := Lower.Candidate.Node
abbrev Edge := Lower.Candidate.Edge
abbrev Anchor := Lower.Candidate.Anchor
abbrev Angle := Lower.Candidate.Angle

def fixedAnchorNode : Node := ⟨4, by omega⟩

def primalCount : ℕ := 57
def constraintCount : ℕ := 53
def totalKKTCount : ℕ := 110
def targetSquaredRadiusSlot : Fin 110 := ⟨56, by omega⟩

def circleMultiplierSlot (i : Fin 8) : Fin 110 := ⟨57 + i.val, by omega⟩
def rodMultiplierSlot (e : Edge) : Fin 110 := ⟨65 + e.val, by omega⟩

theorem kkt_dimensions : primalCount = 57 ∧ constraintCount = 53 ∧
    totalKKTCount = primalCount + constraintCount := by norm_num [primalCount,
      constraintCount, totalKKTCount]

theorem target_squared_radius_slot : targetSquaredRadiusSlot.val = 56 := rfl

theorem circle_multiplier_slot (i : Fin 8) :
    (circleMultiplierSlot i).val = 57 + i.val := rfl

theorem rod_multiplier_slot (e : Edge) :
    (rodMultiplierSlot e).val = 65 + e.val := rfl

theorem rod_multiplier_slots_endpoints :
    (rodMultiplierSlot (0 : Edge)).val = 65 ∧
    (rodMultiplierSlot (⟨44, by omega⟩ : Edge)).val = 109 := by
  constructor <;> simp [rodMultiplierSlot]

/-- Original KKT anchor-multiplier order: q₀,q₁,q₂,q₃,q₅,q₆,q₇,q₈. -/
def kktAnchorNode (i : Fin 8) : Node :=
  if h : i.val < 4 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

def kktAnchorSlot (v : Node) (hv : v.val < 9) (_h4 : v.val ≠ 4) : Fin 8 :=
  ⟨if v.val < 4 then v.val else v.val - 1, by
    by_cases h : v.val < 4 <;> simp [h] <;> omega⟩

theorem kktAnchorNode_slot (v : Node) (hv : v.val < 9) (h4 : v.val ≠ 4) :
    kktAnchorNode (kktAnchorSlot v hv h4) = v := by
  apply Fin.ext
  simp only [kktAnchorNode, kktAnchorSlot, Fin.val_mk]
  by_cases h : v.val < 4
  · simp [h]
  · have hv4 : 4 < v.val := by omega
    simp [h, show ¬ v.val - 1 < 4 by omega]
    omega

def rotatePoint (φ : ℝ) (p : Point) : Point :=
  (Real.cos φ * p.1 - Real.sin φ * p.2,
   Real.sin φ * p.1 + Real.cos φ * p.2)

def rotateConfiguration (φ : ℝ) (z : Node → Point) : Node → Point :=
  fun v => rotatePoint φ (z v)

def quarterTurn (p : Point) : Point := (-p.2, p.1)

/-- A semantic KKT point, separate from any finite certificate.  The 8 circle
multiplier slots and 45 rod multiplier slots follow the historical variable
layout; the 45 rod multipliers are exactly primal KKT indices 65…109. -/
structure KKTPoint where
  z : Node → Point
  t : ℝ
  circleMultiplier : Fin 8 → ℝ
  rodMultiplier : Edge → ℝ
  anchors_unit : ∀ i : Fin 8, sqNorm (z (kktAnchorNode i)) = 1
  rods_equal : ∀ e : Edge,
    sqDist (z (edges e).1) (z (edges e).2) = t
  t_stationary : ∑ e : Edge, rodMultiplier e = 1
  anchor_stationary : ∀ i : Fin 8,
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges rodMultiplier z) (kktAnchorNode i) +
        vsmul (circleMultiplier i) (z (kktAnchorNode i)) = (0, 0)
  free_stationary : ∀ v : Node, 9 ≤ v.val →
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges rodMultiplier z) v = (0, 0)

def KKTPoint.weights (p : KKTPoint) : Edge → ℝ := p.rodMultiplier

theorem KKTPoint.weight_sum (p : KKTPoint) :
    ∑ e : Edge, p.weights e = 1 := p.t_stationary

theorem KKTPoint.contacts (p : KKTPoint) :
    ∀ e : Edge, sqDist (p.z (edges e).1) (p.z (edges e).2) = p.t := p.rods_equal

theorem KKTPoint.free_balance (p : KKTPoint) :
    ∀ v, v ∉ anchorSet → balancedAt p.weights p.z v := by
  intro v hv
  have hv' : 9 ≤ v.val := by
    rw [mem_anchorSet_iff] at hv
    omega
  simpa [balancedAt, KKTPoint.weights] using p.free_stationary v hv'

theorem dot_quarterTurn (p : Point) : dot p (quarterTurn p) = 0 := by
  simp [dot, quarterTurn]
  ring

/-- Edge forces have zero total work against the rotational velocity field.
This is the missing tangent equation at the gauge-fixed anchor q₄; it follows
from antisymmetry of each rod force, without imposing stationarity at q₄. -/
theorem KKTPoint.rotation_work_zero (p : KKTPoint) :
    ∑ v : Node, dot
      (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges p.weights p.z) v)
      (quarterTurn (p.z v)) = 0 := by
  rw [force_work_identity]
  apply Finset.sum_eq_zero
  intro e _
  simp [weightedForce, KKTPoint.weights, vsmul, vsub, quarterTurn, dot]
  ring

theorem KKTPoint.fixed_anchor_quarter_turn_balance (p : KKTPoint) :
    dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges p.weights p.z) fixedAnchorNode)
      (quarterTurn (p.z fixedAnchorNode)) = 0 := by
  let X : ℝ := dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges p.weights p.z) fixedAnchorNode)
      (quarterTurn (p.z fixedAnchorNode))
  have hzero (v : Node) :
      dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges p.weights p.z) v) (quarterTurn (p.z v)) =
        if v = fixedAnchorNode then X else 0 := by
    by_cases hv : v = fixedAnchorNode
    · simp [hv, X]
    · by_cases ha : v.val < 9
      · have h4 : v.val ≠ 4 := by
          intro he
          apply hv
          apply Fin.ext
          exact he
        let i := kktAnchorSlot v ha h4
        have hnode := kktAnchorNode_slot v ha h4
        have hs := p.anchor_stationary i
        rw [hnode] at hs
        have ht := congrArg (fun q : Point => dot q (quarterTurn (p.z v))) hs
        have hperp : dot (vsmul (p.circleMultiplier i) (p.z v))
            (quarterTurn (p.z v)) = 0 := by
          simp [dot, vsmul, quarterTurn]
          ring
        have hsplit (a b c : Point) : dot (a + b) c = dot a c + dot b c := by
          simp [dot]
          ring
        rw [hsplit, hperp] at ht
        simp [dot] at ht
        simpa [hv, X, KKTPoint.weights, dot] using ht
      · have hfree : 9 ≤ v.val := by omega
        have hf : divergence (fun e => (edges e).1) (fun e => (edges e).2)
            (weightedForce edges p.weights p.z) v = (0, 0) := by
          simpa [KKTPoint.weights] using p.free_stationary v hfree
        rw [hf]
        simp [hv, dot, X]
  have hfun : (fun v : Node => dot
      (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges p.weights p.z) v) (quarterTurn (p.z v))) =
      (fun v => if v = fixedAnchorNode then X else 0) := funext hzero
  have hsum := p.rotation_work_zero
  rw [hfun] at hsum
  simp [X] at hsum
  exact hsum

theorem KKTPoint.fixed_anchor_tangent_balance (p : KKTPoint) (θ : Angle)
    (hanchor : p.z fixedAnchorNode = circlePoint θ ⟨4, by omega⟩) :
    dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges p.weights p.z) fixedAnchorNode)
      (-Real.sin (θ ⟨4, by omega⟩), Real.cos (θ ⟨4, by omega⟩)) = 0 := by
  have h := p.fixed_anchor_quarter_turn_balance
  rw [hanchor] at h
  simpa [circlePoint, quarterTurn, dot] using h

theorem KKTPoint.anchor_tangent_balance (p : KKTPoint) (θ : Angle)
    (hanchor : ∀ i : Anchor, p.z (anchorNode i) = circlePoint θ i) :
    ∀ i : Anchor,
      dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges p.weights p.z) (anchorNode i))
        (-Real.sin (θ i), Real.cos (θ i)) = 0 := by
  intro i
  by_cases hi : i.val = 4
  · have hiz : anchorNode i = fixedAnchorNode := by
      apply Fin.ext
      exact hi
    rw [hiz]
    have hq : p.z fixedAnchorNode = circlePoint θ i := by
      rw [← hiz]
      exact hanchor i
    have hrot := p.fixed_anchor_quarter_turn_balance
    rw [hq] at hrot
    simpa [circlePoint, quarterTurn, dot, KKTPoint.weights] using hrot
  · have hlt : (anchorNode i).val < 9 := i.isLt
    have hne : (anchorNode i).val ≠ 4 := hi
    have hs := p.anchor_stationary (kktAnchorSlot (anchorNode i) hlt hne)
    have hnode := kktAnchorNode_slot (anchorNode i) hlt hne
    rw [hnode] at hs
    have hq : p.z (anchorNode i) = circlePoint θ i := hanchor i
    rw [hq] at hs
    have ht : (-Real.sin (θ i), Real.cos (θ i)) =
        quarterTurn (circlePoint θ i) := by
      simp [quarterTurn, circlePoint]
    rw [ht]
    have hd := congrArg (fun q : Point => dot q (quarterTurn (circlePoint θ i))) hs
    have hsplit (a b c : Point) : dot (a + b) c = dot a c + dot b c := by
      simp [dot]
      ring
    rw [hsplit] at hd
    have hperp : dot (vsmul (p.circleMultiplier
        (kktAnchorSlot (anchorNode i) hlt hne)) (circlePoint θ i))
        (quarterTurn (circlePoint θ i)) = 0 := by
      simp [dot, vsmul, quarterTurn, circlePoint]
      ring
    rw [hperp] at hd
    simp [dot] at hd
    simpa [KKTPoint.weights, dot] using hd

private theorem scalarDivergence_smul (source target : Edge → Node)
    (f : Edge → ℝ) (a : ℝ) (v : Node) :
    scalarDivergence source target (fun e => a * f e) v =
      a * scalarDivergence source target f v := by
  unfold scalarDivergence
  have h (c : Prop) [Decidable c] (x : ℝ) :
      (if c then a * x else 0) = a * (if c then x else 0) := by
    by_cases hc : c <;> simp [hc]
  simp_rw [h]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem scalarDivergence_add (source target : Edge → Node)
    (f g : Edge → ℝ) (v : Node) :
    scalarDivergence source target (fun e => f e + g e) v =
      scalarDivergence source target f v + scalarDivergence source target g v := by
  unfold scalarDivergence
  have h (c : Prop) [Decidable c] (x y : ℝ) :
      (if c then x + y else 0) = (if c then x else 0) + (if c then y else 0) := by
    by_cases hc : c <;> simp [hc]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

private theorem scalarDivergence_sub (source target : Edge → Node)
    (f g : Edge → ℝ) (v : Node) :
    scalarDivergence source target (fun e => f e - g e) v =
      scalarDivergence source target f v - scalarDivergence source target g v := by
  unfold scalarDivergence
  have h (c : Prop) [Decidable c] (x y : ℝ) :
      (if c then x - y else 0) = (if c then x else 0) - (if c then y else 0) := by
    by_cases hc : c <;> simp [hc]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

private theorem rotatePoint_add (φ : ℝ) (p q : Point) :
    rotatePoint φ (p + q) = rotatePoint φ p + rotatePoint φ q := by
  apply Prod.ext
  · simp only [rotatePoint, Prod.fst_add, Prod.snd_add]
    ring
  · simp only [rotatePoint, Prod.fst_add, Prod.snd_add]
    ring

private theorem rotatePoint_zero (φ : ℝ) : rotatePoint φ (0, 0) = (0, 0) := by
  simp [rotatePoint]

theorem rotate_divergence (φ : ℝ) (force : Edge → Point) (v : Node) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (fun e => rotatePoint φ (force e)) v =
    rotatePoint φ (divergence (fun e => (edges e).1) (fun e => (edges e).2) force v) := by
  apply Prod.ext
  · change scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
      (fun e => Real.cos φ * (force e).1 - Real.sin φ * (force e).2) v =
        Real.cos φ * scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
          (fun e => (force e).1) v -
        Real.sin φ * scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
          (fun e => (force e).2) v
    rw [scalarDivergence_sub, scalarDivergence_smul, scalarDivergence_smul]
  · change scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
      (fun e => Real.sin φ * (force e).1 + Real.cos φ * (force e).2) v =
        Real.sin φ * scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
          (fun e => (force e).1) v +
        Real.cos φ * scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
          (fun e => (force e).2) v
    rw [scalarDivergence_add, scalarDivergence_smul, scalarDivergence_smul]

theorem rotatePoint_vsub (φ : ℝ) (p q : Point) :
    vsub (rotatePoint φ p) (rotatePoint φ q) = rotatePoint φ (vsub p q) := by
  apply Prod.ext
  · simp only [vsub, rotatePoint]
    ring
  · simp only [vsub, rotatePoint]
    ring

theorem rotatePoint_vsmul (φ a : ℝ) (p : Point) :
    vsmul a (rotatePoint φ p) = rotatePoint φ (vsmul a p) := by
  apply Prod.ext
  · simp only [vsmul, rotatePoint]
    ring
  · simp only [vsmul, rotatePoint]
    ring

theorem rotatePoint_sqDist (φ : ℝ) (p q : Point) :
    sqDist (rotatePoint φ p) (rotatePoint φ q) = sqDist p q := by
  change sqNorm (vsub (rotatePoint φ p) (rotatePoint φ q)) = sqNorm (vsub p q)
  rw [rotatePoint_vsub]
  simp [sqNorm, rotatePoint, vsub]
  nlinarith [Real.sin_sq_add_cos_sq φ]

theorem rotatePoint_norm (φ : ℝ) (p : Point) :
    sqNorm (rotatePoint φ p) = sqNorm p := by
  simp [sqNorm, rotatePoint]
  nlinarith [Real.sin_sq_add_cos_sq φ]

theorem rotate_weightedForce (φ : ℝ) (w : Edge → ℝ) (z : Node → Point) (e : Edge) :
    weightedForce edges w (rotateConfiguration φ z) e =
      rotatePoint φ (weightedForce edges w z e) := by
  simp only [weightedForce, rotateConfiguration, rotatePoint_vsub, rotatePoint_vsmul]

def KKTPoint.rotate (φ : ℝ) (p : KKTPoint) : KKTPoint where
  z := rotateConfiguration φ p.z
  t := p.t
  circleMultiplier := p.circleMultiplier
  rodMultiplier := p.rodMultiplier
  anchors_unit := by
    intro i
    change sqNorm (rotatePoint φ (p.z (kktAnchorNode i))) = 1
    rw [rotatePoint_norm]
    exact p.anchors_unit i
  rods_equal := by
    intro e
    change sqDist (rotatePoint φ (p.z (edges e).1))
      (rotatePoint φ (p.z (edges e).2)) = p.t
    rw [rotatePoint_sqDist]
    exact p.rods_equal e
  t_stationary := p.t_stationary
  anchor_stationary := by
    intro i
    have hforce : weightedForce edges p.rodMultiplier (rotateConfiguration φ p.z) =
        fun e => rotatePoint φ (weightedForce edges p.rodMultiplier p.z e) := by
      funext e
      exact rotate_weightedForce φ p.rodMultiplier p.z e
    rw [hforce, rotate_divergence]
    change rotatePoint φ (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges p.rodMultiplier p.z) (kktAnchorNode i)) +
      vsmul (p.circleMultiplier i) (rotatePoint φ (p.z (kktAnchorNode i))) = (0, 0)
    rw [rotatePoint_vsmul]
    have h := congrArg (rotatePoint φ) (p.anchor_stationary i)
    rw [rotatePoint_add, rotatePoint_zero] at h
    exact h
  free_stationary := by
    intro v hv
    have hforce : weightedForce edges p.rodMultiplier (rotateConfiguration φ p.z) =
        fun e => rotatePoint φ (weightedForce edges p.rodMultiplier p.z e) := by
      funext e
      exact rotate_weightedForce φ p.rodMultiplier p.z e
    rw [hforce, rotate_divergence]
    have h := congrArg (rotatePoint φ) (p.free_stationary v hv)
    rw [rotatePoint_zero] at h
    exact h

theorem rotatePoint_circlePoint (φ : ℝ) (θ : ℝ) :
    rotatePoint (-φ) (Real.cos θ, Real.sin θ) =
      (Real.cos (θ - φ), Real.sin (θ - φ)) := by
  simp only [rotatePoint, Real.cos_neg, Real.sin_neg, Real.cos_sub, Real.sin_sub]
  ring_nf


end
end DiskCovering.N11.Root.RootBalance11
