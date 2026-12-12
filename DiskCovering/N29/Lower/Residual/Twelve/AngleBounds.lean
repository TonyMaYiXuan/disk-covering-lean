module

public import DiskCovering.N29.Lower.Residual.Twelve.AnglesData
public import DiskCovering.N29.Lower.Residual.Bridge.RingAngles
public import DiskCovering.Energy.Simplex.QuarticSimplex
public import DiskCovering.Exact.Interval.IntervalPolynomial
meta import DiskCovering.N29.Lower.Residual.Twelve.AnglesData
meta import DiskCovering.N29.Lower.Residual.Bridge.RingAngles
meta import DiskCovering.Energy.Simplex.QuarticSimplex
meta import DiskCovering.Exact.Interval.IntervalPolynomial

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles
open Exact.Interval
open scoped BigOperators
noncomputable section

inductive Kind | cubic | quartic | gram deriving DecidableEq, Repr

instance : Fintype Kind where
  elems := {.cubic, .quartic, .gram}
  complete := by intro k; cases k <;> simp

def degree : Kind→ℕ | .cubic => 3 | .quartic => 4 | .gram => 2
def powers (k : Kind) (m : Fin 16) : Vector ℚ 5 :=
  match k with | .cubic => cubicPower.get m | .quartic => quarticPower.get m | .gram => gramPower.get m
def coefficient (k : Kind) (m : Fin 16) (j : ℕ) : ℚ := if h : j<5 then (powers k m).get ⟨j,h⟩ else 0
def price (k : Kind) (m : Fin 16) (h : ℕ) : ℚ :=
  match k with
  | .cubic => (cubicPrice.get m).toArray.getD h 0
  | .quartic => (quarticPrice.get m).toArray.getD h 0
  | .gram => (gramPrice.get m).toArray.getD h 0

def polynomial (k : Kind) (m : Fin 16) (z : ℝ) := ∑ i : Fin 5,(coefficient k m i.val:ℝ)*z^i.val

def trigBox (m : Fin 16) (j : ℕ) : Bounds :=
  match j%4 with | 0 => negBounds (Bridge.Receiver.BridgeLeaf.Ring.cc m) | 1 => Bridge.Receiver.BridgeLeaf.Ring.ss m | 2 => Bridge.Receiver.BridgeLeaf.Ring.cc m | _ => negBounds (Bridge.Receiver.BridgeLeaf.Ring.ss m)
def trigReal (m : Fin 16) (j : ℕ) : ℝ :=
  match j%4 with | 0 => -Real.cos (Bridge.Receiver.BridgeLeaf.Ring.center m) | 1 => Real.sin (Bridge.Receiver.BridgeLeaf.Ring.center m)
                 | 2 => Real.cos (Bridge.Receiver.BridgeLeaf.Ring.center m) | _ => -Real.sin (Bridge.Receiver.BridgeLeaf.Ring.center m)
def tail : ℚ := Bridge.Receiver.BridgeLeaf.Ring.half.hi^8/40320
def coBox (k : Kind) (m : Fin 16) (j : ℕ) : Bounds :=
  if j=0 then subBounds (subBounds (pointBounds 1) (Bridge.Receiver.BridgeLeaf.Ring.cc m)) (pointBounds (coefficient k m 0+tail))
  else subBounds (scaleBounds (mulBounds (trigBox m j) (nonnegativePowBounds Bridge.Receiver.BridgeLeaf.Ring.half j)) (1/(Nat.factorial j:ℚ)))
    (pointBounds (coefficient k m j))
def coReal (k : Kind) (m : Fin 16) (j : ℕ) : ℝ :=
  if j=0 then 1-Real.cos (Bridge.Receiver.BridgeLeaf.Ring.center m)-((coefficient k m 0+tail:ℚ):ℝ)
  else trigReal m j*Bridge.Receiver.BridgeLeaf.Ring.H^j*(1/(Nat.factorial j:ℝ))-(coefficient k m j:ℝ)
def indices : List ℕ := [0,1,2,3,4,5,6,7]
def leaf (k : Kind) (m : Fin 16) (l h : ℚ) := decide
  (0≤(Exact.Interval.IntervalPolynomial.enclose (indices.map (coBox k m)) ⟨l,h⟩).lo)
def tree (k : Kind) (m : Fin 16) : ℕ→ℚ→ℚ→Bool
  | 0,l,h => leaf k m l h
  | n+1,l,h => if leaf k m l h then true else
      let mid := (l+h)/2
      tree k m n l mid && tree k m n mid h

theorem coefficient_valid (k : Kind) (m : Fin 16) (j : ℕ) : Contains (coBox k m j) (coReal k m j) := by
  obtain ⟨c,s⟩ := Bridge.Receiver.BridgeLeaf.Ring.trig_sound m
  by_cases eq : j=0
  · simpa only [coBox,coReal,ite_eq_left eq,Rat.cast_one] using subBounds_contains
      (subBounds_contains (pointBounds_contains 1) c) (pointBounds_contains (coefficient k m 0+tail))
  · have signed : Contains (trigBox m j) (trigReal m j) := by
      rcases (show j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 by omega) with x|x|x|x
      · simpa only [trigBox,trigReal,x] using negBounds_contains c
      · simpa only [trigBox,trigReal,x] using s
      · simpa only [trigBox,trigReal,x] using c
      · simpa only [trigBox,trigReal,x] using negBounds_contains s
    have H := nonnegativePowBounds_contains (by norm_num [Bridge.Receiver.BridgeLeaf.Ring.half,DiskCovering.Energy.Analytic.GapSimplex.piLower,Bridge.Receiver.BridgeLeaf.Ring.slack,DiskCovering.N29.Lower.Classification.arcTurnCap])
      Bridge.Receiver.BridgeLeaf.Ring.half_sound j
    simpa only [coBox,coReal,ite_eq_right eq,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using
      subBounds_contains (scaleBounds_contains (mulBounds_contains signed H) (1/(Nat.factorial j:ℚ)))
        (pointBounds_contains (coefficient k m j))

private theorem leaf_sound {k : Kind} {m : Fin 16} {l h : ℚ} {z : ℝ}
    (pass : leaf k m l h=true) (hz : Contains ⟨l,h⟩ z) :
    0≤Exact.Interval.IntervalPolynomial.evaluate (indices.map (coReal k m)) z := by
  have hs (I : List ℕ) : List.Forall₂ Contains (I.map (coBox k m)) (I.map (coReal k m)) := by
    induction I with
    | nil => exact .nil
    | cons a as ih => exact .cons (coefficient_valid _ _ _) ih
  have non : (0:ℚ)≤(Exact.Interval.IntervalPolynomial.enclose (indices.map (coBox k m)) ⟨l,h⟩).lo := of_decide_eq_true pass
  exact (show (0:ℝ)≤((Exact.Interval.IntervalPolynomial.enclose (indices.map (coBox k m)) ⟨l,h⟩).lo:ℝ) by exact_mod_cast non).trans
    (Exact.Interval.IntervalPolynomial.enclose_sound (hs indices) hz).1

private theorem tree_sound {k : Kind} {m : Fin 16} {l h : ℚ} {z : ℝ} {n : ℕ}
    (pass : tree k m n l h=true) (hz : Contains ⟨l,h⟩ z) :
    0≤Exact.Interval.IntervalPolynomial.evaluate (indices.map (coReal k m)) z := by
  induction n generalizing l h with
  | zero => exact leaf_sound pass hz
  | succ n ih =>
    by_cases ok : leaf k m l h=true
    · exact leaf_sound ok hz
    · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp
        (show (tree k m n l ((l+h)/2) && tree k m n ((l+h)/2) h)=true by simpa only [tree,ok,Bool.false_eq_true,ite_false] using pass)
      by_cases side : z≤(((l+h)/2:ℚ):ℝ)
      · exact ih left ⟨hz.1,side⟩
      · exact ih right ⟨le_of_not_ge side,hz.2⟩

theorem guards : ∀ k m,tree k m 23 (-1) 1=true := by native_decide

/-- Degree 2, 3 and 4 source angular polynomials all lie below the true
chord-energy function on the continuous interval, including every
curvature-support Gram mode. -/
theorem certified_offset_of_bound (k : Kind) (m : Fin 16) {z : ℝ} (hz : |z|≤1) (offset : ℚ)
    (box : (offset:ℝ)≤Exact.Interval.IntervalPolynomial.evaluate (indices.map (coReal k m)) z) :
    polynomial k m z+(offset:ℝ)≤1-Real.cos (Bridge.Receiver.BridgeLeaf.Ring.center m+Bridge.Receiver.BridgeLeaf.Ring.H*z) := by
  have a := (abs_le.mp (DiskCovering.Energy.Analytic.TrigonometricQuartic.seventh_error (Bridge.Receiver.BridgeLeaf.Ring.center m) (Bridge.Receiver.BridgeLeaf.Ring.H*z))).2
  have bound : |Bridge.Receiver.BridgeLeaf.Ring.H*z|≤(Bridge.Receiver.BridgeLeaf.Ring.half.hi:ℝ) := by
    rw [abs_mul,abs_of_nonneg Bridge.Receiver.BridgeLeaf.Ring.hp]
    exact (mul_le_of_le_one_right Bridge.Receiver.BridgeLeaf.Ring.hp hz).trans Bridge.Receiver.BridgeLeaf.Ring.half_sound.2
  have rest : |Bridge.Receiver.BridgeLeaf.Ring.H*z|^8/40320≤(tail:ℝ) := by
    unfold tail; push_cast; gcongr
  have id : Exact.Interval.IntervalPolynomial.evaluate (indices.map (coReal k m)) z =
      1-DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh (Bridge.Receiver.BridgeLeaf.Ring.center m) (Bridge.Receiver.BridgeLeaf.Ring.H*z)-(tail:ℝ)-polynomial k m z := by
    have zero (a : ℕ) (q : 5≤a) : coefficient k m a=0 := by simp [coefficient,not_lt.mpr q]
    norm_num [Exact.Interval.IntervalPolynomial.evaluate,indices,coReal,trigReal,polynomial,Fin.sum_univ_succ,
      DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh,Nat.factorial,zero 5 (by decide),zero 6 (by decide),zero 7 (by decide)]; ring
  rw [id] at box
  linarith only [box,rest,a]

theorem certified (k : Kind) (m : Fin 16) {z : ℝ} (hz : |z|≤1) :
    polynomial k m z≤1-Real.cos (Bridge.Receiver.BridgeLeaf.Ring.center m+Bridge.Receiver.BridgeLeaf.Ring.H*z) := by
  have box := tree_sound (guards k m) (z:=z) (by simpa [Contains] using abs_le.mp hz)
  have hbox : ((0 : ℚ) : ℝ) ≤ Exact.Interval.IntervalPolynomial.evaluate (indices.map (coReal k m)) z := by
    simpa only [Rat.cast_zero] using box
  simpa only [Rat.cast_zero,add_zero] using certified_offset_of_bound k m hz 0 hbox

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles
