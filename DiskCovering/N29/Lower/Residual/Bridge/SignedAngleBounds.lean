module

public import DiskCovering.N29.Lower.Residual.Bridge.NinthTaylor
public import DiskCovering.N29.Lower.Residual.Bridge.ChordChannelData
public import DiskCovering.N29.Lower.Residual.Twelve.AngleBounds
meta import DiskCovering.N29.Lower.Residual.Bridge.NinthTaylor
meta import DiskCovering.N29.Lower.Residual.Bridge.ChordChannelData
meta import DiskCovering.N29.Lower.Residual.Twelve.AngleBounds

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords
open Exact.Interval
open Twelve.Receiver.BridgeLeaf.Angles (Kind degree)
open scoped BigOperators
noncomputable section

structure Chart where
  k : Kind
  phase : Fin 4
  deriving DecidableEq, Fintype

def unpacked := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode numerator).getD #[]
def entry (k : Chart) (m : Fin 16) (i : ℕ) : ℚ :=
  (unpacked.getD (10*(16*(4*(degree k.k-2)+k.phase.val)+m.val)+i) 0:ℚ)/denominator
def credit : ℚ := 201/10^8
def price (k : Chart) (m : Fin 16) (h : ℕ) : ℚ := entry k m h+credit
def coefficient (k : Chart) (m : Fin 16) (h : ℕ) : ℚ := if h<5 then entry k m (5+h)+(if h=0 then credit else 0) else 0

def offset (k : Chart) : ℝ := ![0,Real.pi,Real.pi/2,-Real.pi/2] k.phase
def base (k : Chart) : ℚ := ![0,-2,-1,-1] k.phase
def center (k : Chart) (m : Fin 16) := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.center m+offset k
def cc (k : Chart) (m : Fin 16) : Bounds :=
  ![DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.cc m,negBounds (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.cc m),negBounds (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.ss m),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.ss m] k.phase
def ss (k : Chart) (m : Fin 16) : Bounds :=
  ![DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.ss m,negBounds (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.ss m),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.cc m,negBounds (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.cc m)] k.phase

theorem trig_sound (k : Chart) (m : Fin 16) : Contains (cc k m) (Real.cos (center k m)) ∧
    Contains (ss k m) (Real.sin (center k m)) := by
  obtain ⟨c,s⟩ := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.trig_sound m
  rcases k with ⟨k,x⟩;fin_cases x
  all_goals simp [cc,ss,center,offset,Real.cos_add,Real.sin_add,neg_div]
  all_goals first | exact ⟨c,s⟩ | exact ⟨negBounds_contains c,negBounds_contains s⟩ |
    exact ⟨negBounds_contains s,c⟩ | exact ⟨s,negBounds_contains c⟩

def polynomial (k : Chart) (m : Fin 16) (z : ℝ) := ∑ i : Fin 5,(coefficient k m i.val:ℝ)*z^i.val

def trigBox (k : Chart) (m : Fin 16) (j : ℕ) : Bounds :=
  match j%4 with | 0 => negBounds (cc k m) | 1 => ss k m | 2 => cc k m | _ => negBounds (ss k m)
def trigReal (k : Chart) (m : Fin 16) (j : ℕ) : ℝ :=
  match j%4 with | 0 => -Real.cos (center k m) | 1 => Real.sin (center k m)
                 | 2 => Real.cos (center k m) | _ => -Real.sin (center k m)
def tail : ℚ := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.half.hi^10/3628800
def coBox (k : Chart) (m : Fin 16) (j : ℕ) : Bounds :=
  if j=0 then subBounds (subBounds (pointBounds 1) (cc k m)) (pointBounds (coefficient k m 0+tail))
  else subBounds (scaleBounds (mulBounds (trigBox k m j) (nonnegativePowBounds DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.half j)) (1/(Nat.factorial j:ℚ)))
    (pointBounds (coefficient k m j))
def coReal (k : Chart) (m : Fin 16) (j : ℕ) : ℝ :=
  if j=0 then 1-Real.cos (center k m)-((coefficient k m 0+tail:ℚ):ℝ)
  else trigReal k m j*DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.H^j*(1/(Nat.factorial j:ℝ))-(coefficient k m j:ℝ)
def indices : List ℕ := [0,1,2,3,4,5,6,7,8,9]
def leaf (k : Chart) (m : Fin 16) (l h : ℚ) := decide
  (0≤(Exact.Interval.IntervalPolynomial.enclose (indices.map (coBox k m)) ⟨l,h⟩).lo)
def tree (k : Chart) (m : Fin 16) : ℕ→ℚ→ℚ→Bool
  | 0,l,h => leaf k m l h
  | n+1,l,h => if leaf k m l h then true else
      let mid := (l+h)/2
      tree k m n l mid && tree k m n mid h

private theorem valid (k : Chart) (m : Fin 16) (j : ℕ) : Contains (coBox k m j) (coReal k m j) := by
  obtain ⟨c,s⟩ := trig_sound k m
  by_cases eq : j=0
  · simpa only [coBox,coReal,ite_eq_left eq,Rat.cast_one] using subBounds_contains
      (subBounds_contains (pointBounds_contains 1) c) (pointBounds_contains (coefficient k m 0+tail))
  · have signed : Contains (trigBox k m j) (trigReal k m j) := by
      rcases (show j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 by omega) with x|x|x|x
      · simpa only [trigBox,trigReal,x] using negBounds_contains c
      · simpa only [trigBox,trigReal,x] using s
      · simpa only [trigBox,trigReal,x] using c
      · simpa only [trigBox,trigReal,x] using negBounds_contains s
    have H := nonnegativePowBounds_contains (by norm_num [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.half,DiskCovering.Energy.Analytic.GapSimplex.piLower,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.slack,DiskCovering.N29.Lower.Classification.arcTurnCap])
      DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.half_sound j
    simpa only [coBox,coReal,ite_eq_right eq,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using
      subBounds_contains (scaleBounds_contains (mulBounds_contains signed H) (1/(Nat.factorial j:ℚ)))
        (pointBounds_contains (coefficient k m j))

private theorem leaf_sound {k : Chart} {m : Fin 16} {l h : ℚ} {z : ℝ}
    (pass : leaf k m l h=true) (hz : Contains ⟨l,h⟩ z) :
    0≤Exact.Interval.IntervalPolynomial.evaluate (indices.map (coReal k m)) z := by
  have hs (I : List ℕ) : List.Forall₂ Contains (I.map (coBox k m)) (I.map (coReal k m)) := by
    induction I with
    | nil => exact .nil
    | cons a as ih => exact .cons (valid _ _ _) ih
  have non : (0:ℚ)≤(Exact.Interval.IntervalPolynomial.enclose (indices.map (coBox k m)) ⟨l,h⟩).lo := of_decide_eq_true pass
  exact (show (0:ℝ)≤((Exact.Interval.IntervalPolynomial.enclose (indices.map (coBox k m)) ⟨l,h⟩).lo:ℝ) by exact_mod_cast non).trans
    (Exact.Interval.IntervalPolynomial.enclose_sound (hs indices) hz).1

private theorem tree_sound {k : Chart} {m : Fin 16} {l h : ℚ} {z : ℝ} {n : ℕ}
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
four signed chord-energy channels on the full continuous phase interval. -/
theorem certified (k : Chart) (m : Fin 16) {z : ℝ} (hz : |z|≤1) :
    polynomial k m z≤1-Real.cos (center k m+DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.H*z) := by
  have box := tree_sound (guards k m) (z:=z) (by simpa [Contains] using abs_le.mp hz)
  have a := (abs_le.mp (ninth_error (center k m) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.H*z))).2
  have bound : |DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.H*z|≤(DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.half.hi:ℝ) := by
    rw [abs_mul,abs_of_nonneg DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.hp]
    exact (mul_le_of_le_one_right DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.hp hz).trans DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.half_sound.2
  have rest : |DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.H*z|^10/3628800≤(tail:ℝ) := by
    unfold tail; push_cast; gcongr
  have id : Exact.Interval.IntervalPolynomial.evaluate (indices.map (coReal k m)) z =
      1-cosineNinth (center k m) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.H*z)-(tail:ℝ)-polynomial k m z := by
    have zero (a : ℕ) (q : 5≤a) : coefficient k m a=0 := by simp [coefficient,not_lt.mpr q]
    norm_num [Exact.Interval.IntervalPolynomial.evaluate,indices,coReal,trigReal,polynomial,Fin.sum_univ_succ,
      cosineNinth,Nat.factorial,zero 5 (by decide),zero 6 (by decide),zero 7 (by decide),zero 8 (by decide),zero 9 (by decide)]; ring
  rw [id] at box
  linarith only [box,rest,a]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords
