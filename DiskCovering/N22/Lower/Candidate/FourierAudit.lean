module

public import DiskCovering.N22.Lower.Candidate.JointGram
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N22.Lower.Candidate.JointGram
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N22.Lower.Candidate.Joint.FourierAudit

open scoped BigOperators

/-- Integer numerators for a conjugate-symmetric, zero-sum Fourier frame.
The tiny correction at frequency index zero makes the row sum exactly zero. -/
def cosNumerators : Fin 7 → ℤ :=
  ![1000000000004, 623489801858, -222520933957, -900968867903, -900968867903, -222520933957, 623489801858]

def sinNumerators : Fin 7 → ℤ :=
  ![0, 781831482468, 974927912181, 433883739117, -433883739117, -974927912181, -781831482468]

def c (k : Fin 7) : ℚ := (cosNumerators k : ℚ) / 10^12
def s (k : Fin 7) : ℚ := (sinNumerators k : ℚ) / 10^12

def sector (k : Fin 7) (a : Fin 2) : Fin 14 := ⟨2*k.val+a.val, by omega⟩
def sample (m k : Nat) : Fin 7 := ⟨m*k%7, Nat.mod_lt _ (by decide)⟩

def gap : ℚ := 1/2000

/-- Reserve enough spectral slack to cover rational rounding of the frame.
The resulting remainder is verified as a sum of nonnegative edge energies. -/
def shift : ℚ := gap + 1/100000

def block (k : Fin 7) (a b : Fin 2) : ℚ :=
  DiskCovering.N22.Lower.Candidate.Joint.Gram.laplacian (sector 0 a) (sector k b)

def symbol (m : Nat) (a b : Fin 2) (v : Fin 7 → ℚ) : ℚ :=
  ∑ k, block k a b * v (sample m k.val)

structure Mode where
  a : ℚ
  d : ℚ
  r : ℚ
  t : ℚ

def mode (i : Fin 3) : Mode :=
  let m := i.val + 1
  ⟨symbol m 0 0 c - shift, symbol m 1 1 c - shift, symbol m 0 1 c, symbol m 0 1 s⟩

def modes : Vector Mode 3 := Vector.ofFn mode

def determinant (v : Mode) : ℚ := v.a*v.d-v.r^2-v.t^2

def p : ℚ := ∑ k, block k 0 0

def structuralCheck : Bool := decide
  ((∀ i j : Fin 14, DiskCovering.N22.Lower.Candidate.Joint.Gram.laplacian i j = DiskCovering.N22.Lower.Candidate.Joint.Gram.laplacian j i) ∧
   (∀ i : Fin 14, (∑ j, DiskCovering.N22.Lower.Candidate.Joint.Gram.laplacian i j) = 0) ∧
   (∀ i j : Fin 14, DiskCovering.N22.Lower.Candidate.Joint.Gram.laplacian (i+2) (j+2) = DiskCovering.N22.Lower.Candidate.Joint.Gram.laplacian i j) ∧
   (∀ a b : Fin 2, (∑ k, block k a b) = if a = b then p else -p) ∧
   shift < 2*p ∧
   (∀ i, 0 < (modes.get i).a ∧ 0 < (modes.get i).d ∧ 0 < determinant (modes.get i)))

theorem structural_checked : structuralCheck = true := by native_decide

theorem laplacian_periodic (i j : Fin 14) :
    DiskCovering.N22.Lower.Candidate.Joint.Gram.laplacian (i+2) (j+2) = DiskCovering.N22.Lower.Candidate.Joint.Gram.laplacian i j := by
  have checked := structural_checked
  unfold structuralCheck at checked
  exact (of_decide_eq_true checked).2.2.1 i j

def trigCheck : Bool := decide (∀ k : Fin 7,
  Exact.Interval.RationalTrig.checkCosTurn ((k.val : ℚ)/7) (c k-1/10^11) (c k+1/10^11) = true ∧
  Exact.Interval.RationalTrig.checkSinTurn ((k.val : ℚ)/7) (s k-1/10^11) (s k+1/10^11) = true)

theorem trig_checked : trigCheck = true := by native_decide

theorem samples_enclose (k : Fin 7) :
    ((c k-1/10^11 : ℚ) : ℝ) ≤ Real.cos (2*Real.pi*(((k.val : ℚ)/7 : ℚ) : ℝ)) ∧
    Real.cos (2*Real.pi*(((k.val : ℚ)/7 : ℚ) : ℝ)) ≤ ((c k+1/10^11 : ℚ) : ℝ) ∧
    ((s k-1/10^11 : ℚ) : ℝ) ≤ Real.sin (2*Real.pi*(((k.val : ℚ)/7 : ℚ) : ℝ)) ∧
    Real.sin (2*Real.pi*(((k.val : ℚ)/7 : ℚ) : ℝ)) ≤ ((s k+1/10^11 : ℚ) : ℝ) := by
  have checked := trig_checked
  unfold trigCheck at checked
  have h := (of_decide_eq_true checked) k
  have hc := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ h.1
  have hs := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h.2
  exact ⟨hc.1, hc.2, hs⟩

/-- Real form of the Hermitian two-by-two square completion. -/
theorem hermitian_nonneg {a d r t : ℝ} (ha : 0 < a)
    (hdet : 0 ≤ a*d-r^2-t^2) (x y z w : ℝ) :
    0 ≤ a*(x^2+y^2)+d*(z^2+w^2)+2*r*(x*z+y*w)+2*t*(y*z-x*w) := by
  apply nonneg_of_mul_nonneg_right _ ha
  calc
      0 ≤ (a*x+r*z-t*w)^2+(a*y+r*w+t*z)^2+
          (a*d-r^2-t^2)*(z^2+w^2) :=
        add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg hdet (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ = a*(a*(x^2+y^2)+d*(z^2+w^2)+2*r*(x*z+y*w)+2*t*(y*z-x*w)) := by ring

theorem shifted_mode_nonneg (i : Fin 3) (x y z w : ℝ) :
    let v := modes.get i
    0 ≤ (v.a : ℝ)*(x^2+y^2)+(v.d : ℝ)*(z^2+w^2)+
      2*(v.r : ℝ)*(x*z+y*w)+2*(v.t : ℝ)*(y*z-x*w) := by
  have checked := structural_checked
  unfold structuralCheck at checked
  have h := (of_decide_eq_true checked).2.2.2.2.2 i
  apply hermitian_nonneg
  · exact_mod_cast h.1
  · have hd := h.2.2.le
    unfold determinant at hd
    exact_mod_cast hd

open Exact.Interval

def charBounds (k : Fin 7) (cosine : Bool) : Bounds :=
  let v := if cosine then c k else s k
  ⟨v-1/10^11,v+1/10^11⟩

noncomputable def character (k : Fin 7) (cosine : Bool) : ℝ :=
  let θ := 2*Real.pi*(((k.val : ℚ)/7 : ℚ) : ℝ)
  if cosine then Real.cos θ else Real.sin θ

theorem character_mem (k : Fin 7) (cosine : Bool) :
    Contains (charBounds k cosine) (character k cosine) := by
  have h := samples_enclose k
  cases cosine with
  | false => exact h.2.2
  | true => exact ⟨h.1,h.2.1⟩

def cellBox (m : Fin 6) (a b : Fin 2) (cosine : Bool) (k : Fin 7) : Bounds :=
  scaleBounds (charBounds (sample (m.val+1) k.val) cosine) (block k a b)

def symbolBox (m : Fin 6) (a b : Fin 2) (cosine : Bool) : Bounds :=
  ⟨∑ k, (cellBox m a b cosine k).lo, ∑ k, (cellBox m a b cosine k).hi⟩

noncomputable def realSymbol (m : Fin 6) (a b : Fin 2) (cosine : Bool) : ℝ :=
  ∑ k, character (sample (m.val+1) k.val) cosine * (block k a b : ℝ)

theorem symbol_mem (m : Fin 6) (a b : Fin 2) (cosine : Bool) :
    Contains (symbolBox m a b cosine) (realSymbol m a b cosine) := by
  have cell (k : Fin 7) := scaleBounds_contains
    (character_mem (sample (m.val+1) k.val) cosine) (block k a b)
  unfold Contains symbolBox realSymbol
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum (fun k _ => (cell k).1),
    Finset.sum_le_sum (fun k _ => (cell k).2)⟩

def diagBox (m : Fin 6) (a : Fin 2) : Bounds :=
  subBounds (symbolBox m a a true) (pointBounds gap)

def determinantBox (m : Fin 6) : Bounds :=
  let r := symbolBox m 0 1 true
  let t := symbolBox m 0 1 false
  subBounds (subBounds (mulBounds (diagBox m 0) (diagBox m 1)) (mulBounds r r))
    (mulBounds t t)

def modalCheck : Bool := decide (∀ m : Fin 6,
  0 < (diagBox m 0).lo ∧ 0 < (diagBox m 1).lo ∧ 0 < (determinantBox m).lo)

theorem modal_checked : modalCheck = true := by native_decide

/-- The true sine and cosine symbols at each of the six nonzero characters
satisfy the Hermitian lower bound for arbitrary real and imaginary coordinates. -/
theorem exact_mode_lower (m : Fin 6) (x y z w : ℝ) :
    (gap : ℝ)*(x^2+y^2+z^2+w^2) ≤
      realSymbol m 0 0 true*(x^2+y^2)+realSymbol m 1 1 true*(z^2+w^2)+
      2*realSymbol m 0 1 true*(x*z+y*w)+2*realSymbol m 0 1 false*(y*z-x*w) := by
  have checked := modal_checked
  unfold modalCheck at checked
  have ok := (of_decide_eq_true checked) m
  have diag (a : Fin 2) : Contains (diagBox m a) (realSymbol m a a true-(gap : ℝ)) :=
    subBounds_contains (symbol_mem m a a true) (pointBounds_contains gap)
  have r := symbol_mem m 0 1 true
  have t := symbol_mem m 0 1 false
  have det := subBounds_contains
    (subBounds_contains (mulBounds_contains (diag 0) (diag 1)) (mulBounds_contains r r))
    (mulBounds_contains t t)
  have ha : 0 < realSymbol m 0 0 true - (gap : ℝ) :=
    lt_of_lt_of_le (Rat.cast_pos.mpr ok.1) (diag 0).1
  have hd : 0 < (realSymbol m 0 0 true - (gap : ℝ))*(realSymbol m 1 1 true - (gap : ℝ)) -
      (realSymbol m 0 1 true)^2 - (realSymbol m 0 1 false)^2 := by
    have hb : (0 : ℝ) < ((determinantBox m).lo : ℝ) := Rat.cast_pos.mpr ok.2.2
    simpa only [pow_two] using lt_of_lt_of_le hb det.1
  have bound := hermitian_nonneg ha hd.le x y z w
  linarith only [bound]

def which (row : Fin 13) : Fin 3 :=
  ⟨(row.val-1)/4, by omega⟩

def modeFactor (row : Fin 13) (i : Fin 14) : ℚ :=
  if row.val = 0 then (if i.val%2=0 then 1 else -1) else
    let m := which row
    let v := modes.get m
    let k := sample (m.val+1) (i.val/2)
    let x := c k
    let y := -s k
    let even := i.val%2=0
    match (row.val-1)%4 with
    | 0 => if even then v.a*x else v.r*x-v.t*y
    | 1 => if even then v.a*y else v.r*y+v.t*x
    | 2 => if even then 0 else x
    | _ => if even then 0 else y

def modeWeight (row : Fin 13) : ℚ :=
  if row.val = 0 then (p-shift/2)/7 else
    let v := modes.get (which row)
    if (row.val-1)%4 < 2 then 2/(7*v.a) else 2*determinant v/(7*v.a)

def rows : Vector (Vector ℚ 14) 13 :=
  Vector.ofFn fun row => Vector.ofFn (modeFactor row)

def weights : Vector ℚ 13 := Vector.ofFn modeWeight

def projection (i j : Fin 14) : ℚ := gap*((if i=j then 1 else 0)-1/14)

def target (i j : Fin 14) : ℚ := DiskCovering.N22.Lower.Candidate.Joint.Gram.laplacian i j - projection i j

def remainder (i j : Fin 14) : ℚ :=
  target i j - ∑ k : Fin 13, weights.get k * (rows.get k).get i * (rows.get k).get j

def corrections : Vector (Vector ℚ 14) 14 :=
  Vector.ofFn fun i => Vector.ofFn (remainder i)

def correctionCheck : Bool := decide (
  (∀ i : Fin 14, (∑ j, (corrections.get i).get j) = 0) ∧
  (∀ i j : Fin 14, (corrections.get i).get j = (corrections.get j).get i) ∧
  (∀ i j : Fin 14, i < j → (corrections.get i).get j < 0))

theorem corrections_checked : correctionCheck = true := by native_decide

def edgeIndices (k : Fin 209) : Fin 14 × Fin 14 :=
  (⟨(k.val-13)/14, by omega⟩, ⟨(k.val-13)%14, Nat.mod_lt _ (by decide)⟩)

def factor (k : Fin 209) (i : Fin 14) : ℚ :=
  if h : k.val < 13 then (rows.get ⟨k.val,h⟩).get i else
    let (a,b) := edgeIndices k
    (if i=a then 1 else 0) - (if i=b then 1 else 0)

def weight (k : Fin 209) : ℚ :=
  if h : k.val < 13 then weights.get ⟨k.val,h⟩ else
    let (a,b) := edgeIndices k
    if a<b then -(corrections.get a).get b else 0

def certificate : DiskCovering.Energy.Graph.GramDomination.Certificate 14 209 := ⟨factor,weight⟩

/-- Verifies the identity in the original 14 coordinates, including every
entry of the rounding remainder; independent of the grounded triangular factor. -/
theorem certificate_checked : DiskCovering.Energy.Graph.GramDomination.check target certificate = true := by native_decide

set_option maxHeartbeats 0 in
private theorem projection_value (u : Fin 14 → ℝ) :
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (projection i j : ℝ)) u =
      (1/2000 : ℝ)*((∑ i, u i^2)-(∑ i, u i)^2/14) := by
  norm_num [DiskCovering.Energy.Graph.GramDomination.quad, projection, gap, Fin.sum_univ_succ]
  ring

theorem spectral_lower (u : Fin 14 → ℝ) :
    (1/2000 : ℝ)*((∑ i, u i^2)-(∑ i, u i)^2/14) ≤ DiskCovering.N22.Lower.Candidate.Joint.Gram.quadratic u := by
  have h := DiskCovering.Energy.Graph.GramDomination.check_sound target certificate certificate_checked u
  change 0 ≤ DiskCovering.Energy.Graph.GramDomination.quad (fun i j => ((DiskCovering.N22.Lower.Candidate.Joint.Gram.laplacian i j - projection i j : ℚ) : ℝ)) u at h
  simp only [Rat.cast_sub, DiskCovering.Energy.Graph.GramDomination.quad_sub, projection_value] at h
  rw [DiskCovering.N22.Lower.Candidate.Joint.Gram.quadratic_laplacian]
  linarith

theorem grounded_lower (u : Fin 14 → ℝ) (hu : u 0=0) :
    (1/28000 : ℝ)*(∑ i : Fin 13, u i.succ^2) ≤ DiskCovering.N22.Lower.Candidate.Joint.Gram.quadratic u := by
  have h := spectral_lower u
  rw [Fin.sum_univ_succ (fun i => u i ^ 2), Fin.sum_univ_succ u, hu] at h
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 13))
    (fun _ => (1 : ℝ)) (fun i => u i.succ)
  norm_num at cs
  nlinarith only [h,cs]

end DiskCovering.N22.Lower.Candidate.Joint.FourierAudit
