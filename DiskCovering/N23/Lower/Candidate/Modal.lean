module

public import DiskCovering.N23.Lower.Candidate.ModalInput
public import DiskCovering.N23.Lower.Candidate.VariableFourier
public import DiskCovering.N23.Lower.Candidate.AngleSimplex
public import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

/-! Small serialized inputs for the fixed 5,670-mode proof. A certificate
contains integers only. In particular no real curvature, harmonicity, or
root-stationarity assertion is a certificate field. -/
namespace DiskCovering.N23.Lower.Candidate.Modal
open scoped BigOperators
open Exact.Interval Energy.Harmonic.HarmonicFourier

abbrev Mode := Fin 5670
abbrev AllMode := Fin 5671
abbrev Angle := Fin 15
abbrev Direction := Fin 14
abbrev TrigKey := Fin 66
abbrev Raw := RawMode 15

structure Cert where
  modes : Array (Array ℤ)
  polynomials : Array (Array ℤ)
  trigonometry : Array (Array ℤ)
  rawTags : Array ℕ
  deriving Repr

def supplied : Cert :=
  ⟨DiskCovering.N23.Lower.Candidate.ModalInput.modeRows, DiskCovering.N23.Lower.Candidate.ModalInput.polynomialRows, DiskCovering.N23.Lower.Candidate.ModalInput.trigRows,
    DiskCovering.N23.Lower.Candidate.ModalInput.rawModeTags⟩

def cell (rows : Array (Array ℤ)) (i j : ℕ) : ℤ :=
  ((rows[i]?.getD #[])[j]?).getD 0

def u (c : Cert) (m : Mode) : ℤ := cell c.modes m.val 0
def v (c : Cert) (m : Mode) : ℤ := cell c.modes m.val 1
def remainder (c : Cert) (m : Mode) : ℤ := cell c.modes m.val 2
def rangeCode (c : Cert) (m : Mode) : ℤ := cell c.modes m.val 3
def code (c : Cert) (m : Mode) (i : Angle) : ℤ := cell c.modes m.val (4+i.val)
def frequency (c : Cert) (m : Mode) (i : Direction) : ℤ := cell c.modes m.val (19+i.val)
def numerator (c : Cert) (m : Mode) : ℤ := cell c.modes m.val 33
def midpoint (c : Cert) (m : Mode) : ℤ := cell c.modes m.val 34
def trigIndex (c : Cert) (m : Mode) : ℕ := (cell c.modes m.val 35).toNat

def fullFrequency (c : Cert) (m : Mode) : Angle → ℤ :=
  Fin.cases (-(∑ i : Direction, frequency c m i)) (frequency c m)

def allFrequency (c : Cert) (m : AllMode) (i : Angle) : ℤ :=
  if h : m.val < 5670 then fullFrequency c ⟨m.val,h⟩ i else 0

def centerTurn (c : Cert) (m : Mode) : ℚ :=
  DiskCovering.N23.Lower.Candidate.AngleSimplex.centerTurn (fullFrequency c m) (midpoint c m)

def trigAngle (c : Cert) (k : TrigKey) : ℚ :=
  (cell c.trigonometry k.val 0 : ℚ)/(cell c.trigonometry k.val 1 : ℚ)
def sineBounds (c : Cert) (k : TrigKey) : Bounds :=
  ⟨(cell c.trigonometry k.val 2 : ℚ)/DiskCovering.N23.Lower.Candidate.ModalInput.trigDenominator,
   (cell c.trigonometry k.val 3 : ℚ)/DiskCovering.N23.Lower.Candidate.ModalInput.trigDenominator⟩
def cosineBounds (c : Cert) (k : TrigKey) : Bounds :=
  ⟨(cell c.trigonometry k.val 4 : ℚ)/DiskCovering.N23.Lower.Candidate.ModalInput.trigDenominator,
   (cell c.trigonometry k.val 5 : ℚ)/DiskCovering.N23.Lower.Candidate.ModalInput.trigDenominator⟩

def polynomialIndex (cl p n : ℕ) : ℕ := 28*(cl-1)+p*(15-p)/2+n
def polynomialCos (c : Cert) (cl p n : ℕ) : ℤ :=
  cell c.polynomials (polynomialIndex cl p n) 0
def polynomialSin (c : Cert) (cl p n : ℕ) : ℤ :=
  cell c.polynomials (polynomialIndex cl p n) 1

def rawPosition : Raw → ℕ := Sum.elim
  (fun p => 15*p.1.val+p.2.val)
  (fun p => 225+15*(15*(15*p.1.1.val+p.1.2.val)+p.2.1.val)+p.2.2.val)

def tagValue (c : Cert) (r : Raw) : ℕ := (c.rawTags[rawPosition r]?).getD 5671
def tag (c : Cert) (r : Raw) : AllMode :=
  if h : tagValue c r < 5671 then ⟨tagValue c r,h⟩ else 5670

/-- Frozen approximate rows in the ORIGINAL 0..60 indexing. These are
used only in the rational comparison tensors, never as an exact response. -/
def approximateNodeNumerator (v : Fin 61) (j : Angle) : ℤ :=
  if v.val < 46 then cell DiskCovering.N23.Lower.Candidate.ModalInput.approximateResponseNumerators v.val j.val
  else if v.val-46 = j.val then 1152921504606846976 else 0

def differenceNumerator (e : Fin 99) (j : Angle) : ℤ :=
  let edge := DiskCovering.N23.Lower.Candidate.Input.rawEdges[e.val]!
  approximateNodeNumerator edge.1 j-approximateNodeNumerator edge.2 j

/-- Every ungrouped tensor contribution has one fixed integer denominator.
This is the ordered 225+15^4 expansion, including the constant mode. -/
def rawNumerator : Raw → ℤ := Sum.elim
  (fun p => ∑ e : Fin 99,
    DiskCovering.N23.Lower.Candidate.Input.weightNumerators[e.val]!*(10000-2*DiskCovering.N23.Lower.Candidate.Input.penaltyNumerators[e.val]!)*
      differenceNumerator e p.1*differenceNumerator e p.2*
      1152921504606846976*DiskCovering.N23.Lower.Candidate.ModalInput.approximateSquaredRadiusNumerator)
  (fun p => ∑ e : Fin 99,
    DiskCovering.N23.Lower.Candidate.Input.weightNumerators[e.val]!*DiskCovering.N23.Lower.Candidate.Input.penaltyNumerators[e.val]!*
      differenceNumerator e p.1.1*differenceNumerator e p.1.2*
      differenceNumerator e p.2.1*differenceNumerator e p.2.2)

def allNumerator (c : Cert) (m : AllMode) : ℤ :=
  if h : m.val < 5670 then numerator c ⟨m.val,h⟩
  else ∑ r : Raw, if tag c r = m then rawNumerator r else 0

def formatCheck (c : Cert) : Bool := decide (
  c.modes.size = 5670 ∧ (∀ row ∈ c.modes.toList, row.size = 36) ∧
  c.polynomials.size = 56 ∧ (∀ row ∈ c.polynomials.toList, row.size = 2) ∧
  c.trigonometry.size = 66 ∧ (∀ row ∈ c.trigonometry.toList, row.size = 6) ∧
  c.rawTags.size = 50850 ∧
  (∀ m, (rangeCode c m = 1 ∨ rangeCode c m = 2) ∧ 0 ≤ remainder c m ∧
    (∀ i, code c m i = -1 ∨ code c m i = 0 ∨ code c m i = 1) ∧
    (∀ i, -2 ≤ frequency c m i ∧ frequency c m i ≤ 2) ∧ trigIndex c m < 66) ∧
  (∀ r, tagValue c r < 5671))

def phaseCheck (c : Cert) : Bool := decide (
  (∀ m i, rangeCode c m*code c m i =
    midpoint c m-2*DiskCovering.N23.Lower.Candidate.AngleSimplex.tail (fullFrequency c m) i) ∧
  ∀ m, 2*centerTurn c m =
    (cell c.trigonometry (trigIndex c m) 0 : ℚ)/
      (cell c.trigonometry (trigIndex c m) 1 : ℚ))

def trigonometryCheck (c : Cert) : Bool := decide (∀ k : TrigKey,
  Exact.Interval.RationalTrig50.checkSinPi (trigAngle c k) (sineBounds c k) = true ∧
  Exact.Interval.RationalTrig50.checkCosPi (trigAngle c k) (cosineBounds c k) = true)

def sourceCheck (c : Cert) : Bool := decide (
  (∀ r : Raw, rawFrequency r = allFrequency c (tag c r) ∨
    rawFrequency r = -allFrequency c (tag c r)) ∧
  (∀ m : Mode, numerator c m =
    ∑ r : Raw, if tag c r = (⟨m.val, by omega⟩ : AllMode) then rawNumerator r else 0))

theorem source_coefficients (c : Cert) (hc : sourceCheck c = true) (m : AllMode) :
    allNumerator c m = ∑ r : Raw, if tag c r = m then rawNumerator r else 0 := by
  have h := (of_decide_eq_true hc).2
  unfold allNumerator
  split_ifs with hm
  · exact h ⟨m.val,hm⟩
  · rfl

theorem source_frequencies (c : Cert) (hc : sourceCheck c = true) (r : Raw) :
    rawFrequency r = allFrequency c (tag c r) ∨
      rawFrequency r = -allFrequency c (tag c r) :=
  (of_decide_eq_true hc).1 r

theorem trigonometry_sound (c : Cert) (hc : trigonometryCheck c = true) (k : TrigKey) :
    Contains (sineBounds c k) (Real.sin (Real.pi*(trigAngle c k : ℝ))) ∧
    Contains (cosineBounds c k) (Real.cos (Real.pi*(trigAngle c k : ℝ))) := by
  unfold trigonometryCheck at hc
  have h := (of_decide_eq_true hc) k
  exact ⟨Exact.Interval.RationalTrig50.checkSinPi_sound h.1, Exact.Interval.RationalTrig50.checkCosPi_sound h.2⟩

attribute [irreducible] supplied

end DiskCovering.N23.Lower.Candidate.Modal
