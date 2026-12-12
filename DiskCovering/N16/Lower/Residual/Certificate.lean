module

public import DiskCovering.N16.Lower.Residual.Semantics
public import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Residual.LeafAssembly
public import DiskCovering.N16.Lower.Residual.RuntimeInput
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Exact.Root.DifferenceContraction
public import DiskCovering.Exact.Root.RationalClosedBox

@[expose] public section

namespace DiskCovering.N16.Lower.Residual.Forest
open DiskCovering.N16.Lower.Classification (Face)
open Exact.Root (BoxForest ClosedBox)
open Geometry.Basic (length)

open DiskCovering.N16.Lower.Classification

open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def forestScale : ℚ := 10^15

/-- Rational endpoint box used by the executable forest checker. -/
structure ForestBox (n : ℕ) where
  lowerNumerators : Array ℚ
  upperNumerators : Array ℚ
  lowerSize : lowerNumerators.size = n
  upperSize : upperNumerators.size = n

namespace ForestBox

def lower {n : ℕ} (b : ForestBox n) (i : Fin n) : ℚ :=
  b.lowerNumerators[i.val]'(by rw [b.lowerSize]; exact i.isLt)

def upper {n : ℕ} (b : ForestBox n) (i : Fin n) : ℚ :=
  b.upperNumerators[i.val]'(by rw [b.upperSize]; exact i.isLt)

def left {n : ℕ} (b : ForestBox n) (axis : Fin n) (cut : ℚ) : ForestBox n :=
  { lowerNumerators := b.lowerNumerators
    upperNumerators := b.upperNumerators.set axis.val cut (by
      rw [b.upperSize]
      exact axis.isLt)
    lowerSize := b.lowerSize
    upperSize := by
      have h : axis.val < b.upperNumerators.size := by rw [b.upperSize]; exact axis.isLt
      calc
        _ = b.upperNumerators.size := Array.size_set h
        _ = n := b.upperSize }

def right {n : ℕ} (b : ForestBox n) (axis : Fin n) (cut : ℚ) : ForestBox n :=
  { lowerNumerators := b.lowerNumerators.set axis.val cut (by
      rw [b.lowerSize]
      exact axis.isLt)
    upperNumerators := b.upperNumerators
    lowerSize := by
      have h : axis.val < b.lowerNumerators.size := by rw [b.lowerSize]; exact axis.isLt
      calc
        _ = b.lowerNumerators.size := Array.size_set h
        _ = n := b.lowerSize
    upperSize := b.upperSize }

def toClosedBox {n : ℕ} (b : ForestBox n) : ClosedBox n :=
  Exact.Root.ClosedBox.ofRat b.lower b.upper

theorem left_toClosedBox {n : ℕ} (b : ForestBox n) (axis : Fin n) (cut : ℚ) :
    (b.left axis cut).toClosedBox = Exact.Root.ClosedBox.left b.toClosedBox axis (cut : ℝ) := by
  have hupper : (b.left axis cut).upper = Function.update b.upper axis cut := by
    funext i
    simp [ForestBox.left, ForestBox.upper, Array.getElem_set, Function.update,
      Fin.ext_iff, eq_comm]
  change Exact.Root.ClosedBox.ofRat b.lower (b.left axis cut).upper = _
  rw [hupper]
  exact Exact.Root.ClosedBox.ofRat_left b.lower b.upper axis cut

theorem right_toClosedBox {n : ℕ} (b : ForestBox n) (axis : Fin n) (cut : ℚ) :
    (b.right axis cut).toClosedBox = Exact.Root.ClosedBox.right b.toClosedBox axis (cut : ℝ) := by
  have hlower : (b.right axis cut).lower = Function.update b.lower axis cut := by
    funext i
    simp [ForestBox.right, ForestBox.lower, Array.getElem_set, Function.update,
      Fin.ext_iff, eq_comm]
  change Exact.Root.ClosedBox.ofRat (b.right axis cut).lower b.upper = _
  rw [hlower]
  exact Exact.Root.ClosedBox.ofRat_right b.lower b.upper axis cut

def DifferenceRefines {n : ℕ} (raw tightened : ForestBox n)
    (M : Fin n → Fin n → ℚ) : Prop :=
  ∀ j,
    (tightened.lower j ≤ raw.lower j ∨
      ∃ i, tightened.lower j ≤ raw.lower i - M j i) ∧
    (raw.upper j ≤ tightened.upper j ∨
      ∃ i, raw.upper i + M i j ≤ tightened.upper j)

/-! The hot path below compares rational endpoints by their integer
    numerators and positive denominators.  Constructing `b - c` and `b + c`
    as normalized `Rat`s inside every matrix entry is several orders of
    magnitude more expensive than the equivalent cross multiplication. -/

@[inline] def ratLeCross (a b : ℚ) : Bool :=
  decide (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ))

@[inline] def ratSubLeCross (a b c : ℚ) : Bool :=
  decide (a.num * ((b.den : ℤ) * c.den) ≤
    (b.num * (c.den : ℤ) - c.num * (b.den : ℤ)) * (a.den : ℤ))

@[inline] def ratAddLeCross (a b c : ℚ) : Bool :=
  decide ((a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) * (c.den : ℤ) ≤
    c.num * ((a.den : ℤ) * b.den))

theorem ratLeCross_spec (a b : ℚ) (h : ratLeCross a b = true) : a ≤ b := by
  unfold ratLeCross at h
  have h' := of_decide_eq_true h
  rw [← a.num_div_den, ← b.num_div_den]
  have ha : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
  have hb : (0 : ℚ) < b.den := by exact_mod_cast b.den_pos
  exact (div_le_div_iff₀ ha hb).2 (by exact_mod_cast h')

theorem ratSubLeCross_spec (a b c : ℚ) (h : ratSubLeCross a b c = true) :
    a ≤ b - c := by
  unfold ratSubLeCross at h
  have h' := of_decide_eq_true h
  rw [← a.num_div_den, ← b.num_div_den, ← c.num_div_den]
  have ha : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  apply (div_le_div_iff₀ ha
    (by positivity : (0 : ℚ) < (b.den : ℚ) * c.den)).2
  exact_mod_cast (by simpa [mul_comm] using h')

theorem ratAddLeCross_spec (a b c : ℚ) (h : ratAddLeCross a b c = true) :
    a + b ≤ c := by
  unfold ratAddLeCross at h
  have h' := of_decide_eq_true h
  rw [← a.num_div_den, ← b.num_div_den, ← c.num_div_den]
  have hc : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  rw [div_add_div _ _ (by positivity) (by positivity)]
  apply (div_le_div_iff₀
    (by positivity : (0 : ℚ) < (a.den : ℚ) * b.den) hc).2
  exact_mod_cast (by simpa [mul_comm] using h')

def checkDifferenceRefines {n : ℕ} (raw tightened : ForestBox n)
    (M : Fin n → Fin n → ℚ) : Bool :=
  (List.finRange n).all (fun j =>
    (ratLeCross (tightened.lower j) (raw.lower j) ||
      (List.finRange n).any (fun i =>
        ratSubLeCross (tightened.lower j) (raw.lower i) (M j i))) &&
    (ratLeCross (raw.upper j) (tightened.upper j) ||
      (List.finRange n).any (fun i =>
        ratAddLeCross (raw.upper i) (M i j) (tightened.upper j))))

/-! The executable path iterates the boundary stored in the bound runtime row.
The equality to the proof index is erased and used only by the soundness proof.
This avoids evaluating Classification.Input.caseBoundary through its old Fin vector
inside every finite loop. -/
def checkDifferenceRefinesAt {n : ℕ} (boundary : Nat) (hboundary : boundary = n)
    (raw tightened : ForestBox n) (M : Fin n → Fin n → ℚ) : Bool :=
  (List.finRange boundary).all (fun jAt =>
    let j : Fin n := Fin.cast hboundary jAt
    (ratLeCross (tightened.lower j) (raw.lower j) ||
      (List.finRange boundary).any (fun iAt =>
        let i : Fin n := Fin.cast hboundary iAt
        ratSubLeCross (tightened.lower j) (raw.lower i) (M j i))) &&
    (ratLeCross (raw.upper j) (tightened.upper j) ||
      (List.finRange boundary).any (fun iAt =>
        let i : Fin n := Fin.cast hboundary iAt
        ratAddLeCross (raw.upper i) (M i j) (tightened.upper j))))

/-! The runtime entry uses natural indices and the endpoint arrays directly.
This is extensionally the same finite predicate, with the equality to `n`
used only in its proof below; no dependent `Fin.cast` is evaluated in the
checker. -/
@[inline] def lowerAt {n : ℕ} (b : ForestBox n) (i : Nat) : ℚ :=
  b.lowerNumerators.getD i 0

@[inline] def upperAt {n : ℕ} (b : ForestBox n) (i : Nat) : ℚ :=
  b.upperNumerators.getD i 0

@[inline] def checkDifferenceRefinesRowNat {n : ℕ} (boundary : Nat)
    (raw tightened : ForestBox n) (M : Nat → Nat → ℚ) (j : Nat) : Bool :=
    (ratLeCross (tightened.lowerAt j) (raw.lowerAt j) ||
      (List.range boundary).any (fun i =>
        ratSubLeCross (tightened.lowerAt j) (raw.lowerAt i) (M j i))) &&
    (ratLeCross (raw.upperAt j) (tightened.upperAt j) ||
      (List.range boundary).any (fun i =>
        ratAddLeCross (raw.upperAt i) (M i j) (tightened.upperAt j)))

def checkDifferenceRefinesRowsNat {n : ℕ} (boundary : Nat)
    (raw tightened : ForestBox n) (M : Nat → Nat → ℚ) : List Nat → Bool
  | [] => true
  | j :: rest =>
      if checkDifferenceRefinesRowNat boundary raw tightened M j then
        checkDifferenceRefinesRowsNat boundary raw tightened M rest
      else false

@[inline] def checkDifferenceRefinesNat {n : ℕ} (boundary : Nat)
    (raw tightened : ForestBox n) (M : Nat → Nat → ℚ) : Bool :=
  checkDifferenceRefinesRowsNat boundary raw tightened M (List.range boundary)

theorem differenceRefines_of_check {n : ℕ} (raw tightened : ForestBox n)
    (M : Fin n → Fin n → ℚ)
    (h : checkDifferenceRefines raw tightened M = true) :
    DifferenceRefines raw tightened M := by
  intro j
  have hjmem : j ∈ List.finRange n := by simp
  have hj := (List.all_eq_true.mp h) j hjmem
  simp only [Bool.and_eq_true_iff, Bool.or_eq_true_iff,
    List.any_eq_true, List.mem_finRange] at hj
  rcases hj with ⟨hl, hu⟩
  constructor
  · rcases hl with hl | ⟨i, hi, hbound⟩
    · exact Or.inl (ratLeCross_spec _ _ hl)
    · exact Or.inr ⟨i, ratSubLeCross_spec _ _ _ hbound⟩
  · rcases hu with hu | ⟨i, hi, hbound⟩
    · exact Or.inl (ratLeCross_spec _ _ hu)
    · exact Or.inr ⟨i, ratAddLeCross_spec _ _ _ hbound⟩

theorem differenceRefines_of_checkAt {n : ℕ} (boundary : Nat)
    (hboundary : boundary = n) (raw tightened : ForestBox n)
    (M : Fin n → Fin n → ℚ)
    (h : checkDifferenceRefinesAt boundary hboundary raw tightened M = true) :
    DifferenceRefines raw tightened M := by
  cases hboundary
  exact differenceRefines_of_check raw tightened M h

theorem lowerAt_fin {n : ℕ} (b : ForestBox n) (i : Fin n) :
    b.lowerAt i.val = b.lower i := by
  unfold lowerAt lower
  have hi : i.val < b.lowerNumerators.size := by rw [b.lowerSize]; exact i.isLt
  simp [Array.getD, hi]

theorem upperAt_fin {n : ℕ} (b : ForestBox n) (i : Fin n) :
    b.upperAt i.val = b.upper i := by
  unfold upperAt upper
  have hi : i.val < b.upperNumerators.size := by rw [b.upperSize]; exact i.isLt
  simp [Array.getD, hi]

theorem checkDifferenceRefinesRowsNat_member {n : ℕ} (boundary : Nat)
    (raw tightened : ForestBox n) (M : Nat → Nat → ℚ)
    (rows : List Nat) (h : checkDifferenceRefinesRowsNat boundary raw tightened M rows = true)
    (j : Nat) (hj : j ∈ rows) : checkDifferenceRefinesRowNat boundary raw tightened M j = true := by
  induction rows with
  | nil => simp at hj
  | cons head tail ih =>
      simp only [checkDifferenceRefinesRowsNat] at h
      cases hrow : checkDifferenceRefinesRowNat boundary raw tightened M head with
      | false => simp [hrow] at h
      | true =>
          have htail : checkDifferenceRefinesRowsNat boundary raw tightened M tail = true := by
            simpa [hrow] using h
          rcases List.mem_cons.mp hj with heq | htailMem
          · simpa [heq] using hrow
          · exact ih htail htailMem

theorem differenceRefines_of_checkNat {n : ℕ} (boundary : Nat)
    (hboundary : boundary = n) (raw tightened : ForestBox n)
    (M : Nat → Nat → ℚ)
    (h : checkDifferenceRefinesNat boundary raw tightened M = true) :
    DifferenceRefines raw tightened (fun j i => M j.val i.val) := by
  intro j
  have hjmem : j.val ∈ List.range boundary := by simp [hboundary, j.isLt]
  have hj := checkDifferenceRefinesRowsNat_member boundary raw tightened M
    (List.range boundary) h j.val hjmem
  unfold checkDifferenceRefinesRowNat at hj
  simp only [Bool.and_eq_true_iff, Bool.or_eq_true_iff,
    List.any_eq_true, List.mem_range] at hj
  rcases hj with ⟨hl, hu⟩
  constructor
  · rcases hl with hl | ⟨i, hi, hbound⟩
    · have hcross : ratLeCross (tightened.lower j) (raw.lower j) = true := by
        simpa [lowerAt_fin] using hl
      exact Or.inl (ratLeCross_spec _ _ hcross)
    · have hi' : i < n := by simpa [hboundary] using hi
      let iFin : Fin n := ⟨i, hi'⟩
      have hcross : ratSubLeCross (tightened.lower j) (raw.lower iFin)
          (M j.val i) = true := by
        rw [← lowerAt_fin tightened j]
        rw [← lowerAt_fin raw iFin]
        simpa [iFin] using hbound
      exact Or.inr ⟨iFin, ratSubLeCross_spec _ _ _ hcross⟩
  · rcases hu with hu | ⟨i, hi, hbound⟩
    · have hcross : ratLeCross (raw.upper j) (tightened.upper j) = true := by
        simpa [upperAt_fin] using hu
      exact Or.inl (ratLeCross_spec _ _ hcross)
    · have hi' : i < n := by simpa [hboundary] using hi
      let iFin : Fin n := ⟨i, hi'⟩
      have hcross : ratAddLeCross (raw.upper iFin) (M i j.val)
          (tightened.upper j) = true := by
        rw [← upperAt_fin raw iFin]
        rw [← upperAt_fin tightened j]
        simpa [iFin] using hbound
      exact Or.inr ⟨iFin, ratAddLeCross_spec _ _ _ hcross⟩

end ForestBox

def caseDifferenceRat (k : Fin 176) (i j : Fin (Classification.Input.caseBoundary k)) : ℚ :=
  ((((Classification.Input.caseDifferenceNumerators k).getD i.val []).getD j.val 0 : ℤ) : ℚ) /
    100000

def caseDifferenceMatrixRat (k : Fin 176)
    (i j : Fin (Classification.Input.caseBoundary k)) : ℚ := caseDifferenceRat k i j

/-! Runtime data materializes Candidate.Input once, with one bounded Array
lookup per case. The proof-facing index is the original `Fin 176` index. -/
structure ForestCaseInput (k : Fin 176) where
  boundary : Nat
  faces : List Face
  differenceNumerators : List (List ℤ)
  differenceMatrix : List (List ℚ)

def caseInput (k : Fin 176) : ForestCaseInput k :=
  let row := RuntimeInput.rowAt k
  let numerators := row.differenceNumerators.toList.map Array.toList
  { boundary := row.boundary
  , faces := row.faces.toList
  , differenceNumerators := numerators
  , differenceMatrix := numerators.map
      (fun r => r.map (fun x => ((x : ℤ) : ℚ) / 100000)) }

theorem caseInput_binding (k : Fin 176) :
    (caseInput k).boundary = Classification.Input.caseBoundary k ∧
    (caseInput k).faces = Classification.Input.caseFaces k ∧
    (caseInput k).differenceNumerators =
      Classification.Input.caseDifferenceNumerators k := by
  change (RuntimeInput.rowAt k).boundary = _ ∧
      (RuntimeInput.rowAt k).faces.toList = _ ∧
      (RuntimeInput.rowAt k).differenceNumerators.toList.map
        (fun row => row.toList) = _
  exact RuntimeInput.rowAt_binding k

theorem caseInput_boundary (k : Fin 176) :
    (caseInput k).boundary = Classification.Input.caseBoundary k :=
  (caseInput_binding k).1

theorem caseInput_faces (k : Fin 176) :
    (caseInput k).faces = Classification.Input.caseFaces k :=
  (caseInput_binding k).2.1

theorem caseInput_differences (k : Fin 176) :
    (caseInput k).differenceNumerators =
      Classification.Input.caseDifferenceNumerators k :=
  (caseInput_binding k).2.2

def caseDifferenceRatFrom {k : Fin 176} (input : ForestCaseInput k)
    (i j : Fin (Classification.Input.caseBoundary k)) : ℚ :=
  (input.differenceMatrix.getD i.val []).getD j.val 0

@[inline] def caseDifferenceRatAt {k : Fin 176} (input : ForestCaseInput k)
    (i j : Nat) : ℚ :=
  (input.differenceMatrix.getD i []).getD j 0

private theorem getD_map {α β : Type} (f : α → β) (xs : List α)
    (i : ℕ) (d : α) : (xs.map f).getD i (f d) = f (xs.getD i d) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

def caseRootForestBoxFrom (k : Fin 176) (input : ForestCaseInput k)
    (hboundary : input.boundary = Classification.Input.caseBoundary k) :
    ForestBox (Classification.Input.caseBoundary k) :=
  let n := input.boundary
  { lowerNumerators := Array.ofFn (fun i : Fin n =>
      -caseDifferenceRatAt input i.val 0)
    upperNumerators := Array.ofFn (fun i : Fin n =>
      caseDifferenceRatAt input 0 i.val)
    lowerSize := by simp [n, hboundary]
    upperSize := by simp [n, hboundary] }

def caseRootForestBox (k : Fin 176) : ForestBox (Classification.Input.caseBoundary k) :=
  caseRootForestBoxFrom k (caseInput k) (caseInput_boundary k)

private theorem caseDifferenceRatFrom_caseInput (k : Fin 176)
    (i j : Fin (Classification.Input.caseBoundary k)) :
    caseDifferenceRatFrom (caseInput k) i j = caseDifferenceRat k i j := by
  change (((caseInput k).differenceNumerators.map
      (fun row => row.map (fun x => ((x : ℤ) : ℚ) / 100000))).getD i.val []).getD
      j.val 0 = caseDifferenceRat k i j
  have houter := getD_map
    (f := fun row : List ℤ => row.map (fun x => ((x : ℤ) : ℚ) / 100000))
    (xs := (caseInput k).differenceNumerators) (i := i.val) (d := [])
  have houter' :
      ((caseInput k).differenceNumerators.map
        (fun row => row.map (fun x => ((x : ℤ) : ℚ) / 100000))).getD i.val [] =
      ((caseInput k).differenceNumerators.getD i.val []).map
        (fun x => ((x : ℤ) : ℚ) / 100000) := by
    simpa using houter
  rw [houter']
  have hinner := getD_map (f := fun x : ℤ => ((x : ℤ) : ℚ) / 100000)
    (xs := (caseInput k).differenceNumerators.getD i.val []) (i := j.val) (d := 0)
  have hinner' :
      (((caseInput k).differenceNumerators.getD i.val []).map
        (fun x => ((x : ℤ) : ℚ) / 100000)).getD j.val 0 =
      (((((caseInput k).differenceNumerators.getD i.val []).getD j.val 0 : ℤ) : ℚ)
        / 100000) := by
    simpa using hinner
  rw [hinner']
  rw [caseInput_differences k]
  rfl

private theorem caseDifferenceRatAt_caseInput (k : Fin 176)
    (i j : Fin (Classification.Input.caseBoundary k)) :
    caseDifferenceRatAt (caseInput k) i.val j.val = caseDifferenceRat k i j := by
  simpa [caseDifferenceRatAt, caseDifferenceRatFrom] using
    caseDifferenceRatFrom_caseInput k i j

private theorem caseInput_natMatrix_eq (k : Fin 176) :
    (fun j i => caseDifferenceRatAt (caseInput k) j.val i.val) =
      caseDifferenceMatrixRat k := by
  funext j i
  exact caseDifferenceRatAt_caseInput k j i

structure ForestLeafCertificate (n : ℕ) where
  tag : ℕ
  lowerNumerators : List ℤ
  upperNumerators : List ℤ
  force : ForceCertificate

namespace ForestLeafCertificate

def boxFromBoundary {n : ℕ} (boundary : Nat) (hboundary : boundary = n)
    (c : ForestLeafCertificate n) : ForestBox n :=
  { lowerNumerators := Array.ofFn (fun i : Fin boundary =>
      ((c.lowerNumerators.getD i.val 0 : ℤ) : ℚ) / forestScale)
    upperNumerators := Array.ofFn (fun i : Fin boundary =>
      ((c.upperNumerators.getD i.val 0 : ℤ) : ℚ) / forestScale)
    lowerSize := by simp [hboundary]
    upperSize := by simp [hboundary] }

def box {n : ℕ} (c : ForestLeafCertificate n) : ForestBox n :=
  c.boxFromBoundary n rfl

@[simp] theorem boxFromBoundary_eq {n : ℕ} (boundary : Nat) (hboundary : boundary = n)
    (c : ForestLeafCertificate n) : c.boxFromBoundary boundary hboundary = c.box := by
  subst boundary
  rfl

def hasBoxShape {n : ℕ} (c : ForestLeafCertificate n) : Prop :=
  c.lowerNumerators.length = n ∧ c.upperNumerators.length = n

end ForestLeafCertificate

inductive ForestTree (n : ℕ) where
  | leaf (tag : ℕ) : ForestTree n
  | split (axis : Fin n) (cut : ℚ)
      (left right : ForestTree n) : ForestTree n
  deriving DecidableEq, Repr

namespace ForestTree

def leafCount {n : ℕ} : ForestTree n → ℕ
  | .leaf _ => 1
  | .split _ _ left right => left.leafCount + right.leafCount

def toBoxForest {n : ℕ} : (t : ForestTree n) → (b : ClosedBox n) →
    BoxForest n b
  | .leaf tag, _ => .leaf tag
  | .split axis cut left right, b =>
      .split axis (cut : ℝ)
        (left.toBoxForest (Exact.Root.ClosedBox.left b axis (cut : ℝ)))
        (right.toBoxForest (Exact.Root.ClosedBox.right b axis (cut : ℝ)))

end ForestTree

structure ForestCaseCertificate (k : Fin 176) where
  caseLabel : ℕ
  tree : ForestTree (Classification.Input.caseBoundary k)
  leaves : List (ForestLeafCertificate (Classification.Input.caseBoundary k))

abbrev ForestCasePayload := Σ k : Fin 176, ForestCaseCertificate k

structure ForestCertificate where
  caseData : Array (Option ForestCasePayload)

def forestCaseData (cert : ForestCertificate) (k : Fin 176) :
    Option (ForestCaseCertificate k) :=
  match cert.caseData[k.val]? with
  | none => none
  | some none => none
  | some (some ⟨storedIndex, row⟩) =>
      if h : storedIndex = k then some (h ▸ row) else none

def capTurnCoordinates (k : Fin 176) (input : ForestCaseInput k)
    (hinput : input = caseInput k) {n : ℕ} (i : Fin n) :
    Fin (Classification.Input.caseBoundary k) :=
  ⟨(i.val + 1) % input.boundary, by
    have hdim : input.boundary = Classification.Input.caseBoundary k := by
      rw [hinput]
      exact caseInput_boundary k
    have hpos : 0 < input.boundary := by
      rw [hdim]
      have hb := case_boundary_ge_eleven k
      omega
    have hlt := Nat.mod_lt (i.val + 1) hpos
    simpa [hdim] using hlt⟩

def checkArcCap (a : Cap) (lo hi : ℚ) : Bool :=
  let mid := (lo + hi) / 2
  let halfWidth := (hi - lo) / 2
  let sb := Exact.Interval.RationalTrig.sinTurnBounds mid
  let cb := Exact.Interval.RationalTrig.cosTurnBounds mid
  let wb := Exact.Interval.RationalTrig.cosTurnBounds halfWidth
  decide (0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ hi - lo ≤ 1/2) &&
  decide ((a.offset : ℚ) ≤ 1000 * (10^15 * wb.1 - 2) ∧
    (a.normal.x : ℚ) - 1 ≤ 10^15 * cb.1 ∧
    10^15 * cb.2 ≤ (a.normal.x : ℚ) + 1 ∧
    (a.normal.y : ℚ) - 1 ≤ 10^15 * sb.1 ∧
    10^15 * sb.2 ≤ (a.normal.y : ℚ) + 1)

def checkForestLeafWithInput (k : Fin 176) (input : ForestCaseInput k)
    (hinput : input = caseInput k)
    (raw : ForestBox (Classification.Input.caseBoundary k))
    (leaf : ForestLeafCertificate (Classification.Input.caseBoundary k)) : Bool :=
  let leafBox := leaf.boxFromBoundary input.boundary
    (by rw [hinput]; exact caseInput_boundary k)
  decide (leaf.lowerNumerators.length = input.boundary ∧
    leaf.upperNumerators.length = input.boundary) &&
  ForestBox.checkDifferenceRefinesNat input.boundary raw leafBox
    (fun i j => caseDifferenceRatAt input i j) &&
  (leaf.force.check) &&
  decide (leaf.force.boundary = input.boundary) &&
  decide (∀ e ∈ leaf.force.rods,
    (e.source, e.target) ∈ auxiliary input.boundary input.faces) &&
  (List.finRange leaf.force.caps.length).all (fun i =>
    checkArcCap (leaf.force.caps.get i)
      (leafBox.lower (capTurnCoordinates k input hinput i))
      (leafBox.upper (capTurnCoordinates k input hinput i)))

def checkForestLeaf (k : Fin 176)
    (raw : ForestBox (Classification.Input.caseBoundary k))
    (leaf : ForestLeafCertificate (Classification.Input.caseBoundary k)) : Bool :=
  checkForestLeafWithInput k (caseInput k) rfl raw leaf

namespace ForestTree

def checkLeavesWithInput {k : Fin 176} (input : ForestCaseInput k)
    (hinput : input = caseInput k)
    (t : ForestTree (Classification.Input.caseBoundary k))
    (raw : ForestBox (Classification.Input.caseBoundary k))
    (leaves : List (ForestLeafCertificate (Classification.Input.caseBoundary k))) : Bool :=
  match t with
  | .leaf tag =>
      match leaves with
      | [entry] =>
          decide (entry.tag = tag) && checkForestLeafWithInput k input hinput raw entry
      | _ => false
  | .split axis cut left right =>
      let parts := leaves.splitAt left.leafCount
      decide (leaves.length = left.leafCount + right.leafCount) &&
    left.checkLeavesWithInput input hinput (raw.left axis cut) parts.1 &&
        right.checkLeavesWithInput input hinput (raw.right axis cut) parts.2
termination_by t

def checkLeaves {k : Fin 176} (t : ForestTree (Classification.Input.caseBoundary k))
    (raw : ForestBox (Classification.Input.caseBoundary k))
    (leaves : List (ForestLeafCertificate (Classification.Input.caseBoundary k))) : Bool :=
  checkLeavesWithInput (caseInput k) rfl t raw leaves

end ForestTree

def checkForestCaseSlotAt (cert : ForestCertificate) (k : Fin 176) : Bool :=
  match forestCaseData cert k with
  | none => decide (k = Classification.Input.candidateCase)
  | some row =>
      let input := caseInput k
      decide (row.caseLabel = k.val ∧ k ≠ Classification.Input.candidateCase) &&
      row.tree.checkLeavesWithInput input rfl
        (caseRootForestBoxFrom k input (caseInput_boundary k)) row.leaves

def checkForestCaseSlot (cert : ForestCertificate) (k : Fin 176) : Bool :=
  checkForestCaseSlotAt cert k

private theorem checkForestCaseSlot_eq (cert : ForestCertificate) (k : Fin 176) :
    checkForestCaseSlot cert k = checkForestCaseSlotAt cert k := rfl

/-- Check a contiguous case range; ranges are useful for progress reporting on
large exact certificates and share the same per-case predicate as the full test. -/
def checkForestRange (cert : ForestCertificate) (lo hi : ℕ) : Bool :=
  (List.finRange 176).all (fun k =>
    if lo ≤ k.val ∧ k.val < hi then checkForestCaseSlot cert k else true)

/-- Seven exact ranges partition all 176 slots, including the omitted candidate slot. -/
def checkForestChunks (cert : ForestCertificate) : List Bool :=
  [ checkForestRange cert 0 25
  , checkForestRange cert 25 50
  , checkForestRange cert 50 75
  , checkForestRange cert 75 100
  , checkForestRange cert 100 125
  , checkForestRange cert 125 150
  , checkForestRange cert 150 176 ]

def checkForest (cert : ForestCertificate) : Bool :=
  decide (cert.caseData.size = 176) && (checkForestChunks cert).all id

private theorem checkForestRange_slot (cert : ForestCertificate)
    (lo hi : ℕ) (h : checkForestRange cert lo hi = true)
    (k : Fin 176) (hlo : lo ≤ k.val) (hhi : k.val < hi) :
    checkForestCaseSlot cert k = true := by
  unfold checkForestRange at h
  have hall := (List.all_eq_true.mp h) k (by simp)
  simpa [hlo, hhi] using hall

theorem checkForest_slot_of_chunks (cert : ForestCertificate)
    (hchunks : ∀ b ∈ checkForestChunks cert, b = true) (k : Fin 176) :
    checkForestCaseSlot cert k = true := by
  have hcover :
      (0 ≤ k.val ∧ k.val < 25) ∨
      (25 ≤ k.val ∧ k.val < 50) ∨
      (50 ≤ k.val ∧ k.val < 75) ∨
      (75 ≤ k.val ∧ k.val < 100) ∨
      (100 ≤ k.val ∧ k.val < 125) ∨
      (125 ≤ k.val ∧ k.val < 150) ∨
      (150 ≤ k.val ∧ k.val < 176) := by omega
  rcases hcover with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact checkForestRange_slot cert 0 25 (hchunks _ (by simp [checkForestChunks]))
      k h0.1 h0.2
  · exact checkForestRange_slot cert 25 50 (hchunks _ (by simp [checkForestChunks]))
      k h1.1 h1.2
  · exact checkForestRange_slot cert 50 75 (hchunks _ (by simp [checkForestChunks]))
      k h2.1 h2.2
  · exact checkForestRange_slot cert 75 100 (hchunks _ (by simp [checkForestChunks]))
      k h3.1 h3.2
  · exact checkForestRange_slot cert 100 125 (hchunks _ (by simp [checkForestChunks]))
      k h4.1 h4.2
  · exact checkForestRange_slot cert 125 150 (hchunks _ (by simp [checkForestChunks]))
      k h5.1 h5.2
  · exact checkForestRange_slot cert 150 176 (hchunks _ (by simp [checkForestChunks]))
      k h6.1 h6.2

theorem checkForest_slot_of_true (cert : ForestCertificate)
    (h : checkForest cert = true) (k : Fin 176) :
    checkForestCaseSlot cert k = true := by
  have hparts := Bool.and_eq_true_iff.mp h
  have hchunks : ∀ b ∈ checkForestChunks cert, b = true := by
    intro b hb
    have hall := (List.all_eq_true.mp hparts.2) b hb
    simpa using hall
  exact checkForest_slot_of_chunks cert hchunks k

private theorem caseDifferenceRat_cast (k : Fin 176)
    (i j : Fin (Classification.Input.caseBoundary k)) :
    (caseDifferenceRat k i j : ℝ) = caseDifferenceMatrix k i j := by
  simp [caseDifferenceRat, caseDifferenceMatrix,
    caseDifference, Classification.Input.caseDifferenceNumerators]

theorem caseRootForestBox_toClosedBox (k : Fin 176) :
    (caseRootForestBox k).toClosedBox = CaseRootBox k := by
  apply Exact.Root.ClosedBox.ext
  · funext i
    let z : Fin (Classification.Input.caseBoundary k) := ⟨0, by
      have hb := case_boundary_ge_eleven k
      omega⟩
    dsimp [caseRootForestBox, caseRootForestBoxFrom,
      ForestBox.toClosedBox, Exact.Root.ClosedBox.ofRat, ForestBox.lower, CaseRootBox]
    simp only [Array.getElem_ofFn]
    have hrat : caseDifferenceRatAt (caseInput k) i.val 0 =
        caseDifferenceRat k i z := by
      simpa [z] using caseDifferenceRatAt_caseInput k i z
    rw [hrat]
    push_cast
    rw [caseDifferenceRat_cast]
    simp [caseDifferenceMatrix, z]
  · funext i
    let z : Fin (Classification.Input.caseBoundary k) := ⟨0, by
      have hb := case_boundary_ge_eleven k
      omega⟩
    dsimp [caseRootForestBox, caseRootForestBoxFrom,
      ForestBox.toClosedBox, Exact.Root.ClosedBox.ofRat, ForestBox.upper, CaseRootBox]
    simp only [Array.getElem_ofFn]
    have hrat : caseDifferenceRatAt (caseInput k) 0 i.val =
        caseDifferenceRat k z i := by
      simpa [z] using caseDifferenceRatAt_caseInput k z i
    rw [hrat]
    rw [caseDifferenceRat_cast]
    simp [caseDifferenceMatrix, z]

theorem differenceRefines_real_of_rat (k : Fin 176)
    {raw tight : ForestBox (Classification.Input.caseBoundary k)}
    (h : raw.DifferenceRefines tight (caseDifferenceMatrixRat k)) :
    raw.toClosedBox.DifferenceRefines tight.toClosedBox (caseDifferenceMatrix k) := by
  intro j
  obtain ⟨hl, hu⟩ := h j
  constructor
  · rcases hl with hl | ⟨i, hi⟩
    · exact Or.inl (by
        change ((tight.lower j : ℚ) : ℝ) ≤ ((raw.lower j : ℚ) : ℝ)
        exact_mod_cast hl)
    · exact Or.inr ⟨i, by
        have hcast := caseDifferenceRat_cast k j i
        change ((tight.lower j : ℚ) : ℝ) ≤
          ((raw.lower i : ℚ) : ℝ) - caseDifferenceMatrix k j i
        rw [← hcast]
        exact_mod_cast hi⟩
  · rcases hu with hu | ⟨i, hi⟩
    · exact Or.inl (by
        change ((raw.upper j : ℚ) : ℝ) ≤ ((tight.upper j : ℚ) : ℝ)
        exact_mod_cast hu)
    · exact Or.inr ⟨i, by
        have hcast := caseDifferenceRat_cast k i j
        change ((raw.upper i : ℚ) : ℝ) + caseDifferenceMatrix k i j ≤
          ((tight.upper j : ℚ) : ℝ)
        rw [← hcast]
        exact_mod_cast hi⟩

private theorem arcCapBounds_of_check (a : Cap) (lo hi : ℚ)
    (h : checkArcCap a lo hi = true) : a.BoundsOn (lo : ℝ) (hi : ℝ) := by
  let mid : ℚ := (lo + hi) / 2
  let halfWidth : ℚ := (hi - lo) / 2
  let sb := Exact.Interval.RationalTrig.sinTurnBounds mid
  let cb := Exact.Interval.RationalTrig.cosTurnBounds mid
  let wb := Exact.Interval.RationalTrig.cosTurnBounds halfWidth
  unfold checkArcCap at h
  simp only [Bool.and_eq_true_iff] at h
  rcases h with ⟨hdom, hbnd⟩
  have hdom' := of_decide_eq_true hdom
  rcases hdom' with ⟨hlo, horder, hhi, hwidth⟩
  have hmid : 0 ≤ mid ∧ mid ≤ 1 := by
    dsimp [mid]
    constructor <;> linarith
  have hhalfWidth : 0 ≤ halfWidth ∧ halfWidth ≤ 1 := by
    dsimp [halfWidth]
    constructor <;> linarith
  have hbnd' := of_decide_eq_true hbnd
  rcases hbnd' with ⟨hsupportQ, hxloQ, hxhiQ, hyloQ, hyhiQ⟩
  have hsnd : (sb.1 : ℝ) ≤ Real.sin (2 * Real.pi * mid) ∧
      Real.sin (2 * Real.pi * mid) ≤ (sb.2 : ℝ) := by
    simpa [sb] using Exact.Interval.RationalTrig.sinTurn_enclosed mid hmid
  have hcosnd : (cb.1 : ℝ) ≤ Real.cos (2 * Real.pi * mid) ∧
      Real.cos (2 * Real.pi * mid) ≤ (cb.2 : ℝ) := by
    simpa [cb] using Exact.Interval.RationalTrig.cosTurn_enclosed mid hmid
  have hwnd : (wb.1 : ℝ) ≤ Real.cos (2 * Real.pi * halfWidth) ∧
      Real.cos (2 * Real.pi * halfWidth) ≤ (wb.2 : ℝ) := by
    simpa [wb] using Exact.Interval.RationalTrig.cosTurn_enclosed halfWidth hhalfWidth
  have hsupportR : (a.offset : ℝ) ≤ 1000 * ((10^15 : ℝ) * (wb.1 : ℝ) - 2) := by
    exact_mod_cast hsupportQ
  have hangleWidth : 2 * Real.pi * (halfWidth : ℝ) = Real.pi * ((hi : ℝ) - lo) := by
    dsimp [halfWidth]
    push_cast
    ring
  have hwidthLo : (wb.1 : ℝ) ≤ Real.cos (Real.pi * ((hi : ℝ) - lo)) := by
    rw [← hangleWidth]
    exact hwnd.1
  have hwidthScaled : (10^15 : ℝ) * (wb.1 : ℝ) - 2 ≤
      (10^15 : ℝ) * Real.cos (Real.pi * ((hi : ℝ) - lo)) - 2 := by
    have hm := mul_le_mul_of_nonneg_left hwidthLo (by norm_num : (0:ℝ) ≤ (10^15 : ℝ))
    linarith
  have hsupport : (a.offset : ℝ) ≤
      1000 * ((10^15 : ℝ) * Real.cos (Real.pi * ((hi : ℝ) - lo)) - 2) := by
    have hm := mul_le_mul_of_nonneg_left hwidthScaled (by norm_num : (0:ℝ) ≤ (1000:ℝ))
    linarith
  have hangleMid : 2 * Real.pi * (mid : ℝ) =
      2 * Real.pi * (((lo : ℝ) + hi) / 2) := by
    dsimp [mid]
    push_cast
    ring
  have hxlo : (a.normal.x : ℝ) - 1 ≤ (10^15 : ℝ) * Real.cos (2 * Real.pi * (mid : ℝ)) := by
    have h := (show (a.normal.x : ℝ) - 1 ≤ (10^15 : ℝ) * (cb.1 : ℝ) by exact_mod_cast hxloQ)
    have hcoslo := mul_le_mul_of_nonneg_left hcosnd.1
      (by norm_num : (0:ℝ) ≤ (10^15 : ℝ))
    nlinarith
  have hxhi : (10^15 : ℝ) * Real.cos (2 * Real.pi * (mid : ℝ)) ≤
      (a.normal.x : ℝ) + 1 := by
    have h := (show (10^15 : ℝ) * (cb.2 : ℝ) ≤ (a.normal.x : ℝ) + 1 by exact_mod_cast hxhiQ)
    have hcoshi := mul_le_mul_of_nonneg_left hcosnd.2
      (by norm_num : (0:ℝ) ≤ (10^15 : ℝ))
    nlinarith
  have hylo : (a.normal.y : ℝ) - 1 ≤ (10^15 : ℝ) * Real.sin (2 * Real.pi * (mid : ℝ)) := by
    have h := (show (a.normal.y : ℝ) - 1 ≤ (10^15 : ℝ) * (sb.1 : ℝ) by exact_mod_cast hyloQ)
    have hsinlo := mul_le_mul_of_nonneg_left hsnd.1
      (by norm_num : (0:ℝ) ≤ (10^15 : ℝ))
    nlinarith
  have hyhi : (10^15 : ℝ) * Real.sin (2 * Real.pi * (mid : ℝ)) ≤
      (a.normal.y : ℝ) + 1 := by
    have h := (show (10^15 : ℝ) * (sb.2 : ℝ) ≤ (a.normal.y : ℝ) + 1 by exact_mod_cast hyhiQ)
    have hsinhigh := mul_le_mul_of_nonneg_left hsnd.2
      (by norm_num : (0:ℝ) ≤ (10^15 : ℝ))
    nlinarith
  have hnormalX : |(a.normal.x : ℝ) - (10^15 : ℝ) *
      Real.cos (2 * Real.pi * (((lo : ℝ) + hi) / 2))| ≤ 1 := by
    rw [← hangleMid, abs_le]
    constructor <;> linarith
  have hnormalY : |(a.normal.y : ℝ) - (10^15 : ℝ) *
      Real.sin (2 * Real.pi * (((lo : ℝ) + hi) / 2))| ≤ 1 := by
    rw [← hangleMid, abs_le]
    constructor <;> linarith
  refine ⟨⟨?_, ?_⟩, hsupport, hnormalX, hnormalY⟩
  · have horderR : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast horder
    linarith
  · have hwidthR : ((hi - lo : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) :=
      Rat.cast_le.2 hwidth
    have hsub : ((hi - lo : ℚ) : ℝ) = (hi : ℝ) - (lo : ℝ) := by norm_cast
    rw [← hsub]
    simpa using hwidthR

theorem forestLeafFacts_of_check (k : Fin 176)
    (raw : ForestBox (Classification.Input.caseBoundary k))
    (leaf : ForestLeafCertificate (Classification.Input.caseBoundary k))
    (h : checkForestLeaf k raw leaf = true) :
    LeafCertificateFacts k leaf.box.toClosedBox leaf.force := by
  unfold checkForestLeaf at h
  unfold checkForestLeafWithInput at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hshape, hcontract⟩, hforce⟩, hboundary⟩, hrods⟩, hcaps⟩
  have hshape' : leaf.hasBoxShape := by
    simpa [ForestLeafCertificate.hasBoxShape, caseInput_boundary k] using hshape
  have hcontract' : raw.DifferenceRefines leaf.box (caseDifferenceMatrixRat k) := by
    have hcontractCheck : ForestBox.checkDifferenceRefinesNat
        (caseInput k).boundary raw leaf.box
        (fun i j => caseDifferenceRatAt (caseInput k) i j) = true := by
      simpa using hcontract
    have hdiff := ForestBox.differenceRefines_of_checkNat
      (caseInput k).boundary (caseInput_boundary k) raw leaf.box
      (fun i j => caseDifferenceRatAt (caseInput k) i j) hcontractCheck
    rw [caseInput_natMatrix_eq k] at hdiff
    exact hdiff
  have hvalid : leaf.force.Valid := ForceCertificate.valid_of_check leaf.force hforce
  have hboundary' : leaf.force.boundary = Classification.Input.caseBoundary k :=
    hboundary.trans (caseInput_boundary k)
  have hrods' : ∀ e ∈ leaf.force.rods,
      (e.source, e.target) ∈ auxiliary (Classification.Input.caseBoundary k)
        (Classification.Input.caseFaces k) := by
    simpa [caseInput_boundary k, caseInput_faces k] using hrods
  have hcaps' : ∀ i : Fin leaf.force.caps.length,
      (leaf.force.caps.get i).BoundsOn
        (leaf.box.toClosedBox.lower (forceCapCoordinate k leaf.force hvalid hboundary' i))
        (leaf.box.toClosedBox.upper (forceCapCoordinate k leaf.force hvalid hboundary' i)) := by
    intro i
    have hall := List.all_eq_true.mp hcaps
    have hi : i ∈ List.finRange leaf.force.caps.length := by simp
    have hitem := hall i hi
    have hitem' : checkArcCap (leaf.force.caps.get i)
        (leaf.box.lower (capTurnCoordinates k (caseInput k) rfl i))
        (leaf.box.upper (capTurnCoordinates k (caseInput k) rfl i)) = true := by
      simpa using hitem
    have hcoord : forceCapCoordinate k leaf.force hvalid hboundary' i =
        capTurnCoordinates k (caseInput k) rfl i := by
      apply Fin.ext
      have hlen := hvalid.2.2.2.1
      rw [hboundary'] at hlen
      have hlt : i.val + 1 < Classification.Input.caseBoundary k := by omega
      change i.val + 1 = (i.val + 1) % (caseInput k).boundary
      rw [caseInput_boundary k]
      exact (Nat.mod_eq_of_lt hlt).symm
    have hcap := arcCapBounds_of_check (leaf.force.caps.get i)
      (leaf.box.lower (capTurnCoordinates k (caseInput k) rfl i))
      (leaf.box.upper (capTurnCoordinates k (caseInput k) rfl i)) hitem'
    simpa [hcoord, ForestBox.toClosedBox, Exact.Root.ClosedBox.ofRat] using hcap
  refine ⟨hvalid, hboundary', ?_, hcaps'⟩
  intro e he
  have ha := hrods' e he
  exact ⟨(e.source, e.target), ha, rfl, rfl⟩

theorem forestContraction_of_check (k : Fin 176)
    (raw : ForestBox (Classification.Input.caseBoundary k))
    (leaf : ForestLeafCertificate (Classification.Input.caseBoundary k))
    (h : checkForestLeaf k raw leaf = true) :
    raw.DifferenceRefines leaf.box (caseDifferenceMatrixRat k) := by
  unfold checkForestLeaf at h
  unfold checkForestLeafWithInput at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨_, hcontract⟩, _⟩, _⟩, _⟩, _⟩
  have hcontractCheck : ForestBox.checkDifferenceRefinesNat
      (caseInput k).boundary raw leaf.box
      (fun i j => caseDifferenceRatAt (caseInput k) i j) = true := by
    simpa using hcontract
  have hdiff := ForestBox.differenceRefines_of_checkNat
    (caseInput k).boundary (caseInput_boundary k) raw leaf.box
    (fun i j => caseDifferenceRatAt (caseInput k) i j) hcontractCheck
  rw [caseInput_natMatrix_eq k] at hdiff
  exact hdiff

/-! A successful recursive check is assembled at its leaf occurrences. The
finite row and force record remain attached to the leaf reached by the tree;
no global tag lookup or static-tree matching is needed. -/

theorem ForestTree.checkLeaves_assembly_facts {k : Fin 176}
    (input : ForestCaseInput k) (hinput : input = caseInput k)
    (tree : ForestTree (Classification.Input.caseBoundary k))
    (raw : ForestBox (Classification.Input.caseBoundary k))
    (realRaw : ClosedBox (Classification.Input.caseBoundary k))
    (leaves : List (ForestLeafCertificate (Classification.Input.caseBoundary k)))
    (hbind : raw.toClosedBox = realRaw)
    (h : tree.checkLeavesWithInput input hinput raw leaves = true) :
    (tree.toBoxForest realRaw).ForallLeaves (fun tag b =>
      ∃ leaf ∈ leaves, leaf.tag = tag ∧
        LeafCertificateFacts k leaf.box.toClosedBox leaf.force ∧
        b.DifferenceRefines leaf.box.toClosedBox (caseDifferenceMatrix k)) := by
  induction tree generalizing raw realRaw leaves with
  | leaf tag =>
      cases leaves with
      | nil => simp [ForestTree.checkLeavesWithInput] at h
      | cons entry tail =>
          cases tail with
          | nil =>
              have hc : entry.tag = tag ∧
                  checkForestLeafWithInput k input hinput raw entry = true := by
                simpa [ForestTree.checkLeavesWithInput] using h
              have hentry : checkForestLeaf k raw entry = true := by
                simpa [checkForestLeaf, hinput] using hc.2
              have hfacts := forestLeafFacts_of_check k raw entry hentry
              have hcontract := forestContraction_of_check k raw entry hentry
              have hcontractReal := differenceRefines_real_of_rat k hcontract
              rw [hbind] at hcontractReal
              change ∃ leaf ∈ [entry], leaf.tag = tag ∧
                LeafCertificateFacts k leaf.box.toClosedBox leaf.force ∧
                realRaw.DifferenceRefines leaf.box.toClosedBox (caseDifferenceMatrix k)
              exact ⟨entry, by simp, hc.1, hfacts, hcontractReal⟩
          | cons extra rest => simp [ForestTree.checkLeavesWithInput] at h
  | split axis cut left right ihLeft ihRight =>
      let parts := leaves.splitAt left.leafCount
      simp only [ForestTree.checkLeavesWithInput, Bool.and_eq_true_iff,
        decide_eq_true_eq] at h
      rcases h with ⟨⟨_, hleft⟩, hright⟩
      have hleftBox : (raw.left axis cut).toClosedBox =
          Exact.Root.ClosedBox.left realRaw axis (cut : ℝ) := by
        rw [ForestBox.left_toClosedBox, hbind]
      have hrightBox : (raw.right axis cut).toClosedBox =
          Exact.Root.ClosedBox.right realRaw axis (cut : ℝ) := by
        rw [ForestBox.right_toClosedBox, hbind]
      have hleft := ihLeft (raw.left axis cut)
        (Exact.Root.ClosedBox.left realRaw axis (cut : ℝ)) parts.1 hleftBox hleft
      have hright := ihRight (raw.right axis cut)
        (Exact.Root.ClosedBox.right realRaw axis (cut : ℝ)) parts.2 hrightBox hright
      have hparts : parts.1 ++ parts.2 = leaves := by
        simp [parts, List.take_append_drop]
      have hleft' : (left.toBoxForest (Exact.Root.ClosedBox.left realRaw axis (cut : ℝ))).ForallLeaves
          (fun tag b => ∃ leaf ∈ leaves, leaf.tag = tag ∧
            LeafCertificateFacts k leaf.box.toClosedBox leaf.force ∧
            b.DifferenceRefines leaf.box.toClosedBox (caseDifferenceMatrix k)) := by
        apply Exact.Root.BoxForest.forallLeaves_mono _ hleft
        intro tag b hleaf
        rcases hleaf with ⟨leaf, hmem, htag, hfacts, hcontract⟩
        have hmem' : leaf ∈ leaves := by
          rw [← hparts]
          exact List.mem_append.mpr (Or.inl hmem)
        exact ⟨leaf, hmem', htag, hfacts, hcontract⟩
      have hright' : (right.toBoxForest (Exact.Root.ClosedBox.right realRaw axis (cut : ℝ))).ForallLeaves
          (fun tag b => ∃ leaf ∈ leaves, leaf.tag = tag ∧
            LeafCertificateFacts k leaf.box.toClosedBox leaf.force ∧
            b.DifferenceRefines leaf.box.toClosedBox (caseDifferenceMatrix k)) := by
        apply Exact.Root.BoxForest.forallLeaves_mono _ hright
        intro tag b hleaf
        rcases hleaf with ⟨leaf, hmem, htag, hfacts, hcontract⟩
        have hmem' : leaf ∈ leaves := by
          rw [← hparts]
          exact List.mem_append.mpr (Or.inr hmem)
        exact ⟨leaf, hmem', htag, hfacts, hcontract⟩
      exact ⟨hleft', hright'⟩

private theorem checkedForestCaseRow_exists (cert : ForestCertificate)
    (k : Fin 176) (hslot : checkForestCaseSlot cert k = true)
    (hk : k ≠ Classification.Input.candidateCase) :
    ∃ row : ForestCaseCertificate k,
      forestCaseData cert k = some row ∧
      row.tree.checkLeavesWithInput (caseInput k) rfl
        (caseRootForestBoxFrom k (caseInput k) (caseInput_boundary k))
        row.leaves = true := by
  change checkForestCaseSlotAt cert k = true at hslot
  cases hrow : forestCaseData cert k with
  | none => simp [checkForestCaseSlotAt, hrow, hk] at hslot
  | some row =>
      simp only [checkForestCaseSlotAt, hrow] at hslot
      rcases Bool.and_eq_true_iff.mp hslot with ⟨_, htree⟩
      exact ⟨row, rfl, htree⟩

/-- An accepted slot excludes the same original case without checking other slots. -/
theorem checkForestCaseSlot_sound (cert : ForestCertificate)
    (k : Fin 176) (hslot : checkForestCaseSlot cert k = true)
    (hk : k ≠ Classification.Input.candidateCase)
    (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ)
    (hρ : ρ ≤ (Classification.Input.forceUpper : ℝ)) (hcase : CaseRealization k u z ρ) :
    False := by
  obtain ⟨row, _, hchecked⟩ := checkedForestCaseRow_exists cert k hslot hk
  have htree : row.tree.checkLeavesWithInput (caseInput k) rfl
      (caseRootForestBox k) row.leaves = true := hchecked
  let forest := row.tree.toBoxForest (CaseRootBox k)
  have hleaf := row.tree.checkLeaves_assembly_facts (caseInput k) rfl
    (caseRootForestBox k) (CaseRootBox k) row.leaves
    (caseRootForestBox_toClosedBox k) htree
  have hdata : forest.ForallLeaves (fun _ raw =>
      ∃ (box : ClosedBox (Classification.Input.caseBoundary k)) (force : ForceCertificate),
        LeafCertificateFacts k box force ∧
          raw.DifferenceRefines box (caseDifferenceMatrix k)) := by
    apply forest.forallLeaves_mono hleaf
    intro tag raw hleaf
    rcases hleaf with ⟨leaf, _, _, hfacts, hcontract⟩
    exact ⟨leaf.box.toClosedBox, leaf.force, hfacts, hcontract⟩
  have hsemantic := case_leaf_exclusion_of_assembly_data forest hdata
  have hexclude : forest.ForallLeaves (fun _ box =>
      ∀ x, box.Contains x → x = caseBoundaryRestriction k u → False) := by
    apply forest.forallLeaves_mono hsemantic
    intro tag box hl x hbox hx
    subst x
    exact hl u z ρ hcase hbox hρ
  exact forest.excludes hexclude (caseBoundaryRestriction k u)
    (case_angular_in_root_box k u hcase.2.1) rfl trivial

theorem checkForest_sound (cert : ForestCertificate)
    (h : checkForest cert = true) : NoncandidateExclusionGoal := by
  intro k u z ρ hk hρ hcase
  exact checkForestCaseSlot_sound cert k (checkForest_slot_of_true cert h k)
    hk u z ρ hρ hcase


end DiskCovering.N16.Lower.Residual.Forest
