module

public import DiskCovering.N15.Lower.Classification.FiniteModel
public import DiskCovering.N15.Lower.Residual.AngleTree

@[expose] public section

/-! The exact four-rod signatures and min-plus difference closure.

`baseConstraints` is the literal finite system used by the original
acceptor.  Its inequalities are explicit real hypotheses in `sound`.
The theorem proves that the computed closure preserves that one real
angle vector; no separate angle is selected per row or per tree node.
-/
namespace DiskCovering.N15.Lower.Classification.Census

def outerAdjacent (m : Model) (i j : Nat) : Bool :=
  decide (i = j) || m.faces.zipIdx.any (fun (f, _) =>
    decide (i ∈ f.vertices ∧ j ∈ f.vertices))

def anchorsLinked (m : Model) (i j : Nat) : Bool :=
  outerAdjacent m i j || outerAdjacent m i ((j+1) % m.B) ||
    outerAdjacent m ((i+1) % m.B) j ||
    outerAdjacent m ((i+1) % m.B) ((j+1) % m.B)

def insertMask (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x = y then y :: ys else
      if x < y then x :: y :: ys else y :: insertMask x ys

def pairSignature (m : Model) (i j : Nat) : Option (List Nat) :=
  if ¬ (i < j ∧ j < m.B) then some [] else
  if anchorsLinked m i j = false ∨ min (j-i) (m.B-(j-i)) ≤ 2 then some [] else
  let left := (j-i)*10306 < 100000-21954
  let right := (m.B-(j-i))*10306 < 100000-21954
  if left ∧ right then none else
  if left then some [2^j-2^i] else
  if right then some [(2^m.B-1)-(2^j-2^i)] else some []

def collectSignatures (m : Model) : List (Nat × Nat) → Option (List Nat)
  | [] => some []
  | (i,j) :: rest => do
      let here ← pairSignature m i j
      let later ← collectSignatures m rest
      return here.foldr insertMask later

def signature (m : Model) : Option (List Nat) :=
  collectSignatures m ((List.range m.B).flatMap fun i =>
    (List.range m.B).map (fun j => (i,j)))

structure DifferenceRow where
  source : Nat
  target : Nat
  numerator : Int
  deriving Repr, DecidableEq

def maskStart (B mask : Nat) : Nat :=
  ((List.range B).filter fun i => mask.testBit i &&
    !(mask.testBit ((i+B-1)%B))).headD 0

def maskEnd (B mask : Nat) : Nat :=
  ((List.range B).filter fun i => !(mask.testBit i) &&
    mask.testBit ((i+B-1)%B)).headD 0

def maskDifference (B mask : Nat) : DifferenceRow :=
  let i := maskStart B mask
  let j := maskEnd B mask
  ⟨i,j,21954 - if j < i then 100000 else 0⟩

def baseConstraints (B : Nat) (masks : List Nat) : List DifferenceRow :=
  (List.range (B-1)).flatMap (fun i => [⟨i,i+1,10306⟩, ⟨i+1,i,0⟩]) ++
    [⟨B-1,0,10306-100000⟩, ⟨0,B-1,100000⟩] ++
    masks.map (maskDifference B)

abbrev IntegerMatrix := Array (Array Int)

def matrixEntry (M : IntegerMatrix) (i j : Nat) : Int :=
  (M[i]?.getD #[])[j]?.getD 0

def matrixOf (B : Nat) (f : Nat → Nat → Int) : IntegerMatrix :=
  Array.ofFn (fun i : Fin B => Array.ofFn (fun j : Fin B => f i j))

theorem matrixOf_entry (B : Nat) (f : Nat → Nat → Int)
    (i j : Nat) (hi : i < B) (hj : j < B) :
    matrixEntry (matrixOf B f) i j = f i j := by
  simp [matrixEntry, matrixOf, hi, hj]

def addDifference (B : Nat) (M : IntegerMatrix) (row : DifferenceRow) : IntegerMatrix :=
  matrixOf B (fun i j => if i = row.source ∧ j = row.target
    then min (matrixEntry M i j) row.numerator else matrixEntry M i j)

def initialMatrix (B : Nat) (masks : List Nat) : IntegerMatrix :=
  (baseConstraints B masks).foldl (addDifference B)
    (matrixOf B (fun i j => if i = j then 0 else 10^8))

def closureStep (B : Nat) (M : IntegerMatrix) (k : Nat) : IntegerMatrix :=
  matrixOf B (fun i j => min (matrixEntry M i j)
    (matrixEntry M i k + matrixEntry M k j))

def closedMatrix (B : Nat) (masks : List Nat) : IntegerMatrix :=
  (List.range B).foldl (closureStep B) (initialMatrix B masks)

def differenceMatrix (B : Nat) (masks : List Nat) : Residual.Forest.DifferenceMatrix :=
  { n := B
    values := (closedMatrix B masks).foldl (fun acc row => acc ++ row) #[] }

def MatrixHolds (B : Nat) (M : IntegerMatrix) (u : Nat → ℝ) : Prop :=
  ∀ i, i < B → ∀ j, j < B →
    100000 * (u j-u i) ≤ (matrixEntry M i j : ℝ)

def RowHolds (row : DifferenceRow) (u : Nat → ℝ) : Prop :=
  100000 * (u row.target-u row.source) ≤ (row.numerator : ℝ)

private theorem cast_min_int (a b : Int) :
    ((min a b : Int) : ℝ) = min (a : ℝ) (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]

theorem addDifference_sound (B : Nat) (M : IntegerMatrix) (row : DifferenceRow)
    (u : Nat → ℝ) (hM : MatrixHolds B M u) (hrow : RowHolds row u) :
    MatrixHolds B (addDifference B M row) u := by
  intro i hi j hj
  rw [addDifference, matrixOf_entry _ _ i j hi hj]
  split_ifs with heq
  · rw [cast_min_int]
    exact le_min (hM i hi j hj) (by simpa [RowHolds, heq.1, heq.2] using hrow)
  · exact hM i hi j hj

theorem addDifferences_sound (B : Nat) (M : IntegerMatrix) (rs : List DifferenceRow)
    (u : Nat → ℝ) (hM : MatrixHolds B M u)
    (hrs : ∀ row ∈ rs, RowHolds row u) :
    MatrixHolds B (rs.foldl (addDifference B) M) u := by
  induction rs generalizing M with
  | nil => exact hM
  | cons row rs ih =>
    apply ih (addDifference B M row)
    · exact addDifference_sound B M row u hM (hrs row (by simp))
    · intro r hr
      exact hrs r (List.mem_cons_of_mem row hr)

theorem initialMatrix_sound (B : Nat) (masks : List Nat) (u : Nat → ℝ)
    (hu : ∀ i, i < B → 0 ≤ u i ∧ u i ≤ 1)
    (hrows : ∀ row ∈ baseConstraints B masks, RowHolds row u) :
    MatrixHolds B (initialMatrix B masks) u := by
  apply addDifferences_sound B _ _ u ?_ hrows
  intro i hi j hj
  rw [matrixOf_entry B _ i j hi hj]
  by_cases hij : i = j
  · simp [hij]
  · simp only [ite_eq_right hij]
    have h0 := (hu i hi).1
    have h1 := (hu j hj).2
    norm_num
    linarith

theorem closureStep_sound (B : Nat) (M : IntegerMatrix) (u : Nat → ℝ)
    (hM : MatrixHolds B M u) (k : Nat) (hk : k < B) :
    MatrixHolds B (closureStep B M k) u := by
  intro i hi j hj
  rw [closureStep, matrixOf_entry _ _ i j hi hj, cast_min_int]
  refine le_min (hM i hi j hj) ?_
  push_cast
  linarith [hM i hi k hk, hM k hk j hj]

theorem closureSteps_sound (B : Nat) (M : IntegerMatrix) (ks : List Nat)
    (u : Nat → ℝ) (hM : MatrixHolds B M u) (hks : ∀ k ∈ ks, k < B) :
    MatrixHolds B (ks.foldl (closureStep B) M) u := by
  induction ks generalizing M with
  | nil => exact hM
  | cons k ks ih =>
    apply ih (closureStep B M k)
    · exact closureStep_sound B M u hM k (hks k (by simp))
    · intro l hl
      exact hks l (List.mem_cons_of_mem k hl)

theorem closedMatrix_sound (B : Nat) (masks : List Nat) (u : Nat → ℝ)
    (hu : ∀ i, i < B → 0 ≤ u i ∧ u i ≤ 1)
    (hrows : ∀ row ∈ baseConstraints B masks, RowHolds row u) :
    MatrixHolds B (closedMatrix B masks) u := by
  apply closureSteps_sound B _ _ u (initialMatrix_sound B masks u hu hrows)
  intro k hk
  exact List.mem_range.mp hk

/-- A finite row-by-row binding avoids any assumption about an external
Floyd-Warshall run or about array flattening. -/
def matrixBindingCheck (B : Nat) (masks : List Nat) (M : Residual.Forest.DifferenceMatrix) : Bool :=
  let closed := closedMatrix B masks
  decide (M.n = B ∧ M.values.size = B*B) &&
  (List.range B).all (fun i => (List.range B).all (fun j =>
    decide (M.entry i j = (matrixEntry closed i j : ℚ) / 100000)))

theorem matrixBinding_sound {B : Nat} {masks : List Nat} {M : Residual.Forest.DifferenceMatrix}
    (hcheck : matrixBindingCheck B masks M = true) (u : Nat → ℝ)
    (hu : ∀ i, i < B → 0 ≤ u i ∧ u i ≤ 1)
    (hrows : ∀ row ∈ baseConstraints B masks, RowHolds row u) : M.Holds u := by
  simp only [matrixBindingCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at hcheck
  have hc := closedMatrix_sound B masks u hu hrows
  intro i hi j hj
  have hiB : i < B := by simpa [hcheck.1.1] using hi
  have hjB : j < B := by simpa [hcheck.1.1] using hj
  have heq : M.entry i j = (matrixEntry (closedMatrix B masks) i j : ℚ) / 100000 :=
    of_decide_eq_true ((List.all_eq_true.mp
      ((List.all_eq_true.mp hcheck.2) i (List.mem_range.mpr hiB))) j
        (List.mem_range.mpr hjB))
  rw [heq]
  push_cast
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)).mpr (by
    nlinarith [hc i hiB j hjB])

end DiskCovering.N15.Lower.Classification.Census
