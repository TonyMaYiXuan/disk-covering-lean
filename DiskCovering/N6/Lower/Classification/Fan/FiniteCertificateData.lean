module

public import DiskCovering.N6.Lower.Classification.Fan.Fourier
public import DiskCovering.N6.Lower.Classification.Fan.PhaseTrig
public import DiskCovering.N6.Lower.Classification.Fan.AngleSimplex
public import DiskCovering.N6.Lower.Classification.Fan.FinitePolarTuples
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.N6.Lower.Energy.QuarticCosine
public import DiskCovering.Energy.Analytic.QuarticCosineInterval
public import DiskCovering.Energy.Analytic.QuarticIntegerPolar

@[expose] public section

/-! One compact exact certificate for the whole angle simplex.
The sorted polar tuple contributes integer elementary symmetric polynomials.
Only the degree-dependent coefficients need interval arithmetic. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
open Root (b)
open scoped BigOperators Matrix
open DiskCovering.Exact.Interval DiskCovering.N6.Lower.Classification.Fan.FiniteIntervals DiskCovering.N6.Lower.Classification.Fan.FourierData

abbrev Direction := Fin 5

def cap : ℚ := 59/50
def kappa : ℚ := 49/1000
def gamma : ℚ := 1/1000
def scale : ℚ := 10^14

def roundDown (q : ℚ) : ℚ := (⌊q*scale⌋ : ℚ)/scale
def roundUp (q : ℚ) : ℚ := -roundDown (-q)

theorem roundDown_le (q : ℚ) : roundDown q ≤ q := by
  unfold roundDown
  have h := Int.floor_le (q*scale)
  apply (div_le_iff₀ (by norm_num [scale] : (0 : ℚ)<scale)).mpr
  exact h

theorem le_roundUp (q : ℚ) : q ≤ roundUp q := by
  have h := roundDown_le (-q)
  simpa [roundUp] using neg_le_neg h

def phaseIndex (m : Mode) : ℤ := ∑ i : Anchor, (i.val : ℤ)*frequency m i

def phaseNumerator (m : Mode) : Anchor → ℤ :=
  let n := phaseIndex m
  fun j => n - 6 * ∑ i : Anchor, if j.val < i.val then frequency m i else 0

def surplusBox : Bounds := subBounds (pointBounds (6*cap))
  (scaleBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds 2)

def phaseScaleBox : Bounds := scaleBounds surplusBox (1/6)

def vertexBox (m : Mode) (j : Anchor) : Bounds :=
  scaleBounds phaseScaleBox (phaseNumerator m j : ℚ)

def R (m : Mode) : ℚ := roundUp
  ((Finset.univ : Finset Anchor).sup' Finset.univ_nonempty
    (fun j => absUpper (vertexBox m j)))

def cosineBox (m : Mode) : Bounds := DiskCovering.N6.Lower.Classification.Fan.PhaseTrig.cosBox (phaseIndex m)
def sineBox (m : Mode) : Bounds := DiskCovering.N6.Lower.Classification.Fan.PhaseTrig.sinBox (phaseIndex m)

def polynomialBox (m : Mode) : Fin 5 → Bounds :=
  DiskCovering.Energy.Analytic.QuarticCosineInterval.polynomialBox (cosineBox m) (sineBox m) (R m)

def errorUpper (m : Mode) : ℚ :=
  DiskCovering.Energy.Analytic.QuarticCosineInterval.errorUpper (cosineBox m) (sineBox m) (R m)

def scaledPolynomialBox (m : Mode) : Fin 5 → Bounds :=
  let polynomial := polynomialBox m
  fun k => mulBounds (scaleBounds (polynomial k) ((Nat.choose 4 k.val : ℚ)⁻¹))
    (nonnegativePowBounds phaseScaleBox k.val)

/-- Phase numerators and coefficient intervals are independent of the tuple. -/
structure PolarInputs where
  numerators : Vector ℤ 6
  coefficients : Vector Bounds 5

def polarInputs (m : Mode) : PolarInputs :=
  ⟨Vector.ofFn (phaseNumerator m), Vector.ofFn (scaledPolynomialBox m)⟩

def PolarInputs.eval (d : PolarInputs) (t : Tuple) : Bounds :=
  sumBox Finset.univ fun k : Fin 5 =>
    scaleBounds d.coefficients[k.val]
      (DiskCovering.Energy.Analytic.QuarticSimplex.integerElementary (fun j => d.numerators[(t j).val]) k : ℚ)

def polarBounds (m : Mode) (t : Tuple) : Bounds :=
  (polarInputs m).eval (sortTuple t)

def lower (m : Mode) (t : Tuple) : ℚ := roundDown
  ((mulBounds (negBounds (coefficientBox m)) (polarBounds m t)).lo-
    absUpper (coefficientBox m)*errorUpper m)

def rodUpper (e : Edge) (k : PairMode) (t : Tuple) : ℚ :=
  (mulBounds (rodBox e k) (polarBounds (pairToMode k) t)).hi+
    absUpper (rodBox e k)*errorUpper (pairToMode k)

def freq (m : Mode) (j : Direction) : ℚ := frequency m j.succ

def ear0 : Direction → ℚ := ![-1,0,0,0,0]
def ear4 : Direction → ℚ := ![0,0,0,1,-1]

def correction (i j : Direction) : ℚ :=
  -kappa*(ear0 i*ear4 j+ear4 i*ear0 j)

def coefficientMatrix (t : Tuple) (i j : Direction) : ℚ :=
  correction i j + ∑ m : Mode, lower m t*freq m i*freq m j

def matrix (t : Tuple) : Matrix Direction Direction ℚ := fun i j =>
  coefficientMatrix t i j - if i=j then gamma else 0

/-- An untrusted rational LDL proposal, consumed only after the complete
factorization identity and every pivot have passed the public checker. -/
def ldlStep (A : Matrix Direction Direction ℚ)
    (state : Matrix Direction Direction ℚ × (Direction → ℚ)) (j : Direction) :
    Matrix Direction Direction ℚ × (Direction → ℚ) :=
  let L := state.1
  let d := state.2
  let pivot := A j j-∑ k : Direction, if k < j then L j k*L j k*d k else 0
  let nextL : Matrix Direction Direction ℚ := fun i k =>
    if k = j ∧ j < i then
      (A i j-∑ h : Direction, if h < j then L i h*L j h*d h else 0)/pivot
    else L i k
  (nextL,fun k => if k=j then pivot else d k)

def ldl (A : Matrix Direction Direction ℚ) :
    Matrix Direction Direction ℚ × (Direction → ℚ) :=
  (List.finRange 5).foldl (ldlStep A) (1,fun _ => 0)

/-- Fixed-size data for the LDL state; its view is the original matrix. -/
abbrev MatrixTable := Vector (Vector ℚ 5) 5
abbrev VectorTable := Vector ℚ 5
abbrev StateTable := MatrixTable × VectorTable

def tabulateMatrix (A : Matrix Direction Direction ℚ) : MatrixTable :=
  Vector.ofFn (fun i : Direction => Vector.ofFn (fun j : Direction => A i j))

def viewMatrix (A : MatrixTable) : Matrix Direction Direction ℚ :=
  fun i j => A[i.val][j.val]

theorem view_tabulateMatrix (A : Matrix Direction Direction ℚ) :
    viewMatrix (tabulateMatrix A) = A := by
  funext i j
  simp only [viewMatrix, tabulateMatrix, Vector.getElem_ofFn]

def tabulateState (s : Matrix Direction Direction ℚ × (Direction → ℚ)) : StateTable :=
  (tabulateMatrix s.1, Vector.ofFn s.2)

def viewState (s : StateTable) : Matrix Direction Direction ℚ × (Direction → ℚ) :=
  (viewMatrix s.1, fun i => s.2[i.val])

theorem view_tabulateState (s : Matrix Direction Direction ℚ × (Direction → ℚ)) :
    viewState (tabulateState s) = s := by
  cases s with
  | mk A d =>
    simp [viewState, tabulateState, view_tabulateMatrix, Vector.getElem_ofFn]

def ldlTableStep (A : MatrixTable) (s : StateTable) (j : Direction) : StateTable :=
  tabulateState (ldlStep (viewMatrix A) (viewState s) j)

theorem view_ldlTableStep (A : MatrixTable) (s : StateTable) (j : Direction) :
    viewState (ldlTableStep A s j) = ldlStep (viewMatrix A) (viewState s) j := by
  simp only [ldlTableStep, view_tabulateState]

def ldlTable (A : MatrixTable) : StateTable :=
  (List.finRange 5).foldl (ldlTableStep A) (tabulateState (1, fun _ => 0))

theorem view_ldlTable (A : MatrixTable) : viewState (ldlTable A) = ldl (viewMatrix A) := by
  have hf (xs : List Direction) (s : StateTable) :
      viewState (xs.foldl (ldlTableStep A) s) =
        xs.foldl (ldlStep (viewMatrix A)) (viewState s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons j rest ih =>
      simp only [List.foldl_cons]
      rw [ih, view_ldlTableStep]
  unfold ldlTable ldl
  rw [hf, view_tabulateState]

def certificate (t : Tuple) : DiskCovering.Energy.Graph.GramDomination.Certificate 5 5 :=
  let state := ldl (matrix t)
  ⟨fun k i => state.1 i k,state.2⟩

/-- These bounds depend on the mode but not on the polar tuple. -/
structure ModeInputs where
  polar : PolarInputs
  coefficient : Bounds
  error : ℚ
  directions : Vector ℚ 5

def modeInputs (m : Mode) : ModeInputs :=
  ⟨polarInputs m, coefficientBox m, errorUpper m, Vector.ofFn (freq m)⟩

def actualModes : Vector ModeInputs 136 := Vector.ofFn modeInputs

def lowerFromMode (d : ModeInputs) (t : Tuple) : ℚ :=
  roundDown ((mulBounds (negBounds d.coefficient) (d.polar.eval t)).lo -
    absUpper d.coefficient * d.error)

/-- Mode bounds and each 5×5 matrix are materialized once per tuple. -/
def matrixTableWith (modes : Vector ModeInputs 136) (t : Tuple) : MatrixTable :=
  let sorted := sortTuple t
  let coefficients : Vector ℚ 136 :=
    Vector.ofFn (fun m : Mode => lowerFromMode modes[m.val] sorted)
  tabulateMatrix (fun i j =>
    correction i j + (∑ m : Mode,
      coefficients[m.val]*modes[m.val].directions[i.val]*modes[m.val].directions[j.val]) -
      if i=j then gamma else 0)

theorem view_matrixTableWith (t : Tuple) :
    viewMatrix (matrixTableWith actualModes t) = matrix t := by
  funext i j
  simp [viewMatrix, matrixTableWith, tabulateMatrix, actualModes, modeInputs,
    lowerFromMode, lower, polarBounds, matrix, coefficientMatrix, Vector.getElem_ofFn]

def matrixCheckWith (modes : Vector ModeInputs 136) (t : Tuple) : Bool :=
  let rows := matrixTableWith modes t
  let state := ldlTable rows
  let factor := viewState state
  DiskCovering.Energy.Graph.GramDomination.check (viewMatrix rows) ⟨fun k i => factor.1 i k,factor.2⟩

def matrixCheck : Tuple → Bool := matrixCheckWith actualModes

theorem matrixCheck_eq (t : Tuple) :
    matrixCheck t = DiskCovering.Energy.Graph.GramDomination.check (matrix t) (certificate t) := by
  change DiskCovering.Energy.Graph.GramDomination.check (viewMatrix (matrixTableWith actualModes t))
      ⟨fun k i => (viewState (ldlTable (matrixTableWith actualModes t))).1 i k,
        (viewState (ldlTable (matrixTableWith actualModes t))).2⟩ = _
  rw [view_ldlTable, view_matrixTableWith]
  rfl

def matrixGate : Bool :=
  let modes := actualModes
  checkRepresentatives (matrixCheckWith modes)

theorem matrixGate_sound (h : matrixGate = true) (t : Tuple) : matrixCheck t = true := by
  refine checkRepresentatives_sound (matrixCheckWith actualModes) h (fun u => ?_) t
  simp only [matrixCheckWith, matrixTableWith, sortTuple_idempotent]

def rodModes : Vector (PolarInputs × ℚ) 16 := Vector.ofFn fun k : PairMode =>
  let m := pairToMode k
  (polarInputs m, errorUpper m)

def rodBoxes : Vector (Vector Bounds 16) 18 :=
  Vector.ofFn fun e : Edge => Vector.ofFn (rodBox e)

/-- The 16 pair-mode polar bounds are shared by all 18 rods. -/
def rodCheckWith (modes : Vector (PolarInputs × ℚ) 16)
    (boxes : Vector (Vector Bounds 16) 18) (t : Tuple) : Bool :=
  let sorted := sortTuple t
  let polars := Vector.ofFn fun k : PairMode => modes[k.val].1.eval sorted
  decide (∀ e : Edge,
    (∑ k : PairMode,
      let b := boxes[e.val][k.val]
      (mulBounds b polars[k.val]).hi + absUpper b * modes[k.val].2) ≤
      (169/100 : ℚ)*DiskCovering.N6.Lower.Classification.Fan.StressCircuit.b3.lo)

def rodCheck : Tuple → Bool := rodCheckWith rodModes rodBoxes

theorem rodCheck_eq (t : Tuple) :
    rodCheck t = decide (∀ e : Edge,
      (∑ k : PairMode, rodUpper e k t) ≤ (169/100 : ℚ)*DiskCovering.N6.Lower.Classification.Fan.StressCircuit.b3.lo) := by
  unfold rodCheck rodCheckWith
  apply decide_eq_decide.mpr
  simp only [rodModes, rodBoxes, Vector.getElem_ofFn, rodUpper, polarBounds]

def rodGate : Bool :=
  let modes := rodModes
  let boxes := rodBoxes
  checkRepresentatives (rodCheckWith modes boxes)

theorem rodGate_sound (h : rodGate = true) (t : Tuple) : rodCheck t = true := by
  refine checkRepresentatives_sound (rodCheckWith rodModes rodBoxes) h (fun u => ?_) t
  unfold rodCheckWith
  apply decide_eq_decide.mpr
  simp only [sortTuple_idempotent]

end DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
