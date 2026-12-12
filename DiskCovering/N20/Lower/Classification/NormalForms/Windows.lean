module

public import DiskCovering.N20.Lower.Classification.NormalForms.Parameters
public import DiskCovering.N20.Lower.Classification.NormalForms.OriginLensPropagation
meta import DiskCovering.N20.Lower.Classification.NormalForms.Parameters
meta import DiskCovering.N20.Lower.Classification.NormalForms.OriginLensPropagation

@[expose] public section

/-! Exact common windows evaluated before core and cap-diagonal expansion.
The algorithm is the finite provider from the offline certificate generator.  Its output
is a necessary-domain filter; the real-geometry interpretation of its three
window families is a separate explicitly named semantic obligation.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms.Windows
open Residual.Forest

def D : ℤ := 10000000
def A : ℤ := 873043
def C4 : ℤ := 1822179
def C6 : ℤ := 3019184

def closedEdge (M : RawMatrix) (i j : ℕ) (weight : ℤ) : Option RawMatrix :=
  DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.closedEdge M.size M i j weight

def base (B : ℕ) : Option RawMatrix :=
  if (B : ℤ)*A < D then none else
  some (Array.ofFn (fun i : Fin B => Array.ofFn (fun j : Fin B =>
    if i.val = j.val then 0 else
      min ((((j.val+B-i.val)%B : ℕ) : ℤ)*A) D -
        (if j.val < i.val then D else 0))))

def add (B : ℕ) (M : RawMatrix) (firstOwner : ℤ) (span : ℕ) (cap : ℤ) :
    Option RawMatrix :=
  if ¬ (0 < B ∧ span < B ∧ 0 ≤ cap) then none else
  let i := ((firstOwner-1)%(B : ℤ)).toNat
  let j := ((firstOwner+(span : ℤ))%(B : ℤ)).toNat
  let turn := (firstOwner+(span : ℤ))/(B : ℤ) - (firstOwner-1)/(B : ℤ)
  closedEdge M i j (cap-turn*D)

structure State where
  matrix : RawMatrix
  position : ℕ
  previous : ℕ
  first : ℕ
  deriving Repr, DecidableEq

def capStep (B : ℕ) (state : State) (cap : Cap) : Option State := do
  let advance := cap.removed+1
  let first := if 0 < cap.removed then
    add B state.matrix state.position advance C4 else some state.matrix
  let M ← first
  let second := if 0 < state.previous then
    add B M ((state.position : ℤ)-(state.previous : ℤ))
      (state.previous+advance) C6 else some M
  let M ← second
  return ⟨M,state.position+advance,advance,
    if state.first = 0 then advance else state.first⟩

def processCaps (B : ℕ) : State → Fan → Option State
  | state, [] => some state
  | state, cap::rest => do
    let next ← capStep B state cap
    processCaps B next rest

def child (B : ℕ) (state : State) (fan : Fan) : Option State := do
  let M ← add B state.matrix state.position (weight fan) C6
  processCaps B ⟨M,state.position,state.previous,state.first⟩ fan

def close (B : ℕ) (state : State) : Option RawMatrix :=
  if state.position = B ∧ 0 < state.previous ∧ 0 < state.first then
    add B state.matrix ((B : ℤ)-(state.previous : ℤ))
      (state.previous+state.first) C6
  else none

def finishRows (B : ℕ) : State → FanRow → Option RawMatrix
  | state, [] => close B state
  | state, fan::rest => do
    let next ← child B state fan
    finishRows B next rest

def run (B : ℕ) (fans : FanRow) : Option RawMatrix := do
  let M ← base B
  finishRows B ⟨M,0,0,0⟩ fans

/-- All active outer labels of one fan, including both end guards. -/
def fanOwners (B : ℕ) : ℕ → Fan → Finset ℕ
  | position,[] => {position%B}
  | position,cap::rest =>
    insert (position%B) (fanOwners B (position+cap.removed+1) rest)

def neighborRows (B : ℕ) : ℕ → FanRow → List (List ℕ)
  | _,[] => []
  | position,fan::rest =>
    (fanOwners B position fan).sort (· ≤ ·)::neighborRows B (position+weight fan) rest

/-- Recursive form of the same running-position owner-list construction. -/
def fanNeighbors (B : ℕ) (fans : FanRow) : Array (List ℕ) :=
  (neighborRows B 0 fans).toArray

def shape (fans : FanRow) : List (List ℕ) := fans.map (fun f => f.map Cap.removed)

theorem shape_ignores_diagonals (a b : FanRow)
    (h : a.map (fun f => f.map Cap.removed) = b.map (fun f => f.map Cap.removed)) :
    shape a = shape b := h

def constantsCheck (B : ℕ) : Bool :=
  decide (12 ≤ B ∧ B ≤ 14 ∧
    0 < A ∧ A < C4 ∧ C4 < C6 ∧ 2*C6 < D ∧ 2*A ≤ C4 ∧
    (((B-12+2 : ℕ) : ℤ)*A+C4 < D) ∧
    (((2*(B-12)+3 : ℕ) : ℤ)*A+C6 < D) ∧
    (((B-9+1 : ℕ) : ℤ)*A+C6 < D))

theorem actual_constants : constantsCheck 12 = true ∧ constantsCheck 13 = true ∧
    constantsCheck 14 = true := by native_decide

end DiskCovering.N20.Lower.Classification.NormalForms.Windows
