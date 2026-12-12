module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Combinatorics.RootBlockPaths
meta import DiskCovering.Combinatorics.RootBlockPaths

@[expose] public section

/-! Actual finite route checker and its complete bounded gate. -/

namespace DiskCovering.N21.Lower.Classification.SmallCorePaths

def active (k : ℕ) (extra : Bool) (u : ℕ) : Bool :=
  decide (u<k ∨ (extra=true ∧ u=k))

def adjacent (k : ℕ) (extra : Bool) (a b u v : ℕ) : Bool := decide
  (u≠v ∧ ((u<k ∧ v<k ∧ (v=(u+1)%k ∨ u=(v+1)%k)) ∨
    (extra=true ∧ ((u=k ∧ (v=a ∨ v=b)) ∨ (v=k ∧ (u=a ∨ u=b))))))

def forward (k x y : ℕ) : List ℕ :=
  (List.range (((y+k-x)%k)+1)).map (fun t => (x+t)%k)

def backward (k x y : ℕ) : List ℕ :=
  (List.range (((x+k-y)%k)+1)).map (fun t => (x+k-t)%k)

def route (k : ℕ) (extra : Bool) (a b s x y : ℕ) : List ℕ :=
  let attach := if a=s then b else a
  let xx := if extra && decide (x=k) then attach else x
  let yy := if extra && decide (y=k) then attach else y
  let f := forward k xx yy
  let middle := if f.contains s then backward k xx yy else f
  (if extra && decide (x=k) then [k] else []) ++ middle ++
    (if extra && decide (y=k) then [k] else [])

def chainCheck (adj : ℕ→ℕ→Bool) : List ℕ→Bool
  | [] => true
  | [_] => true
  | u::v::tail => adj u v && chainCheck adj (v::tail)

def routeCheck (k : ℕ) (extra : Bool) (a b s x y : ℕ) : Bool :=
  let r := route k extra a b s x y
  decide (r.head?=some x) && decide (r.getLast?=some y) &&
    r.all (fun t => active k extra t && decide (t≠s)) &&
      chainCheck (adjacent k extra a b) r

def Scope (k : ℕ) (extra : Bool) (a b s x y : ℕ) : Prop :=
  (k=6 ∨ k=7 ∨ k=8) ∧ a<k ∧ b<k ∧ a≠b ∧
    active k extra s=true ∧ active k extra x=true ∧ active k extra y=true ∧
      x≠s ∧ y≠s

instance (k : ℕ) (extra : Bool) (a b s x y : ℕ) :
    Decidable (Scope k extra a b s x y) := inferInstanceAs
      (Decidable ((k=6 ∨ k=7 ∨ k=8) ∧ a<k ∧ b<k ∧ a≠b ∧
        active k extra s=true ∧ active k extra x=true ∧ active k extra y=true ∧
          x≠s ∧ y≠s))

/-- The complete finite domain includes both endpoint orders, every
deleted label, and every pair of different attachment vertices. -/
def check : Bool :=
  (List.finRange 9).all fun k => [false, true].all fun extra =>
    (List.finRange 9).all fun a => (List.finRange 9).all fun b =>
      (List.finRange 9).all fun s => (List.finRange 9).all fun x =>
        (List.finRange 9).all fun y => decide (
          Scope k.val extra a.val b.val s.val x.val y.val →
            routeCheck k.val extra a.val b.val s.val x.val y.val = true)

theorem check_sound (hcheck : check = true) (k : Fin 9) (extra : Bool) (a b s x y : Fin 9)
    (h : Scope k.val extra a.val b.val s.val x.val y.val) :
    routeCheck k.val extra a.val b.val s.val x.val y.val = true := by
  simp only [check, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hcheck
  have hextra : extra ∈ [false, true] := by cases extra <;> simp
  exact hcheck k extra hextra a b s x y h

theorem actual_check : check=true := by native_decide

end DiskCovering.N21.Lower.Classification.SmallCorePaths
