module

public import DiskCovering.N26.Lower.B16.K9.Linked.Midpoint
public import DiskCovering.N26.Lower.B16.K9.WindingDecode

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear DiskCovering.N26.Lower.Classification Classification.ActualCentral
open scoped BigOperators

abbrev T := Fin 35
abbrev Coeff := T → ℚ
def unit (j : T) : Coeff := fun i => if i=j then 1 else 0
def add (a b : Coeff) : Coeff := fun i => a i+b i
def mul (a : ℚ) (f : Coeff) : Coeff := fun i => a*f i
def zero : Coeff := fun _ => 0
def total (xs : List Coeff) : Coeff := xs.foldr add zero

def mapVars (m : V → T) : Lin → Coeff
  | .zero => zero
  | .variableAt j => unit (m j)
  | .plus a b => add (mapVars m a) (mapVars m b)
  | .scale c a => mul c (mapVars m a)

noncomputable def value (a : Coeff) (x : T → ℝ) : ℝ := ∑i,(a i:ℝ)*x i

theorem unit_real (j : T) (x : T → ℝ) : value (unit j) x=x j := by
  classical
  simp [value,unit,apply_ite (fun q : ℚ => (q : ℝ)),ite_mul]
theorem add_real (a b : Coeff) (x : T → ℝ) : value (add a b) x=value a x+value b x := by
  simp [value,add,add_mul,Finset.sum_add_distrib]
theorem mul_real (t : ℚ) (a : Coeff) (x : T → ℝ) : value (mul t a) x=(t:ℝ)*value a x := by
  simp [value,mul,mul_assoc,Finset.mul_sum]
theorem total_real (l : List Coeff) (x : T → ℝ) :
    value (total l) x=(l.map (fun a => value a x)).sum := by
  induction l with
  | nil => simp [total,zero,value]
  | cons h t ih => exact (add_real _ _ _).trans (congrArg (value h x+·) ih)
theorem mapped (m : V → T) (e : Lin) (x : T → ℝ) :
    value (mapVars m e) x=e.value (fun i => x (m i)) := by
  induction e with
  | zero => simp [mapVars,zero,value,DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear.Lin.value]
  | variableAt j => exact unit_real _ _
  | plus a b ha hb => simp only [mapVars,add_real,ha,hb,DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear.Lin.value]
  | scale w a ha => simp only [mapVars,mul_real,ha,DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear.Lin.value]

def hh (j : Nat) : T := ⟨j%18,by omega⟩
def aa (j : Nat) : T := ⟨18+j%16,by omega⟩
def moved (w : List Nat) (j : V) : T :=
  if j.val<18 then hh j.val else aa (mark w (j.val-18+1))

def arcSum (n : Nat) := total ((List.range n).map fun j => unit (aa j))
def halfSum (n : Nat) := total ((List.range n).map fun j => unit (hh j))

def displacement (n a : Nat) := add (unit 34) (add (halfSum n) (mul (-1) (arcSum a)))
def sg (negative : Bool) : ℚ := if negative then -1 else 1

inductive Constraint where
  | localRow (d : RowDesc)
  | turnTotal (negative : Bool)
  | arcTotal (negative : Bool)
  | shell (i : Shell) (u : Nat) (negative : Bool)
  | witness (i : Shell) (u : Nat) (negative : Bool)
  | mid (i : Shell) (k : Fin 8) (negative : Bool)

def Constraint.ok (w : List Nat) (r : Role) : Constraint → Bool
  | .localRow d => d.allowed r && decide (d.rowKind≠.totalShare)
  | .turnTotal _ | .arcTotal _ | .mid _ _ _ => true
  | .shell i u _ => decide (mark w i.val≤u ∧ u≤mark w (i.val+1)+1)
  | .witness i u _ => decide (u=mark w (i.val+1) ∨ u=mark w (i.val+1)+1)

def Constraint.form (w : List Nat) (r : Role) : Constraint → Coeff
  | .localRow d => mapVars (moved w) (d.lhs r)
  | .turnTotal negative => mul (sg negative) (halfSum 18)
  | .arcTotal negative => mul (sg negative) (arcSum 16)
  | .shell i u neg => mul (sg neg) (displacement (2*i.val) u)
  | .witness i u neg => mul (sg neg) (displacement (2*i.val+1) u)
  | .mid i k neg =>
    let a := mark w (i.val+1)
    add (mul (sg neg) (displacement (2*i.val+1) a))
      (mul ((1-sg neg+(Classification.SupportTangents.linesD k).price)/2) (unit (aa a)))

def Constraint.found (src : Nat) : Constraint → Bool
  | .localRow d => d.usedFaces src
  | _ => true

def Constraint.cost (r : Role) : Constraint → ℚ
  | .localRow d => d.rhs r
  | .turnTotal neg | .arcTotal neg => sg neg
  | .shell _ _ _ => sc
  | .witness _ _ _ => wc
  | .mid _ k _ => Classification.SupportTangents.arcCap/2+(Classification.SupportTangents.linesD k).intercept/2

structure Entry where
  word : List Nat
  role : Role
  rows : List (Constraint × Nat)

def Entry.vector (e : Entry) := total (e.rows.map fun (c,p) => mul ((p:ℚ)/1000000) (c.form e.word e.role))
def Entry.cost (e : Entry) := (e.rows.map fun (c,p) => ((p:ℚ)/1000000)*c.cost e.role).sum

def error (i : T) (d : ℚ) :=
  if i.val<18 then |d|/12 else if i.val<34 then max 0 d*Classification.SupportTangents.arcCap else |d|/8

def Entry.checked (e : Entry) := e.rows.all (fun q => q.1.ok e.word e.role) &&
  decide (e.cost+∑i,error i (halfSum 18 i-e.vector i)<1)

end DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
