module

public import DiskCovering.N24.Lower.Candidate.Network
public import DiskCovering.N24.Upper.CoordinateBounds

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Exact.Interval

/-- Division is allowed only when its denominator interval avoids zero. -/
inductive WeightExpr where
  | poly (e : Root.Expr 42)
  | add (u v : WeightExpr)
  | neg (u : WeightExpr)
  | mul (u v : WeightExpr)
  | inv (u : WeightExpr)


namespace WeightExpr
instance : Add WeightExpr := ⟨.add⟩
instance : Neg WeightExpr := ⟨.neg⟩
instance : Sub WeightExpr := ⟨fun a b => a+(-b)⟩
instance : Mul WeightExpr := ⟨.mul⟩
instance : Div WeightExpr := ⟨fun a b => a*(.inv b)⟩
instance (n : Nat) : OfNat WeightExpr n := ⟨.poly (.const n)⟩

noncomputable def eval (z : Root.Vector) : WeightExpr → ℝ
  | .poly p => p.eval z
  | .add a b => a.eval z + b.eval z
  | .neg a => -(a.eval z)
  | .mul a b => a.eval z * b.eval z
  | .inv a => (a.eval z)⁻¹

@[simp] theorem eval_add (z : Root.Vector) (a b : WeightExpr) :
    (a+b).eval z = a.eval z+b.eval z := rfl

@[simp] theorem eval_neg (z : Root.Vector) (a : WeightExpr) :
    (-a).eval z = -a.eval z := rfl

@[simp] theorem eval_sub (z : Root.Vector) (a b : WeightExpr) :
    (a-b).eval z = a.eval z-b.eval z := by
  change _ + -_ = _ - _
  ring

@[simp] theorem eval_mul (z : Root.Vector) (a b : WeightExpr) :
    (a*b).eval z = a.eval z*b.eval z := rfl

@[simp] theorem eval_div (z : Root.Vector) (a b : WeightExpr) :
    (a/b).eval z = a.eval z/b.eval z := by
  change _ * _⁻¹ = _ / _
  rw [div_eq_mul_inv]

@[simp] theorem eval_nat (z : Root.Vector) (n : Nat) :
    (WeightExpr.poly (.const (n : ℚ))).eval z = (n : ℝ) := by
  change (((n : ℚ) : ℝ)) = _
  norm_cast

def polyBox : Root.Expr 42 → Bounds
  | .const q => pointBounds q
  | .var i => Upper.coordinateBox i
  | .add a b => addBounds (polyBox a) (polyBox b)
  | .neg a => negBounds (polyBox a)
  | .mul a b => mulBounds (polyBox a) (polyBox b)

theorem polyBox_sound (p : Root.Expr 42) : Contains (polyBox p) (p.eval Root.exactRoot) := by
  induction p with
  | const q => exact pointBounds_contains q
  | var i => exact Upper.coordinate_mem i
  | add a b ha hb => exact addBounds_contains ha hb
  | neg a ha => exact negBounds_contains ha
  | mul a b ha hb => exact mulBounds_contains ha hb

def bounds : WeightExpr → Bounds
  | .poly p => polyBox p
  | .add a b => addBounds a.bounds b.bounds
  | .neg a => negBounds a.bounds
  | .mul a b => mulBounds a.bounds b.bounds
  | .inv a => Upper.inverseB a.bounds

def safe : WeightExpr → Bool
  | .poly _ => true
  | .add a b | .mul a b => a.safe && b.safe
  | .neg a => a.safe
  | .inv a => a.safe && decide (Upper.NonzeroB a.bounds)

theorem bounds_sound (e : WeightExpr) (h : e.safe = true) :
    Contains e.bounds (e.eval Root.exactRoot) := by
  induction e with
  | poly p => exact polyBox_sound p
  | add a b ha hb =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    exact addBounds_contains (ha h₁) (hb h₂)
  | neg a ha => exact negBounds_contains (ha h)
  | mul a b ha hb =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    exact mulBounds_contains (ha h₁) (hb h₂)
  | inv a ha =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    exact Exact.Interval.inv ⟨of_decide_eq_true h₂,le_rfl,le_rfl⟩ (ha h₁)

abbrev XY := WeightExpr × WeightExpr
def center (i : Fin 24) : XY := (.poly (Root.centerExpr i).1,.poly (Root.centerExpr i).2)
def subP (a b : XY) : XY := (a.1-b.1,a.2-b.2)
def normP (a : XY) : WeightExpr := a.1*a.1+a.2*a.2
def detP (a b : XY) : WeightExpr := a.1*b.2-a.2*b.1
def t : WeightExpr := .poly (.var 23)

def boundaryWitness (a b : XY) : XY :=
  let A := 1+normP a-t
  let B := 1+normP b-t
  let den := 2*detP a b
  ((A*b.2-B*a.2)/den,(a.1*B-b.1*A)/den)

def triangleWitness (a b c : XY) : XY :=
  let u := subP b a
  let v := subP c a
  let d := 2*detP u v
  (a.1+(normP u*v.2-normP v*u.2)/d,a.2+(u.1*normP v-v.1*normP u)/d)

def firstShare : Contact → WeightExpr
  | .boundary i j =>
    let a := center i
    let b := center j
    let q := boundaryWitness a b
    let numerator := -(detP q b)
    numerator / (detP q a - detP q b)
  | .triangle i j k =>
    let a := center i
    let b := center j
    let c := center k
    detP (subP (triangleWitness a b c) a) (subP c a) / detP (subP b a) (subP c a)

def secondShare : Contact → WeightExpr
  | .boundary _ _ => 0
  | .triangle i j k =>
    let a := center i
    let b := center j
    let c := center k
    detP (subP b a) (subP (triangleWitness a b c) a) / detP (subP b a) (subP c a)

def orbit (k : Fin 18) : WeightExpr :=
  .poly (.mul (.var (Root.multiplierIndex k)) (Root.gradientExpr k 23))

def portion {A : Type} [OfNat A 1] [Sub A] (c : Contact) (k : Fin 3) (p q : A) : A :=
  match c with
  | .boundary _ _ => if k=0 then p else 1-p
  | .triangle _ _ _ => if k=0 then 1-p-q else if k=1 then p else q

def rod (e : Rod) : WeightExpr :=
  let a := rodAddress e
  let c := contacts a.source
  let k := orbitAddress a.source
  orbit k.1 / .poly (.const k.2) * portion c a.slot (firstShare c) (secondShare c)

@[simp] theorem eval_portion (c : Contact) (k : Fin 3) (p q : WeightExpr) (z : Root.Vector) :
    (portion c k p q).eval z = portion c k (p.eval z) (q.eval z) := by
  cases c <;> unfold portion <;> split_ifs <;> first | rfl | simp [eval,Root.Expr.eval,sub_eq_add_neg]

end WeightExpr
end DiskCovering.N24.Lower.Candidate
