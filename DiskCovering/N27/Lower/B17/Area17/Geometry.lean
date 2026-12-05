module

public import DiskCovering.N27.Lower.Area.HermitianBlock
public import DiskCovering.N27.Lower.Constants

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open Area IntegerGram

/-- The exact list sum used by the executable shape checks. -/
def certificateSum {α : Type} [AddMonoid α] (xs : List α) : α := xs.sum

@[no_expose] def certificateSumTail {α : Type} [AddMonoid α] (xs : List α) : α :=
  xs.foldl (· + ·) 0

private theorem foldl_add_sum {α : Type} [AddMonoid α] (xs : List α) (acc : α) :
    xs.foldl (· + ·) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

@[csimp] theorem certificateSum_eq_tail : @certificateSum = @certificateSumTail := by
  funext α inst xs
  symm
  simpa only [certificateSum, certificateSumTail, zero_add] using foldl_add_sum xs 0

def site (i : Nat) : Fin 80 := ⟨i%80,Nat.mod_lt _ (by decide)⟩
abbrev Edge := Physical.Edge 80

def cycle (k start : Nat) : List Edge :=
  (List.range k).map fun i => (site (start+i),site (start+(i+1)%k))

structure Shape where
  word : List Nat
  selected : List Nat
  faceNodes : Option (List (List Nat)) := none
  sectors : List Nat := []
  deriving DecidableEq, Repr

def Shape.shell (s : Shape) (j : Nat) := site (34+j%s.word.length)
def Shape.owner (_ : Shape) (i : Nat) := site (17+i%17)
def Shape.groups (s : Shape) : List (List Edge) :=
  let hubs := match s.faceNodes with
    | none => s.selected.zipIdx.map (fun row =>
        let (j,i) := row
        let a := site (34+s.word.length+i)
        [(a,s.shell j),(a,s.shell (j+1)),(a,s.owner (certificateSum (s.word.take j)))])
    | some fs => fs.zipIdx.map fun entry =>
        entry.1.map (fun n => (site (34+s.word.length+entry.2),site n))
  (List.range 17).map (fun i => [(site i,s.owner i),(site i,s.owner (i+1))]) ++ hubs

def Shape.sectorVertex (s : Shape) (j t : Nat) : Fin 80 :=
  if t=0 then s.shell (j+1) else s.owner ((certificateSum (s.word.take j))+(t-1))

def Shape.sectorCycle (s : Shape) (j : Nat) : List Edge :=
  let n := s.word.getD j 0+2
  (List.range n).map (fun t => (s.sectorVertex j t,s.sectorVertex j ((t+1)%n)))

def Shape.equalities (s : Shape) : List (Edge × Edge) :=
  s.groups.flatMap fun g => match g with
    | [] => []
    | x::xs => xs.map (fun y => (y,x))
def Shape.main (s : Shape) : List (Edge × Nat) :=
  (s.groups.filterMap (fun g => g.head?.map (fun a => (a,1)))) ++
    (cycle s.word.length 34).map (fun a => (a,4))

/-- Each natural unit of the shell radius budget is the square of
the common covering radius. The shell and anchor polygons use the
same orientation-corrected physical placement. -/
def Model (s : Shape) (z : Fin 80 → Point) (r : ℝ) : Prop :=
  (∀ i ∈ List.range 17, sqNorm (z (site i))=1) ∧
  (∀ e ∈ s.equalities, sqDist (z e.1.1) (z e.1.2)=sqDist (z e.2.1) (z e.2.2)) ∧
  (∀ e ∈ s.main, sqDist (z e.1.1) (z e.1.2) ≤ (e.2 : ℝ)*r^2) ∧
  (∀ i, 17 ≤ i → i<34+s.word.length →
    (1-(if i<34 then 1 else 3)*upperRadius)^2 ≤ sqNorm (z (site i))) ∧
  (Physical.twiceArea (cycle s.word.length 34) z ≤
    2*((18-s.word.length : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2) ∧
  (∀ j∈s.sectors, Physical.twiceArea (s.sectorCycle j) z ≤
    2*((s.word.getD j 0 : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2) ∧
  (2*(30323/10000 : ℝ) ≤ Physical.twiceArea (cycle 17 0) z)

namespace Model

variable {s : Shape} {z : Fin 80 → Point} {r : ℝ}

theorem unit (h : Model s z r) : ∀ i ∈ List.range 17, sqNorm (z (site i))=1 :=
  h.1

theorem tied (h : Model s z r) : ∀ e ∈ s.equalities, sqDist (z e.1.1) (z e.1.2)=sqDist (z e.2.1) (z e.2.2) :=
  h.2.1

theorem lengths (h : Model s z r) : ∀ e ∈ s.main, sqDist (z e.1.1) (z e.1.2) ≤ (e.2 : ℝ)*r^2 :=
  h.2.2.1

theorem radial (h : Model s z r) : ∀ i, 17 ≤ i → i<34+s.word.length →
    (1-(if i<34 then 1 else 3)*upperRadius)^2 ≤ sqNorm (z (site i)) :=
  h.2.2.2.1

theorem shell (h : Model s z r) : Physical.twiceArea (cycle s.word.length 34) z ≤
    2*((18-s.word.length : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2 :=
  h.2.2.2.2.1

theorem sector (h : Model s z r) : ∀ j∈s.sectors, Physical.twiceArea (s.sectorCycle j) z ≤
    2*((s.word.getD j 0 : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2 :=
  h.2.2.2.2.2.1

theorem lower (h : Model s z r) : 2*(30323/10000 : ℝ) ≤ Physical.twiceArea (cycle 17 0) z :=
  h.2.2.2.2.2.2

end Model

inductive Charge where
  | anchor (i : Nat) (w : Int)
  | tie (x y : Edge) (w : Int)
  | radial (i : Nat) (unit : Int) (w : Nat)
  | sector (j w : Nat)
  | shell (w : Nat)
  | lower (w : Nat)
  deriving DecidableEq, Repr

def unitForm (i : Fin 80) : Form 160 :=
  outer (Physical.vx i) (Physical.vx i) ++ outer (Physical.vy i) (Physical.vy i)
def distForm (e : Edge) : Form 160 :=
  outer (Physical.dx e) (Physical.dx e) ++ outer (Physical.dy e) (Physical.dy e)
def Charge.form (s : Shape) : Charge → Form 160
  | .anchor i w => scale w (unitForm (site i))
  | .tie x y w => scale w (distForm x ++ scale (-1) (distForm y))
  | .radial i a w => scale a (unitForm (site 0)) ++ scale (-(w : Int)) (unitForm (site i))
  | .sector j w => scale (w : Int) ((s.sectorCycle j).flatMap Physical.turn)
  | .shell w => scale (w : Int) ((cycle s.word.length 34).flatMap Physical.turn)
  | .lower w => scale (-(w : Int)) ((cycle 17 0).flatMap Physical.turn)

def Charge.ok (s : Shape) : Charge → Bool
  | .anchor i _ => decide (i<17)
  | .tie x y _ => decide ((x,y) ∈ s.equalities)
  | .radial i a w => decide (17 ≤ i ∧ i<34+s.word.length ∧
      (a : ℚ) ≤ w*(1-(if i<34 then 1 else 3)*upperRadiusQ)^2)
  | .sector j _ => decide (j∈s.sectors)
  | .shell _ => true
  | .lower _ => true

def Charge.constant : Charge → ℚ
  | .anchor _ w => w
  | .lower w => -4*w*(30323/10000 : ℚ)
  | _ => 0

def Charge.budget (s : Shape) : Charge → ℚ
  | .sector j w => 4*w*(s.word.getD j 0 : ℚ)*(12990381057/10000000000 : ℚ)
  | .shell w => 4*w*(18-s.word.length : Nat)*(12990381057/10000000000 : ℚ)
  | _ => 0

def values (e : Edge) : List (Fin 80 × Int) := [(e.1,1),(e.2,-1)]

def fits (v : List (Fin 80 × Int)) (e : Edge) : Bool :=
  decide (v=values e ∨ v=(values e).reverse)

structure Priced where
  key : Nat
  shape : Shape
  charges : List Charge
  deriving DecidableEq, Repr

def Priced.pay (p : Priced) (i : Nat) : Nat :=
  (p.shape.main[i]?).map Prod.snd |>.getD 0

def Priced.CheapExtra (p : Priced) (s : Hermitian.System 80) (extra : Form 160) (budget : ℚ) : Prop :=
  p.charges.all (Charge.ok p.shape) = true ∧
  (s.lengths.all (fun e => match p.shape.main[e.id]? with
    | none => false
    | some price => fits e.nodes price.1)) = true ∧
  IntegerGram.check 1 ((p.charges.flatMap (Charge.form p.shape) ++ extra) ++
    scale (-1) (s.atoms.flatMap Hermitian.Atom.form)) [] = true ∧
  let charge := certificateSum (p.charges.map (Charge.budget p.shape))
  let length := certificateSum (s.lengths.map (fun e => (e.weight*p.pay e.id : ℚ)))
  0 ≤ charge+budget+length ∧ certificateSum (p.charges.map Charge.constant) + (charge+budget+length)*upperRadiusQ^2 < 0

instance (p : Priced) (s : Hermitian.System 80) (a : Form 160) (b : ℚ) : Decidable (p.CheapExtra s a b) := by
  unfold Priced.CheapExtra
  infer_instance

abbrev Priced.Cheap (p : Priced) (s : Hermitian.System 80) := p.CheapExtra s [] 0

end DiskCovering.N27.Classification.Area17
