module

public import DiskCovering.N27.Lower.Residual.Area.HermitianBlock
public import DiskCovering.N27.Root.Constants
public import DiskCovering.N27.Lower.Classification.Bundle06
public import DiskCovering.N27.Lower.B17.RingArea.Anchor
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
public import DiskCovering.N27.Lower.B17.Area.Part00

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open DiskCovering.Geometry.Basic (length sqNorm)

open Energy.Graph.IntegerGram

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
abbrev Edge := Energy.Graph.Physical.Edge 80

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
  (Energy.Graph.Physical.twiceArea (cycle s.word.length 34) z ≤
    2*((18-s.word.length : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2) ∧
  (∀ j∈s.sectors, Energy.Graph.Physical.twiceArea (s.sectorCycle j) z ≤
    2*((s.word.getD j 0 : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2) ∧
  (2*(30323/10000 : ℝ) ≤ Energy.Graph.Physical.twiceArea (cycle 17 0) z)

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

theorem shell (h : Model s z r) : Energy.Graph.Physical.twiceArea (cycle s.word.length 34) z ≤
    2*((18-s.word.length : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2 :=
  h.2.2.2.2.1

theorem sector (h : Model s z r) : ∀ j∈s.sectors, Energy.Graph.Physical.twiceArea (s.sectorCycle j) z ≤
    2*((s.word.getD j 0 : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2 :=
  h.2.2.2.2.2.1

theorem lower (h : Model s z r) : 2*(30323/10000 : ℝ) ≤ Energy.Graph.Physical.twiceArea (cycle 17 0) z :=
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
  outer (Energy.Graph.Physical.vx i) (Energy.Graph.Physical.vx i) ++ outer (Energy.Graph.Physical.vy i) (Energy.Graph.Physical.vy i)
def distForm (e : Edge) : Form 160 :=
  outer (Energy.Graph.Physical.dx e) (Energy.Graph.Physical.dx e) ++ outer (Energy.Graph.Physical.dy e) (Energy.Graph.Physical.dy e)
def Charge.form (s : Shape) : Charge → Form 160
  | .anchor i w => scale w (unitForm (site i))
  | .tie x y w => scale w (distForm x ++ scale (-1) (distForm y))
  | .radial i a w => scale a (unitForm (site 0)) ++ scale (-(w : Int)) (unitForm (site i))
  | .sector j w => scale (w : Int) ((s.sectorCycle j).flatMap Energy.Graph.Physical.turn)
  | .shell w => scale (w : Int) ((cycle s.word.length 34).flatMap Energy.Graph.Physical.turn)
  | .lower w => scale (-(w : Int)) ((cycle 17 0).flatMap Energy.Graph.Physical.turn)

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

def Priced.CheapExtra (p : Priced) (s : Residual.Area.Hermitian.System 80) (extra : Form 160) (budget : ℚ) : Prop :=
  p.charges.all (Charge.ok p.shape) = true ∧
  (s.lengths.all (fun e => match p.shape.main[e.id]? with
    | none => false
    | some price => fits e.nodes price.1)) = true ∧
  Energy.Graph.IntegerGram.check 1 ((p.charges.flatMap (Charge.form p.shape) ++ extra) ++
    scale (-1) (s.atoms.flatMap Residual.Area.Hermitian.Atom.form)) [] = true ∧
  let charge := certificateSum (p.charges.map (Charge.budget p.shape))
  let length := certificateSum (s.lengths.map (fun e => (e.weight*p.pay e.id : ℚ)))
  0 ≤ charge+budget+length ∧ certificateSum (p.charges.map Charge.constant) + (charge+budget+length)*upperRadiusQ^2 < 0

instance (p : Priced) (s : Residual.Area.Hermitian.System 80) (a : Form 160) (b : ℚ) : Decidable (p.CheapExtra s a b) := by
  unfold Priced.CheapExtra
  infer_instance

abbrev Priced.Cheap (p : Priced) (s : Residual.Area.Hermitian.System 80) := p.CheapExtra s [] 0

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedTriangle
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)

theorem no_mark {x y z p : Point} {r : ℝ}
    (hx : sqDist p x≤r^2) (hy : sqDist p y≤r^2) (hz : sqDist p z≤r^2) :
    orient x y z / 2 ≤ (649519052838329 / 500000000000000 : ℝ)*r^2 := by
  have id : (649519052838329 / 1500000000000000 : ℝ) * sqDist p x + (649519052838329 / 1500000000000000 : ℝ) * sqDist p y + (649519052838329 / 1500000000000000 : ℝ) * sqDist p z - (orient x y z / 2) =
      (649519052838329 / 1500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (-375000000000000 / 649519052838329 : ℝ)*(y.2-p.2) + (375000000000000 / 649519052838329 : ℝ)*(z.2-p.2))^2 + (649519052838329 / 1500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (375000000000000 / 649519052838329 : ℝ)*(y.1-p.1) + (-375000000000000 / 649519052838329 : ℝ)*(z.1-p.1))^2 + (281250000000000019391011512241 / 974278579257493500000000000000 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (140625000000000000000000000000 / 281250000000000019391011512241 : ℝ)*(z.1-p.1) + (-243569644814373375000000000000 / 281250000000000019391011512241 : ℝ)*(z.2-p.2))^2 + (281250000000000019391011512241 / 974278579257493500000000000000 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (243569644814373375000000000000 / 281250000000000019391011512241 : ℝ)*(z.1-p.1) + (140625000000000000000000000000 / 281250000000000019391011512241 : ℝ)*(z.2-p.2))^2 + (12594831431007908005577485289 / 421875000000000029086517268361500000000000000 : ℝ) * ((1 / 1 : ℝ)*(z.1-p.1))^2 + (12594831431007908005577485289 / 421875000000000029086517268361500000000000000 : ℝ) * ((1 / 1 : ℝ)*(z.2-p.2))^2 := by
    dsimp [sqDist,orient,cross,vsub]
    ring
  have pos : 0 ≤ (649519052838329 / 1500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (-375000000000000 / 649519052838329 : ℝ)*(y.2-p.2) + (375000000000000 / 649519052838329 : ℝ)*(z.2-p.2))^2 + (649519052838329 / 1500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (375000000000000 / 649519052838329 : ℝ)*(y.1-p.1) + (-375000000000000 / 649519052838329 : ℝ)*(z.1-p.1))^2 + (281250000000000019391011512241 / 974278579257493500000000000000 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (140625000000000000000000000000 / 281250000000000019391011512241 : ℝ)*(z.1-p.1) + (-243569644814373375000000000000 / 281250000000000019391011512241 : ℝ)*(z.2-p.2))^2 + (281250000000000019391011512241 / 974278579257493500000000000000 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (243569644814373375000000000000 / 281250000000000019391011512241 : ℝ)*(z.1-p.1) + (140625000000000000000000000000 / 281250000000000019391011512241 : ℝ)*(z.2-p.2))^2 + (12594831431007908005577485289 / 421875000000000029086517268361500000000000000 : ℝ) * ((1 / 1 : ℝ)*(z.1-p.1))^2 + (12594831431007908005577485289 / 421875000000000029086517268361500000000000000 : ℝ) * ((1 / 1 : ℝ)*(z.2-p.2))^2 := by positivity
  linarith only [hx,hy,hz,id,pos]

theorem one_mark0 {x y z p : Point} {r : ℝ}
    (hx : sqDist p x≤r^2) (hy : sqDist p y≤r^2) (hz : sqDist p z≤r^2) :
    orient x y z / 2 - (9 / 32 : ℝ) * (sqDist x y) ≤ (27 / 40 : ℝ)*r^2 := by
  have id : (3 / 16 : ℝ) * sqDist p x + (3 / 16 : ℝ) * sqDist p y + (3 / 10 : ℝ) * sqDist p z - (orient x y z / 2 - (9 / 32 : ℝ) * (sqDist x y)) =
      (15 / 32 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (-3 / 5 : ℝ)*(y.1-p.1) + (-8 / 15 : ℝ)*(y.2-p.2) + (8 / 15 : ℝ)*(z.2-p.2))^2 + (15 / 32 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (8 / 15 : ℝ)*(y.1-p.1) + (-3 / 5 : ℝ)*(y.2-p.2) + (-8 / 15 : ℝ)*(z.1-p.1))^2 + (1 / 6 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (4 / 5 : ℝ)*(z.1-p.1) + (-3 / 5 : ℝ)*(z.2-p.2))^2 + (1 / 6 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (3 / 5 : ℝ)*(z.1-p.1) + (4 / 5 : ℝ)*(z.2-p.2))^2 := by
    dsimp [sqDist,orient,cross,vsub]
    ring
  have pos : 0 ≤ (15 / 32 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (-3 / 5 : ℝ)*(y.1-p.1) + (-8 / 15 : ℝ)*(y.2-p.2) + (8 / 15 : ℝ)*(z.2-p.2))^2 + (15 / 32 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (8 / 15 : ℝ)*(y.1-p.1) + (-3 / 5 : ℝ)*(y.2-p.2) + (-8 / 15 : ℝ)*(z.1-p.1))^2 + (1 / 6 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (4 / 5 : ℝ)*(z.1-p.1) + (-3 / 5 : ℝ)*(z.2-p.2))^2 + (1 / 6 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (3 / 5 : ℝ)*(z.1-p.1) + (4 / 5 : ℝ)*(z.2-p.2))^2 := by positivity
  linarith only [hx,hy,hz,id,pos]

theorem two_marks0 {x y z p : Point} {r : ℝ}
    (hx : sqDist p x≤r^2) (_hy : sqDist p y≤r^2) (_hz : sqDist p z≤r^2) :
    orient x y z / 2 - (9 / 32 : ℝ) * (sqDist x y + sqDist z x) ≤ (25480947161671 / 500000000000000 : ℝ)*r^2 := by
  have id : (25480947161671 / 500000000000000 : ℝ) * sqDist p x - (orient x y z / 2 - (9 / 32 : ℝ) * (sqDist x y + sqDist z x)) =
      (306730947161671 / 500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (-140625000000000 / 306730947161671 : ℝ)*(y.1-p.1) + (-125000000000000 / 306730947161671 : ℝ)*(y.2-p.2) + (-140625000000000 / 306730947161671 : ℝ)*(z.1-p.1) + (125000000000000 / 306730947161671 : ℝ)*(z.2-p.2))^2 + (306730947161671 / 500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (125000000000000 / 306730947161671 : ℝ)*(y.1-p.1) + (-140625000000000 / 306730947161671 : ℝ)*(y.2-p.2) + (-125000000000000 / 306730947161671 : ℝ)*(z.1-p.1) + (-140625000000000 / 306730947161671 : ℝ)*(z.2-p.2))^2 + (494953524455039 / 9815390309173472 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (-265625000000000 / 494953524455039 : ℝ)*(z.1-p.1) + (-203847577293368 / 494953524455039 : ℝ)*(z.2-p.2))^2 + (494953524455039 / 9815390309173472 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (203847577293368 / 494953524455039 : ℝ)*(z.1-p.1) + (-265625000000000 / 494953524455039 : ℝ)*(z.2-p.2))^2 + (433176101748407 / 15838512782561248 : ℝ) * ((1 / 1 : ℝ)*(z.1-p.1))^2 + (433176101748407 / 15838512782561248 : ℝ) * ((1 / 1 : ℝ)*(z.2-p.2))^2 := by
    dsimp [sqDist,orient,cross,vsub]
    ring
  have pos : 0 ≤ (306730947161671 / 500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (-140625000000000 / 306730947161671 : ℝ)*(y.1-p.1) + (-125000000000000 / 306730947161671 : ℝ)*(y.2-p.2) + (-140625000000000 / 306730947161671 : ℝ)*(z.1-p.1) + (125000000000000 / 306730947161671 : ℝ)*(z.2-p.2))^2 + (306730947161671 / 500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (125000000000000 / 306730947161671 : ℝ)*(y.1-p.1) + (-140625000000000 / 306730947161671 : ℝ)*(y.2-p.2) + (-125000000000000 / 306730947161671 : ℝ)*(z.1-p.1) + (-140625000000000 / 306730947161671 : ℝ)*(z.2-p.2))^2 + (494953524455039 / 9815390309173472 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (-265625000000000 / 494953524455039 : ℝ)*(z.1-p.1) + (-203847577293368 / 494953524455039 : ℝ)*(z.2-p.2))^2 + (494953524455039 / 9815390309173472 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (203847577293368 / 494953524455039 : ℝ)*(z.1-p.1) + (-265625000000000 / 494953524455039 : ℝ)*(z.2-p.2))^2 + (433176101748407 / 15838512782561248 : ℝ) * ((1 / 1 : ℝ)*(z.1-p.1))^2 + (433176101748407 / 15838512782561248 : ℝ) * ((1 / 1 : ℝ)*(z.2-p.2))^2 := by positivity
  linarith only [hx,id,pos]

theorem one_mark1 {x y z p : Point} {r : ℝ}
    (hx : sqDist p x≤r^2) (hy : sqDist p y≤r^2) (hz : sqDist p z≤r^2) :
    orient x y z / 2 - (1 / 12 : ℝ) * (sqDist x y) ≤ (16 / 15 : ℝ)*r^2 := by
  have id : (1 / 3 : ℝ) * sqDist p x + (1 / 3 : ℝ) * sqDist p y + (2 / 5 : ℝ) * sqDist p z - (orient x y z / 2 - (1 / 12 : ℝ) * (sqDist x y)) =
      (5 / 12 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (-1 / 5 : ℝ)*(y.1-p.1) + (-3 / 5 : ℝ)*(y.2-p.2) + (3 / 5 : ℝ)*(z.2-p.2))^2 + (5 / 12 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (3 / 5 : ℝ)*(y.1-p.1) + (-1 / 5 : ℝ)*(y.2-p.2) + (-3 / 5 : ℝ)*(z.1-p.1))^2 + (1 / 4 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (3 / 5 : ℝ)*(z.1-p.1) + (-4 / 5 : ℝ)*(z.2-p.2))^2 + (1 / 4 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (4 / 5 : ℝ)*(z.1-p.1) + (3 / 5 : ℝ)*(z.2-p.2))^2 := by
    dsimp [sqDist,orient,cross,vsub]
    ring
  have pos : 0 ≤ (5 / 12 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (-1 / 5 : ℝ)*(y.1-p.1) + (-3 / 5 : ℝ)*(y.2-p.2) + (3 / 5 : ℝ)*(z.2-p.2))^2 + (5 / 12 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (3 / 5 : ℝ)*(y.1-p.1) + (-1 / 5 : ℝ)*(y.2-p.2) + (-3 / 5 : ℝ)*(z.1-p.1))^2 + (1 / 4 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (3 / 5 : ℝ)*(z.1-p.1) + (-4 / 5 : ℝ)*(z.2-p.2))^2 + (1 / 4 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (4 / 5 : ℝ)*(z.1-p.1) + (3 / 5 : ℝ)*(z.2-p.2))^2 := by positivity
  linarith only [hx,hy,hz,id,pos]

theorem two_marks1 {x y z p : Point} {r : ℝ}
    (hx : sqDist p x≤r^2) (hy : sqDist p y≤r^2) (hz : sqDist p z≤r^2) :
    orient x y z / 2 - (1 / 12 : ℝ) * (sqDist x y + sqDist z x) ≤ (1251442841485013 / 1500000000000000 : ℝ)*r^2 := by
  have id : (351442841485013 / 1500000000000000 : ℝ) * sqDist p x + (3 / 10 : ℝ) * sqDist p y + (3 / 10 : ℝ) * sqDist p z - (orient x y z / 2 - (1 / 12 : ℝ) * (sqDist x y + sqDist z x)) =
      (200480947161671 / 500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (-125000000000000 / 601442841485013 : ℝ)*(y.1-p.1) + (-125000000000000 / 200480947161671 : ℝ)*(y.2-p.2) + (-125000000000000 / 601442841485013 : ℝ)*(z.1-p.1) + (125000000000000 / 200480947161671 : ℝ)*(z.2-p.2))^2 + (200480947161671 / 500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (125000000000000 / 200480947161671 : ℝ)*(y.1-p.1) + (-125000000000000 / 601442841485013 : ℝ)*(y.2-p.2) + (-125000000000000 / 200480947161671 : ℝ)*(z.1-p.1) + (-125000000000000 / 601442841485013 : ℝ)*(z.2-p.2))^2 + (7583185354155299 / 36086570489100780 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (5000000000000000 / 7583185354155299 : ℝ)*(z.1-p.1) + (-5271642622275195 / 7583185354155299 : ℝ)*(z.2-p.2))^2 + (7583185354155299 / 36086570489100780 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (5271642622275195 / 7583185354155299 : ℝ)*(z.1-p.1) + (5000000000000000 / 7583185354155299 : ℝ)*(z.2-p.2))^2 + (1959655952860988 / 113747780312329485 : ℝ) * ((1 / 1 : ℝ)*(z.1-p.1))^2 + (1959655952860988 / 113747780312329485 : ℝ) * ((1 / 1 : ℝ)*(z.2-p.2))^2 := by
    dsimp [sqDist,orient,cross,vsub]
    ring
  have pos : 0 ≤ (200480947161671 / 500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (-125000000000000 / 601442841485013 : ℝ)*(y.1-p.1) + (-125000000000000 / 200480947161671 : ℝ)*(y.2-p.2) + (-125000000000000 / 601442841485013 : ℝ)*(z.1-p.1) + (125000000000000 / 200480947161671 : ℝ)*(z.2-p.2))^2 + (200480947161671 / 500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (125000000000000 / 200480947161671 : ℝ)*(y.1-p.1) + (-125000000000000 / 601442841485013 : ℝ)*(y.2-p.2) + (-125000000000000 / 200480947161671 : ℝ)*(z.1-p.1) + (-125000000000000 / 601442841485013 : ℝ)*(z.2-p.2))^2 + (7583185354155299 / 36086570489100780 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (5000000000000000 / 7583185354155299 : ℝ)*(z.1-p.1) + (-5271642622275195 / 7583185354155299 : ℝ)*(z.2-p.2))^2 + (7583185354155299 / 36086570489100780 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (5271642622275195 / 7583185354155299 : ℝ)*(z.1-p.1) + (5000000000000000 / 7583185354155299 : ℝ)*(z.2-p.2))^2 + (1959655952860988 / 113747780312329485 : ℝ) * ((1 / 1 : ℝ)*(z.1-p.1))^2 + (1959655952860988 / 113747780312329485 : ℝ) * ((1 / 1 : ℝ)*(z.2-p.2))^2 := by positivity
  linarith only [hx,hy,hz,id,pos]

theorem one_mark2 {x y z p : Point} {r : ℝ}
    (hx : sqDist p x≤r^2) (hy : sqDist p y≤r^2) (hz : sqDist p z≤r^2) :
    orient x y z / 2 - (-9 / 80 : ℝ) * (sqDist x y) ≤ (108 / 65 : ℝ)*r^2 := by
  have id : (3 / 5 : ℝ) * sqDist p x + (3 / 5 : ℝ) * sqDist p y + (6 / 13 : ℝ) * sqDist p z - (orient x y z / 2 - (-9 / 80 : ℝ) * (sqDist x y)) =
      (39 / 80 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (3 / 13 : ℝ)*(y.1-p.1) + (-20 / 39 : ℝ)*(y.2-p.2) + (20 / 39 : ℝ)*(z.2-p.2))^2 + (39 / 80 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (20 / 39 : ℝ)*(y.1-p.1) + (3 / 13 : ℝ)*(y.2-p.2) + (-20 / 39 : ℝ)*(z.1-p.1))^2 + (1 / 3 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (5 / 13 : ℝ)*(z.1-p.1) + (-12 / 13 : ℝ)*(z.2-p.2))^2 + (1 / 3 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (12 / 13 : ℝ)*(z.1-p.1) + (5 / 13 : ℝ)*(z.2-p.2))^2 := by
    dsimp [sqDist,orient,cross,vsub]
    ring
  have pos : 0 ≤ (39 / 80 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (3 / 13 : ℝ)*(y.1-p.1) + (-20 / 39 : ℝ)*(y.2-p.2) + (20 / 39 : ℝ)*(z.2-p.2))^2 + (39 / 80 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (20 / 39 : ℝ)*(y.1-p.1) + (3 / 13 : ℝ)*(y.2-p.2) + (-20 / 39 : ℝ)*(z.1-p.1))^2 + (1 / 3 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (5 / 13 : ℝ)*(z.1-p.1) + (-12 / 13 : ℝ)*(z.2-p.2))^2 + (1 / 3 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (12 / 13 : ℝ)*(z.1-p.1) + (5 / 13 : ℝ)*(z.2-p.2))^2 := by positivity
  linarith only [hx,hy,hz,id,pos]

theorem two_marks2 {x y z p : Point} {r : ℝ}
    (hx : sqDist p x≤r^2) (hy : sqDist p y≤r^2) (hz : sqDist p z≤r^2) :
    orient x y z / 2 - (-9 / 80 : ℝ) * (sqDist x y + sqDist z x) ≤ (13156252313101723 / 6500000000000000 : ℝ)*r^2 := by
  have id : (4706252313101723 / 6500000000000000 : ℝ) * sqDist p x + (13 / 20 : ℝ) * sqDist p y + (13 / 20 : ℝ) * sqDist p z - (orient x y z / 2 - (-9 / 80 : ℝ) * (sqDist x y + sqDist z x)) =
      (3243752313101723 / 6500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (731250000000000 / 3243752313101723 : ℝ)*(y.1-p.1) + (-1625000000000000 / 3243752313101723 : ℝ)*(y.2-p.2) + (731250000000000 / 3243752313101723 : ℝ)*(z.1-p.1) + (1625000000000000 / 3243752313101723 : ℝ)*(z.2-p.2))^2 + (3243752313101723 / 6500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (1625000000000000 / 3243752313101723 : ℝ)*(y.1-p.1) + (731250000000000 / 3243752313101723 : ℝ)*(y.2-p.2) + (-1625000000000000 / 3243752313101723 : ℝ)*(z.1-p.1) + (731250000000000 / 3243752313101723 : ℝ)*(z.2-p.2))^2 + (100400099463374089 / 259500185048137840 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (25918750000000000 / 100400099463374089 : ℝ)*(z.1-p.1) + (-94125046262034460 / 100400099463374089 : ℝ)*(z.2-p.2))^2 + (100400099463374089 / 259500185048137840 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (94125046262034460 / 100400099463374089 : ℝ)*(z.1-p.1) + (25918750000000000 / 100400099463374089 : ℝ)*(z.2-p.2))^2 + (169209601684396627 / 8032007957069927120 : ℝ) * ((1 / 1 : ℝ)*(z.1-p.1))^2 + (169209601684396627 / 8032007957069927120 : ℝ) * ((1 / 1 : ℝ)*(z.2-p.2))^2 := by
    dsimp [sqDist,orient,cross,vsub]
    ring
  have pos : 0 ≤ (3243752313101723 / 6500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.1-p.1) + (731250000000000 / 3243752313101723 : ℝ)*(y.1-p.1) + (-1625000000000000 / 3243752313101723 : ℝ)*(y.2-p.2) + (731250000000000 / 3243752313101723 : ℝ)*(z.1-p.1) + (1625000000000000 / 3243752313101723 : ℝ)*(z.2-p.2))^2 + (3243752313101723 / 6500000000000000 : ℝ) * ((1 / 1 : ℝ)*(x.2-p.2) + (1625000000000000 / 3243752313101723 : ℝ)*(y.1-p.1) + (731250000000000 / 3243752313101723 : ℝ)*(y.2-p.2) + (-1625000000000000 / 3243752313101723 : ℝ)*(z.1-p.1) + (731250000000000 / 3243752313101723 : ℝ)*(z.2-p.2))^2 + (100400099463374089 / 259500185048137840 : ℝ) * ((1 / 1 : ℝ)*(y.1-p.1) + (25918750000000000 / 100400099463374089 : ℝ)*(z.1-p.1) + (-94125046262034460 / 100400099463374089 : ℝ)*(z.2-p.2))^2 + (100400099463374089 / 259500185048137840 : ℝ) * ((1 / 1 : ℝ)*(y.2-p.2) + (94125046262034460 / 100400099463374089 : ℝ)*(z.1-p.1) + (25918750000000000 / 100400099463374089 : ℝ)*(z.2-p.2))^2 + (169209601684396627 / 8032007957069927120 : ℝ) * ((1 / 1 : ℝ)*(z.1-p.1))^2 + (169209601684396627 / 8032007957069927120 : ℝ) * ((1 / 1 : ℝ)*(z.2-p.2))^2 := by positivity
  linarith only [hx,hy,hz,id,pos]

inductive Price where
  | low | middle | high
  deriving DecidableEq, Repr

noncomputable def coeff : Price → ℝ
  | .low => 9/8
  | .middle => 1/3
  | .high => -9/20

noncomputable def intercept : Price → ℝ
  | .low => 27/40
  | .middle => 16/15
  | .high => 108/65

noncomputable def tight : ℝ := 1299038105676658/1000000000000000
noncomputable def weight (v : Bool) : ℝ := if v then 1 else 0

theorem triangle (s : Price) {x y z p : Point} {r : ℝ}
    (hx : sqDist p x≤r^2) (hy : sqDist p y≤r^2) (hz : sqDist p z≤r^2)
    (u v w : Bool) (ht : ¬ (u=true ∧ v=true ∧ w=true)) :
    orient x y z/2 - coeff s/4*
      (weight u*sqDist x y + weight v*sqDist y z + weight w*sqDist z x) ≤
    (tight+(weight u+weight v+weight w)*(intercept s-tight))*r^2 := by
  cases s <;> cases u <;> cases v <;> cases w
  · convert no_mark hx hy hz using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert one_mark0 hz hx hy using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert one_mark0 hy hz hx using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert two_marks0 hz hx hy using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert one_mark0 hx hy hz using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert two_marks0 hx hy hz using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert two_marks0 hy hz hx using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · exact (ht ⟨rfl,rfl,rfl⟩).elim
  · convert no_mark hx hy hz using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert one_mark1 hz hx hy using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert one_mark1 hy hz hx using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert two_marks1 hz hx hy using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert one_mark1 hx hy hz using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert two_marks1 hx hy hz using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert two_marks1 hy hz hx using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · exact (ht ⟨rfl,rfl,rfl⟩).elim
  · convert no_mark hx hy hz using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert one_mark2 hz hx hy using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert one_mark2 hy hz hx using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert two_marks2 hz hx hy using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert one_mark2 hx hy hz using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert two_marks2 hx hy hz using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · convert two_marks2 hy hz hx using 1 <;>
      dsimp [coeff,intercept,tight,weight,sqDist,orient,cross,vsub] <;> ring
  · exact (ht ⟨rfl,rfl,rfl⟩).elim

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedTriangle
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.Geometry.Basic (cross length sqNorm)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Circle (mirror)



inductive Port where
  | anchor : Fin 17 → Port
  | owner : Fin 17 → Port
  | shell : Nat → Port
  | witness : Nat → Port
  | fan : Nat → Nat → Port
  | deep : Port
  | central : Nat → Port
  deriving DecidableEq, Repr

def oi (n : Nat) : Fin 17 := ⟨n%17,Nat.mod_lt _ (by decide)⟩

abbrev Arm := Port × Port

def groups (w : List Nat) : List (List Arm) :=
  (List.finRange 17).map (fun i => [(Port.anchor i,Port.owner i),
    (Port.anchor i,Port.owner (successor i))]) ++
  (List.range w.length).map (fun j =>
    [(Port.witness j,Port.shell j),(Port.witness j,Port.shell ((j+1)%w.length)),
     (Port.witness j,Port.owner (oi (certificateSum (w.take j))))])

def rim (k : Nat) : List Arm :=
  (List.range k).map fun j => (Port.shell j,Port.shell ((j+1)%k))

def switches : List Arm :=
  (List.finRange 17).map fun i => (Port.anchor i,Port.anchor (successor i))

def sectorPort (w : List Nat) (i t : Nat) : Port :=
  if t=0 then .shell ((i+1)%w.length) else .owner (oi (certificateSum (w.take i)+(t-1)))

def sectorBoundary (w : List Nat) (j : Nat) : List Arm :=
  let n := w.getD j 0+2
  (List.range n).map (fun t => (sectorPort w j t,sectorPort w j ((t+1)%n)))

def localIndices (t : Nat) : List Nat :=
  if t<8 then [0,t+1,t+2]
  else let n := t-8; [n/64,(n/8)%8,n%8]

def soo (w : List Nat) (j t : Nat) : List Port := (localIndices t).map (sectorPort w j)

def fanGroup (w : List Nat) (u : Nat × Nat) : List Arm :=
  (soo w u.1 u.2).map (fun v => (.fan u.1 u.2,v))

def extended (w : List Nat) (xs : List (Nat × Nat)) (ys : List (List Arm)) : List (List Arm) :=
  groups w ++ (xs.map (fanGroup w) ++ ys)

def paired (w : List Nat) (xs : List (Nat × Nat) := []) (ys : List (List Arm) := []) : List (Arm × Arm) :=
  (extended w xs ys).flatMap fun g => g.flatMap fun a => g.map (fun b => (a,b))

def rope (w : List Nat) (xs : List (Nat × Nat) := []) (ys : List (List Arm) := []) : List (Arm × Nat) :=
  ((extended w xs ys).flatten.map (fun e => (e,1))) ++ (rim w.length).flatMap (fun e => [(e,4),(e.swap,4)])

noncomputable def area (g : List Arm) (z : Port → Point) : ℝ :=
  (g.map fun e => cross (z e.1) (z e.2)).sum

def Original (w : List Nat) (r : ℝ) (z : Port → Point) : Prop :=
  (∀ i, sqNorm (z (.anchor i)) = 1) ∧
  (∀ g ∈ groups w, ∀ a ∈ g, ∀ b ∈ g,
    sqDist (z a.1) (z a.2) = sqDist (z b.1) (z b.2)) ∧
  (∀ g ∈ groups w, ∀ a ∈ g, sqDist (z a.1) (z a.2) ≤ r^2) ∧
  (∀ a ∈ rim w.length, sqDist (z a.1) (z a.2) ≤ 4*r^2) ∧
  (∀ i, (1-DiskCovering.N27.Root.upperRadius)^2 ≤ sqNorm (z (.owner i))) ∧
  (∀ j, j<w.length → (1-3*DiskCovering.N27.Root.upperRadius)^2 ≤ sqNorm (z (.shell j))) ∧
  (area (rim w.length) z ≤ 2*((18-w.length : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2) ∧
  (2*(30323/10000 : ℝ) ≤ area switches z)

namespace Original

variable {w : List Nat} {r : ℝ} {z : Port → Point}

theorem unit (h : Original w r z) : ∀ i, sqNorm (z (.anchor i)) = 1 :=
  h.1

theorem tied (h : Original w r z) : ∀ g ∈ groups w, ∀ a ∈ g, ∀ b ∈ g,
    sqDist (z a.1) (z a.2) = sqDist (z b.1) (z b.2) :=
  h.2.1

theorem arm (h : Original w r z) : ∀ g ∈ groups w, ∀ a ∈ g, sqDist (z a.1) (z a.2) ≤ r^2 :=
  h.2.2.1

theorem chord (h : Original w r z) : ∀ a ∈ rim w.length, sqDist (z a.1) (z a.2) ≤ 4*r^2 :=
  h.2.2.2.1

theorem ownerFar (h : Original w r z) : ∀ i, (1-DiskCovering.N27.Root.upperRadius)^2 ≤ sqNorm (z (.owner i)) :=
  h.2.2.2.2.1

theorem shellFar (h : Original w r z) : ∀ j, j<w.length → (1-3*DiskCovering.N27.Root.upperRadius)^2 ≤ sqNorm (z (.shell j)) :=
  h.2.2.2.2.2.1

theorem shell (h : Original w r z) : area (rim w.length) z ≤ 2*((18-w.length : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2 :=
  h.2.2.2.2.2.2.1

theorem lower (h : Original w r z) : 2*(30323/10000 : ℝ) ≤ area switches z :=
  h.2.2.2.2.2.2.2

end Original

structure Mount where
  reverse : Bool
  ports : Array Port
  deriving DecidableEq, Repr

def Mount.atSite (m : Mount) (i : Fin 80) : Port := m.ports[i.val]?.getD (.anchor 0)
def Mount.atEdge (m : Mount) (e : Edge) : Arm := (m.atSite e.1,m.atSite e.2)
def Mount.orient (m : Mount) (e : Edge) : Arm := if m.reverse then (m.atEdge e).swap else m.atEdge e

def Mount.Binds (m : Mount) (s : Shape) (w : List Nat) (xs : List (Nat × Nat) := []) (ys : List (List Arm) := []) : Prop :=
  (∀ j∈s.sectors, ∃ v ∈ List.range w.length, 0<w.getD v 0 ∧ s.word.getD j 0=w.getD v 0 ∧
    ((s.sectorCycle j).map m.orient).Perm (sectorBoundary w v)) ∧ s.word.length=w.length ∧
  (∀ i ∈ List.range 17, ∃ j : Fin 17, m.atSite (site i)=.anchor j) ∧
  (∀ e ∈ s.equalities, (m.atEdge e.1,m.atEdge e.2) ∈ paired w xs ys) ∧
  (∀ e ∈ s.main, (m.atEdge e.1,e.2) ∈ rope w xs ys) ∧
  (∀ i : Nat, i ∈ List.range (34+s.word.length) → (17 : Nat) ≤ i →
    if i<34 then ∃ j : Fin 17, m.atSite (site i)=.owner j
    else ∃ j ∈ List.range w.length, m.atSite (site i)=.shell j) ∧
  ((cycle s.word.length 34).map m.orient).Perm (rim w.length) ∧
  ((cycle 17 0).map m.orient).Perm switches

instance (m : Mount) (s : Shape) (w : List Nat) (xs : List (Nat × Nat)) (ys : List (List Arm)) : Decidable (m.Binds s w xs ys) := by
  unfold Mount.Binds
  letI (i : Nat) : Decidable
      (if i < 34 then ∃ j : Fin 17, m.atSite (site i) = .owner j
       else ∃ j ∈ List.range w.length, m.atSite (site i) = .shell j) := by
    split <;> infer_instance
  refine @instDecidableAnd _ _ ?_
    (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_
      (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_))))))
  all_goals infer_instance

noncomputable def Mount.place (m : Mount) (z : Port → Point) (i : Fin 80) : Point :=
  mirror m.reverse (z (m.atSite i))

private theorem distance_swap (p q : Point) : sqDist p q=sqDist q p := by
  dsimp [sqDist]
  ring

theorem mount_area (m : Mount) (z : Port → Point) (g : List Edge) (t : List Arm)
    (h : (g.map m.orient).Perm t) : Energy.Graph.Physical.twiceArea g (m.place z) = area t z := by
  have hev (e : Edge) : cross (m.place z e.1) (m.place z e.2) =
      cross (z (m.orient e).1) (z (m.orient e).2) := by
    cases hr : m.reverse
    · simp [Mount.place,mirror,Mount.orient,Mount.atEdge,hr]
    · simp [Mount.place,mirror,Mount.orient,Mount.atEdge,hr,cross]
      ring
  unfold Energy.Graph.Physical.twiceArea area
  simpa only [List.map_map,Function.comp_def,hev] using
    (h.map (fun e : Arm => cross (z e.1) (z e.2))).sum_eq

theorem placed_over (s : Shape) (w : List Nat) (m : Mount) (xs : List (Nat × Nat))
    (ys : List (List Arm)) (h : m.Binds s w xs ys) {r : ℝ} {z : Port → Point} (o : Original w r z)
    (fans : ∀ u∈xs, ∃ d : ℝ, d≤r^2 ∧ ∀ a∈fanGroup w u, sqDist (z a.1) (z a.2)=d)
    (centers : ∀ g∈ys, ∃ d : ℝ, d≤r^2 ∧ ∀ a∈g, sqDist (z a.1) (z a.2)=d)
    (sectors : ∀ _j∈s.sectors, ∀ v<w.length, 0<w.getD v 0 → area (sectorBoundary w v) z ≤
      2*(w.getD v 0 : ℝ)*(12990381057/10000000000 : ℝ)*r^2) : Model s (m.place z) r := by
  have equal (g) (hg : g∈extended w xs ys) (a) (ha : a∈g) (b) (hb : b∈g) :
      sqDist (z a.1) (z a.2)=sqDist (z b.1) (z b.2) := by
    obtain h|h := List.mem_append.mp hg
    · exact o.tied g h a ha b hb
    · obtain h|h := List.mem_append.mp h
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        obtain ⟨_,hd,he⟩ := fans u hu
        exact (he a ha).trans (he b hb).symm
      · obtain ⟨_,hd,he⟩ := centers g h
        exact (he a ha).trans (he b hb).symm
  have bound (g) (hg : g∈extended w xs ys) (a) (ha : a∈g) : sqDist (z a.1) (z a.2)≤r^2 := by
    obtain h|h := List.mem_append.mp hg
    · exact o.arm g h a ha
    · obtain h|h := List.mem_append.mp h
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        obtain ⟨_,hd,he⟩ := fans u hu
        exact (he a ha).trans_le hd
      · obtain ⟨_,hd,he⟩ := centers g h
        exact (he a ha).trans_le hd
  obtain ⟨hsector,hlen,hq,ht,hl,hf,hs,ha⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := hq i hi
    simp [Mount.place,mirror_norm,hj,o.unit j]
  · intro e he
    obtain ⟨g,hg,hit⟩ := List.mem_flatMap.mp (ht e he)
    obtain ⟨a,hag,hit'⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,hbg,eqv⟩ := List.mem_map.mp hit'
    have ex : a = m.atEdge e.1 := congrArg Prod.fst eqv
    have ey : b = m.atEdge e.2 := congrArg Prod.snd eqv
    simp only [Mount.place,mirror_dist]
    change sqDist (z (m.atEdge e.1).1) (z (m.atEdge e.1).2) =
      sqDist (z (m.atEdge e.2).1) (z (m.atEdge e.2).2)
    rw [←ex,←ey]
    exact equal g hg a hag b hbg
  · intro e he
    have mem := hl e he
    obtain hit|hit := List.mem_append.mp mem
    · obtain ⟨a,hag,eqv⟩ := List.mem_map.mp hit
      obtain ⟨g,hg,hg'⟩ := List.mem_flatten.mp hag
      have ex := congrArg Prod.fst eqv
      have ep := congrArg Prod.snd eqv
      change a=m.atEdge e.1 at ex
      change 1=e.2 at ep
      simp only [Mount.place,mirror_dist,←ep,Nat.cast_one,one_mul]
      change sqDist (z (m.atEdge e.1).1) (z (m.atEdge e.1).2) ≤ r^2
      rw [←ex]
      exact bound _ hg _ hg'
    · obtain ⟨a,ha,hit'⟩ := List.mem_flatMap.mp hit
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit'
      obtain eqv|eqv := hit'
      all_goals
        have ex := congrArg Prod.fst eqv
        have ep := congrArg Prod.snd eqv
        change e.2=4 at ep
        change sqDist (m.place z e.1.1) (m.place z e.1.2) ≤ (e.2 : ℝ)*r^2
        simp only [Mount.place,mirror_dist,ep,Nat.cast_ofNat]
        change sqDist (z (m.atEdge e.1).1) (z (m.atEdge e.1).2) ≤ 4*r^2
      · change m.atEdge e.1=a at ex
        simpa only [ex] using o.chord a ha
      · change m.atEdge e.1=a.swap at ex
        simpa only [ex,Prod.fst_swap,Prod.snd_swap,distance_swap (z a.2) (z a.1)] using o.chord a ha
  · intro i hlo hhi
    have pos := hf i (List.mem_range.mpr hhi) hlo
    by_cases hs : i<34
    · simp only [hs,ite_true] at pos ⊢
      obtain ⟨j,hj⟩ := pos
      simpa only [Mount.place,mirror_norm,hj,one_mul] using o.ownerFar j
    · simp only [hs,ite_false] at pos ⊢
      obtain ⟨j,hj,e⟩ := pos
      simpa only [Mount.place,mirror_norm,e] using o.shellFar j (List.mem_range.mp hj)
  · rw [mount_area m z _ _ hs,hlen]
    exact o.shell
  · intro j hj
    obtain ⟨v,hlo,hpos,hval,hturn⟩ := hsector j hj
    rw [mount_area m z _ _ hturn,hval]
    exact sectors j hj v (List.mem_range.mp hlo) hpos
  · rw [mount_area m z _ _ ha]
    exact o.lower

theorem placed_extended (s : Shape) (w : List Nat) (m : Mount) (xs : List (Nat × Nat))
    (h : m.Binds s w xs) {r : ℝ} {z : Port → Point} (o : Original w r z)
    (fans : ∀ u∈xs, ∃ d : ℝ, d≤r^2 ∧ ∀ a∈fanGroup w u, sqDist (z a.1) (z a.2)=d)
    (sectors : ∀ _j∈s.sectors, ∀ v<w.length, 0<w.getD v 0 → area (sectorBoundary w v) z ≤
      2*(w.getD v 0 : ℝ)*(12990381057/10000000000 : ℝ)*r^2) : Model s (m.place z) r :=
  placed_over s w m xs [] h o fans (by simp) sectors

theorem placed_model (s : Shape) (w : List Nat) (m : Mount) (h : m.Binds s w)
    {r : ℝ} {z : Port → Point} (o : Original w r z) (hempty : s.sectors=[]) :
    Model s (m.place z) r :=
  placed_extended s w m [] h o (by simp) (by simp [hempty])

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17

open Energy.Graph.IntegerGram Residual.Area.Hermitian

noncomputable section

def Refuted (s : Shape) : Prop := ∀ (z : Fin 80 → Point) (r : ℝ),
  0≤r → r≤DiskCovering.N27.Root.upperRadius → Model s z r → False

end
end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.SectorData

def rows : List Priced := [
  ⟨5,{ word := [0, 2, 1, 2, 2, 3, 3, 0, 4], selected := [0, 1, 2, 3, 4, 5, 6, 7, 8], faceNodes := some [[34, 35, 17], [35, 36, 17], [36, 37, 19], [37, 19, 20], [37, 38, 20], [38, 39, 22], [39, 40, 24], [40, 41, 27], [41, 42, 30], [42, 34, 30]], sectors := [1, 2, 3, 4, 5, 6, 8] },[
    .anchor 0 (-32669960000000000000000),
    .anchor 1 69973000000000000000000,
    .anchor 2 (-51585550000000000000000),
    .anchor 3 75392090000000000000000,
    .anchor 4 14305260000000000000000,
    .anchor 5 50709750000000000000000,
    .anchor 6 (-5075090000000000000000),
    .anchor 7 (-25058640000000000000000),
    .anchor 8 119178100000000000000000,
    .anchor 9 (-49639150000000000000000),
    .anchor 10 (-34568230000000000000000),
    .anchor 11 137368270000000000000000,
    .anchor 12 (-24507980000000000000000),
    .anchor 13 (-102750220000000000000000),
    .anchor 14 83251310000000000000000,
    .anchor 15 80634680000000000000000,
    .anchor 16 3251270000000000000000,
    .tie (site 0,site 18) (site 0,site 17) 695661780000000000000000,
    .tie (site 1,site 19) (site 1,site 18) 757770230000000000000000,
    .tie (site 2,site 20) (site 2,site 19) 1018262450000000000000000,
    .tie (site 3,site 21) (site 3,site 20) 466634740000000000000000,
    .tie (site 4,site 22) (site 4,site 21) 801294160000000000000000,
    .tie (site 5,site 23) (site 5,site 22) 371202940000000000000000,
    .tie (site 6,site 24) (site 6,site 23) 801897470000000000000000,
    .tie (site 7,site 25) (site 7,site 24) 327300860000000000000000,
    .tie (site 8,site 26) (site 8,site 25) 317203260000000000000000,
    .tie (site 9,site 27) (site 9,site 26) 859054040000000000000000,
    .tie (site 10,site 28) (site 10,site 27) 318162460000000000000000,
    .tie (site 11,site 29) (site 11,site 28) 305968180000000000000000,
    .tie (site 12,site 30) (site 12,site 29) 752329860000000000000000,
    .tie (site 13,site 31) (site 13,site 30) 471998550000000000000000,
    .tie (site 14,site 32) (site 14,site 31) 467300980000000000000000,
    .tie (site 15,site 33) (site 15,site 32) 469446430000000000000000,
    .tie (site 16,site 17) (site 16,site 33) 739805280000000000000000,
    .tie (site 43,site 35) (site 43,site 34) 221025690000000000000000,
    .tie (site 43,site 17) (site 43,site 34) 914083060000000000000000,
    .tie (site 44,site 36) (site 44,site 35) 279324720000000000000000,
    .tie (site 44,site 17) (site 44,site 35) 324418760000000000000000,
    .tie (site 45,site 37) (site 45,site 36) 320076880000000000000000,
    .tie (site 45,site 19) (site 45,site 36) 437973770000000000000000,
    .tie (site 46,site 19) (site 46,site 37) 10780590000000000000000,
    .tie (site 46,site 20) (site 46,site 37) 7577170000000000000000,
    .tie (site 47,site 38) (site 47,site 37) 788654420000000000000000,
    .tie (site 47,site 20) (site 47,site 37) 840284470000000000000000,
    .tie (site 48,site 39) (site 48,site 38) 1027179920000000000000000,
    .tie (site 48,site 22) (site 48,site 38) 930162050000000000000000,
    .tie (site 49,site 40) (site 49,site 39) 1266810300000000000000000,
    .tie (site 49,site 24) (site 49,site 39) 1216082120000000000000000,
    .tie (site 50,site 41) (site 50,site 40) 1172087580000000000000000,
    .tie (site 50,site 27) (site 50,site 40) 1383006640000000000000000,
    .tie (site 51,site 42) (site 51,site 41) 274548130000000000000000,
    .tie (site 51,site 30) (site 51,site 41) 1138854980000000000000000,
    .tie (site 52,site 34) (site 52,site 42) 832891680000000000000000,
    .tie (site 52,site 30) (site 52,site 42) 811608950000000000000000,
    .radial 17 42050372409510256467 71070000000000000000,
    .radial 18 19815209961931876869 33490000000000000000,
    .radial 19 25684630171617282021 43410000000000000000,
    .radial 20 36163201937093947872 61120000000000000000,
    .radial 21 19063782172990297782 32220000000000000000,
    .radial 22 55345319194956935274 93540000000000000000,
    .radial 23 18963197350848511605 32050000000000000000,
    .radial 24 75669370021841377509 127890000000000000000,
    .radial 25 22211495430603841674 37540000000000000000,
    .radial 26 22116827362705689978 37380000000000000000,
    .radial 27 77053890514851846063 130230000000000000000,
    .radial 28 21637570268971297017 36570000000000000000,
    .radial 29 21779572370818524561 36810000000000000000,
    .radial 30 103998789340363272537 175770000000000000000,
    .radial 31 22093160345731152054 37340000000000000000,
    .radial 32 22880088660134538027 38670000000000000000,
    .radial 33 22229245693334745117 37570000000000000000,
    .radial 34 2684536762319203373 28370000000000000000,
    .radial 35 4976376042663620211 52590000000000000000,
    .radial 36 3808692445659074225 40250000000000000000,
    .radial 37 5333115682915414244 56360000000000000000,
    .radial 38 4244917841298535894 44860000000000000000,
    .radial 39 4878911366414456324 51560000000000000000,
    .radial 40 4392534244161347218 46420000000000000000,
    .radial 41 3966717697441699168 41920000000000000000,
    .radial 42 5266877553425691214 55660000000000000000,
    .shell 134229800000000000000000,
    .sector 1 57857510000000000000000,
    .sector 2 908882500000000000000,
    .sector 3 33213110000000000000000,
    .sector 4 27070382500000000000000,
    .sector 5 57459507500000000000000,
    .sector 6 46634790000000000000000,
    .sector 8 83527755000000000000000,
    .lower 250000000000000000000000]⟩,
  ⟨20,{ word := [1, 2, 2, 2, 1, 2, 2, 5], selected := [0, 1, 2, 3, 4, 5, 6, 7], faceNodes := some [[34, 35, 17], [35, 17, 18], [35, 36, 18], [36, 18, 19], [36, 19, 20], [36, 37, 20], [37, 20, 21], [37, 21, 22], [37, 38, 22], [38, 22, 23], [38, 23, 24], [38, 39, 24], [39, 24, 25], [39, 40, 25], [40, 25, 26], [40, 26, 27], [40, 41, 27], [41, 27, 28], [41, 28, 29], [41, 34, 29], [34, 29, 30], [34, 30, 31], [34, 31, 32], [34, 32, 33], [34, 33, 17]], sectors := [0, 1, 2, 3, 4, 5, 6, 7] },[
    .anchor 0 (-159866160000000000000000),
    .anchor 1 59417610000000000000000,
    .anchor 2 17005790000000000000000,
    .anchor 3 24560180000000000000000,
    .anchor 4 37112020000000000000000,
    .anchor 5 10483460000000000000000,
    .anchor 6 61970880000000000000000,
    .anchor 7 (-116247720000000000000000),
    .anchor 8 66372280000000000000000,
    .anchor 9 (-20012520000000000000000),
    .anchor 10 62705680000000000000000,
    .anchor 11 27581310000000000000000,
    .anchor 12 (-21177050000000000000000),
    .anchor 13 34414530000000000000000,
    .anchor 14 9154180000000000000000,
    .anchor 15 31778370000000000000000,
    .anchor 16 43424570000000000000000,
    .tie (site 0,site 18) (site 0,site 17) 976754560000000000000000,
    .tie (site 1,site 19) (site 1,site 18) 515613890000000000000000,
    .tie (site 2,site 20) (site 2,site 19) 808474200000000000000000,
    .tie (site 3,site 21) (site 3,site 20) 552434400000000000000000,
    .tie (site 4,site 22) (site 4,site 21) 729256680000000000000000,
    .tie (site 5,site 23) (site 5,site 22) 639257760000000000000000,
    .tie (site 6,site 24) (site 6,site 23) 659302710000000000000000,
    .tie (site 7,site 25) (site 7,site 24) 1114491190000000000000000,
    .tie (site 8,site 26) (site 8,site 25) 447003490000000000000000,
    .tie (site 9,site 27) (site 9,site 26) 875864750000000000000000,
    .tie (site 10,site 28) (site 10,site 27) 325063840000000000000000,
    .tie (site 11,site 29) (site 11,site 28) 657077130000000000000000,
    .tie (site 12,site 30) (site 12,site 29) 392278330000000000000000,
    .tie (site 13,site 31) (site 13,site 30) 486576240000000000000000,
    .tie (site 14,site 32) (site 14,site 31) 444378740000000000000000,
    .tie (site 15,site 33) (site 15,site 32) 456272330000000000000000,
    .tie (site 16,site 17) (site 16,site 33) 467726190000000000000000,
    .tie (site 42,site 35) (site 42,site 34) 469446010000000000000000,
    .tie (site 42,site 17) (site 42,site 34) 738773510000000000000000,
    .tie (site 43,site 17) (site 43,site 35) 15240920000000000000000,
    .tie (site 43,site 18) (site 43,site 35) 20557040000000000000000,
    .tie (site 44,site 36) (site 44,site 35) 639982190000000000000000,
    .tie (site 44,site 18) (site 44,site 35) 629055710000000000000000,
    .tie (site 45,site 18) (site 45,site 36) 235672230000000000000000,
    .tie (site 45,site 19) (site 45,site 36) 169585640000000000000000,
    .tie (site 46,site 19) (site 46,site 36) 41905400000000000000000,
    .tie (site 46,site 20) (site 46,site 36) 47430870000000000000000,
    .tie (site 47,site 37) (site 47,site 36) 800943010000000000000000,
    .tie (site 47,site 20) (site 47,site 36) 789770440000000000000000,
    .tie (site 48,site 20) (site 48,site 37) 80925050000000000000000,
    .tie (site 48,site 21) (site 48,site 37) 73461320000000000000000,
    .tie (site 49,site 21) (site 49,site 37) 108952710000000000000000,
    .tie (site 49,site 22) (site 49,site 37) 126885480000000000000000,
    .tie (site 50,site 38) (site 50,site 37) 666913690000000000000000,
    .tie (site 50,site 22) (site 50,site 37) 727261770000000000000000,
    .tie (site 51,site 22) (site 51,site 38) 35797740000000000000000,
    .tie (site 51,site 23) (site 51,site 38) 31680580000000000000000,
    .tie (site 52,site 23) (site 52,site 38) 211544410000000000000000,
    .tie (site 52,site 24) (site 52,site 38) 338085250000000000000000,
    .tie (site 53,site 39) (site 53,site 38) 325917980000000000000000,
    .tie (site 53,site 24) (site 53,site 38) 516611610000000000000000,
    .tie (site 54,site 24) (site 54,site 39) 36985530000000000000000,
    .tie (site 54,site 25) (site 54,site 39) 33301410000000000000000,
    .tie (site 55,site 40) (site 55,site 39) 563489300000000000000000,
    .tie (site 55,site 25) (site 55,site 39) 586975720000000000000000,
    .tie (site 56,site 25) (site 56,site 40) 424586430000000000000000,
    .tie (site 56,site 26) (site 56,site 40) 233539840000000000000000,
    .tie (site 57,site 26) (site 57,site 40) 20320420000000000000000,
    .tie (site 57,site 27) (site 57,site 40) 18706620000000000000000,
    .tie (site 58,site 41) (site 58,site 40) 1146376630000000000000000,
    .tie (site 58,site 27) (site 58,site 40) 882420570000000000000000,
    .tie (site 59,site 27) (site 59,site 41) 131958360000000000000000,
    .tie (site 59,site 28) (site 59,site 41) 106600460000000000000000,
    .tie (site 60,site 28) (site 60,site 41) 34076990000000000000000,
    .tie (site 60,site 29) (site 60,site 41) 28733560000000000000000,
    .tie (site 61,site 34) (site 61,site 41) 1338928010000000000000000,
    .tie (site 61,site 29) (site 61,site 41) 998096440000000000000000,
    .tie (site 62,site 29) (site 62,site 34) 54557900000000000000000,
    .tie (site 62,site 30) (site 62,site 34) 80978890000000000000000,
    .tie (site 63,site 30) (site 63,site 34) 222403850000000000000000,
    .tie (site 63,site 31) (site 63,site 34) 240559450000000000000000,
    .tie (site 64,site 31) (site 64,site 34) 291142990000000000000000,
    .tie (site 64,site 32) (site 64,site 34) 302254570000000000000000,
    .tie (site 65,site 32) (site 65,site 34) 127210150000000000000000,
    .tie (site 65,site 33) (site 65,site 34) 87448530000000000000000,
    .tie (site 66,site 33) (site 66,site 34) 311557810000000000000000,
    .tie (site 66,site 17) (site 66,site 34) 456840270000000000000000,
    .radial 17 1370687121588851137422 2316620000000000000000,
    .radial 18 1059104926364815733481 1790010000000000000000,
    .radial 19 652742244911999578401 1103210000000000000000,
    .radial 20 1170481908246991203825 1978250000000000000000,
    .radial 21 643506191537686153560 1087600000000000000000,
    .radial 22 1106563212153007905582 1870220000000000000000,
    .radial 23 654014347074380991816 1105360000000000000000,
    .radial 24 966194134477023478338 1632980000000000000000,
    .radial 25 1114728333009223489362 1884020000000000000000,
    .radial 26 696419724738509317143 1177030000000000000000,
    .radial 27 1618054783006721519070 2734700000000000000000,
    .radial 28 678042286057780619157 1145970000000000000000,
    .radial 29 1826608536586349705358 3087180000000000000000,
    .radial 30 778520606623181375499 1315790000000000000000,
    .radial 31 885347604492001929954 1496340000000000000000,
    .radial 32 838693997280944047269 1417490000000000000000,
    .radial 33 885412688788681909245 1496450000000000000000,
    .radial 34 92775962940284206805 980450000000000000000,
    .radial 35 133364796173601058931 1409390000000000000000,
    .radial 36 107520570564696553283 1136270000000000000000,
    .radial 37 107955849701343304623 1140870000000000000000,
    .radial 38 99797204666194847985 1054650000000000000000,
    .radial 39 135429533295694996809 1431210000000000000000,
    .radial 40 111824156463543129575 1181750000000000000000,
    .radial 41 126511042289400145984 1336960000000000000000,
    .shell 121593687500000000000000,
    .sector 0 4828225000000000000000,
    .sector 1 7874207500000000000000,
    .sector 2 10966042500000000000000,
    .sector 3 6095432500000000000000,
    .sector 4 9626027500000000000000,
    .sector 5 4082312500000000000000,
    .sector 6 5507592500000000000000,
    .sector 7 1111160000000000000000,
    .lower 250000000000000000000000]⟩,
  ⟨21,{ word := [1, 2, 2, 1, 3, 3, 1, 4], selected := [0, 1, 2, 3, 4, 5, 6, 7], faceNodes := some [[34, 35, 17], [35, 17, 18], [35, 36, 18], [36, 37, 20], [37, 38, 22], [38, 22, 23], [38, 39, 23], [39, 40, 26], [40, 41, 29], [41, 29, 30], [41, 34, 30]], sectors := [0, 1, 2, 3, 4, 5, 6, 7] },[
    .anchor 0 (-92711700000000000000000),
    .anchor 1 73790560000000000000000,
    .anchor 2 50674080000000000000000,
    .anchor 3 52421370000000000000000,
    .anchor 4 73576820000000000000000,
    .anchor 5 (-115316580000000000000000),
    .anchor 6 44874760000000000000000,
    .anchor 7 120886690000000000000000,
    .anchor 8 (-24247210000000000000000),
    .anchor 9 (-21750830000000000000000),
    .anchor 10 121449520000000000000000,
    .anchor 11 44882420000000000000000,
    .anchor 12 (-120490330000000000000000),
    .anchor 13 26062570000000000000000,
    .anchor 14 71251000000000000000000,
    .anchor 15 71162450000000000000000,
    .anchor 16 24526350000000000000000,
    .tie (site 0,site 18) (site 0,site 17) 911199400000000000000000,
    .tie (site 1,site 19) (site 1,site 18) 530703190000000000000000,
    .tie (site 2,site 20) (site 2,site 19) 733685660000000000000000,
    .tie (site 3,site 21) (site 3,site 20) 527149790000000000000000,
    .tie (site 4,site 22) (site 4,site 21) 670394140000000000000000,
    .tie (site 5,site 23) (site 5,site 22) 1066887820000000000000000,
    .tie (site 6,site 24) (site 6,site 23) 358356910000000000000000,
    .tie (site 7,site 25) (site 7,site 24) 349273850000000000000000,
    .tie (site 8,site 26) (site 8,site 25) 810854370000000000000000,
    .tie (site 9,site 27) (site 9,site 26) 348704390000000000000000,
    .tie (site 10,site 28) (site 10,site 27) 338488860000000000000000,
    .tie (site 11,site 29) (site 11,site 28) 588578630000000000000000,
    .tie (site 12,site 30) (site 12,site 29) 883692010000000000000000,
    .tie (site 13,site 31) (site 13,site 30) 466850910000000000000000,
    .tie (site 14,site 32) (site 14,site 31) 456408780000000000000000,
    .tie (site 15,site 33) (site 15,site 32) 463063110000000000000000,
    .tie (site 16,site 17) (site 16,site 33) 659093830000000000000000,
    .tie (site 42,site 35) (site 42,site 34) 410453120000000000000000,
    .tie (site 42,site 17) (site 42,site 34) 955948440000000000000000,
    .tie (site 43,site 17) (site 43,site 35) 6390600000000000000000,
    .tie (site 43,site 18) (site 43,site 35) 7093860000000000000000,
    .tie (site 44,site 36) (site 44,site 35) 698437470000000000000000,
    .tie (site 44,site 18) (site 44,site 35) 689447600000000000000000,
    .tie (site 45,site 37) (site 45,site 36) 703818260000000000000000,
    .tie (site 45,site 20) (site 45,site 36) 695659920000000000000000,
    .tie (site 46,site 38) (site 46,site 37) 433272180000000000000000,
    .tie (site 46,site 22) (site 46,site 37) 697621600000000000000000,
    .tie (site 47,site 22) (site 47,site 38) 6144210000000000000000,
    .tie (site 47,site 23) (site 47,site 38) 4960390000000000000000,
    .tie (site 48,site 39) (site 48,site 38) 1155582840000000000000000,
    .tie (site 48,site 23) (site 48,site 38) 1090817820000000000000000,
    .tie (site 49,site 40) (site 49,site 39) 1218351600000000000000000,
    .tie (site 49,site 26) (site 49,site 39) 1260450050000000000000000,
    .tie (site 50,site 41) (site 50,site 40) 591712690000000000000000,
    .tie (site 50,site 29) (site 50,site 40) 1002900900000000000000000,
    .tie (site 51,site 29) (site 51,site 41) 3856450000000000000000,
    .tie (site 51,site 30) (site 51,site 41) 4352770000000000000000,
    .tie (site 52,site 34) (site 52,site 41) 988964420000000000000000,
    .tie (site 52,site 30) (site 52,site 41) 840072760000000000000000,
    .radial 17 342230982206062015521 578410000000000000000,
    .radial 18 309298328085992494275 522750000000000000000,
    .radial 19 188022616354216537218 317780000000000000000,
    .radial 20 353839654032072867243 598030000000000000000,
    .radial 21 188188285473038302686 318060000000000000000,
    .radial 22 317629118061029843523 536830000000000000000,
    .radial 23 415504066759231428225 702250000000000000000,
    .radial 24 213790081085244701973 361330000000000000000,
    .radial 25 211476630175983619902 357420000000000000000,
    .radial 26 582705624930098226804 984840000000000000000,
    .radial 27 212600813482274171292 359320000000000000000,
    .radial 28 215186435086742439489 363690000000000000000,
    .radial 29 442295129974408358193 747530000000000000000,
    .radial 30 353561566582622046636 597560000000000000000,
    .radial 31 226777356650022387768 383280000000000000000,
    .radial 32 231972266875933462086 392060000000000000000,
    .radial 33 226197514734146208630 382300000000000000000,
    .radial 34 27113158918129056837 286530000000000000000,
    .radial 35 35769536183443146529 378010000000000000000,
    .radial 36 34177928557704373151 361190000000000000000,
    .radial 37 34818545895769265884 367960000000000000000,
    .radial 38 39300028485245384028 415320000000000000000,
    .radial 39 32665806687353267409 345210000000000000000,
    .radial 40 34136293162025118675 360750000000000000000,
    .radial 41 36881390499877783104 389760000000000000000,
    .shell 97686037500000000000000,
    .sector 0 1842622500000000000000,
    .sector 1 33743807500000000000000,
    .sector 2 33535630000000000000000,
    .sector 3 1525477500000000000000,
    .sector 4 51768152500000000000000,
    .sector 5 51710480000000000000000,
    .sector 6 1111642500000000000000,
    .sector 7 92991867500000000000000,
    .lower 250000000000000000000000]⟩,
  ⟨22,{ word := [1, 2, 2, 1, 4, 1, 2, 4], selected := [0, 1, 2, 3, 4, 5, 6, 7], faceNodes := some [[34, 35, 17], [35, 17, 18], [35, 36, 18], [36, 18, 19], [36, 19, 20], [36, 37, 20], [37, 20, 21], [37, 21, 22], [37, 38, 22], [38, 22, 23], [38, 39, 23], [39, 23, 24], [39, 24, 25], [39, 25, 26], [39, 26, 27], [39, 40, 27], [40, 27, 28], [40, 41, 28], [41, 28, 29], [41, 29, 30], [41, 34, 30], [34, 30, 31], [34, 31, 32], [34, 32, 33], [34, 33, 17]], sectors := [0, 1, 2, 3, 4, 5, 6, 7] },[
    .anchor 0 (-136258460000000000000000),
    .anchor 1 71415370000000000000000,
    .anchor 2 43906200000000000000000,
    .anchor 3 42785510000000000000000,
    .anchor 4 70814280000000000000000,
    .anchor 5 (-107318690000000000000000),
    .anchor 6 39897650000000000000000,
    .anchor 7 62353790000000000000000,
    .anchor 8 67691440000000000000000,
    .anchor 9 37483790000000000000000,
    .anchor 10 (-123393960000000000000000),
    .anchor 11 85124170000000000000000,
    .anchor 12 20251920000000000000000,
    .anchor 13 (-6684780000000000000000),
    .anchor 14 64467120000000000000000,
    .anchor 15 47934260000000000000000,
    .anchor 16 39620340000000000000000,
    .tie (site 0,site 18) (site 0,site 17) 946662790000000000000000,
    .tie (site 1,site 19) (site 1,site 18) 500863250000000000000000,
    .tie (site 2,site 20) (site 2,site 19) 732006610000000000000000,
    .tie (site 3,site 21) (site 3,site 20) 571711230000000000000000,
    .tie (site 4,site 22) (site 4,site 21) 628958750000000000000000,
    .tie (site 5,site 23) (site 5,site 22) 1058762500000000000000000,
    .tie (site 6,site 24) (site 6,site 23) 387485550000000000000000,
    .tie (site 7,site 25) (site 7,site 24) 420167430000000000000000,
    .tie (site 8,site 26) (site 8,site 25) 471599070000000000000000,
    .tie (site 9,site 27) (site 9,site 26) 549842600000000000000000,
    .tie (site 10,site 28) (site 10,site 27) 970203940000000000000000,
    .tie (site 11,site 29) (site 11,site 28) 368174680000000000000000,
    .tie (site 12,site 30) (site 12,site 29) 724782960000000000000000,
    .tie (site 13,site 31) (site 13,site 30) 422795640000000000000000,
    .tie (site 14,site 32) (site 14,site 31) 410990630000000000000000,
    .tie (site 15,site 33) (site 15,site 32) 486031930000000000000000,
    .tie (site 16,site 17) (site 16,site 33) 505720380000000000000000,
    .tie (site 42,site 35) (site 42,site 34) 403181480000000000000000,
    .tie (site 42,site 17) (site 42,site 34) 668254000000000000000000,
    .tie (site 43,site 17) (site 43,site 35) 18289300000000000000000,
    .tie (site 43,site 18) (site 43,site 35) 22472160000000000000000,
    .tie (site 44,site 36) (site 44,site 35) 567801910000000000000000,
    .tie (site 44,site 18) (site 44,site 35) 563786200000000000000000,
    .tie (site 45,site 18) (site 45,site 36) 236326500000000000000000,
    .tie (site 45,site 19) (site 45,site 36) 159235590000000000000000,
    .tie (site 46,site 19) (site 46,site 36) 41654500000000000000000,
    .tie (site 46,site 20) (site 46,site 36) 49480850000000000000000,
    .tie (site 47,site 37) (site 47,site 36) 681804450000000000000000,
    .tie (site 47,site 20) (site 47,site 36) 655442180000000000000000,
    .tie (site 48,site 20) (site 48,site 37) 48241020000000000000000,
    .tie (site 48,site 21) (site 48,site 37) 40886540000000000000000,
    .tie (site 49,site 21) (site 49,site 37) 161882250000000000000000,
    .tie (site 49,site 22) (site 49,site 37) 241280290000000000000000,
    .tie (site 50,site 38) (site 50,site 37) 401700840000000000000000,
    .tie (site 50,site 22) (site 50,site 37) 558257070000000000000000,
    .tie (site 51,site 22) (site 51,site 38) 24039170000000000000000,
    .tie (site 51,site 23) (site 51,site 38) 20220770000000000000000,
    .tie (site 52,site 39) (site 52,site 38) 706137010000000000000000,
    .tie (site 52,site 23) (site 52,site 38) 648398880000000000000000,
    .tie (site 53,site 23) (site 53,site 39) 468146620000000000000000,
    .tie (site 53,site 24) (site 53,site 39) 307645930000000000000000,
    .tie (site 54,site 24) (site 54,site 39) 88271770000000000000000,
    .tie (site 54,site 25) (site 54,site 39) 113884200000000000000000,
    .tie (site 55,site 25) (site 55,site 39) 130019410000000000000000,
    .tie (site 55,site 26) (site 55,site 39) 104394350000000000000000,
    .tie (site 56,site 26) (site 56,site 39) 257942840000000000000000,
    .tie (site 56,site 27) (site 56,site 39) 349361980000000000000000,
    .tie (site 57,site 40) (site 57,site 39) 513840160000000000000000,
    .tie (site 57,site 27) (site 57,site 39) 710178120000000000000000,
    .tie (site 58,site 27) (site 58,site 40) 14962060000000000000000,
    .tie (site 58,site 28) (site 58,site 40) 15271450000000000000000,
    .tie (site 59,site 41) (site 59,site 40) 807730180000000000000000,
    .tie (site 59,site 28) (site 59,site 40) 691616080000000000000000,
    .tie (site 60,site 28) (site 60,site 41) 248425620000000000000000,
    .tie (site 60,site 29) (site 60,site 41) 157316640000000000000000,
    .tie (site 61,site 29) (site 61,site 41) 24763160000000000000000,
    .tie (site 61,site 30) (site 61,site 41) 24101560000000000000000,
    .tie (site 62,site 34) (site 62,site 41) 1164511320000000000000000,
    .tie (site 62,site 30) (site 62,site 41) 928961830000000000000000,
    .tie (site 63,site 30) (site 63,site 34) 99950420000000000000000,
    .tie (site 63,site 31) (site 63,site 34) 117141120000000000000000,
    .tie (site 64,site 31) (site 64,site 34) 203901200000000000000000,
    .tie (site 64,site 32) (site 64,site 34) 217371490000000000000000,
    .tie (site 65,site 32) (site 65,site 34) 106626770000000000000000,
    .tie (site 65,site 33) (site 65,site 34) 81675140000000000000000,
    .tie (site 66,site 33) (site 66,site 34) 327376640000000000000000,
    .tie (site 66,site 17) (site 66,site 34) 496289810000000000000000,
    .radial 17 1244192832614189568123 2102830000000000000000,
    .radial 18 996422831907752041767 1684070000000000000000,
    .radial 19 643725111444700629357 1087970000000000000000,
    .radial 20 1037627108460422567451 1753710000000000000000,
    .radial 21 643654110393777015585 1087850000000000000000,
    .radial 22 986754855473653299813 1667730000000000000000,
    .radial 23 1143761846082737887629 1933090000000000000000,
    .radial 24 796211701811648473689 1345690000000000000000,
    .radial 25 678148787634166039815 1146150000000000000000,
    .radial 26 771343583725652750046 1303660000000000000000,
    .radial 27 1172316102062517892935 1981350000000000000000,
    .radial 28 1225986979806526270086 2072060000000000000000,
    .radial 29 675563166029697771618 1141780000000000000000,
    .radial 30 1450007128979014989708 2450680000000000000000,
    .radial 31 756853452582991906077 1279170000000000000000,
    .radial 32 747386645793176736477 1263170000000000000000,
    .radial 33 845930187720909017532 1429720000000000000000,
    .radial 34 88084410854426395623 930870000000000000000,
    .radial 35 122310598620758995553 1292570000000000000000,
    .radial 36 101292293874677167805 1070450000000000000000,
    .radial 37 100452962148143105982 1061580000000000000000,
    .radial 38 116228992074609711070 1228300000000000000000,
    .radial 39 80460402150159274870 850300000000000000000,
    .radial 40 120481479987849929596 1273240000000000000000,
    .radial 41 106479685672715191383 1125270000000000000000,
    .shell 105619777500000000000000,
    .sector 0 5533475000000000000000,
    .sector 1 7116147500000000000000,
    .sector 2 7086272500000000000000,
    .sector 3 6005240000000000000000,
    .sector 4 1960587500000000000000,
    .sector 5 4265707500000000000000,
    .sector 6 4716170000000000000000,
    .sector 7 1848367500000000000000,
    .lower 250000000000000000000000]⟩,
  ⟨23,{ word := [1, 2, 2, 3, 2, 1, 2, 4], selected := [0, 1, 2, 3, 4, 5, 6, 7], faceNodes := some [[34, 35, 17], [35, 17, 18], [35, 36, 18], [36, 18, 19], [36, 19, 20], [36, 37, 20], [37, 20, 21], [37, 21, 22], [37, 38, 22], [38, 22, 23], [38, 23, 24], [38, 24, 25], [38, 39, 25], [39, 25, 26], [39, 26, 27], [39, 40, 27], [40, 27, 28], [40, 41, 28], [41, 28, 29], [41, 29, 30], [41, 34, 30], [34, 30, 31], [34, 31, 32], [34, 32, 33], [34, 33, 17]], sectors := [0, 1, 2, 3, 4, 5, 6, 7] },[
    .anchor 0 (-141211600000000000000000),
    .anchor 1 79551740000000000000000,
    .anchor 2 6817680000000000000000,
    .anchor 3 51194880000000000000000,
    .anchor 4 (-2438100000000000000000),
    .anchor 5 (-19159670000000000000000),
    .anchor 6 99690120000000000000000,
    .anchor 7 (-53530000000000000000),
    .anchor 8 (-5355190000000000000000),
    .anchor 9 83245140000000000000000,
    .anchor 10 (-122944540000000000000000),
    .anchor 11 89214110000000000000000,
    .anchor 12 19223720000000000000000,
    .anchor 13 (-4336610000000000000000),
    .anchor 14 65433610000000000000000,
    .anchor 15 49215560000000000000000,
    .anchor 16 42173770000000000000000,
    .tie (site 0,site 18) (site 0,site 17) 988770480000000000000000,
    .tie (site 1,site 19) (site 1,site 18) 418242930000000000000000,
    .tie (site 2,site 20) (site 2,site 19) 804596770000000000000000,
    .tie (site 3,site 21) (site 3,site 20) 384206830000000000000000,
    .tie (site 4,site 22) (site 4,site 21) 804605120000000000000000,
    .tie (site 5,site 23) (site 5,site 22) 408375230000000000000000,
    .tie (site 6,site 24) (site 6,site 23) 359958850000000000000000,
    .tie (site 7,site 25) (site 7,site 24) 689042330000000000000000,
    .tie (site 8,site 26) (site 8,site 25) 496557040000000000000000,
    .tie (site 9,site 27) (site 9,site 26) 530283570000000000000000,
    .tie (site 10,site 28) (site 10,site 27) 1026298800000000000000000,
    .tie (site 11,site 29) (site 11,site 28) 370772490000000000000000,
    .tie (site 12,site 30) (site 12,site 29) 742251260000000000000000,
    .tie (site 13,site 31) (site 13,site 30) 442504980000000000000000,
    .tie (site 14,site 32) (site 14,site 31) 407145040000000000000000,
    .tie (site 15,site 33) (site 15,site 32) 490222070000000000000000,
    .tie (site 16,site 17) (site 16,site 33) 509287510000000000000000,
    .tie (site 42,site 35) (site 42,site 34) 422597650000000000000000,
    .tie (site 42,site 17) (site 42,site 34) 672399510000000000000000,
    .tie (site 43,site 17) (site 43,site 35) 5786980000000000000000,
    .tie (site 43,site 18) (site 43,site 35) 6635120000000000000000,
    .tie (site 44,site 36) (site 44,site 35) 630398930000000000000000,
    .tie (site 44,site 18) (site 44,site 35) 620725050000000000000000,
    .tie (site 45,site 18) (site 45,site 36) 298629940000000000000000,
    .tie (site 45,site 19) (site 45,site 36) 200823070000000000000000,
    .tie (site 46,site 19) (site 46,site 36) 9333760000000000000000,
    .tie (site 46,site 20) (site 46,site 36) 9464950000000000000000,
    .tie (site 47,site 37) (site 47,site 36) 967596630000000000000000,
    .tie (site 47,site 20) (site 47,site 36) 845096300000000000000000,
    .tie (site 48,site 20) (site 48,site 37) 119862110000000000000000,
    .tie (site 48,site 21) (site 48,site 37) 117959950000000000000000,
    .tie (site 49,site 21) (site 49,site 37) 18984410000000000000000,
    .tie (site 49,site 22) (site 49,site 37) 15531540000000000000000,
    .tie (site 50,site 38) (site 50,site 37) 1217940300000000000000000,
    .tie (site 50,site 22) (site 50,site 37) 1130981650000000000000000,
    .tie (site 51,site 22) (site 51,site 38) 44213930000000000000000,
    .tie (site 51,site 23) (site 51,site 38) 49960470000000000000000,
    .tie (site 52,site 23) (site 52,site 38) 197622720000000000000000,
    .tie (site 52,site 24) (site 52,site 38) 190446180000000000000000,
    .tie (site 53,site 24) (site 53,site 38) 87678430000000000000000,
    .tie (site 53,site 25) (site 53,site 38) 89962140000000000000000,
    .tie (site 54,site 39) (site 54,site 38) 861939800000000000000000,
    .tie (site 54,site 25) (site 54,site 38) 996777360000000000000000,
    .tie (site 55,site 25) (site 55,site 39) 7253440000000000000000,
    .tie (site 55,site 26) (site 55,site 39) 7603150000000000000000,
    .tie (site 56,site 26) (site 56,site 39) 202956980000000000000000,
    .tie (site 56,site 27) (site 56,site 39) 326073160000000000000000,
    .tie (site 57,site 40) (site 57,site 39) 404374270000000000000000,
    .tie (site 57,site 27) (site 57,site 39) 636498740000000000000000,
    .tie (site 58,site 27) (site 58,site 40) 6996710000000000000000,
    .tie (site 58,site 28) (site 58,site 40) 6742960000000000000000,
    .tie (site 59,site 41) (site 59,site 40) 663655190000000000000000,
    .tie (site 59,site 28) (site 59,site 40) 649766000000000000000000,
    .tie (site 60,site 28) (site 60,site 41) 315214580000000000000000,
    .tie (site 60,site 29) (site 60,site 41) 188572130000000000000000,
    .tie (site 61,site 29) (site 61,site 41) 7957150000000000000000,
    .tie (site 61,site 30) (site 61,site 41) 7914420000000000000000,
    .tie (site 62,site 34) (site 62,site 41) 1096885620000000000000000,
    .tie (site 62,site 30) (site 62,site 41) 917230990000000000000000,
    .tie (site 63,site 30) (site 63,site 34) 85626800000000000000000,
    .tie (site 63,site 31) (site 63,site 34) 96035340000000000000000,
    .tie (site 64,site 31) (site 64,site 34) 231463490000000000000000,
    .tie (site 64,site 32) (site 64,site 34) 247845300000000000000000,
    .tie (site 65,site 32) (site 65,site 34) 68667360000000000000000,
    .tie (site 65,site 33) (site 65,site 34) 53813350000000000000000,
    .tie (site 66,site 33) (site 66,site 34) 327375430000000000000000,
    .tie (site 66,site 17) (site 66,site 34) 459587960000000000000000,
    .radial 17 394659341558907151662 667020000000000000000,
    .radial 18 365483826383545525851 617710000000000000000,
    .radial 19 213198405660881253873 360330000000000000000,
    .radial 20 475150866289310631186 803060000000000000000,
    .radial 21 203607347031949760172 344120000000000000000,
    .radial 22 568665167109953603391 961110000000000000000,
    .radial 23 234688057073761688865 396650000000000000000,
    .radial 24 243669690015598831023 411830000000000000000,
    .radial 25 501190501715545982067 847070000000000000000,
    .radial 26 216085781731774880601 365210000000000000000,
    .radial 27 372832435154139551253 630130000000000000000,
    .radial 28 372583931475906903051 629710000000000000000,
    .radial 29 214571092645404453465 362650000000000000000,
    .radial 30 435141774093854270664 735440000000000000000,
    .radial 31 239936218087865473512 405520000000000000000,
    .radial 32 234972061277456143953 397130000000000000000,
    .radial 33 261591538619567673972 442120000000000000000,
    .radial 34 28031030141058075967 296230000000000000000,
    .radial 35 43087903233064831015 455350000000000000000,
    .radial 36 37103761363164710419 392110000000000000000,
    .radial 37 39960517262157193670 422300000000000000000,
    .radial 38 35517831291382199015 375350000000000000000,
    .radial 39 35426990428082007431 374390000000000000000,
    .radial 40 45791365175238240968 483920000000000000000,
    .radial 41 33130419852774038948 350120000000000000000,
    .shell 113431107500000000000000,
    .sector 0 1757882500000000000000,
    .sector 1 2075807500000000000000,
    .sector 2 3138427500000000000000,
    .sector 3 1311427500000000000000,
    .sector 4 1612630000000000000000,
    .sector 5 1985567500000000000000,
    .sector 6 1564667500000000000000,
    .sector 7 653987500000000000000,
    .lower 250000000000000000000000]⟩,
  ⟨26,{ word := [0, 2, 1, 4, 3, 1, 2, 2, 2], selected := [0, 1, 2, 3, 4, 5, 6, 7, 8], faceNodes := some [[34, 35, 17], [35, 36, 17], [36, 17, 18], [36, 18, 19], [36, 37, 19], [37, 19, 20], [37, 38, 20], [38, 20, 21], [38, 21, 22], [38, 22, 23], [38, 23, 24], [38, 39, 24], [39, 24, 25], [39, 25, 26], [39, 26, 27], [39, 40, 27], [40, 27, 28], [40, 41, 28], [41, 28, 29], [41, 29, 30], [41, 42, 30], [42, 30, 31], [42, 31, 32], [42, 34, 32], [34, 32, 33], [34, 33, 17]], sectors := [1, 2, 3, 4, 5, 6, 7, 8] },[
    .anchor 0 (-10548270000000000000000),
    .anchor 1 52822610000000000000000,
    .anchor 2 (-79583440000000000000000),
    .anchor 3 38038370000000000000000,
    .anchor 4 44221590000000000000000,
    .anchor 5 59199180000000000000000,
    .anchor 6 (-43356430000000000000000),
    .anchor 7 (-3598980000000000000000),
    .anchor 8 101431810000000000000000,
    .anchor 9 46521250000000000000000,
    .anchor 10 (-133994110000000000000000),
    .anchor 11 49104490000000000000000,
    .anchor 12 25256750000000000000000,
    .anchor 13 15631540000000000000000,
    .anchor 14 47323720000000000000000,
    .anchor 15 13915540000000000000000,
    .anchor 16 6389100000000000000000,
    .tie (site 0,site 18) (site 0,site 17) 610176320000000000000000,
    .tie (site 1,site 19) (site 1,site 18) 743742430000000000000000,
    .tie (site 2,site 20) (site 2,site 19) 987854350000000000000000,
    .tie (site 3,site 21) (site 3,site 20) 345843910000000000000000,
    .tie (site 4,site 22) (site 4,site 21) 432122390000000000000000,
    .tie (site 5,site 23) (site 5,site 22) 383671410000000000000000,
    .tie (site 6,site 24) (site 6,site 23) 779515140000000000000000,
    .tie (site 7,site 25) (site 7,site 24) 321169320000000000000000,
    .tie (site 8,site 26) (site 8,site 25) 367661320000000000000000,
    .tie (site 9,site 27) (site 9,site 26) 488454390000000000000000,
    .tie (site 10,site 28) (site 10,site 27) 899750080000000000000000,
    .tie (site 11,site 29) (site 11,site 28) 514850270000000000000000,
    .tie (site 12,site 30) (site 12,site 29) 748378070000000000000000,
    .tie (site 13,site 31) (site 13,site 30) 587604250000000000000000,
    .tie (site 14,site 32) (site 14,site 31) 662616120000000000000000,
    .tie (site 15,site 33) (site 15,site 32) 678924890000000000000000,
    .tie (site 16,site 17) (site 16,site 33) 832095300000000000000000,
    .tie (site 43,site 35) (site 43,site 34) 193838150000000000000000,
    .tie (site 43,site 17) (site 43,site 34) 302560500000000000000000,
    .tie (site 44,site 36) (site 44,site 35) 197306840000000000000000,
    .tie (site 44,site 17) (site 44,site 35) 322472460000000000000000,
    .tie (site 45,site 17) (site 45,site 36) 278277710000000000000000,
    .tie (site 45,site 18) (site 45,site 36) 172248400000000000000000,
    .tie (site 46,site 18) (site 46,site 36) 77034440000000000000000,
    .tie (site 46,site 19) (site 46,site 36) 93434670000000000000000,
    .tie (site 47,site 37) (site 47,site 36) 404586110000000000000000,
    .tie (site 47,site 19) (site 47,site 36) 479482060000000000000000,
    .tie (site 48,site 19) (site 48,site 37) 68234010000000000000000,
    .tie (site 48,site 20) (site 48,site 37) 42142930000000000000000,
    .tie (site 49,site 38) (site 49,site 37) 681680720000000000000000,
    .tie (site 49,site 20) (site 49,site 37) 666090430000000000000000,
    .tie (site 50,site 20) (site 50,site 38) 422103470000000000000000,
    .tie (site 50,site 21) (site 50,site 38) 300863710000000000000000,
    .tie (site 51,site 21) (site 51,site 38) 89659090000000000000000,
    .tie (site 51,site 22) (site 51,site 38) 117576970000000000000000,
    .tie (site 52,site 22) (site 52,site 38) 240407410000000000000000,
    .tie (site 52,site 23) (site 52,site 38) 229440890000000000000000,
    .tie (site 53,site 23) (site 53,site 38) 80979250000000000000000,
    .tie (site 53,site 24) (site 53,site 38) 54768900000000000000000,
    .tie (site 54,site 39) (site 54,site 38) 1123804230000000000000000,
    .tie (site 54,site 24) (site 54,site 38) 1125296920000000000000000,
    .tie (site 55,site 24) (site 55,site 39) 65154590000000000000000,
    .tie (site 55,site 25) (site 55,site 39) 82946450000000000000000,
    .tie (site 56,site 25) (site 56,site 39) 102856130000000000000000,
    .tie (site 56,site 26) (site 56,site 39) 84568840000000000000000,
    .tie (site 57,site 26) (site 57,site 39) 221412930000000000000000,
    .tie (site 57,site 27) (site 57,site 39) 352097350000000000000000,
    .tie (site 58,site 40) (site 58,site 39) 458479040000000000000000,
    .tie (site 58,site 27) (site 58,site 39) 807857310000000000000000,
    .tie (site 59,site 27) (site 59,site 40) 21724960000000000000000,
    .tie (site 59,site 28) (site 59,site 40) 32079960000000000000000,
    .tie (site 60,site 41) (site 60,site 40) 530745270000000000000000,
    .tie (site 60,site 28) (site 60,site 40) 625842750000000000000000,
    .tie (site 61,site 28) (site 61,site 41) 207604990000000000000000,
    .tie (site 61,site 29) (site 61,site 41) 161997540000000000000000,
    .tie (site 62,site 29) (site 62,site 41) 77028140000000000000000,
    .tie (site 62,site 30) (site 62,site 41) 91930640000000000000000,
    .tie (site 63,site 42) (site 63,site 41) 583204410000000000000000,
    .tie (site 63,site 30) (site 63,site 41) 693809730000000000000000,
    .tie (site 64,site 30) (site 64,site 42) 77574590000000000000000,
    .tie (site 64,site 31) (site 64,site 42) 67743920000000000000000,
    .tie (site 65,site 31) (site 65,site 42) 187770820000000000000000,
    .tie (site 65,site 32) (site 65,site 42) 245009770000000000000000,
    .tie (site 66,site 34) (site 66,site 42) 377716480000000000000000,
    .tie (site 66,site 32) (site 66,site 42) 510775700000000000000000,
    .tie (site 67,site 32) (site 67,site 34) 55417550000000000000000,
    .tie (site 67,site 33) (site 67,site 34) 49818330000000000000000,
    .tie (site 68,site 33) (site 68,site 34) 215881940000000000000000,
    .tie (site 68,site 17) (site 68,site 34) 327574130000000000000000,
    .radial 17 1235199366163865157003 2087630000000000000000,
    .radial 18 655771623084740432673 1108330000000000000000,
    .radial 19 900849500610324270174 1522540000000000000000,
    .radial 20 1357439508837353534463 2294230000000000000000,
    .radial 21 867970097278447459257 1466970000000000000000,
    .radial 22 793667497486885646859 1341390000000000000000,
    .radial 23 773225111575128515004 1306840000000000000000,
    .radial 24 1722106823135277501936 2910560000000000000000,
    .radial 25 712205625060526112451 1203710000000000000000,
    .radial 26 853320213771208484301 1442210000000000000000,
    .radial 27 1481218007614186876983 2503430000000000000000,
    .radial 28 1092374835476772420144 1846240000000000000000,
    .radial 29 677847033167740681284 1145640000000000000000,
    .radial 30 1101421552715289541593 1861530000000000000000,
    .radial 31 680018481975154535811 1149310000000000000000,
    .radial 32 998280692740253268801 1687210000000000000000,
    .radial 33 664309499458304988756 1122760000000000000000,
    .radial 34 106283810061224153280 1123200000000000000000,
    .radial 35 198742776238950399870 2100300000000000000000,
    .radial 36 105432176967784857180 1114200000000000000000,
    .radial 37 143591963366814294763 1517470000000000000000,
    .radial 38 94873819127123006198 1002620000000000000000,
    .radial 39 105324303442615879674 1113060000000000000000,
    .radial 40 149311152718755523239 1577910000000000000000,
    .radial 41 110256205312622114422 1165180000000000000000,
    .radial 42 108058045672556020155 1141950000000000000000,
    .shell 171445565000000000000000,
    .sector 1 8588190000000000000000,
    .sector 2 9186295000000000000000,
    .sector 3 1607922500000000000000,
    .sector 4 2815225000000000000000,
    .sector 5 6358555000000000000000,
    .sector 6 10430847500000000000000,
    .sector 7 10582957500000000000000,
    .sector 8 8291090000000000000000,
    .lower 250000000000000000000000]⟩,
  ⟨27,{ word := [0, 3, 1, 1, 1, 4, 2, 1, 4], selected := [0, 1, 2, 3, 4, 5, 6, 7, 8], faceNodes := some [[34, 35, 17], [35, 36, 17], [36, 37, 20], [37, 20, 21], [37, 38, 21], [38, 21, 22], [38, 39, 22], [39, 22, 23], [39, 40, 23], [40, 41, 27], [41, 42, 29], [42, 29, 30], [42, 34, 30]], sectors := [1, 2, 3, 4, 5, 6, 7, 8] },[
    .anchor 0 (-40214740000000000000000),
    .anchor 1 125743270000000000000000,
    .anchor 2 63740030000000000000000,
    .anchor 3 (-35833520000000000000000),
    .anchor 4 38902050000000000000000,
    .anchor 5 (-45204990000000000000000),
    .anchor 6 23833790000000000000000,
    .anchor 7 64442460000000000000000,
    .anchor 8 65762460000000000000000,
    .anchor 9 (-12899820000000000000000),
    .anchor 10 30728090000000000000000,
    .anchor 11 77156360000000000000000,
    .anchor 12 (-98129860000000000000000),
    .anchor 13 25149080000000000000000,
    .anchor 14 72644460000000000000000,
    .anchor 15 74726440000000000000000,
    .anchor 16 (-52961470000000000000000),
    .tie (site 0,site 18) (site 0,site 17) 447985230000000000000000,
    .tie (site 1,site 19) (site 1,site 18) 438555280000000000000000,
    .tie (site 2,site 20) (site 2,site 19) 622874590000000000000000,
    .tie (site 3,site 21) (site 3,site 20) 828370010000000000000000,
    .tie (site 4,site 22) (site 4,site 21) 771737440000000000000000,
    .tie (site 5,site 23) (site 5,site 22) 1000096210000000000000000,
    .tie (site 6,site 24) (site 6,site 23) 463760980000000000000000,
    .tie (site 7,site 25) (site 7,site 24) 452323530000000000000000,
    .tie (site 8,site 26) (site 8,site 25) 459692140000000000000000,
    .tie (site 9,site 27) (site 9,site 26) 751892590000000000000000,
    .tie (site 10,site 28) (site 10,site 27) 431371900000000000000000,
    .tie (site 11,site 29) (site 11,site 28) 607476700000000000000000,
    .tie (site 12,site 30) (site 12,site 29) 934734220000000000000000,
    .tie (site 13,site 31) (site 13,site 30) 459010590000000000000000,
    .tie (site 14,site 32) (site 14,site 31) 448679120000000000000000,
    .tie (site 15,site 33) (site 15,site 32) 453821320000000000000000,
    .tie (site 16,site 17) (site 16,site 33) 857233240000000000000000,
    .tie (site 43,site 35) (site 43,site 34) 231519690000000000000000,
    .tie (site 43,site 17) (site 43,site 34) 936918410000000000000000,
    .tie (site 44,site 36) (site 44,site 35) 802344280000000000000000,
    .tie (site 44,site 17) (site 44,site 35) 831627190000000000000000,
    .tie (site 45,site 37) (site 45,site 36) 174209490000000000000000,
    .tie (site 45,site 20) (site 45,site 36) 806865350000000000000000,
    .tie (site 46,site 20) (site 46,site 37) 123727160000000000000000,
    .tie (site 46,site 21) (site 46,site 37) 238660520000000000000000,
    .tie (site 47,site 38) (site 47,site 37) 35353370000000000000000,
    .tie (site 47,site 21) (site 47,site 37) 76448120000000000000000,
    .tie (site 48,site 21) (site 48,site 38) 255229400000000000000000,
    .tie (site 48,site 22) (site 48,site 38) 246868260000000000000000,
    .tie (site 49,site 39) (site 49,site 38) 70129650000000000000000,
    .tie (site 49,site 22) (site 49,site 38) 80506300000000000000000,
    .tie (site 50,site 22) (site 50,site 39) 238713370000000000000000,
    .tie (site 50,site 23) (site 50,site 39) 122460680000000000000000,
    .tie (site 51,site 40) (site 51,site 39) 914094020000000000000000,
    .tie (site 51,site 23) (site 51,site 39) 922177150000000000000000,
    .tie (site 52,site 41) (site 52,site 40) 857836600000000000000000,
    .tie (site 52,site 27) (site 52,site 40) 951698310000000000000000,
    .tie (site 53,site 42) (site 53,site 41) 514576570000000000000000,
    .tie (site 53,site 29) (site 53,site 41) 815435390000000000000000,
    .tie (site 54,site 29) (site 54,site 42) 6091830000000000000000,
    .tie (site 54,site 30) (site 54,site 42) 6173580000000000000000,
    .tie (site 55,site 34) (site 55,site 42) 924055170000000000000000,
    .tie (site 55,site 30) (site 55,site 42) 897027770000000000000000,
    .radial 17 655416617830122363813 1107730000000000000000,
    .radial 18 198489354611205934107 335470000000000000000,
    .radial 19 200435966757361678356 338760000000000000000,
    .radial 20 333953443019217376602 564420000000000000000,
    .radial 21 248213757274710112431 419510000000000000000,
    .radial 22 246403230476157961245 416450000000000000000,
    .radial 23 342615571231898256786 579060000000000000000,
    .radial 24 233510622979278427146 394660000000000000000,
    .radial 25 239421460468669273665 404650000000000000000,
    .radial 26 231836181528329869023 391830000000000000000,
    .radial 27 430272285351343092801 727210000000000000000,
    .radial 28 190874491899648357060 322600000000000000000,
    .radial 29 372193425695827027305 629050000000000000000,
    .radial 30 357951798231398831538 604980000000000000000,
    .radial 31 232410106689962413680 392800000000000000000,
    .radial 32 238717366713676770426 403460000000000000000,
    .radial 33 230753415501744759000 390000000000000000000,
    .radial 34 27654419061959365025 292250000000000000000,
    .radial 35 45013540283230350530 475700000000000000000,
    .radial 36 28929029925140178188 305720000000000000000,
    .radial 37 43438965319360363074 459060000000000000000,
    .radial 38 40624791075039844628 429320000000000000000,
    .radial 39 35064573233873951424 370560000000000000000,
    .radial 40 27248473954086633884 287960000000000000000,
    .radial 41 34777856759082721737 367530000000000000000,
    .radial 42 39018989564410416315 412350000000000000000,
    .shell 131046625000000000000000,
    .sector 1 43292915000000000000000,
    .sector 2 4546205000000000000000,
    .sector 3 24751865000000000000000,
    .sector 4 3504265000000000000000,
    .sector 5 104021100000000000000000,
    .sector 6 31963317500000000000000,
    .sector 7 1724557500000000000000,
    .sector 8 96306835000000000000000,
    .lower 250000000000000000000000]⟩,
  ⟨28,{ word := [1, 1, 1, 2, 2, 2, 4, 2, 2], selected := [0, 1, 2, 3, 4, 5, 6, 7, 8], faceNodes := some [[34, 35, 17], [35, 17, 18], [35, 36, 18], [36, 18, 19], [36, 37, 19], [37, 19, 20], [37, 38, 20], [38, 20, 21], [38, 21, 22], [38, 39, 22], [39, 22, 23], [39, 23, 24], [39, 40, 24], [40, 24, 25], [40, 25, 26], [40, 41, 26], [41, 26, 27], [41, 27, 28], [41, 28, 29], [41, 29, 30], [41, 42, 30], [42, 30, 31], [42, 31, 32], [42, 34, 32], [34, 32, 33], [34, 33, 17]], sectors := [0, 1, 2, 3, 4, 5, 6, 7, 8] },[
    .anchor 0 (-61105910000000000000000),
    .anchor 1 22098120000000000000000,
    .anchor 2 (-29832310000000000000000),
    .anchor 3 55757750000000000000000,
    .anchor 4 (-24851610000000000000000),
    .anchor 5 41708080000000000000000,
    .anchor 6 (-36468580000000000000000),
    .anchor 7 42023530000000000000000,
    .anchor 8 7423750000000000000000,
    .anchor 9 (-51866200000000000000000),
    .anchor 10 39201950000000000000000,
    .anchor 11 36676340000000000000000,
    .anchor 12 (-48903390000000000000000),
    .anchor 13 (-2091740000000000000000),
    .anchor 14 58940100000000000000000,
    .anchor 15 (-29345950000000000000000),
    .anchor 16 62282560000000000000000,
    .tie (site 0,site 18) (site 0,site 17) 777987210000000000000000,
    .tie (site 1,site 19) (site 1,site 18) 718145290000000000000000,
    .tie (site 2,site 20) (site 2,site 19) 863205240000000000000000,
    .tie (site 3,site 21) (site 3,site 20) 463259150000000000000000,
    .tie (site 4,site 22) (site 4,site 21) 886816910000000000000000,
    .tie (site 5,site 23) (site 5,site 22) 404589930000000000000000,
    .tie (site 6,site 24) (site 6,site 23) 881248260000000000000000,
    .tie (site 7,site 25) (site 7,site 24) 311562130000000000000000,
    .tie (site 8,site 26) (site 8,site 25) 701960390000000000000000,
    .tie (site 9,site 27) (site 9,site 26) 410500070000000000000000,
    .tie (site 10,site 28) (site 10,site 27) 447373600000000000000000,
    .tie (site 11,site 29) (site 11,site 28) 377084700000000000000000,
    .tie (site 12,site 30) (site 12,site 29) 770000420000000000000000,
    .tie (site 13,site 31) (site 13,site 30) 382288990000000000000000,
    .tie (site 14,site 32) (site 14,site 31) 544812130000000000000000,
    .tie (site 15,site 33) (site 15,site 32) 556137200000000000000000,
    .tie (site 16,site 17) (site 16,site 33) 556321930000000000000000,
    .tie (site 43,site 35) (site 43,site 34) 242300620000000000000000,
    .tie (site 43,site 17) (site 43,site 34) 415988580000000000000000,
    .tie (site 44,site 17) (site 44,site 35) 174691460000000000000000,
    .tie (site 44,site 18) (site 44,site 35) 247249450000000000000000,
    .tie (site 45,site 36) (site 45,site 35) 103607750000000000000000,
    .tie (site 45,site 18) (site 45,site 35) 166317980000000000000000,
    .tie (site 46,site 18) (site 46,site 36) 285746720000000000000000,
    .tie (site 46,site 19) (site 46,site 36) 287816130000000000000000,
    .tie (site 47,site 37) (site 47,site 36) 105449300000000000000000,
    .tie (site 47,site 19) (site 47,site 36) 128314770000000000000000,
    .tie (site 48,site 19) (site 48,site 37) 284811150000000000000000,
    .tie (site 48,site 20) (site 48,site 37) 223928140000000000000000,
    .tie (site 49,site 38) (site 49,site 37) 289601370000000000000000,
    .tie (site 49,site 20) (site 49,site 37) 326957260000000000000000,
    .tie (site 50,site 20) (site 50,site 38) 443975440000000000000000,
    .tie (site 50,site 21) (site 50,site 38) 300987580000000000000000,
    .tie (site 51,site 21) (site 51,site 38) 12112520000000000000000,
    .tie (site 51,site 22) (site 51,site 38) 12857060000000000000000,
    .tie (site 52,site 39) (site 52,site 38) 727112910000000000000000,
    .tie (site 52,site 22) (site 52,site 38) 765837980000000000000000,
    .tie (site 53,site 22) (site 53,site 39) 250401520000000000000000,
    .tie (site 53,site 23) (site 53,site 39) 226317730000000000000000,
    .tie (site 54,site 23) (site 54,site 39) 15851610000000000000000,
    .tie (site 54,site 24) (site 54,site 39) 12823180000000000000000,
    .tie (site 55,site 40) (site 55,site 39) 1027248660000000000000000,
    .tie (site 55,site 24) (site 55,site 39) 1001143600000000000000000,
    .tie (site 56,site 24) (site 56,site 40) 129716690000000000000000,
    .tie (site 56,site 25) (site 56,site 40) 132946830000000000000000,
    .tie (site 57,site 25) (site 57,site 40) 22913820000000000000000,
    .tie (site 57,site 26) (site 57,site 40) 17592800000000000000000,
    .tie (site 58,site 41) (site 58,site 40) 1195465850000000000000000,
    .tie (site 58,site 26) (site 58,site 40) 1133400030000000000000000,
    .tie (site 59,site 26) (site 59,site 41) 32420880000000000000000,
    .tie (site 59,site 27) (site 59,site 41) 50574590000000000000000,
    .tie (site 60,site 27) (site 60,site 41) 267994490000000000000000,
    .tie (site 60,site 28) (site 60,site 41) 239480570000000000000000,
    .tie (site 61,site 28) (site 61,site 41) 237006430000000000000000,
    .tie (site 61,site 29) (site 61,site 41) 265347220000000000000000,
    .tie (site 62,site 29) (site 62,site 41) 69559860000000000000000,
    .tie (site 62,site 30) (site 62,site 41) 47824210000000000000000,
    .tie (site 63,site 42) (site 63,site 41) 1028054980000000000000000,
    .tie (site 63,site 30) (site 63,site 41) 1133166010000000000000000,
    .tie (site 64,site 30) (site 64,site 42) 13475630000000000000000,
    .tie (site 64,site 31) (site 64,site 42) 16455840000000000000000,
    .tie (site 65,site 31) (site 65,site 42) 168254130000000000000000,
    .tie (site 65,site 32) (site 65,site 42) 186211810000000000000000,
    .tie (site 66,site 34) (site 66,site 42) 708588820000000000000000,
    .tie (site 66,site 32) (site 66,site 42) 849021460000000000000000,
    .tie (site 67,site 32) (site 67,site 34) 8048480000000000000000,
    .tie (site 67,site 33) (site 67,site 34) 8504610000000000000000,
    .tie (site 68,site 33) (site 68,site 34) 295106620000000000000000,
    .tie (site 68,site 17) (site 68,site 34) 473309570000000000000000,
    .radial 17 406415932241008865409 686890000000000000000,
    .radial 18 284016037202942356962 480020000000000000000,
    .radial 19 281241079462677785373 475330000000000000000,
    .radial 20 362401197422611961250 612500000000000000000,
    .radial 21 230528578840486648722 389620000000000000000,
    .radial 22 454933317038811609609 768890000000000000000,
    .radial 23 231161671544555538189 390690000000000000000,
    .radial 24 672439119789058765650 1136500000000000000000,
    .radial 25 225481587470666436429 381090000000000000000,
    .radial 26 732991182718414044204 1238840000000000000000,
    .radial 27 266963951472787782720 451200000000000000000,
    .radial 28 301642048094729475861 509810000000000000000,
    .radial 29 271531685748873602052 458920000000000000000,
    .radial 30 692283913522208814924 1170040000000000000000,
    .radial 31 232232604062653379250 392500000000000000000,
    .radial 32 564280852215420452970 953700000000000000000,
    .radial 33 241226070512977790370 407700000000000000000,
    .radial 34 42307239564078809590 447100000000000000000,
    .radial 35 46221913016921440663 488470000000000000000,
    .radial 36 35193264456882556168 371920000000000000000,
    .radial 37 39985119995967662224 422560000000000000000,
    .radial 38 38015008773144757246 401740000000000000000,
    .radial 39 47219269995238127429 499010000000000000000,
    .radial 40 52314874670983249094 552860000000000000000,
    .radial 41 39814793377279803004 420760000000000000000,
    .radial 42 49231016613740286883 520270000000000000000,
    .shell 195708242500000000000000,
    .sector 0 4833435000000000000000,
    .sector 1 3399972500000000000000,
    .sector 2 4834370000000000000000,
    .sector 3 2447502500000000000000,
    .sector 4 2396885000000000000000,
    .sector 5 2379185000000000000000,
    .sector 6 481707500000000000000,
    .sector 7 2299127500000000000000,
    .sector 8 1768905000000000000000,
    .lower 250000000000000000000000]⟩
]

def selectors : List (Nat × Bool × List Nat) := [
  (0, false, [0, 2, 1, 2, 2, 3, 3, 0, 4]),
  (1, true, [1, 2, 2, 2, 1, 2, 2, 5]),
  (2, false, [1, 2, 2, 1, 3, 3, 1, 4]),
  (3, true, [1, 2, 2, 1, 4, 1, 2, 4]),
  (4, true, [1, 2, 2, 3, 2, 1, 2, 4]),
  (5, true, [0, 2, 1, 4, 3, 1, 2, 2, 2]),
  (6, false, [0, 3, 1, 1, 1, 4, 2, 1, 4]),
  (7, true, [1, 1, 1, 2, 2, 2, 4, 2, 2])
]

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.SectorData
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedDisk
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedTriangle
open scoped BigOperators

abbrev Tri (α : Type*) := α × α × α

def edges {α : Type*} [DecidableEq α] (t : Tri α) : Finset (α × α) :=
  {(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}

noncomputable def cap (F M : Nat) (p : Price) : ℝ := F*tight + M*(intercept p-tight)

private theorem single {α : Type*} [DecidableEq α] (z : α → Point) (t : Tri α)
    (M : Finset (α × α)) (p : Price) (r : ℝ)
    (h₁ : t.1≠t.2.1) (h₂ : t.2.1≠t.2.2) (h₃ : t.2.2≠t.1)
    (hmark : ¬ ((t.1,t.2.1)∈M ∧ (t.2.1,t.2.2)∈M ∧ (t.2.2,t.1)∈M))
    (hub : ∃ v, sqDist v (z t.1)≤r^2 ∧ sqDist v (z t.2.1)≤r^2 ∧ sqDist v (z t.2.2)≤r^2) :
    (∑ e∈edges t, cross (z e.1) (z e.2)/2) -
      coeff p/4*(∑ e∈(edges t).filter (·∈M),sqDist (z e.1) (z e.2)) ≤
      (tight + (((edges t).filter (·∈M)).card : ℝ)*(intercept p-tight))*r^2 := by
  classical
  let a := (t.1,t.2.1)
  let b := (t.2.1,t.2.2)
  let c := (t.2.2,t.1)
  have hab : a≠b := fun h => h₁ (congrArg Prod.fst h)
  have hbc : b≠c := fun h => h₂ (congrArg Prod.fst h)
  have hac : a≠c := fun h => h₃ (congrArg Prod.fst h).symm
  have sum (f : α × α → ℝ) :
      (∑ e∈(edges t).filter (·∈M),f e) =
      weight (decide (a∈M))*f a + weight (decide (b∈M))*f b + weight (decide (c∈M))*f c := by
    change (∑ e∈({a,b,c} : Finset _).filter (·∈M),f e) = _
    rw [Finset.sum_filter]
    by_cases ha : a∈M <;> by_cases hb : b∈M <;> by_cases hc : c∈M <;>
      simp [ha,hb,hc,hab,hbc,hac,weight,add_assoc]
  have cnt := sum (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at cnt
  have ar : (∑ e∈edges t, cross (z e.1) (z e.2)/2) = orient (z t.1) (z t.2.1) (z t.2.2)/2 := by
    change (∑ e∈({a,b,c} : Finset _),cross (z e.1) (z e.2)/2)=_
    simp [hab,hbc,hac,a,b,c,cross,orient,vsub]
    ring
  obtain ⟨v,hx,hy,hz⟩ := hub
  have hnot : ¬(decide (a∈M)=true ∧ decide (b∈M)=true ∧ decide (c∈M)=true) := by
    simpa only [decide_eq_true_eq,a,b,c] using hmark
  rw [ar,sum,cnt]
  exact triangle p hx hy hz _ _ _ hnot

private theorem marked_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (E : β → Finset (α × α)) (M : Finset (α × α))
    (hu : ∀ f∈F, ∀ g∈F, ∀ e, e∈E f → e∈E g → f=g) (hm : M⊆allEdges F E)
    (v : α×α → ℝ) : (∑ f∈F,∑ e∈(E f).filter (·∈M),v e)=∑ e∈M,v e := by
  classical
  let G (f : β) := (E f).filter (·∈M)
  have dis : (↑F : Set β).PairwiseDisjoint G := by
    intro f hf g hg hne
    apply Finset.disjoint_left.mpr
    intro e a b
    exact hne (hu f hf g hg e (Finset.mem_filter.mp a).1 (Finset.mem_filter.mp b).1)
  have he : F.biUnion G=M := by
    ext e
    constructor
    · intro h
      obtain ⟨_,_,a⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp a).2
    · intro h
      obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp (hm h)
      exact Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_filter.mpr ⟨he,h⟩⟩
  exact (Finset.sum_biUnion dis).symm.trans (congrArg (fun S : Finset (α×α) => ∑ e∈S,v e) he)

theorem polygon {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (T : β → Tri α) (z : α → Point) (M : Finset (α × α)) (p : Price) (r : ℝ)
    (distinct : ∀ f∈F, (T f).1≠(T f).2.1 ∧ (T f).2.1≠(T f).2.2 ∧ (T f).2.2≠(T f).1)
    (unique : ∀ f∈F, ∀ g∈F, ∀ e, e∈edges (T f) → e∈edges (T g) → f=g)
    (marked : M⊆allEdges F (fun f => edges (T f)))
    (not_three : ∀ f∈F, ¬ (((T f).1,(T f).2.1)∈M ∧ ((T f).2.1,(T f).2.2)∈M ∧
      ((T f).2.2,(T f).1)∈M))
    (hub : ∀ f∈F, ∃ v, sqDist v (z (T f).1)≤r^2 ∧ sqDist v (z (T f).2.1)≤r^2 ∧
      sqDist v (z (T f).2.2)≤r^2) :
    (∑ e∈boundaryEdges F (fun f => edges (T f)),cross (z e.1) (z e.2)/2) -
    coeff p/4*(∑ e∈M, sqDist (z e.1) (z e.2)) ≤ cap F.card M.card p*r^2 := by
  classical
  let E (f : β) := edges (T f)
  let v (e : α×α) := cross (z e.1) (z e.2)/2
  let d (e : α×α) := sqDist (z e.1) (z e.2)
  have su := sum_faces_eq_boundary F E v unique (fun e _ => by dsimp [v,cross]; ring)
  have sd := marked_sum F E M unique marked d
  have sn := marked_sum F E M unique marked (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at sn
  have hf (f) (h : f∈F) := single z (T f) M p r (distinct f h).1
    (distinct f h).2.1 (distinct f h).2.2 (not_three f h) (hub f h)
  have hl := Finset.sum_le_sum hf
  change (∑ f∈F, ((∑ e∈E f,v e)-coeff p/4*(∑ e∈(E f).filter (·∈M), d e))) ≤
    ∑ f∈F, (tight+(((E f).filter (·∈M)).card : ℝ)*(intercept p-tight))*r^2 at hl
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,su,sd,←Finset.sum_mul,Finset.sum_add_distrib,
    ←Finset.sum_mul,sn,Finset.sum_const,nsmul_eq_mul] at hl
  exact hl

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedDisk
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17



def systems : Array (Nat × Residual.Area.Hermitian.System 80) := Area.Signed17.Block000.certified.val.toArray

def checkEntry (p : Priced) : Option (Nat × Residual.Area.Hermitian.System 80) → Bool
  | some (k, s) => decide (k = p.key ∧ p.Cheap s)
  | none => false

theorem checkEntry_spec (p : Priced) (x : Option (Nat × Residual.Area.Hermitian.System 80))
    (h : checkEntry p x = true) : ∃ k s, x = some (k, s) ∧ k = p.key ∧ p.Cheap s := by
  cases x with
  | none => cases h
  | some e => exact ⟨e.1, e.2, rfl, of_decide_eq_true h⟩

def accepted (p : Priced) : Bool :=
  checkEntry p systems[p.key]?

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.Geometry.Basic (cross length sqNorm)

open Energy.Graph.IntegerGram Residual.Area.Hermitian

noncomputable section

theorem flatten_value {α : Type} (xs : List α) (f : α → Form 160) (z : Fin 80 → Point) :
    value (xs.flatMap f) (Energy.Graph.Physical.coords z) = (xs.map fun x => value (f x) (Energy.Graph.Physical.coords z)).sum := by
  induction xs with
  | nil => simp [value]
  | cons a t ih => simp only [List.flatMap_cons,value_append,List.map_cons,List.sum_cons,ih]

private theorem coords_castAdd (z : Fin 80 → Point) (i : Fin 80) :
    Energy.Graph.Physical.coords z (Fin.castAdd 80 i) = (z i).1 := Fin.addCases_left i

private theorem coords_natAdd (z : Fin 80 → Point) (i : Fin 80) :
    Energy.Graph.Physical.coords z (Fin.natAdd 80 i) = (z i).2 := Fin.addCases_right i

theorem single (i : Fin 80) (z : Fin 80 → Point) :
    value (unitForm i) (Energy.Graph.Physical.coords z) = sqNorm (z i) := by
  simp only [unitForm,value_append,value_outer,linear,Energy.Graph.Physical.vx,Energy.Graph.Physical.vy,
    coords_castAdd,coords_natAdd,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sqNorm]
  push_cast
  ring

theorem distance (e : Edge) (z : Fin 80 → Point) :
    value (distForm e) (Energy.Graph.Physical.coords z) = sqDist (z e.1) (z e.2) := by
  simp only [distForm,value_append,value_outer,linear,Energy.Graph.Physical.dx,Energy.Graph.Physical.dy,
    coords_castAdd,coords_natAdd,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sqDist]
  push_cast
  ring

private theorem turn (e : Edge) (z : Fin 80 → Point) :
    value (Energy.Graph.Physical.turn e) (Energy.Graph.Physical.coords z) = 2*cross (z e.1) (z e.2) := by
  simp only [Energy.Graph.Physical.turn,value_append,value_outer,value_scale,linear,
    Energy.Graph.Physical.vx,Energy.Graph.Physical.vy,coords_castAdd,coords_natAdd,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cross]
  push_cast
  ring

theorem turns (edges : List Edge) (z : Fin 80 → Point) :
    value (edges.flatMap Energy.Graph.Physical.turn) (Energy.Graph.Physical.coords z) = 2*Energy.Graph.Physical.twiceArea edges z := by
  induction edges with
  | nil => simp [value,Energy.Graph.Physical.twiceArea]
  | cons e t ih => simp only [List.flatMap_cons,value_append,turn,ih,Energy.Graph.Physical.twiceArea,
      List.map_cons,List.sum_cons,mul_add]

private theorem cost_bound {s : Shape} {r : ℝ} {z : Fin 80 → Point} (m : Model s z r)
    (a : Charge) (h : a.ok s = true) :
    value (a.form s) (Energy.Graph.Physical.coords z) ≤ (a.constant : ℝ)+(a.budget s : ℝ)*r^2 := by
  cases a with
  | anchor i w =>
    have hi : i<17 := of_decide_eq_true h
    simp [Charge.form,Charge.constant,Charge.budget,value_scale,single,m.unit i (List.mem_range.mpr hi)]
  | tie x y w =>
    have hx : (x,y) ∈ s.equalities := of_decide_eq_true h
    simp [Charge.form,Charge.constant,Charge.budget,value_scale,value_append,distance,m.tied _ hx]
  | radial i a w =>
    obtain ⟨hlo,hhi,coef⟩ := (of_decide_eq_true h :
      17 ≤ i ∧ i<34+s.word.length ∧ (a : ℚ) ≤ w*(1-(if i<34 then 1 else 3)*DiskCovering.N27.Root.upperRadiusQ)^2)
    have lower := m.radial i hlo hhi
    have scale := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg w : (0:ℝ)≤w)
    have cash : (a : ℝ) ≤ w*(1-(if i<34 then 1 else 3)*DiskCovering.N27.Root.upperRadius)^2 := by
      by_cases h : i<34 <;> simp only [h,ite_true,ite_false,DiskCovering.N27.Root.upperRadius] at coef ⊢ <;>
        exact_mod_cast coef
    simp only [Charge.form,Charge.constant,Charge.budget,value_append,value_scale,single,
      m.unit 0 (by decide),Rat.cast_zero,Int.cast_neg,Int.cast_natCast,zero_mul,
      zero_add,mul_one]
    linarith only [cash,scale]
  | sector j w =>
    have mem : j∈s.sectors := of_decide_eq_true h
    have h := mul_le_mul_of_nonneg_left (m.sector j mem) (Nat.cast_nonneg w : (0:ℝ)≤w)
    simp only [Charge.form,Charge.constant,Charge.budget,value_scale,turns]
    push_cast
    linarith only [h]
  | shell w =>
    have h := mul_le_mul_of_nonneg_left m.shell (Nat.cast_nonneg w : (0:ℝ)≤w)
    simp only [Charge.form,Charge.constant,Charge.budget,value_scale,turns]
    push_cast
    linarith only [h]
  | lower w =>
    have h := mul_le_mul_of_nonneg_left m.lower (Nat.cast_nonneg w : (0:ℝ)≤w)
    simp only [Charge.form,Charge.constant,Charge.budget,value_scale,turns]
    push_cast
    linarith only [h]

private theorem all_costs {p : Shape} {z : Fin 80 → Point} {r : ℝ} (m : Model p z r)
    (xs : List Charge) (h : xs.all (Charge.ok p) = true) :
    value (xs.flatMap (Charge.form p)) (Energy.Graph.Physical.coords z) ≤
      ((xs.map Charge.constant).sum : ℚ) + (((xs.map (Charge.budget p)).sum : ℚ) : ℝ)*r^2 := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have ha := List.all_eq_true.mp h x (by simp)
    have ht := List.all_eq_true.mpr (fun a ha => List.all_eq_true.mp h a (List.mem_cons_of_mem _ ha))
    have next := cost_bound m x ha
    have rest := ih ht
    simp only [List.flatMap_cons,value_append,List.map_cons,List.sum_cons,Rat.cast_add,add_mul]
    linarith only [next,rest]

private theorem weighted_pay (xs : List (Incidence 80)) (p : Priced) (r : ℝ) :
    (xs.map (fun e => (e.weight : ℝ)*(p.pay e.id*r^2))).sum =
    (((xs.map (fun e => (e.weight*p.pay e.id : ℚ))).sum : ℚ) : ℝ)*r^2 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Rat.cast_add,Rat.cast_mul,
      Rat.cast_natCast,add_mul,mul_assoc]

theorem row_with_extra (p : Priced) (s : System 80) (h : Residual.Area.HermitianRows.Valid s) (a : Form 160) (b : ℚ)
    (hc : p.CheapExtra s a b) (z : Fin 80 → Point) (r : ℝ) (hr : 0≤r) (hu : r≤DiskCovering.N27.Root.upperRadius)
    (m : Model p.shape z r) (hextra : value a (Energy.Graph.Physical.coords z)≤(b : ℝ)*r^2) : False := by
  obtain ⟨charges,ports,algebra,budget,strict⟩ := hc
  have pay (e : Incidence 80) (he : e∈s.lengths) : e.cost z ≤ (p.pay e.id : ℝ)*r^2 := by
    have matchRow := List.all_eq_true.mp ports e he
    cases found : p.shape.main[e.id]? with
    | none => simp [found] at matchRow
    | some a =>
      have fits' : e.nodes = values a.1 ∨ e.nodes=(values a.1).reverse :=
        of_decide_eq_true (show fits e.nodes a.1 = true by simpa [found] using matchRow)
      obtain ⟨hi,hval⟩ := List.getElem?_eq_some_iff.mp found
      have hm : a∈p.shape.main := hval ▸ List.getElem_mem hi
      have eqv : e.cost z = sqDist (z a.1.1) (z a.1.2) := by
        obtain hh|hh := fits' <;> simp [Residual.Area.Hermitian.Incidence.cost,hh,values,linear,sqDist] <;> ring
      simpa only [eqv,Priced.pay,found,Option.map_some,Option.getD_some] using
        (m.lengths a hm : sqDist (z a.1.1) (z a.1.2) ≤ _)
  have H := h z (fun i => (p.pay i : ℝ)*r^2) pay
  rw [weighted_pay] at H
  have compare := Energy.Graph.IntegerGram.check_sound _ _ _ algebra (Energy.Graph.Physical.coords z)
  rw [value_append,value_append,value_scale,flatten_value s.atoms] at compare
  simp only [atom_value,Int.cast_neg,Int.cast_one,neg_one_mul] at compare
  have bounds := all_costs m p.charges charges
  let total : ℚ := (p.charges.map (Charge.budget p.shape)).sum + b +
    (s.lengths.map fun e => (e.weight*p.pay e.id : ℚ)).sum
  have b0 : (0:ℝ) ≤ total := by dsimp [total]; exact_mod_cast budget
  have top : ((p.charges.map Charge.constant).sum : ℚ)+(total : ℝ)*DiskCovering.N27.Root.upperRadius^2 < 0 := by
    unfold DiskCovering.N27.Root.upperRadius
    dsimp [total]
    exact_mod_cast strict
  have monotone := mul_le_mul_of_nonneg_left
    (show r^2≤DiskCovering.N27.Root.upperRadius^2 from pow_le_pow_left₀ hr hu 2) b0
  dsimp only [total] at top monotone
  simp only [Rat.cast_add] at top monotone
  linarith only [H,compare,bounds,hextra,top,monotone]

theorem row_excludes (p : Priced) (s : System 80) (h : Residual.Area.HermitianRows.Valid s) (hc : p.Cheap s) :
    Refuted p.shape := by
  intro z r hr hu m
  exact row_with_extra p s h [] 0 hc z r hr hu m (by simp [value])

end
end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17



theorem accepted_refutes (p : Priced) (h : accepted p = true) : Refuted p.shape := by
  obtain ⟨key,s,hr,_,hcheap⟩ := checkEntry_spec p systems[p.key]? h
  have member : (key,s) ∈ Area.Signed17.Block000.certified.val :=
    List.mem_toArray.mp (Array.mem_of_getElem? hr)
  exact row_excludes p s (Area.Signed17.Block000.certified.property (key,s) member) hcheap

abbrev Shapes := {shapes : List Shape // ∀ s ∈ shapes, Refuted s}

def ofChecked (rows : List Priced) (h : rows.all accepted = true) : Shapes :=
  ⟨rows.map Priced.shape, by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact accepted_refutes p (List.all_eq_true.mp h p hp)⟩

def join (blocks : List Shapes) : Shapes :=
  ⟨blocks.flatMap Subtype.val, by
    intro s hs
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hs
    exact b.property s hb⟩

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.SectorCheck



def gram := Residual.Area.HermitianRows.join [Area.Signed17.Block000.certified,Area.Signed17.Block001.certified]
def bank := gram.val.toArray

def good (p : Priced) : Bool := checkEntry p bank[p.key]?

theorem sound (p : Priced) (h : good p = true) : Refuted p.shape := by
  obtain ⟨k,s,hs,_,hcheap⟩ := checkEntry_spec p bank[p.key]? h
  have hm : (k,s)∈gram.val := List.mem_toArray.mp (Array.mem_of_getElem? hs)
  exact row_excludes p s (gram.property _ hm) hcheap

def shapes (ps : List Priced) (h : ps.all good=true) : Shapes :=
  ⟨ps.map DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Priced.shape, by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact sound p (List.all_eq_true.mp h p hp)⟩

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.SectorCheck
end
