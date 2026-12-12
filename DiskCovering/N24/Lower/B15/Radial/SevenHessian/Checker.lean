module

public import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Data
public import DiskCovering.Energy.Schur.HermitianSchur
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.GetD

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.SevenHessian
open Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.Radial.SevenResponseData
open scoped BigOperators

abbrev Axis := Fin 13
abbrev Index := Fin 5 → Port
abbrev Corner := Fin 128
def radScale : Int := 10^8
def trigScale : Int := 10^12
def common : Int := 100*(DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale:Int)*radScale^2
def bound (c : Corner) (i : Port) : Int := sourceWords.getD ((if c.val.testBit i.val then 7 else 0)+i.val) 0
def kr (m : Pair) : Int := -(stiffness m:Int)
def deg (u : Axis) : Int := ∑ m : Pair, if (pair m).1.val=u.val ∨ (pair m).2.val=u.val then (stiffness m:Int) else 0
def rUnit (u : Axis) (i : Port) : Int := if u.val=i.val then 1 else 0
def tUnit (u : Axis) (i : Port) : Int := if i.val≠0 ∧ u.val=6+i.val then 1 else 0

def base (c : Corner) (u v : Axis) : Int :=
  if u≠v then 0 else if h : u.val<7 then
    2*deg u*(100*radScale^2+330*bound c ⟨_,h⟩*radScale)
  else (DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale:Int)*radScale^2

/-- Pair contributions to the 13-variable radial/angular Hessian,
multiplied by the common positive integer denominator. -/
def coeff (c : Corner) (m : Pair) (u v : Axis) : Int × Int :=
  let i := (pair m).1
  let j := (pair m).2
  let ri := bound c i
  let rj := bound c j
  let k := kr m
  let ui := rUnit u i
  let uj := rUnit u j
  let vi := rUnit v i
  let vj := rUnit v j
  let du := tUnit u i-tUnit u j
  let dv := tUnit v i-tUnit v j
  (660*k*radScale*(rj*ui*vi+ri*uj*vj)+
    200*k*(radScale^2*(ui*vj+uj*vi)-ri*rj*du*dv),
   200*k*radScale*((ui*rj+uj*ri)*dv+(vi*rj+vj*ri)*du))

def inside (m : Pair) (i : Port) : Bool :=
  decide ((pair m).1 ≤ i ∧ i < (pair m).2)
def multiplicity (β : Index) (m : Pair) := ((List.ofFn β).filter (inside m)).length
def trig (β : Index) (m : Pair) : Int × Int :=
  let offset := 14+12*m.val+2*multiplicity β m
  (sourceWords.getD offset 0,sourceWords.getD (offset+1) 0)

structure Entry where
  fixed : Int
  terms : List (Pair × Int × Int)
  deriving Inhabited

def entry (c : Corner) (u v : Axis) : Entry :=
  let rowError := if u = v then 2 * common +
    (∑ q : Axis, ∑ m : Pair, (|(coeff c m u q).1| + |(coeff c m u q).2|)) else 0
  let terms := (List.finRange 17).filterMap fun m =>
    let a := coeff c m u v
    if a=(0,0) then none else some (m,200000*a.1,200000*a.2)
  ⟨trigScale*(200000*base c u v-rowError),terms⟩

def eval (e : Entry) (t : Pair → Int × Int) : Int :=
  e.fixed+(e.terms.map fun m => m.2.1*(t m.1).1+m.2.2*(t m.1).2).sum

def prepare (c : Corner) : Array (Array Entry) :=
  Array.ofFn (fun i : Axis => Array.ofFn (fun j : Axis => entry c i j))
def grab (A : Array (Array Entry)) (i j : Axis) : Entry := (A.getD i.val #[]).getD j.val default
def angular (β : Index) : Array (Int × Int) := Array.ofFn (trig β)
def readAngle (t : Array (Int × Int)) (m : Pair) := t.getD m.val (0,0)
def coefficientAt (A : Array (Array Entry)) (t : Array (Int × Int)) (i j : Axis) :=
  eval (grab A i j) (readAngle t)
def matrix (c : Corner) (β : Index) := coefficientAt (prepare c) (angular β)
/-- Evaluate each entry before the symmetry test and the Schur elimination read it. -/
def checkDense {n : ℕ} (a : Fin n → Fin n → Int) : Bool :=
  let cells : Vector (Vector Int n) n := Vector.ofFn (fun i => Vector.ofFn (a i))
  Energy.Schur.Exact.HermitianSchur.checkSymmetricInt (fun (i j : Fin n) =>
    (cells[i.val]'i.isLt)[j.val]'j.isLt)

private theorem checkDense_sound {n : ℕ} (a : Fin n → Fin n → Int)
    (accepted : checkDense a = true) (x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, (a i j : ℝ) * x i * x j := by
  unfold checkDense at accepted
  simp only [Vector.getElem_ofFn] at accepted
  exact Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound a accepted x

def checkCached (A : Array (Array Entry)) (β : Index) : Bool :=
  let t := angular β
  checkDense (coefficientAt A t)

def check (c : Corner) (β : Index) : Bool := checkCached (prepare c) β

theorem check_sound (c : Corner) (β : Index) (ok : check c β = true) (x : Axis → ℝ) :
    0 ≤ ∑ i, ∑ j, (matrix c β i j : ℝ) * x i * x j := by
  unfold check checkCached at ok
  exact checkDense_sound (matrix c β) ok x

end DiskCovering.N24.Lower.B15.Radial.SevenHessian
