module

public import DiskCovering.N24.Lower.Candidate.Fourier
public import DiskCovering.Energy.Schur.TwoCurrentParallelKernel
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Energy.Simplex.QuinticSimplex

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open Geometry.Basic (length)
open scoped BigOperators
open DiskCovering.Exact
abbrev Direction := Fin 14
abbrev Index := Fin 5 → Anchor

structure Phase where
  amplitude : Nat
  positive : Nat
  negative : Nat
  deriving DecidableEq, Repr, Inhabited

structure Rounded where
  cosine : Int
  sine : Int
  error : Int
  deriving DecidableEq, Repr, Inhabited

structure HessianMode where
  phase : Phase
  value : Rounded
  frequency : List (Fin 15 × Int)
  deriving DecidableEq, Repr, Inhabited

structure ScalarMode where
  phase : Phase
  rods : Array Rounded
  deriving DecidableEq, Repr, Inhabited

structure Source where
  trig : Array (Int × Int)
  hessian : Array HessianMode
  scalar : Array ScalarMode

def scale : Int := 10^18
def trigScale : Int := 10^8
def safety : Int := 10^14
def rodLimit : Int := 2707*10^14

def multiplicity (β : Index) (mask : Nat) : Nat :=
  ((List.ofFn β).filter (fun j => mask.testBit j.val)).length

def trigAt (s : Source) (β : Index) (p : Phase) : Int × Int :=
  s.trig.getD (p.amplitude*36+6*multiplicity β p.positive+multiplicity β p.negative) (0,0)

def Rounded.low (v : Rounded) (cs : Int × Int) : Int :=
  v.cosine*cs.1+v.sine*cs.2-v.error*trigScale

def Rounded.high (v : Rounded) (cs : Int × Int) : Int :=
  v.cosine*cs.1+v.sine*cs.2+v.error*trigScale

def projected (m : HessianMode) (i : Direction) : Int :=
  ((m.frequency.filter (fun a => a.1.val = i.val+1)).map Prod.snd).sum

abbrev Cell := List (Nat × Int)
abbrev Cells := Array (Array Cell)

/-- Group the sparse rank-one source entries once per finite block. -/
def prepareCells (s : Source) : Cells :=
  Array.ofFn (fun i : Direction => Array.ofFn (fun j : Direction =>
    (s.hessian.toList.zipIdx).filterMap fun p =>
      let c := projected p.1 i * projected p.1 j
      if c=0 then none else some (p.2,c)))

def modeValues (s : Source) (β : Index) : Array Int :=
  s.hessian.map (fun m => m.value.low (trigAt s β m.phase))

def matrixTable (p : Cells) (v : Array Int) : Array (Array Int) :=
  p.map (fun row => row.map (fun cell =>
    cell.foldl (fun z entry => z + v.getD entry.1 0 * entry.2) 0))

def atEntry (p : Array (Array Int)) (i j : Direction) : Int := (p.getD i.val #[]).getD j.val 0

def matrix (s : Source) (β : Index) (i j : Direction) : Int :=
  atEntry (matrixTable (prepareCells s) (modeValues s β)) i j

def scalarTable (s : Source) (β : Index) : Array Int :=
  let eval := s.scalar.map (fun m => (m,trigAt s β m.phase))
  Array.ofFn (fun e : Rod => (eval.toList.map fun p =>
    (p.1.rods.getD e.val ⟨0,0,0⟩).high p.2).sum)

def scalar (s : Source) (β : Index) (e : Rod) : Int :=
  (scalarTable s β).getD e.val 0

def checkCached (s : Source) (p : Cells) (β : Index) : Bool :=
  let A := matrixTable p (modeValues s β)
  let U := scalarTable s β
  DiskCovering.Energy.Schur.TwoCurrentParallelKernel.positiveCheck (atEntry A) safety &&
    decide (∀ e : Rod, U.getD e.val 0 ≤ rodLimit)

def check (s : Source) (β : Index) : Bool := checkCached s (prepareCells s) β

theorem check_sound (s : Source) (β : Index) (ok : check s β = true) :
    (∀ d : Direction → ℝ, (safety : ℝ) * ∑ i, d i^2 ≤
      ∑ i, ∑ j, (matrix s β i j : ℝ)*d i*d j) ∧
    ∀ e : Rod, scalar s β e ≤ rodLimit := by
  unfold check checkCached at ok
  dsimp only at ok
  obtain ⟨sch,cap⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨fun d => ?_,of_decide_eq_true cap⟩
  have h := DiskCovering.Energy.Schur.TwoCurrentParallelKernel.positive_sound (a := matrix s β) (margin := safety) sch d
  have hnorm : DiskCovering.Energy.Schur.TwoCurrentParallelKernel.normSquared d = ∑ i, d i^2 := by
    simp only [DiskCovering.Energy.Schur.TwoCurrentParallelKernel.normSquared, dotProduct, pow_two]
  have henergy : DiskCovering.Energy.Schur.TwoCurrentParallelKernel.energy (matrix s β) d =
      ∑ i, ∑ j, (matrix s β i j : ℝ) * d i * d j := by
    unfold DiskCovering.Energy.Schur.TwoCurrentParallelKernel.energy DiskCovering.Energy.Schur.TwoCurrentParallelKernel.castMatrix
    rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change d i * (matrix s β i j : ℝ) * d j = _
    ring
  simpa only [hnorm, henergy] using h

end DiskCovering.N24.Lower.Candidate.Bernstein
