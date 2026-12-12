module

public import DiskCovering.Energy.Schur.SharedSchurKernel
public import DiskCovering.N30.Lower.B16.Individual.HermitianSound

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual.Hermitian
open Geometry.Basic (cross sqNorm)

open Energy.Graph.IntegerGram (linear)
open Energy.Schur.Exact.HermitianSchur (Terms eval)
open Energy.Schur.SharedSchurKernel (scale relabel eval_scale eval_append eval_relabel)

variable {n : ℕ}

/-- A dot product written entirely in the shared kernel's native atoms. -/
def twiceDot (i j : Fin n) : Terms n :=
  [(1, .norm i), (1, .norm j), (-1, .rod i j)]

def crossTerms (i : Fin n) : Energy.Graph.IntegerGram.Vector n → Terms n
  | [] => []
  | (j,b) :: tail => scale (b : ℚ) (twiceDot i j) ++ crossTerms i tail

/-- Square a linear incidence on the original sites. Only its two or four
nonzero coefficients participate, including the two inward-reflection signs. -/
def squareTerms : Energy.Graph.IntegerGram.Vector n → Terms n
  | [] => []
  | (i,a) :: tail => [((a : ℚ)^2, .norm i)] ++
      scale (a : ℚ) (crossTerms i tail) ++ squareTerms tail

def atomTerms (a : Atom n) : Terms n :=
  if a.i = a.j then [((a.re : ℚ), .norm a.i)]
  else scale (a.re : ℚ) (twiceDot a.i a.j) ++ [((-2 : ℚ)*a.im, .cross a.i a.j)]

def systemTerms (s : System n) : Terms n :=
  s.lengths.flatMap (fun e => scale (e.weight : ℚ) (squareTerms e.nodes)) ++
    s.atoms.flatMap atomTerms

/-- Reverse elimination takes the private face witnesses before the sixteen
anchors. Unused padded sites contribute zero rows. -/
def System.schurCheck (s : System n) : Bool :=
  Energy.Schur.Exact.HermitianSchur.check (relabel Fin.rev (systemTerms s))

noncomputable section

private theorem twiceDot_value (i j : Fin n) (z : Fin n → Point) :
    eval z (twiceDot i j) = 2*((z i).1*(z j).1+(z i).2*(z j).2) := by
  simp [twiceDot, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, sqNorm, sqDist]; ring

private theorem cross_value (i : Fin n) (v : Energy.Graph.IntegerGram.Vector n) (z : Fin n → Point) :
    eval z (crossTerms i v) = 2*((z i).1*linear v (fun j => (z j).1) +
      (z i).2*linear v (fun j => (z j).2)) := by
  induction v with
  | nil => simp [crossTerms, eval, linear]
  | cons e v ih =>
    obtain ⟨j,b⟩ := e
    simp only [crossTerms, eval_append, eval_scale, twiceDot_value, ih, Rat.cast_intCast]
    simp only [linear, List.map_cons, List.sum_cons]
    ring

private theorem square_value (v : Energy.Graph.IntegerGram.Vector n) (z : Fin n → Point) :
    eval z (squareTerms v) = (linear v (fun j => (z j).1))^2 +
      (linear v (fun j => (z j).2))^2 := by
  induction v with
  | nil => simp [squareTerms, eval, linear]
  | cons e v ih =>
    obtain ⟨i,a⟩ := e
    simp only [squareTerms, eval_append, eval_scale, cross_value, ih, eval,
      Energy.Schur.Exact.HermitianSchur.Atom.eval, Rat.cast_pow, Rat.cast_intCast, add_zero]
    simp only [linear, List.map_cons, List.sum_cons, sqNorm]
    ring

private theorem atomTerms_value (a : Atom n) (z : Fin n → Point) :
    eval z (atomTerms a) = a.energy z := by
  by_cases h : a.i = a.j <;>
    simp [atomTerms, Atom.energy, h, eval_append, eval_scale, twiceDot_value,
      eval, Energy.Schur.Exact.HermitianSchur.Atom.eval]; ring

private theorem eval_flatMap {α : Type} (l : List α) (f : α → Terms n) (z : Fin n → Point) :
    eval z (l.flatMap f) = (l.map fun a => eval z (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

theorem eval_system (s : System n) (z : Fin n → Point) :
    eval z (systemTerms s) = (s.lengths.map fun e => (e.weight : ℝ)*e.cost z).sum +
      (s.atoms.map fun a => a.energy z).sum := by
  simp only [systemTerms, eval_append, eval_flatMap, eval_scale, Rat.cast_intCast,
    square_value, atomTerms_value, Incidence.cost]

/-- Recover positivity in the original site coordinates, before elimination.
The inputs include the actual anchor diagonal and signed oriented area terms. -/
theorem schur_physical_nonneg (s : System n) (h : s.schurCheck = true) (z : Fin n → Point) :
    0 ≤ (s.lengths.map fun e => (e.weight : ℝ)*e.cost z).sum +
      (s.atoms.map fun a => a.energy z).sum := by
  have hp := Energy.Schur.Exact.HermitianSchur.check_sound (relabel Fin.rev (systemTerms s)) h (z ∘ Fin.rev)
  rw [eval_relabel] at hp
  have rev : (z ∘ Fin.rev) ∘ Fin.rev = z := by funext i; simp [Function.comp_def]
  rw [rev] at hp
  rwa [eval_system] at hp

end
end DiskCovering.N30.Lower.B16.Individual.Hermitian
