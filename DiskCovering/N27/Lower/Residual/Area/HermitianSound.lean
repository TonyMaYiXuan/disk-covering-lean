module

public import DiskCovering.N27.Lower.Residual.Area.Hermitian
public import DiskCovering.Energy.Graph.PhysicalGramSound

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.Area.Hermitian
open Geometry.Basic (cross sqNorm)

open Energy.Graph.IntegerGram

noncomputable section

def Incidence.cost {n : Nat} (e : Incidence n) (z : Fin n → Point) : ℝ :=
  (linear e.nodes (fun i => (z i).1))^2 + (linear e.nodes (fun i => (z i).2))^2

def Atom.energy {n : Nat} (a : Atom n) (z : Fin n → Point) : ℝ :=
  if a.i = a.j then (a.re : ℝ)*sqNorm (z a.i)
  else 2*(a.re : ℝ)*((z a.i).1*(z a.j).1+(z a.i).2*(z a.j).2) -
    2*(a.im : ℝ)*cross (z a.i) (z a.j)

private theorem x_linear {n : Nat} (v : Energy.Graph.IntegerGram.Vector n) (z : Fin n → Point) :
    linear (xRow v) (Energy.Graph.Physical.coords z) = linear v (fun i => (z i).1) := by
  induction v with
  | nil => simp [xRow,linear]
  | cons e v ih =>
    change (e.2 : ℝ)*Energy.Graph.Physical.coords z (Fin.castAdd n e.1) + linear (xRow v) (Energy.Graph.Physical.coords z) = _
    rw [ih]
    simp [Energy.Graph.Physical.coords,linear]

private theorem y_linear {n : Nat} (v : Energy.Graph.IntegerGram.Vector n) (z : Fin n → Point) :
    linear (yRow v) (Energy.Graph.Physical.coords z) = linear v (fun i => (z i).2) := by
  induction v with
  | nil => simp [yRow,linear]
  | cons e v ih =>
    change (e.2 : ℝ)*Energy.Graph.Physical.coords z (Fin.natAdd n e.1) + linear (yRow v) (Energy.Graph.Physical.coords z) = _
    have hy : Energy.Graph.Physical.coords z (Fin.natAdd n e.1) = (z e.1).2 := Fin.addCases_right e.1
    rw [ih, hy]
    simp [linear]

theorem incidence_value {n : Nat} (e : Incidence n) (z : Fin n → Point) :
    value e.form (Energy.Graph.Physical.coords z) = (e.weight : ℝ)*e.cost z := by
  simp only [Incidence.form, value_scale, value_append, value_outer, x_linear, y_linear,
    Int.cast_natCast, Incidence.cost, pow_two]

theorem atom_value {n : Nat} (a : Atom n) (z : Fin n → Point) :
    value a.form (Energy.Graph.Physical.coords z) = a.energy z := by
  have hx (i : Fin n) : Energy.Graph.Physical.coords z (Fin.castAdd n i) = (z i).1 := Fin.addCases_left i
  have hy (i : Fin n) : Energy.Graph.Physical.coords z (i.addNat n) = (z i).2 := by
    rw [show i.addNat n = Fin.natAdd n i from Fin.ext (Nat.add_comm _ _)]
    exact Fin.addCases_right i
  by_cases h : a.i = a.j <;>
    simp [Atom.form, Atom.energy, h, hx, hy, sqNorm, cross, value] <;> ring

private theorem sum_value {n : Nat} {α : Type} (l : List α) (f : α → Form n) (v : Fin n → ℝ) :
    value (l.flatMap f) v = (l.map fun t => value (f t) v).sum := by
  induction l with
  | nil => simp [value]
  | cons a l ih => simp only [List.flatMap_cons,value_append,List.map_cons,List.sum_cons,ih]

/-- The signs and ordered pairs in the upper triangle are evaluated in the coordinates of the same physical configuration. -/
theorem physical_nonneg {n : Nat} (s : System n) (scaleSq : Int) (cols : List (Energy.Graph.IntegerGram.Vector (n+n)))
    (h : Energy.Graph.IntegerGram.check scaleSq s.form cols = true) (z : Fin n → Point) :
    0 ≤ (s.lengths.map fun e => (e.weight : ℝ)*e.cost z).sum +
        (s.atoms.map fun a => a.energy z).sum := by
  simpa only [System.form,value_append,sum_value,incidence_value,atom_value]
    using Energy.Graph.IntegerGram.check_sound scaleSq s.form cols h (Energy.Graph.Physical.coords z)

theorem budget {n : Nat} (s : System n) (scaleSq : Int) (cols : List (Energy.Graph.IntegerGram.Vector (n+n)))
    (h : Energy.Graph.IntegerGram.check scaleSq s.form cols = true) (z : Fin n → Point) (pay : Nat → ℝ)
    (lengths : ∀ e ∈ s.lengths, e.cost z ≤ pay e.id) :
    -(s.atoms.map fun a => a.energy z).sum ≤
      (s.lengths.map fun e => (e.weight : ℝ)*pay e.id).sum := by
  have bound (rs : List (Incidence n)) (hh : ∀ e ∈ rs, e.cost z ≤ pay e.id) :
      (rs.map fun e => (e.weight : ℝ)*e.cost z).sum ≤
        (rs.map fun e => (e.weight : ℝ)*pay e.id).sum := by
    induction rs with
    | nil => simp
    | cons e rs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left (hh e List.mem_cons_self) (Nat.cast_nonneg _))
        (ih (fun a ha => hh a (List.mem_cons_of_mem e ha)))
  have hp := physical_nonneg s scaleSq cols h z
  have hb := bound s.lengths lengths
  linarith

end
end DiskCovering.N27.Lower.Residual.Area.Hermitian
