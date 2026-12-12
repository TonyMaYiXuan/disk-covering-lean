module

public import DiskCovering.N28.Lower.Energy.IntegerGramSound
public import DiskCovering.Energy.Analytic.CircleAnchorArea

@[expose] public section

namespace DiskCovering.N28.Lower.Energy.Area.Forms
open Geometry.Basic (cross sqNorm)

open DiskCovering.N28.Lower.Energy.Area.IntegerGram

inductive Term (n : Nat) where
  | edge (i j : Fin n) (w : Int)
  | norm (i : Fin n) (w : Int)
  | turn (i j : Fin n) (w : Int)

variable {n : Nat}

def delta (i j : Fin n) : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector n := [(i,1),(j,-1)]

def xrow (v : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector n) : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector (n+n) :=
  v.map fun e => (Fin.castAdd n e.1,e.2)

def yrow (v : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector n) : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector (n+n) :=
  v.map fun e => (Fin.natAdd n e.1,e.2)

def both (v : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector n) : Form (n+n) :=
  outer (xrow v) (xrow v) ++ outer (yrow v) (yrow v)

def Term.form : Term n → Form (n+n)
  | .edge i j w => scale w (both (delta i j))
  | .norm i w => scale w (both [(i,1)])
  | .turn i j w =>
    let xi := Fin.castAdd n i
    let xj := Fin.castAdd n j
    let yi := Fin.natAdd n i
    let yj := Fin.natAdd n j
    [((xi,yj),-w),((yj,xi),-w),((yi,xj),w),((xj,yi),w)]

noncomputable def Term.energy (z : Fin n → Point) : Term n → ℝ
  | .edge i j w => (w : ℝ)*sqDist (z i) (z j)
  | .norm i w => (w : ℝ)*sqNorm (z i)
  | .turn i j w => -2*(w : ℝ)*cross (z i) (z j)

noncomputable def coords (z : Fin n → Point) : Fin (n+n) → ℝ :=
  Fin.addCases (fun i => (z i).1) (fun i => (z i).2)

theorem term_value (t : Term n) (z : Fin n → Point) :
    value t.form (coords z) = t.energy z := by
  have hx (i : Fin n) : coords z (Fin.castAdd n i) = (z i).1 := Fin.addCases_left i
  have hy (i : Fin n) : coords z (Fin.natAdd n i) = (z i).2 := Fin.addCases_right i
  cases t with
  | edge i j w =>
    simp only [Term.form, Term.energy, value_scale, both, value_append, value_outer]
    simp only [delta, xrow, yrow, linear, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hx, hy, Int.cast_neg, Int.cast_one, sqDist]
    ring
  | norm i w =>
    simp only [Term.form, Term.energy, value_scale, both, value_append, value_outer]
    simp only [xrow, yrow, linear, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hx, hy, Int.cast_one, sqNorm]
    ring
  | turn i j w =>
    simp only [Term.form, Term.energy, value, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hx, hy, Int.cast_neg, cross]
    ring

theorem terms_value (ts : List (Term n)) (z : Fin n → Point) :
    value (ts.flatMap Term.form) (coords z) = (ts.map (Term.energy z)).sum := by
  induction ts with
  | nil => simp [value]
  | cons a ts ih => simp only [List.flatMap_cons, value_append, term_value, ih,
      List.map_cons, List.sum_cons]

end DiskCovering.N28.Lower.Energy.Area.Forms
