module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Coordinates
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Diameter

@[expose] public section

/-! Immutable coordinate and contraction-window names. Repetitions of a
name in two inequalities or epochs evaluate at the same original frame. -/

namespace DiskCovering.N25.Lower.B16.Plane.Contraction
open Root (radius)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped BigOperators

inductive Column where
  | scalar (q : ℚ)
  | half (i : Fin 16)
  | arc (i : Fin 8)
  | chord (i j : Fin 10)
  | angle (i j : Fin 10)
  | x (v : Knot)
  | y (v : Knot)
  | radius (v : Ray)
  | phase (v : Ray)
  | product (v : Ray)
  | path (i : Fin 8) (span : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Limit where
  col : Column
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr, Inhabited

def fastGetD {α : Type} (d : α) : List α → Nat → α
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, n =>
    match n with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
    | m + 8 => fastGetD d rest m
  | l, n => l.getD n d

private theorem fastGetD_eq_list_getD {α : Type} (d : α) :
    ∀ (l : List α) (n : Nat), fastGetD d l n = l.getD n d
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, 0 => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, 1 => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, 2 => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, 3 => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, 4 => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, 5 => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, 6 => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, 7 => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest, m + 8 => fastGetD_eq_list_getD d rest m
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | [_, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _, _], _ => rfl

private theorem list_getD_eq_array_getD {α : Type} (d : α) :
    ∀ (l : List α) (n : Nat), l.getD n d = (Array.mk l).getD n d
  | [], _ => by simp [List.getD, Array.getD]
  | _ :: _, 0 => by simp [List.getD, Array.getD]
  | hd :: tl, k + 1 => by
    have ih := list_getD_eq_array_getD d tl k
    change tl.getD k d = (Array.mk tl).getD k d at ih
    change tl.getD k d = (Array.mk (hd :: tl)).getD (k + 1) d
    by_cases h : k < tl.length
    · have h' : k + 1 < (Array.mk (hd :: tl)).size := Nat.succ_lt_succ h
      have h'' : k < (Array.mk tl).size := h
      rw [Array.getD, dite_eq_left h']
      rw [Array.getD, dite_eq_left h''] at ih
      exact ih
    · have h' : ¬(k + 1 < (Array.mk (hd :: tl)).size) := fun hk => h (Nat.lt_of_succ_lt_succ hk)
      have h'' : ¬(k < (Array.mk tl).size) := h
      rw [Array.getD, dite_eq_right h']
      rw [Array.getD, dite_eq_right h''] at ih
      exact ih

theorem fastGetD_eq_array_getD {α : Type} (d : α) (a : Array α) (n : Nat) :
    fastGetD d a.toList n = a.getD n d := by
  cases a with
  | mk l => exact (fastGetD_eq_list_getD d l n).trans (list_getD_eq_array_getD d l n)

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)

noncomputable def Column.val : Column → ℝ
  | .scalar q => (q:ℝ)
  | .half i => DiskCovering.N25.Lower.B16.Plane.half P i.val
  | .arc i => P.arc i
  | .chord i j => DiskCovering.N25.Lower.B16.Plane.Faces.chord P i j
  | .angle i j => DiskCovering.N25.Lower.B16.Plane.Faces.angle P i j
  | .x v => (point H v).1
  | .y v => (point H v).2
  | .radius v => v.rad (P:=P)
  | .phase v => v.phase H
  | .product v => v.rad (P:=P)*v.phase H
  | .path i s => Diameter.path P i s

def Limit.contains (v : Limit) : Prop := v.col.val H∈Set.Icc (v.lo:ℝ) (v.hi:ℝ)

def Ready (w : Array Limit) : Prop := ∀ j : Fin w.size,(w[j]).contains H

noncomputable def coordinates (cols : Array Column) (j : Nat) : ℝ :=
  (fastGetD (.scalar 0) cols.toList j).val H

theorem product_box (a b : DiskCovering.Exact.Interval.Bounds) {r θ : ℝ}
    (hr : DiskCovering.Exact.Interval.Contains a r) (ht : DiskCovering.Exact.Interval.Contains b θ) :
    DiskCovering.Exact.Interval.Contains (DiskCovering.Exact.Interval.mulBounds a b) (r*θ) :=
  DiskCovering.Exact.Interval.mulBounds_contains hr ht

end DiskCovering.N25.Lower.B16.Plane.Contraction
