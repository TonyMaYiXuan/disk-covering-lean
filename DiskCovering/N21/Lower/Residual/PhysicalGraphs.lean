module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! Literal physical incidences for the finite residual sources. These
constructors use Nat labels until the final range-checked actual tables.
Every `%` below is the stated cyclic successor on a boundary or inner ring;
none is used to coerce an arbitrary input into a bounded vertex index. -/

namespace DiskCovering.N21.Lower.Residual.PhysicalGraphs

open scoped BigOperators

def b12Guard (zeros : Finset (Fin 8)) (j : ℕ) : ℕ :=
  j + (Finset.univ.filter (fun h : Fin 8 => h.val < j ∧
    (⟨(h.val + 1) % 8, by omega⟩ : Fin 8) ∉ zeros)).card

/-- Vertices 0..11 are the original circle anchors, 12..19 are the
eight inner ring points, 20..27 the eight actual guard owners, and 28..36
the eight IIO witnesses followed by the true inner-ear witness. -/
def b12Rod (zeros : Finset (Fin 8)) (k : ℕ) : ℕ × ℕ :=
  if k < 16 then
    let j := k / 2
    let p := b12Guard zeros j
    (if k % 2 = 0 then p else (p + 1) % 12, 20 + j)
  else
    let f := (k - 16) / 3
    let h := (k - 16) % 3
    let center := if f < 8 then
      if h = 0 then 20 + f else if h = 1 then 12 + f else 12 + (f + 1) % 8
      else if h = 0 then 19 else if h = 1 then 12 else 13
    (center, 28 + f)

def mark (steps : Fin 7 → ℕ) (j : ℕ) : ℕ :=
  (∑ h : Fin 7, if 0 < h.val ∧ h.val ≤ j then steps h else 0) % 13

def wheelFace (steps : Fin 7 → ℕ) (ear : Option ℕ)
    (f h : ℕ) : ℕ :=
  if f < 7 then
    if h = 0 then 8 + mark steps f else if h = 1 then f else (f + 1) % 7
  else if f < 14 then
    if h = 0 then 7 else if h = 1 then f - 7 else (f - 7 + 1) % 7
  else match ear with
    | none =>
      if h = 0 then 0 else if h = 1 then 18 + (f - 14)
      else if f = 16 then 8 else 19 + (f - 14)
    | some e =>
      let p := 2 * e - 2
      if f = 14 then
        if h = 0 then e else if h = 1 then 8 + p else 10 + p
      else
        if h = 0 then 8 + p else if h = 1 then 9 + p else 10 + p

/-- The 26 boundary rods are retained for all thirteen physical owners,
including owners that do not serve as a guard. Each subsequent block of
three rods has one common actual face witness. -/
def wheelRod (steps : Fin 7 → ℕ) (ear : Option ℕ) (k : ℕ) : ℕ × ℕ :=
  if k < 26 then
    let p := k / 2
    (if k % 2 = 0 then p else (p + 1) % 13, 21 + p)
  else
    let f := (k - 26) / 3
    let h := (k - 26) % 3
    (13 + wheelFace steps ear f h, 34 + f)

end DiskCovering.N21.Lower.Residual.PhysicalGraphs
