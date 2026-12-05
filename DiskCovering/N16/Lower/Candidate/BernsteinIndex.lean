module

public import DiskCovering.N16.Lower.Candidate.Semantics
public import Mathlib.Data.Sym.Card

@[expose] public section

/-! Actual index cardinality for the quintic Bernstein coefficient table.
This binds the mathematical index type to the 4,368 rows emitted by the
candidate generator; it does not assert any coefficient values or matrix
positivity. -/

namespace DiskCovering.N16.Candidate

open DiskCovering.N16.Root

abbrev BernsteinIndex :=
  Candidate.Certificate.SimplexIndex (Fin 12) 5

theorem bernstein_index_count_actual :
    Fintype.card BernsteinIndex = 4368 := by
  change Fintype.card (↥((Finset.univ : Finset (Fin 12)).sym 5)) = 4368
  rw [Fintype.card_coe]
  simp only [Finset.sym_univ, Finset.card_univ]
  rw [Sym.card_sym_eq_choose]
  norm_num [Nat.choose]


end DiskCovering.N16.Candidate
