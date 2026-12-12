module

public import DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding

@[expose] public section

/-! A single semantic bridge for every ordered five-tuple. The unordered
block is chosen using the already proved `Sym` bijection, so neither a
sorting network nor a `12^5` finite check is needed. -/

namespace DiskCovering.N16.Lower.Candidate.QuinticModePolar

open DiskCovering.N16.Root

noncomputable section
open scoped BigOperators
open Energy.Simplex.QuinticSimplex
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics
open DiskCovering.N16.Lower.Candidate.QuinticPolarPrelude
open DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding
open DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding
open DiskCovering.N16.Lower.Candidate.QuinticTableSemantics
open DiskCovering.N16.Lower.Candidate.QuinticSemantics

abbrev ModeIndex := Fin 2278
abbrev AnchorIndex := Fin 12

def modeSign (m : ModeIndex) (i : AnchorIndex) : Int :=
  if ((modes m).positive / 2^i.val) % 2 = 1 then 1
  else if ((modes m).negative / 2^i.val) % 2 = 1 then -1 else 0

theorem modeSign_cases (m : ModeIndex) (i : AnchorIndex) :
    modeSign m i = -1 ∨ modeSign m i = 0 ∨ modeSign m i = 1 := by
  unfold modeSign
  split
  · exact Or.inr (Or.inr rfl)
  · split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

theorem modeSign_pos (m : ModeIndex) (i : AnchorIndex) :
    modeSign m i = 1 ↔ ((modes m).positive / 2^i.val) % 2 = 1 := by
  simp only [modeSign]
  split <;> simp_all
  split <;> simp_all

theorem modeSign_neg (m : ModeIndex) (i : AnchorIndex) :
    modeSign m i = -1 ↔ ((modes m).negative / 2^i.val) % 2 = 1 := by
  rcases mode_metadata m with ⟨_, _, _, _, hp, hn⟩
  have hd : ¬ (((modes m).positive / 2^i.val) % 2 = 1 ∧
      ((modes m).negative / 2^i.val) % 2 = 1) := by
    rintro ⟨h₁, h₂⟩
    exact (lt_asymm ((hp i).mp h₁) ((hn i).mp h₂))
  unfold modeSign
  split <;> simp_all

theorem maskCount_sum (mask : Nat) (row : Fin 5 → Nat) :
    maskCount mask row =
      ∑ i : Fin 5, if (mask / 2^(row i)) % 2 = 1 then 1 else 0 := by
  simp only [Fin.sum_univ_succ]
  simp [maskCount, List.finRange, List.foldl, Nat.add_assoc]

theorem row_plusCount (m : ModeIndex) (row : Fin 5 → AnchorIndex) :
    plusCount (fun t => modeSign m (row t)) =
      tableP (blockOf (rowSymIndex row)) (modes m) := by
  unfold tableP
  rw [blockOf_maskCount]
  simp only [plusCount, maskCount_sum, modeSign_pos]

theorem row_minusCount (m : ModeIndex) (row : Fin 5 → AnchorIndex) :
    minusCount (fun t => modeSign m (row t)) =
      tableQ (blockOf (rowSymIndex row)) (modes m) := by
  unfold tableQ
  rw [blockOf_maskCount]
  simp only [minusCount, maskCount_sum, modeSign_neg]

theorem mode_vertex_sign (m : ModeIndex) (i : AnchorIndex) :
    modeVertex m i = (modeSign m i : ℝ) *
      (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) := by
  rw [mode_vertex_scaled]
  simp only [modeSign, Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero]

theorem mode_polar5_table (m : ModeIndex) (row : Fin 5 → AnchorIndex)
    (a c : ℝ) :
    polar5 (modeVertex m) (a * Real.cos c) (-a * Real.sin c)
        (-a * Real.cos c / 2) (a * Real.sin c / 6)
        (a * Real.cos c / 24) (-a * Real.sin c / 120)
        (row 0) (row 1) (row 2) (row 3) (row 4) =
      a * Real.cos c * tablePolynomial (modes m).radius
          (tableP (blockOf (rowSymIndex row)) (modes m))
          (tableQ (blockOf (rowSymIndex row)) (modes m)) 0
          (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) -
        a * Real.sin c * tablePolynomial (modes m).radius
          (tableP (blockOf (rowSymIndex row)) (modes m))
          (tableQ (blockOf (rowSymIndex row)) (modes m)) 1
          (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) := by
  have hv : (fun t => modeVertex m (row t)) =
      fun t => (modeSign m (row t) : ℝ) *
        (DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2) := by
    funext t
    exact mode_vertex_sign m (row t)
  change polar5 (fun t => modeVertex m (row t))
      (a * Real.cos c) (-a * Real.sin c)
      (-a * Real.cos c / 2) (a * Real.sin c / 6)
      (a * Real.cos c / 24) (-a * Real.sin c / 120) 0 1 2 3 4 = _
  rw [hv, polar5_sign_table (modes m).radius _
    (fun t => modeSign_cases m (row t))]
  rw [row_plusCount, row_minusCount]

end
end DiskCovering.N16.Lower.Candidate.QuinticModePolar
