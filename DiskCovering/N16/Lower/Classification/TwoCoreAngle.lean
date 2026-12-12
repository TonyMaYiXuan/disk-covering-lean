module

public import DiskCovering.N16.Lower.Classification.RodPath

@[expose] public section

/-! Ordered actual boundary angles and their normalized forward turns. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem twoCore_boundary_angle_strictMono (ρ : ℝ) (s : TwoCoreInput ρ) :
    StrictMono s.boundary.angle := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h := sub_pos.mp (s.boundary.gap_pos i)
  have he₀ : i.castSucc = (⟨i.val, by omega⟩ : Fin (s.B+1)) := Fin.ext rfl
  have he₁ : i.succ = (⟨i.val+1, by omega⟩ : Fin (s.B+1)) := Fin.ext rfl
  rw [he₀, he₁]
  exact h

theorem twoCore_boundary_angle_bounds (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin (s.B+1)) : 0 ≤ s.boundary.angle i ∧ s.boundary.angle i ≤ 2*Real.pi := by
  have hm := (twoCore_boundary_angle_strictMono ρ s).monotone
  have hlo := hm (Fin.zero_le i)
  have hhi := hm (Fin.le_last i)
  constructor
  · simpa [s.boundary.first] using hlo
  · have he : Fin.last s.B = (⟨s.B, by omega⟩ : Fin (s.B+1)) := Fin.ext rfl
    rw [he, s.boundary.last] at hhi
    exact hhi

/-- The forward separation of two actual boundary anchors, in turns. -/
def twoCoreForwardTurn (ρ : ℝ) (s : TwoCoreInput ρ) (i j : Fin s.B) : ℝ :=
  let x := s.boundary.angle ⟨i.val, by omega⟩
  let y := s.boundary.angle ⟨j.val, by omega⟩
  if x ≤ y then (y-x)/(2*Real.pi) else 1+(y-x)/(2*Real.pi)

theorem twoCoreForwardTurn_bounds (ρ : ℝ) (s : TwoCoreInput ρ) (i j : Fin s.B) :
    0 ≤ twoCoreForwardTurn ρ s i j ∧ twoCoreForwardTurn ρ s i j ≤ 1 := by
  let x := s.boundary.angle ⟨i.val, by omega⟩
  let y := s.boundary.angle ⟨j.val, by omega⟩
  have hx := twoCore_boundary_angle_bounds ρ s ⟨i.val, by omega⟩
  have hy := twoCore_boundary_angle_bounds ρ s ⟨j.val, by omega⟩
  have hp : 0 < 2*Real.pi := by positivity
  change 0 ≤ x ∧ x ≤ 2*Real.pi at hx
  change 0 ≤ y ∧ y ≤ 2*Real.pi at hy
  by_cases hxy : x ≤ y
  · have h0 : 0 ≤ (y-x)/(2*Real.pi) := div_nonneg (by linarith) (le_of_lt hp)
    have h1 : (y-x)/(2*Real.pi) ≤ 1 := by
      apply (div_le_iff₀ hp).mpr
      linarith
    simpa [twoCoreForwardTurn, x, y, hxy] using And.intro h0 h1
  · have h0 : -1 ≤ (y-x)/(2*Real.pi) := by
      apply (le_div_iff₀ hp).mpr
      linarith
    have h1 : (y-x)/(2*Real.pi) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hp)
    have hb : 0 ≤ 1+(y-x)/(2*Real.pi) ∧ 1+(y-x)/(2*Real.pi) ≤ 1 := by
      constructor <;> linarith
    simpa [twoCoreForwardTurn, x, y, hxy] using hb

theorem twoCoreForwardTurn_cos (ρ : ℝ) (s : TwoCoreInput ρ) (i j : Fin s.B) :
    Real.cos (s.boundary.angle ⟨j.val, by omega⟩ - s.boundary.angle ⟨i.val, by omega⟩) =
      Real.cos (2*Real.pi*twoCoreForwardTurn ρ s i j) := by
  let x := s.boundary.angle ⟨i.val, by omega⟩
  let y := s.boundary.angle ⟨j.val, by omega⟩
  have he : 2*Real.pi*((y-x)/(2*Real.pi)) = y-x := by field_simp
  by_cases hxy : x ≤ y
  · simp [twoCoreForwardTurn, x, y, hxy, he]
  · have he' : 2*Real.pi*(1+(y-x)/(2*Real.pi)) = (y-x)+2*Real.pi := by
      rw [mul_add, he]
      ring
    simp [twoCoreForwardTurn, x, y, hxy, he', Real.cos_add_two_pi]

end
end DiskCovering.N16.Lower.Classification
