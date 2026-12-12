module

public import Mathlib.Tactic

@[expose] public section

/-! The seven closed continuous angle cells in the two-fan gates cover
their entire domain, including all cut hyperplanes and zero arcs.
This is a real-variable case split, not a finite sample argument. -/

namespace DiskCovering.N22.Lower.Certificates.AngleCells

structure Bound (n : ℕ) where
  index : Fin n
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

abbrev Cell (n : ℕ) := List (Bound n)

def Satisfied {n : ℕ} (scale : ℝ) (x : Fin n → ℝ) (cell : Cell n) : Prop :=
  ∀ b ∈ cell, (b.lower : ℝ)*scale ≤ x b.index ∧ x b.index ≤ (b.upper : ℝ)*scale

def low (i : Fin 16) : Bound 16 := ⟨i, 0, 1⟩
def high (i : Fin 16) : Bound 16 := ⟨i, 1, 2⟩

def twoFanCells (distance : ℕ) : List (Cell 16) :=
  if distance=1 then [[]]
  else if distance=2 then [[low 15], [high 15]]
  else if distance=3 then
    [[high 15], [high 11, low 15], [low 4, low 11, low 15], [high 4, low 11, low 15]]
  else []

theorem twoFanCells_cover (distance : ℕ) (hd : distance=1 ∨ distance=2 ∨ distance=3)
    (A : ℝ) (x : Fin 16 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2*A) :
    ∃ cell ∈ twoFanCells distance, Satisfied A x cell := by
  rcases hd with rfl | rfl | rfl
  · exact ⟨[], by simp [twoFanCells], by simp [Satisfied]⟩
  · by_cases h : x 15 ≤ A
    · refine ⟨[low 15], by simp [twoFanCells], ?_⟩
      simpa [Satisfied, low] using And.intro (hx 15).1 h
    · refine ⟨[high 15], by simp [twoFanCells], ?_⟩
      simpa [Satisfied, high] using And.intro (le_of_lt (lt_of_not_ge h)) (hx 15).2
  · by_cases h15 : A ≤ x 15
    · refine ⟨[high 15], by simp [twoFanCells], ?_⟩
      simpa [Satisfied, high] using And.intro h15 (hx 15).2
    have h15' : x 15 ≤ A := le_of_lt (lt_of_not_ge h15)
    by_cases h11 : A ≤ x 11
    · refine ⟨[high 11, low 15], by simp [twoFanCells], ?_⟩
      simp only [Satisfied, List.mem_cons, forall_eq_or_imp, high, low]
      norm_num
      exact ⟨⟨h11, (hx 11).2⟩, ⟨(hx 15).1, h15'⟩⟩
    have h11' : x 11 ≤ A := le_of_lt (lt_of_not_ge h11)
    by_cases h4 : x 4 ≤ A
    · refine ⟨[low 4, low 11, low 15], by simp [twoFanCells], ?_⟩
      simp only [Satisfied, List.mem_cons, forall_eq_or_imp, low]
      norm_num
      exact ⟨⟨(hx 4).1, h4⟩, ⟨(hx 11).1, h11'⟩, ⟨(hx 15).1, h15'⟩⟩
    · refine ⟨[high 4, low 11, low 15], by simp [twoFanCells], ?_⟩
      simp only [Satisfied, List.mem_cons, forall_eq_or_imp, high, low]
      norm_num
      exact ⟨⟨(lt_of_not_ge h4).le, (hx 4).2⟩,
        ⟨(hx 11).1, h11'⟩, ⟨(hx 15).1, h15'⟩⟩

end DiskCovering.N22.Lower.Certificates.AngleCells
