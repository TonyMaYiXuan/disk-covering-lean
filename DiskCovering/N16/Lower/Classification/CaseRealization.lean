module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.RodTable
public import DiskCovering.Exact.Root.ClosedBox

@[expose] public section

namespace DiskCovering.N16.Classification

noncomputable section

theorem case_boundary_le_sixteen (k : Fin 176) : Classification.Input.caseBoundary k ≤ 16 := by
  revert k
  decide +kernel

def caseGap (k : Fin 176) (u : Fin 16 → ℝ) (i : Fin 16) : ℝ :=
  if hnext : i.val+1 < Classification.Input.caseBoundary k then
    u ⟨i.val+1,by
      have : Classification.Input.caseBoundary k ≤ 16 := case_boundary_le_sixteen k
      omega⟩-u i
  else 1-u i

def caseDifference (k : Fin 176) (i j : Fin 16) : ℝ :=
  ((((Classification.Input.caseDifferenceNumerators k).getD i.val []).getD j.val 0 : ℤ) : ℝ)/100000

def CaseAngularDomain (k : Fin 176) (u : Fin 16 → ℝ) : Prop :=
  u 0 = 0 ∧
  (∀ i : Fin 16, i.val < Classification.Input.caseBoundary k →
    0 ≤ u i ∧ u i ≤ 1 ∧ 0 ≤ caseGap k u i ∧
      caseGap k u i ≤ (Classification.Input.gapCapTurns : ℝ)) ∧
  (∀ i j : Fin 16, i.val < Classification.Input.caseBoundary k →
    j.val < Classification.Input.caseBoundary k → u j-u i ≤ caseDifference k i j)

def caseBoundaryRestriction (k : Fin 176) (u : Fin 16 → ℝ) :
    Fin (Classification.Input.caseBoundary k) → ℝ :=
  fun i => u ⟨i.val, by
    have hB := case_boundary_le_sixteen k
    omega⟩

def CaseRootBox (k : Fin 176) : ClosedBox (Classification.Input.caseBoundary k) :=
  { lower := fun i => -caseDifference k ⟨i.val, by
      have hB := case_boundary_le_sixteen k
      omega⟩ 0
    upper := fun i => caseDifference k 0 ⟨i.val, by
      have hB := case_boundary_le_sixteen k
      omega⟩ }

set_option maxRecDepth 100000 in
theorem case_angular_in_root_box
    (k : Fin 176) (u : Fin 16 → ℝ)
    (h : CaseAngularDomain k u) :
    (CaseRootBox k).Contains (caseBoundaryRestriction k u) := by
  intro i
  let j : Fin 16 := ⟨i.val, by
    have hBfun : ∀ k : Fin 176, Classification.Input.caseBoundary k ≤ 16 := by
      decide
    have hB := hBfun k
    omega⟩
  let z : Fin 16 := ⟨0, by
    have hBfun : ∀ k : Fin 176, 11 ≤ Classification.Input.caseBoundary k := by
      decide
    have hB := hBfun k
    omega⟩
  have hi : j.val < Classification.Input.caseBoundary k := by
    exact i.isLt
  have hz : z.val < Classification.Input.caseBoundary k := by
    have hBfun : ∀ k : Fin 176, 11 ≤ Classification.Input.caseBoundary k := by
      decide
    have hB := hBfun k
    change 0 < Classification.Input.caseBoundary k
    omega
  have hup := h.2.2 z j hz hi
  have hlo := h.2.2 j z hi hz
  have hu0 := h.1
  have hz0 : u z = 0 := by simpa [z] using hu0
  have hlo' : -caseDifference k j z ≤ u j := by
    nlinarith [hlo, hz0]
  have hup' : u j ≤ caseDifference k z j := by
    nlinarith [hup, hz0]
  constructor
  · simpa [CaseRootBox, caseBoundaryRestriction, j, z] using hlo'
  · simpa [CaseRootBox, caseBoundaryRestriction, j, z] using hup'

/-! Difference inequalities also tighten every split box.  These two lemmas
are the semantic bridge used by the generated leaf-box bindings; they only
use the active coordinates of `CaseAngularDomain`. -/
theorem case_difference_lower
    (k : Fin 176) (u : Fin 16 → ℝ) (h : CaseAngularDomain k u)
    (b : ClosedBox (Classification.Input.caseBoundary k))
    (hb : b.Contains (caseBoundaryRestriction k u))
    (i j : Fin (Classification.Input.caseBoundary k)) :
    b.lower i - caseDifference k
        ⟨j.val, by
          have hj := j.isLt
          have hB := case_boundary_le_sixteen k
          omega⟩ ⟨i.val, by
          have hi := i.isLt
          have hB := case_boundary_le_sixteen k
          omega⟩ ≤
      caseBoundaryRestriction k u j := by
  let ii : Fin 16 := ⟨i.val, by
    have hB := case_boundary_le_sixteen k
    omega⟩
  let jj : Fin 16 := ⟨j.val, by
    have hB := case_boundary_le_sixteen k
    omega⟩
  have hd := h.2.2 jj ii (by exact j.isLt) (by exact i.isLt)
  have hi := (hb i).1
  dsimp [caseBoundaryRestriction, ii, jj] at hd hi ⊢
  linarith

theorem case_difference_upper
    (k : Fin 176) (u : Fin 16 → ℝ) (h : CaseAngularDomain k u)
    (b : ClosedBox (Classification.Input.caseBoundary k))
    (hb : b.Contains (caseBoundaryRestriction k u))
    (i j : Fin (Classification.Input.caseBoundary k)) :
    caseBoundaryRestriction k u j ≤
      b.upper i + caseDifference k
        ⟨i.val, by
          have hi := i.isLt
          have hB := case_boundary_le_sixteen k
          omega⟩ ⟨j.val, by
          have hj := j.isLt
          have hB := case_boundary_le_sixteen k
          omega⟩ := by
  let ii : Fin 16 := ⟨i.val, by
    have hB := case_boundary_le_sixteen k
    omega⟩
  let jj : Fin 16 := ⟨j.val, by
    have hB := case_boundary_le_sixteen k
    omega⟩
  have hd := h.2.2 ii jj (by exact i.isLt) (by exact j.isLt)
  have hi := (hb i).2
  dsimp [caseBoundaryRestriction, ii, jj] at hd hi ⊢
  linarith

/-- The enlarged necessary model intentionally permits repeated centers and
places no Voronoi, symmetry, or proximity condition on the free points. -/
def CaseRealization (k : Fin 176) (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ CaseAngularDomain k u ∧
  (∀ i : Fin 16, i.val < Classification.Input.caseBoundary k →
    z i.val = (Real.cos (2*Real.pi*u i),Real.sin (2*Real.pi*u i))) ∧
  (∀ e ∈ auxiliary (Classification.Input.caseBoundary k) (Classification.Input.caseFaces k),
    length (vsub (z e.1) (z e.2)) ≤ ρ)

/-- Includes general position, irredundancy, padding to sixteen centers,
necessary metric branches, safe pruning, and complete census semantics. -/
theorem case_boundary_ge_eleven (k : Fin 176) :
    11 ≤ Classification.Input.caseBoundary k := by
  revert k
  decide +kernel

theorem case_realization_boundary_unit
    (k : Fin 176) (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ)
    (h : CaseRealization k u z ρ) :
    z 0 = (1,0) ∧
      ∀ i : Fin (Classification.Input.caseBoundary k), length (z i.val) = 1 := by
  have hB := case_boundary_ge_eleven k
  have hB16 := case_boundary_le_sixteen k
  have hB0 : 0 < Classification.Input.caseBoundary k := by omega
  have hu0 := h.2.1.1
  have hz0 := h.2.2.1 (⟨0, by omega⟩ : Fin 16) (by omega)
  refine ⟨?_, ?_⟩
  · rw [hz0]
    simp [hu0]
  · intro i
    have hzi := h.2.2.1 (⟨i.val, by omega⟩ : Fin 16) i.isLt
    rw [hzi]
    dsimp [length, sqNorm]
    rw [Real.cos_sq_add_sin_sq]
    norm_num

end
end DiskCovering.N16.Classification
