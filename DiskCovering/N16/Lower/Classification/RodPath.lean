module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
public import DiskCovering.N16.Lower.Classification.BoundaryRodCap
public import DiskCovering.N16.Lower.Classification.SmallCycle
public import DiskCovering.N16.Lower.Classification.TwoCoreArc

@[expose] public section

/-! Actual rod-path lengths transport to the certified short-arc bounds. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap vsub)

open DiskCovering.N16.Root

open scoped BigOperators
open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Actual boundary radians and the certificate's turns denote the same
    point, with no extra rotation or rounded angle. -/
theorem boundaryPoint_radian (θ : ℝ) :
    boundaryPoint (θ/(2*Real.pi)) = circlePoint θ := by
  have h : 2*Real.pi*(θ/(2*Real.pi)) = θ := by field_simp
  simp [boundaryPoint, Geometry.UnitDiskVoronoi.boundaryPoint, circlePoint, h]

def twoCoreAnchorTurn (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin (s.B+1)) : ℝ :=
  s.boundary.angle i/(2*Real.pi)

theorem twoCoreArc_eq_turn_gap (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    twoCoreArc ρ s i = twoCoreAnchorTurn ρ s ⟨i.val+1, by omega⟩ -
      twoCoreAnchorTurn ρ s ⟨i.val, by omega⟩ := by
  dsimp [twoCoreArc, twoCoreAnchorTurn]
  ring

theorem twoCore_left_anchor_turn_rod (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    length (vsub (boundaryPoint (twoCoreAnchorTurn ρ s ⟨i.val, by omega⟩))
      (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)) ≤ ρ := by
  simpa [twoCoreAnchorTurn, boundaryPoint_radian] using s.boundary.left_rod i

theorem twoCore_right_anchor_turn_rod (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    length (vsub (boundaryPoint (twoCoreAnchorTurn ρ s ⟨i.val+1, by omega⟩))
      (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)) ≤ ρ := by
  simpa [twoCoreAnchorTurn, boundaryPoint_radian] using s.boundary.right_rod i

theorem rodPath_distance (p : ℕ → Point) (n : ℕ) (ρ : ℝ)
    (hrod : ∀ i < n, length (vsub (p (i+1)) (p i)) ≤ ρ) :
    length (vsub (p n) (p 0)) ≤ n*ρ :=
  Geometry.FiniteComplex.FiniteRodArc.rodPath_distance p n ρ hrod

theorem fourRod_path_shortArc (p : ℕ → Point) (n : ℕ) (ρ u v : ℝ) (hn : n ≤ 4)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (Input.forceUpper : ℝ))
    (hδ0 : 0 ≤ v-u) (hδ1 : v-u ≤ 1) (hbranch : v-u < 1-21143/100000)
    (hfirst : p 0 = boundaryPoint u) (hlast : p n = boundaryPoint v)
    (hrod : ∀ i < n, length (vsub (p (i+1)) (p i)) ≤ ρ) :
    v-u < 21143/100000 := by
  have h := rodPath_distance p n ρ hrod
  rw [hlast, hfirst, length_vsub_swap] at h
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have h' : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ 4*ρ :=
    h.trans (mul_le_mul_of_nonneg_right hn' hρ0)
  exact fourRod_shortArc ρ u v hρ0 hρ hδ0 hδ1 hbranch h'

theorem sixRod_path_shortArc (p : ℕ → Point) (n : ℕ) (ρ u v : ℝ) (hn : n ≤ 6)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (Input.forceUpper : ℝ))
    (hδ0 : 0 ≤ v-u) (hδ1 : v-u ≤ 1) (hbranch : v-u < 1-37566/100000)
    (hfirst : p 0 = boundaryPoint u) (hlast : p n = boundaryPoint v)
    (hrod : ∀ i < n, length (vsub (p (i+1)) (p i)) ≤ ρ) :
    v-u < 37566/100000 := by
  have h := rodPath_distance p n ρ hrod
  rw [hlast, hfirst, length_vsub_swap] at h
  have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
  have h' : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ 6*ρ :=
    h.trans (mul_le_mul_of_nonneg_right hn' hρ0)
  exact sixRod_shortArc ρ u v hρ0 hρ hδ0 hδ1 hbranch h'

end
end DiskCovering.N16.Lower.Classification
