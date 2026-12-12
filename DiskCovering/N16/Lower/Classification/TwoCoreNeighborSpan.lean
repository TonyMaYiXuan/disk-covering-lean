module

public import DiskCovering.N16.Lower.Classification.Geometry
public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.TwoCoreShortCapWidth
public import DiskCovering.N16.Lower.Classification.TwoCoreNodes
public import DiskCovering.N16.Lower.Classification.TwoCoreFanPrice
public import DiskCovering.N16.Lower.Classification.TwoCoreArcBudget

@[expose] public section

/-! The upper fan-length bound only needs two actual faces meeting at the
same inner site. Both arcs of the original boundary are charged. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

theorem twoCore_forwardTurn_point (ρ : ℝ) (s : TwoCoreInput ρ) (a b : Fin s.B) :
    boundaryPoint (twoCoreBoundaryTurn ρ s a.val + twoCoreForwardTurn ρ s a b) =
      boundaryPoint (twoCoreBoundaryTurn ρ s b.val) := by
  rw [twoCore_forwardTurn_eq_lift]
  split_ifs
  · rw [show twoCoreBoundaryTurn ρ s a.val +
        (twoCoreBoundaryTurn ρ s b.val - twoCoreBoundaryTurn ρ s a.val + 1) =
        twoCoreBoundaryTurn ρ s b.val + 1 by ring, boundaryPoint_period_one]
  · congr 1
    ring

private theorem sixRod_two_short_sides_impossible (ρ u width : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (Input.forceUpper : ℝ))
    (hw : 0 ≤ width ∧ width ≤ 1)
    (hfirst : width ≤ 6*(9974/100000 : ℝ))
    (hsecond : 1-width ≤ 6*(9974/100000 : ℝ))
    (hrod : length (vsub (boundaryPoint u) (boundaryPoint (u+width))) ≤ 6*ρ) :
    False := by
  have h₁ := sixRod_shortArc ρ u (u+width) hρ0 hρ
    (by linarith [hw.1]) (by linarith [hw.2]) (by linarith) hrod
  have hrod' : length (vsub (boundaryPoint (u+width)) (boundaryPoint (u+1))) ≤ 6*ρ := by
    rw [boundaryPoint_period_one,length_vsub_swap]
    exact hrod
  have h₂ := sixRod_shortArc ρ (u+width) (u+1) hρ0 hρ
    (by linarith [hw.2]) (by linarith [hw.1]) (by linarith) hrod'
  linarith

/-- If two boundary owners have a common face-neighbor, their left anchor
and either anchor of the second owner cannot cut the boundary into two
arcs of at most six original gaps each. -/
theorem twoCore_common_neighbor_not_two_six_gaps (ρ : ℝ) (s : TwoCoreInput ρ)
    (a b : Fin s.B) (x : Fin 16) (h₁ h₂ : Fin s.faces.length)
    (ha : a.val ∈ faceVertices (s.faces.get h₁))
    (hxa : x.val ∈ faceVertices (s.faces.get h₁))
    (hb : b.val ∈ faceVertices (s.faces.get h₂))
    (hxb : x.val ∈ faceVertices (s.faces.get h₂))
    (right : Bool) (m : ℕ) (hm : 0 < m) (hm₁ : m ≤ 6) (hm₂ : s.B-m ≤ 6)
    (hindex : (finRotate s.B)^[m] a = if right then next b else b) : False := by
  let d := (finRotate s.B)^[m] a
  let cap := twoCoreOwnerBlockSet ρ s a m
  let width := ∑ k ∈ cap, twoCoreArc ρ s k
  let u := twoCoreBoundaryTurn ρ s a.val
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  have hwidth : width = twoCoreForwardTurn ρ s a d :=
    twoCoreOwnerBlock_forward ρ s a m hm (by omega)
  have hw : 0 ≤ width ∧ width ≤ 1 := by rw [hwidth]; exact twoCoreForwardTurn_bounds ρ s a d
  have hcap : cap.card = m := twoCoreOwnerBlock_card ρ s a m (by omega)
  have hfirst : width ≤ 6*(9974/100000 : ℝ) := by
    calc
      width ≤ ∑ _k ∈ cap, (9974/100000 : ℝ) :=
        Finset.sum_le_sum (fun k _ => (twoCoreArc_bounds ρ s k).2)
      _ = (m : ℝ)*(9974/100000) := by simp [hcap]
      _ ≤ _ := by gcongr; exact_mod_cast hm₁
  have hlower := twoCore_selected_arc_lower ρ s cap
  rw [hcap] at hlower
  have hm₂' : ((s.B-m : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hm₂
  have hsecond : 1-width ≤ 6*(9974/100000 : ℝ) := by
    change 1-((s.B-m : ℕ) : ℝ)*(9974/100000) ≤ width at hlower
    linarith
  let ia : Fin 16 := ⟨a.val,lt_of_lt_of_le a.isLt s.boundary_le⟩
  let ib : Fin 16 := ⟨b.val,lt_of_lt_of_le b.isLt s.boundary_le⟩
  have hleft : length (vsub (boundaryPoint u) (s.centers ia)) ≤ ρ := by
    simpa [u,ia,twoCoreBoundaryTurn,show a.val ≤ s.B by omega,twoCoreAnchorTurn,
      boundaryPoint_radian] using s.boundary.left_rod a
  have hright : length (vsub (s.centers ib) (boundaryPoint (u+width))) ≤ ρ := by
    rw [length_vsub_swap,hwidth]
    change length (vsub (boundaryPoint (twoCoreBoundaryTurn ρ s a.val +
      twoCoreForwardTurn ρ s a d)) (s.centers ib)) ≤ ρ
    rw [twoCore_forwardTurn_point]
    have hd : d = if right then next b else b := hindex
    rw [hd]
    cases right
    · simpa [twoCoreBoundaryTurn,show b.val ≤ s.B by omega,twoCoreAnchorTurn,
        boundaryPoint_radian,ib] using s.boundary.left_rod b
    · simpa [twoCoreBoundaryTurn,show (next b).val ≤ s.B by omega,twoCoreAnchorTurn,
        boundaryPoint_radian,ib,← twoCore_next_anchor ρ s b] using s.boundary.right_rod b
  have hax := twoCore_face_pair_distance ρ s ia x h₁ ha hxa
  have hxb' := twoCore_face_pair_distance ρ s x ib h₂ hxb hb
  apply sixRod_two_short_sides_impossible ρ u width s.radius_nonneg
    (force_upper_of_below_radius s.radius_lt) hw hfirst hsecond
  linarith [length_vsub_triangle (boundaryPoint u) (s.centers ia) (boundaryPoint (u+width)),
    length_vsub_triangle (s.centers ia) (s.centers x) (boundaryPoint (u+width)),
    length_vsub_triangle (s.centers x) (s.centers ib) (boundaryPoint (u+width))]

end
end DiskCovering.N16.Lower.Classification
