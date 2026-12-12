module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.TwoCoreFanPrice
public import DiskCovering.N16.Lower.Classification.BoundaryRodCap

@[expose] public section

/-! Four actual rods bound the exposed width of a shared-owner face. -/

namespace DiskCovering.N16.Lower.Classification
open Root (exactRoot)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- The path from one owner's left boundary anchor to another owner's right
boundary anchor uses their common actual face witness and four radius rods. -/
theorem twoCore_shared_face_anchor_distance (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (h : Fin s.faces.length)
    (hb : ib.val ∈ faceVertices (s.faces.get h))
    (hc : ic.val ∈ faceVertices (s.faces.get h)) :
    length (vsub (circlePoint (s.boundary.angle ⟨ib.val, by omega⟩))
      (circlePoint (s.boundary.angle ⟨ic.val+1, by omega⟩))) ≤ 4*ρ := by
  let b : Fin 16 := ⟨ib.val, lt_of_lt_of_le ib.isLt s.boundary_le⟩
  let c : Fin 16 := ⟨ic.val, lt_of_lt_of_le ic.isLt s.boundary_le⟩
  let q := circlePoint (s.boundary.angle ⟨ib.val, by omega⟩)
  let t := circlePoint (s.boundary.angle ⟨ic.val+1, by omega⟩)
  have hqb : length (vsub q (s.centers b)) ≤ ρ := s.boundary.left_rod ib
  have hpc : length (vsub (s.witness h) (s.centers c)) ≤ ρ := s.witness_rods h c hc
  have hbp : length (vsub (s.centers b) (s.witness h)) ≤ ρ := by
    rw [length_vsub_swap]
    exact s.witness_rods h b hb
  have hct : length (vsub (s.centers c) t) ≤ ρ := by
    rw [length_vsub_swap]
    exact s.boundary.right_rod ic
  have h₁ := length_vsub_triangle q (s.centers b) t
  have h₂ := length_vsub_triangle (s.centers b) (s.witness h) t
  have h₃ := length_vsub_triangle (s.witness h) (s.centers c) t
  change length (vsub q t) ≤ 4*ρ
  linarith

/-- A real common face gives the sharp four-rod width bound on the selected
short branch; no discrete ear case or numerical comparison is assumed. -/
theorem twoCore_shared_face_short_width (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (h : Fin s.faces.length)
    (hb : ib.val ∈ faceVertices (s.faces.get h))
    (hc : ic.val ∈ faceVertices (s.faces.get h))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hbranch : a < 1-21143/100000)
    (hangle : Real.cos (s.boundary.angle ⟨ic.val+1, by omega⟩ -
        s.boundary.angle ⟨ib.val, by omega⟩) = Real.cos (2*Real.pi*a)) :
    a < 21143/100000 := by
  let θb := s.boundary.angle ⟨ib.val, by omega⟩
  let θc := s.boundary.angle ⟨ic.val+1, by omega⟩
  let q := circlePoint θb
  let t := circlePoint θc
  have hrod := twoCore_shared_face_anchor_distance ρ s ib ic h hb hc
  change length (vsub q t) ≤ 4*ρ at hrod
  have hcos : Real.cos (θc-θb) = Real.cos (2*Real.pi*a) := hangle
  have hcos' := Real.cos_sub θc θb
  have hb1 := Real.cos_sq_add_sin_sq θb
  have hc1 := Real.cos_sq_add_sin_sq θc
  have hdouble := Real.cos_two_mul_eq_one_sub (Real.pi*a)
  have he : 2*(Real.pi*a) = 2*Real.pi*a := by ring
  rw [he] at hdouble
  have hsq : length (vsub q t)^2 = 4*(Real.sin (Real.pi*a))^2 := by
    rw [length_sq]
    dsimp [sqNorm, vsub, q, t, circlePoint]
    nlinarith
  have hsin0 : 0 ≤ Real.sin (Real.pi*a) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hlen0 := length_nonneg (vsub q t)
  have hsinLen : 2*Real.sin (Real.pi*a) ≤ length (vsub q t) := by nlinarith
  have hρ : ρ ≤ (Input.forceUpper : ℝ) := by
    have h := s.radius_lt.trans exactRoot.radius_lt_force_upper
    simpa [Input.forceUpper] using le_of_lt h
  have hm := fourRod_sine_margin
  have hρ4 := mul_le_mul_of_nonneg_left hρ (show (0 : ℝ) ≤ 4 by norm_num)
  have hsin : Real.sin (Real.pi*a) < Real.sin (Real.pi*(21143/100000)) := by linarith
  exact shortArc_of_sine (21143/100000) a (by norm_num) (by norm_num)
    ha0 ha1 hbranch hsin

end
end DiskCovering.N16.Lower.Classification
