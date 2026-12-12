module

public import DiskCovering.N16.Lower.Classification.TwoCoreLPrice
public import DiskCovering.N16.Lower.Classification.TwoCoreNonzero

@[expose] public section

/-! The actual three-face unit fan has one net angular capacity. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

/-- Three vertices in one real supported face have a common angular window,
so signed increments telescope without a choice of angle lift. -/
theorem twoCore_face_detour (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (x y z : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hx : x.val ∈ faceVertices (s.faces.get h))
    (hy : y.val ∈ faceVertices (s.faces.get h))
    (hz : z.val ∈ faceVertices (s.faces.get h)) :
    signedIncrement (s.centers x) (s.centers z) =
      signedIncrement (s.centers x) (s.centers y) +
      signedIncrement (s.centers y) (s.centers z) := by
  let q := pointComplex (circlePoint (s.boundary.angle ⟨i.val, by omega⟩))
  have hqnorm : ‖q‖ = 1 := pointComplex_circle_norm _
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hqnorm]; norm_num)
  have hx0 := pointComplex_ne_zero (twoCore_face_site_nonzero ρ s i x h hi hx)
  have hy0 := pointComplex_ne_zero (twoCore_face_site_nonzero ρ s i y h hi hy)
  have hz0 := pointComplex_ne_zero (twoCore_face_site_nonzero ρ s i z h hi hz)
  have hxq := twoCore_left_anchor_arg ρ s i x h hi hx
    (twoCore_face_site_nonzero ρ s i x h hi hx)
  have hyq := twoCore_left_anchor_arg ρ s i y h hi hy
    (twoCore_face_site_nonzero ρ s i y h hi hy)
  have hzq := twoCore_left_anchor_arg ρ s i z h hi hz
    (twoCore_face_site_nonzero ρ s i z h hi hz)
  change |Complex.arg (pointComplex (s.centers x) / q)| < 2*Real.pi/5 at hxq
  change |Complex.arg (pointComplex (s.centers y) / q)| < 2*Real.pi/5 at hyq
  change |Complex.arg (pointComplex (s.centers z) / q)| < 2*Real.pi/5 at hzq
  have hxy := signedIncrement_eq_arg_sub hx0 hy0 hq hxq hyq
  have hyz := signedIncrement_eq_arg_sub hy0 hz0 hq hyq hzq
  have hxz := signedIncrement_eq_arg_sub hx0 hz0 hq hxq hzq
  change Complex.arg (pointComplex (s.centers z) / pointComplex (s.centers x)) =
    Complex.arg (pointComplex (s.centers y) / pointComplex (s.centers x)) +
    Complex.arg (pointComplex (s.centers z) / pointComplex (s.centers y))
  linarith

/-- Any two sites in the same actual face are joined by at most two rods. -/
theorem twoCore_face_pair_distance (ρ : ℝ) (s : TwoCoreInput ρ)
    (x y : Fin 16) (h : Fin s.faces.length)
    (hx : x.val ∈ faceVertices (s.faces.get h))
    (hy : y.val ∈ faceVertices (s.faces.get h)) :
    length (vsub (s.centers x) (s.centers y)) ≤ 2*ρ := by
  have ht := length_vsub_triangle (s.centers x) (s.witness h) (s.centers y)
  have hx' := s.witness_rods h x hx
  have hy' := s.witness_rods h y hy
  rw [length_vsub_swap] at hx'
  linarith

private theorem abs_signedIncrement_angle {x y : Point}
    (hx : x ≠ (0,0)) (hy : y ≠ (0,0)) :
    |signedIncrement x y| = angle (pointComplex y) (pointComplex x) := by
  unfold signedIncrement
  exact (Complex.angle_eq_abs_arg (pointComplex_ne_zero hy) (pointComplex_ne_zero hx)).symm

/-- The actual middle-face witness provides the same `r` cone for both
owners, so the three face detours reduce to four actual cone angles. -/
theorem twoCore_unit_fan_angle_bound (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (u v w : Fin 16)
    (h₁ h₂ h₃ : Fin s.faces.length)
    (h₁b : ib.val ∈ faceVertices (s.faces.get h₁))
    (h₁u : u.val ∈ faceVertices (s.faces.get h₁))
    (h₁v : v.val ∈ faceVertices (s.faces.get h₁))
    (h₂b : ib.val ∈ faceVertices (s.faces.get h₂))
    (h₂c : ic.val ∈ faceVertices (s.faces.get h₂))
    (h₂v : v.val ∈ faceVertices (s.faces.get h₂))
    (h₃c : ic.val ∈ faceVertices (s.faces.get h₃))
    (h₃v : v.val ∈ faceVertices (s.faces.get h₃))
    (h₃w : w.val ∈ faceVertices (s.faces.get h₃)) :
    let b : Fin 16 := ⟨ib.val, lt_of_lt_of_le ib.isLt s.boundary_le⟩
    let c : Fin 16 := ⟨ic.val, lt_of_lt_of_le ic.isLt s.boundary_le⟩
    let p := s.witness h₂
    |signedIncrement (s.centers u) (s.centers v) +
      signedIncrement (s.centers v) (s.centers w)| ≤
      angle (pointComplex (s.centers u)) (pointComplex (s.centers b)) +
      angle (pointComplex p) (pointComplex (s.centers b)) +
      angle (pointComplex (s.centers w)) (pointComplex (s.centers c)) +
      angle (pointComplex p) (pointComplex (s.centers c)) := by
  let b : Fin 16 := ⟨ib.val, lt_of_lt_of_le ib.isLt s.boundary_le⟩
  let c : Fin 16 := ⟨ic.val, lt_of_lt_of_le ic.isLt s.boundary_le⟩
  let p := s.witness h₂
  have hb₁ : b.val ∈ faceVertices (s.faces.get h₁) := h₁b
  have hb₂ : b.val ∈ faceVertices (s.faces.get h₂) := h₂b
  have hc₂ : c.val ∈ faceVertices (s.faces.get h₂) := h₂c
  have hc₃ : c.val ∈ faceVertices (s.faces.get h₃) := h₃c
  have hu0 := twoCore_face_site_nonzero ρ s ib u h₁ h₁b h₁u
  have hb0 := twoCore_face_site_nonzero ρ s ib b h₁ h₁b hb₁
  have hc0 := twoCore_face_site_nonzero ρ s ic c h₃ h₃c hc₃
  have hw0 := twoCore_face_site_nonzero ρ s ic w h₃ h₃c h₃w
  have hdet₁ := twoCore_face_detour ρ s ib u b v h₁ h₁b h₁u hb₁ h₁v
  have hdet₂ := twoCore_face_detour ρ s ib b v c h₂ h₂b hb₂ h₂v hc₂
  have hdet₃ := twoCore_face_detour ρ s ic v c w h₃ h₃c h₃v hc₃ h₃w
  have hnet : signedIncrement (s.centers u) (s.centers v) +
      signedIncrement (s.centers v) (s.centers w) =
      signedIncrement (s.centers u) (s.centers b) +
      signedIncrement (s.centers b) (s.centers c) +
      signedIncrement (s.centers c) (s.centers w) := by linarith
  dsimp only
  rw [hnet]
  have hsum := abs_add_le (signedIncrement (s.centers u) (s.centers b) +
    signedIncrement (s.centers b) (s.centers c)) (signedIncrement (s.centers c) (s.centers w))
  have hsum' := abs_add_le (signedIncrement (s.centers u) (s.centers b))
    (signedIncrement (s.centers b) (s.centers c))
  rw [abs_signedIncrement_angle hc0 hw0] at hsum
  rw [abs_signedIncrement_angle hu0 hb0, abs_signedIncrement_angle hb0 hc0] at hsum'
  have htri := angle_le_angle_add_angle (pointComplex (s.centers c)) (pointComplex p)
    (pointComplex (s.centers b))
  have hcomm₁ := angle_comm (pointComplex (s.centers b)) (pointComplex (s.centers u))
  have hcomm₂ := angle_comm (pointComplex (s.centers c)) (pointComplex p)
  linarith


/-- The three actual faces `{u,b,v}`, `{b,v,c}`, `{v,c,w}` give an
L-price bound on the net increment across the two inner edges. Both prices
use the very same real middle-face witness and actual boundary arcs. -/
theorem twoCore_unit_fan_net_price (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (u v w : Fin 16)
    (h₁ h₂ h₃ : Fin s.faces.length)
    (h₁b : ib.val ∈ faceVertices (s.faces.get h₁))
    (h₁u : u.val ∈ faceVertices (s.faces.get h₁))
    (h₁v : v.val ∈ faceVertices (s.faces.get h₁))
    (h₂b : ib.val ∈ faceVertices (s.faces.get h₂))
    (h₂c : ic.val ∈ faceVertices (s.faces.get h₂))
    (h₂v : v.val ∈ faceVertices (s.faces.get h₂))
    (h₃c : ic.val ∈ faceVertices (s.faces.get h₃))
    (h₃v : v.val ∈ faceVertices (s.faces.get h₃))
    (h₃w : w.val ∈ faceVertices (s.faces.get h₃)) :
    |signedIncrement (s.centers u) (s.centers v) +
      signedIncrement (s.centers v) (s.centers w)| <
      2*Real.pi*(5266/10000-(3/5)*(twoCoreArc ρ s ib + twoCoreArc ρ s ic)) := by
  let b : Fin 16 := ⟨ib.val, lt_of_lt_of_le ib.isLt s.boundary_le⟩
  let c : Fin 16 := ⟨ic.val, lt_of_lt_of_le ic.isLt s.boundary_le⟩
  let p := s.witness h₂
  have hb₁ : b.val ∈ faceVertices (s.faces.get h₁) := h₁b
  have hb₂ : b.val ∈ faceVertices (s.faces.get h₂) := h₂b
  have hc₂ : c.val ∈ faceVertices (s.faces.get h₂) := h₂c
  have hc₃ : c.val ∈ faceVertices (s.faces.get h₃) := h₃c
  have hub : length (vsub (s.centers u) (s.centers b)) ≤ 2*ρ :=
    twoCore_face_pair_distance ρ s u b h₁ h₁u hb₁
  have hwc : length (vsub (s.centers w) (s.centers c)) ≤ 2*ρ :=
    twoCore_face_pair_distance ρ s w c h₃ h₃w hc₃
  have hpb : length (vsub p (s.centers b)) ≤ ρ := s.witness_rods h₂ b hb₂
  have hpc : length (vsub p (s.centers c)) ≤ ρ := s.witness_rods h₂ c hc₂
  have hlb := twoCore_price_L_cones ρ s ib (s.centers u) p hub hpb
  have hlc := twoCore_price_L_cones ρ s ic (s.centers w) p hwc hpc
  have hnet := twoCore_unit_fan_angle_bound ρ s ib ic u v w h₁ h₂ h₃
    h₁b h₁u h₁v h₂b h₂c h₂v h₃c h₃v h₃w
  dsimp only at hnet
  linarith

end
end DiskCovering.N16.Lower.Classification
