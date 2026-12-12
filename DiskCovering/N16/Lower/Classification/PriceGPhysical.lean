module

public import DiskCovering.N16.Lower.Classification.PriceGFull

@[expose] public section

/-! Construct the full physical boundary footprint of an actual owner. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm unitDisk_iff vsub)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

/-- A center in the unit disk that reaches the unit circle has two exact
radius-`r` footprint endpoints. The half-angle is determined by the real
center norm and the actual radius, not by a rounded radial surrogate. -/
theorem physical_footprint_endpoints (r : ℝ) (b : Point) (θ : ℝ)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (hb : inUnitDisk b)
    (hanchor : length (vsub (circlePoint θ) b) ≤ r) :
    let R := length b
    let d := Real.arccos ((1+R^2-r^2)/(2*R))
    let φ := Complex.arg (pointComplex b)
    0 ≤ d ∧ d ≤ Real.pi/2 ∧
    length (vsub (circlePoint (φ-d)) b) ≤ r ∧
    length (vsub (circlePoint (φ+d)) b) ≤ r := by
  let R := length b
  let z := pointComplex b
  let φ := Complex.arg z
  let X := (1+R^2-r^2)/(2*R)
  let d := Real.arccos X
  have hq : length (circlePoint θ) = 1 := by
    have hn := pointComplex_circle_norm θ
    rw [pointComplex_norm] at hn
    exact hn
  have ht := length_vsub_triangle (circlePoint θ) b (0,0)
  have ht' : length (circlePoint θ) ≤ length (vsub (circlePoint θ) b)+R := by
    simpa [R, vsub] using ht
  have hRlower : 1-r ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hRle : R ≤ 1 := by
    have hR2 := length_sq b
    have hbn := (unitDisk_iff b).mp hb
    dsimp [R] at *
    nlinarith [length_nonneg b]
  have hRnorm : ‖z‖ = R := pointComplex_norm b
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hRnorm]; exact ne_of_gt hR0)
  have hX0 : 0 ≤ X := by
    dsimp [X]
    apply div_nonneg
    · nlinarith [sq_nonneg R]
    · positivity
  have hX1 : X ≤ 1 := by
    dsimp [X]
    apply (div_le_iff₀ (show 0 < 2*R by positivity)).mpr
    have hprod : 0 ≤ (r-(1-R))*(r+(1-R)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hd0 : 0 ≤ d := Real.arccos_nonneg X
  have hdHalf : d ≤ Real.pi/2 := Real.arccos_le_pi_div_two.mpr hX0
  have hdcos : Real.cos d = X := Real.cos_arccos (by linarith) hX1
  have hXeq : 2*R*X = 1+R^2-r^2 := by
    dsimp [X]
    field_simp [ne_of_gt hR0]
  have hrcos : R*Real.cos φ = b.1 := by
    have hh := Complex.cos_arg hz
    change Real.cos φ = b.1/‖z‖ at hh
    rw [hRnorm] at hh
    rw [hh]
    field_simp [ne_of_gt hR0]
  have hrsin : R*Real.sin φ = b.2 := by
    have hh := Complex.sin_arg z
    change Real.sin φ = b.2/‖z‖ at hh
    rw [hRnorm] at hh
    rw [hh]
    field_simp [ne_of_gt hR0]
  have hdotMinus : Real.cos (φ-d)*b.1+Real.sin (φ-d)*b.2 = R*Real.cos d := by
    rw [Real.cos_sub, Real.sin_sub, ← hrcos, ← hrsin]
    calc
      _ = R*(Real.cos φ^2+Real.sin φ^2)*Real.cos d := by ring
      _ = R*Real.cos d := by rw [Real.cos_sq_add_sin_sq]; ring
  have hdotPlus : Real.cos (φ+d)*b.1+Real.sin (φ+d)*b.2 = R*Real.cos d := by
    rw [Real.cos_add, Real.sin_add, ← hrcos, ← hrsin]
    calc
      _ = R*(Real.cos φ^2+Real.sin φ^2)*Real.cos d := by ring
      _ = R*Real.cos d := by rw [Real.cos_sq_add_sin_sq]; ring
  have hnorm : b.1^2+b.2^2 = R^2 := by
    have hh := length_sq b
    change R^2 = b.1^2+b.2^2 at hh
    exact hh.symm
  have hdist (ψ : ℝ) : sqNorm (vsub (circlePoint ψ) b) =
      1+R^2-2*(Real.cos ψ*b.1+Real.sin ψ*b.2) := by
    have hh := Real.cos_sq_add_sin_sq ψ
    dsimp [sqNorm,vsub,circlePoint]
    nlinarith
  have hminus : length (vsub (circlePoint (φ-d)) b) ≤ r := by
    have hs := length_sq (vsub (circlePoint (φ-d)) b)
    rw [hdist, hdotMinus, hdcos] at hs
    have hn := length_nonneg (vsub (circlePoint (φ-d)) b)
    nlinarith
  have hplus : length (vsub (circlePoint (φ+d)) b) ≤ r := by
    have hs := length_sq (vsub (circlePoint (φ+d)) b)
    rw [hdist, hdotPlus, hdcos] at hs
    have hn := length_nonneg (vsub (circlePoint (φ+d)) b)
    nlinarith
  exact ⟨hd0,hdHalf,hminus,hplus⟩


/-- The physical footprint contains an actual responsibility arc and gives
its owner the G price needed by the B11 adjacent-unit-fan argument. -/
theorem twoCore_owner_footprint_price (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (x : Point)
    (hx : length (vsub x (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)) ≤ 2*ρ) :
    ∃ span : ℝ, twoCoreArc ρ s i ≤ span ∧ span < 9974/100000 ∧
      angle (pointComplex x)
        (pointComplex (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)) +
        Real.pi*span + (12/5)*Real.pi*twoCoreArc ρ s i < Real.pi*(5766/10000) ∧
      (∀ θ : ℝ, length (vsub (circlePoint θ)
          (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)) ≤ ρ →
        angle (pointComplex (circlePoint θ))
          (pointComplex (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)) ≤ Real.pi*span) := by
  let owner : Fin 16 := ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩
  let b := s.centers owner
  let R := length b
  let z := pointComplex b
  let X := (1+R^2-ρ^2)/(2*R)
  let d := Real.arccos X
  let φ := Complex.arg z
  let span := d/Real.pi
  let a := twoCoreArc ρ s i
  let θ₀ := s.boundary.angle ⟨i.val, by omega⟩
  let θ₁ := s.boundary.angle ⟨i.val+1, by omega⟩
  let q₀ := pointComplex (circlePoint θ₀)
  let q₁ := pointComplex (circlePoint θ₁)
  have hphys : 0 ≤ d ∧ d ≤ Real.pi/2 ∧
      length (vsub (circlePoint (φ-d)) b) ≤ ρ ∧
      length (vsub (circlePoint (φ+d)) b) ≤ ρ :=
    physical_footprint_endpoints ρ b θ₀ s.radius_nonneg (twoCore_radius_le_sharp ρ s)
      (s.normalized owner) (s.boundary.left_rod i)
  have hRnorm : ‖z‖ = R := pointComplex_norm b
  have hq₀ : ‖q₀‖ = 1 := pointComplex_circle_norm θ₀
  have hq₁ : ‖q₁‖ = 1 := pointComplex_circle_norm θ₁
  have h₀ : ‖q₀-z‖ ≤ ρ := by
    dsimp [q₀,z,b,θ₀,owner]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod i
  have h₁ : ‖q₁-z‖ ≤ ρ := by
    dsimp [q₁,z,b,θ₁,owner]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.right_rod i
  have hRlower : 1-ρ ≤ R := by
    have ht := norm_add_le (q₀-z) z
    simp only [sub_add_cancel] at ht
    rw [hq₀,hRnorm] at ht
    linarith
  have hR0 : 0 < R := by
    have hr := twoCore_radius_le_sharp ρ s
    linarith
  have ha := twoCoreArc_bounds ρ s i
  change 0 ≤ a ∧ a ≤ 9974/100000 at ha
  have hθ : θ₁-θ₀ = 2*Real.pi*a := by
    dsimp [θ₀,θ₁,a,twoCoreArc]
    field_simp
  have hgap0 : 0 ≤ θ₁-θ₀ := by
    rw [hθ]
    exact mul_nonneg (by positivity) ha.1
  have hgapPi : θ₁-θ₀ ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hsum : ‖q₀+q₁‖ = 2*Real.cos (Real.pi*a) := by
    have hh := circle_sum_norm θ₀ θ₁ hgap0 hgapPi
    change ‖q₀+q₁‖ = 2*Real.cos ((θ₁-θ₀)/2) at hh
    have he : (θ₁-θ₀)/2 = Real.pi*a := by nlinarith [hθ]
    simpa [he] using hh
  have hs₀ : ‖q₀-z‖^2 ≤ ρ^2 := by nlinarith [norm_nonneg (q₀-z)]
  have hs₁ : ‖q₁-z‖^2 ≤ ρ^2 := by nlinarith [norm_nonneg (q₁-z)]
  have he₀ := norm_sub_sq_real q₀ z
  have he₁ := norm_sub_sq_real q₁ z
  rw [hq₀,hRnorm] at he₀
  rw [hq₁,hRnorm] at he₁
  have hinner := real_inner_le_norm (q₀+q₁) z
  rw [inner_add_left,hsum,hRnorm] at hinner
  have hquad : 1+R^2-2*Real.cos (Real.pi*a)*R ≤ ρ^2 := by nlinarith
  have hXle : X ≤ Real.cos (Real.pi*a) := by
    dsimp [X]
    apply (div_le_iff₀ (show 0 < 2*R by positivity)).mpr
    nlinarith
  have hA := Real.arccos_le_arccos hXle
  have harccos : Real.arccos (Real.cos (Real.pi*a)) = Real.pi*a := by
    apply Real.arccos_cos
    · exact mul_nonneg (le_of_lt Real.pi_pos) ha.1
    · nlinarith [Real.pi_pos]
  rw [harccos] at hA
  change Real.pi*a ≤ d at hA
  have haSpan : a ≤ span := by
    dsimp [span]
    apply (le_div_iff₀ Real.pi_pos).mpr
    nlinarith
  have hspan0 : 0 ≤ span := div_nonneg hphys.1 (le_of_lt Real.pi_pos)
  have hspanHalf : span ≤ 1/2 := by
    dsimp [span]
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [hphys.2.1]
  have hspanθ : (φ+d)-(φ-d) = 2*Real.pi*span := by
    dsimp [span]
    field_simp
    ring
  have hcap := twoCore_anchor_span_cap ρ s (φ-d) (φ+d) span b hspan0 hspanHalf
    hspanθ hphys.2.2.1 hphys.2.2.2
  have hprice := twoCore_two_anchor_cone_G ρ s (φ-d) (φ+d) span b x
    hspan0 hspanHalf hspanθ hphys.2.2.1 hphys.2.2.2 hx
  refine ⟨span, haSpan, hcap, ?_, ?_⟩
  · have hpos : 0 ≤ Real.pi*(span-a) :=
      mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr haSpan)
    change angle (pointComplex x) (pointComplex b) + Real.pi*span +
      (12/5)*Real.pi*a < Real.pi*(5766/10000)
    nlinarith
  · intro θ hrod
    let q := pointComplex (circlePoint θ)
    have hq : ‖q‖ = 1 := pointComplex_circle_norm θ
    have hclose : ‖q-z‖ ≤ ρ := by
      dsimp [q,z,b,owner]
      rw [pointComplex_sub,pointComplex_norm]
      exact hrod
    have hs : ‖q-z‖^2 ≤ ρ^2 := by nlinarith [norm_nonneg (q-z)]
    have hi := norm_sub_sq_real q z
    rw [hq,hRnorm] at hi
    have hbound : X ≤ ⟪q,z⟫ / (‖q‖ * ‖z‖) := by
      rw [hq,hRnorm,one_mul]
      dsimp [X]
      rw [div_le_div_iff₀ (show 0 < 2*R by positivity) hR0]
      have hmul : (1+R^2-ρ^2) ≤ 2*⟪q,z⟫ := by linarith
      calc
        (1+R^2-ρ^2)*R ≤ (2*⟪q,z⟫)*R := mul_le_mul_of_nonneg_right hmul hR0.le
        _ = ⟪q,z⟫*(2*R) := by ring
    have h := Real.arccos_le_arccos hbound
    change angle q z ≤ d at h
    have he : Real.pi*span = d := by dsimp [span]; field_simp
    rw [he]
    exact h

end
end DiskCovering.N16.Lower.Classification
