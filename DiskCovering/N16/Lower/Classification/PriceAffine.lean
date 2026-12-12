module

public import DiskCovering.N16.Lower.Classification.SmallCyclePriceGeometry
public import DiskCovering.N16.Lower.Classification.TwoCoreArc
public import DiskCovering.N16.Lower.Classification.CommonAnchor

@[expose] public section

/-! Generic exact affine edge-price cells. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

def priceAffineCheck (α slope : ℚ) (c : PriceCell) : Bool :=
  decide (0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 9974/100000 ∧
    0 ≤ c.sinLower ∧ 2*(37/120 : ℚ) < c.radial ∧ c.radial ≤ c.cosUpper ∧
    (37/120 : ℚ)^2 < 1+c.radial^2-2*c.cosUpper*c.radial ∧
    (37/120 : ℚ)^2 < (c.radial-37/120)^2*c.sinLower^2) &&
  Exact.Interval.RationalTrig.checkCosTurn (c.lo/2) (-2) c.cosUpper &&
  Exact.Interval.RationalTrig.checkSinTurn ((α-slope*c.hi)/2) c.sinLower 2

theorem priceAffineCell_sound (α slope : ℚ) (c : PriceCell) (h : priceAffineCheck α slope c = true) :
    (0 : ℝ) ≤ c.lo ∧ (c.lo : ℝ) ≤ c.hi ∧ (c.hi : ℝ) ≤ 9974/100000 ∧
    (0 : ℝ) ≤ c.sinLower ∧ 2*(37/120 : ℝ) < c.radial ∧
    (c.radial : ℝ) ≤ c.cosUpper ∧
    (37/120 : ℝ)^2 < 1+(c.radial : ℝ)^2-2*(c.cosUpper : ℝ)*c.radial ∧
    (37/120 : ℝ)^2 < ((c.radial : ℝ)-37/120)^2*(c.sinLower : ℝ)^2 ∧
    Real.cos (2*Real.pi*((c.lo/2 : ℚ) : ℝ)) ≤ c.cosUpper ∧
    (c.sinLower : ℝ) ≤ Real.sin (2*Real.pi*(((α-slope*c.hi)/2 : ℚ) : ℝ)) := by
  simp only [priceAffineCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlo, horder, hhi, hs, hr, hc, hrad, hang⟩, hcos⟩, hsin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hlo
  · exact_mod_cast horder
  · have h' : (c.hi : ℝ) ≤ ((9974/100000 : ℚ) : ℝ) := by exact_mod_cast hhi
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hs
  · have h' : ((2*(37/120 : ℚ) : ℚ) : ℝ) < c.radial := by exact_mod_cast hr
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hc
  · have h' : (((37/120 : ℚ)^2 : ℚ) : ℝ) <
        ((1+c.radial^2-2*c.cosUpper*c.radial : ℚ) : ℝ) := by exact_mod_cast hrad
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · have h' : (((37/120 : ℚ)^2 : ℚ) : ℝ) <
        (((c.radial-37/120)^2*c.sinLower^2 : ℚ) : ℝ) := by exact_mod_cast hang
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · exact (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos).2
  · exact (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin).1

theorem priceAffine_cell_edge (α slope : ℚ) (c : PriceCell) (hc : priceAffineCheck α slope c = true)
    (hslope : 0 ≤ (slope : ℝ))
    (hphi0 : 0 ≤ (α : ℝ)-(slope : ℝ)*(c.hi : ℝ))
    (hphi2 : (α : ℝ)-(slope : ℝ)*(c.hi : ℝ) ≤ 1/2)
    (r θ₀ θ₁ a : ℝ) (b p x y : ℂ)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (ha : 0 ≤ a) (haCap : a ≤ 9974/100000)
    (hlo : (c.lo : ℝ) ≤ a) (hhi : a ≤ (c.hi : ℝ))
    (hθ : θ₁-θ₀ = 2*Real.pi*a)
    (h₀ : ‖pointComplex (circlePoint θ₀)-b‖ ≤ r)
    (h₁ : ‖pointComplex (circlePoint θ₁)-b‖ ≤ r)
    (hpb : ‖p-b‖ ≤ r) (hxp : ‖x-p‖ ≤ r) (hyp : ‖y-p‖ ≤ r)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    |Complex.arg (y/x)| < 2*Real.pi*((α : ℝ)-(slope : ℝ)*a) := by
  rcases priceAffineCell_sound α slope c hc with
    ⟨hc0, hcOrder, hcHi, hs, hcR, hcC, hRad, hMargin, hCos, hSin⟩
  have hgap0 : 0 ≤ θ₁-θ₀ := by rw [hθ]; positivity
  have hgapPi : θ₁-θ₀ ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hcosArg : 2*Real.pi*((c.lo/2 : ℚ) : ℝ) = Real.pi*(c.lo : ℝ) := by
    push_cast
    ring
  rw [hcosArg] at hCos
  have hloPi : Real.pi*(c.lo : ℝ) ≤ Real.pi*a :=
    mul_le_mul_of_nonneg_left hlo (le_of_lt Real.pi_pos)
  have hcosMono : Real.cos (Real.pi*a) ≤ Real.cos (Real.pi*(c.lo : ℝ)) := by
    apply Real.strictAntiOn_cos.antitoneOn
      (show Real.pi*(c.lo : ℝ) ∈ Set.Icc 0 Real.pi by
        constructor
        · positivity
        · nlinarith [Real.pi_pos])
      (show Real.pi*a ∈ Set.Icc 0 Real.pi by
        constructor
        · exact mul_nonneg (le_of_lt Real.pi_pos) ha
        · nlinarith [Real.pi_pos]) hloPi
  have hsum : ‖pointComplex (circlePoint θ₀)+pointComplex (circlePoint θ₁)‖ ≤
      2*(c.cosUpper : ℝ) := by
    rw [circle_sum_norm θ₀ θ₁ hgap0 hgapPi]
    have he : (θ₁-θ₀)/2 = Real.pi*a := by nlinarith [hθ]
    rw [he]
    linarith
  have hstrict : r^2 < 1+(c.radial : ℝ)^2-2*(c.cosUpper : ℝ)*c.radial := by
    nlinarith
  have hb := owner_norm_of_anchor_sum _ _ b r _ _ hr0 hcC
    (pointComplex_circle_norm θ₀) (pointComplex_circle_norm θ₁) h₀ h₁ hsum hstrict
  have hnorm : ‖b‖ ≤ ‖p‖+r := by
    have h := norm_add_le p (b-p)
    have he : p+(b-p) = b := by ring
    rw [he, norm_sub_rev] at h
    linarith
  have hpr : r < ‖p‖ := by nlinarith
  have hpLower : (c.radial : ℝ)-37/120 ≤ ‖p‖ := by linarith
  let β : ℝ := Real.pi*((α : ℝ)-(slope : ℝ)*(c.hi : ℝ))
  have hβ0 : 0 ≤ β := mul_nonneg (le_of_lt Real.pi_pos) hphi0
  have hβhalf : β ≤ Real.pi/2 := by
    have hh := mul_le_mul_of_nonneg_left hphi2 (le_of_lt Real.pi_pos)
    dsimp [β]
    nlinarith
  have hsinArg : 2*Real.pi*(((α-slope*c.hi)/2 : ℚ) : ℝ) = β := by
    dsimp [β]
    push_cast
    ring
  rw [hsinArg] at hSin
  have hp2 : ((c.radial : ℝ)-37/120)^2 ≤ ‖p‖^2 := by
    nlinarith [norm_nonneg p]
  have hs2 : (c.sinLower : ℝ)^2 ≤ (Real.sin β)^2 := by nlinarith
  have hprod := mul_le_mul hp2 hs2 (sq_nonneg (c.sinLower : ℝ)) (sq_nonneg ‖p‖)
  have hmargin : r^2 < ‖p‖^2*(Real.sin β)^2 := by nlinarith
  have hax := angle_lt_of_close_sine x p r β hr0 hpr hxp hβ0 hβhalf hmargin
  have hay := angle_lt_of_close_sine y p r β hr0 hpr hyp hβ0 hβhalf hmargin
  have ht := angle_le_angle_add_angle y p x
  have hang : angle y x < 2*β := by
    rw [angle_comm p x] at ht
    linarith
  rw [Complex.angle_eq_abs_arg hy0 hx0] at hang
  have hHiPi : 0 ≤ 2*Real.pi*(slope : ℝ)*((c.hi : ℝ)-a) :=
    mul_nonneg (mul_nonneg (by positivity) hslope) (by linarith)
  dsimp [β] at hang
  nlinarith

/-- A checked cell gives its affine price on a real two-core face. -/
theorem twoCore_face_price_affine_cell (α slope : ℚ) (c : PriceCell)
    (hc : priceAffineCheck α slope c = true) (hslope : 0 ≤ (slope : ℝ))
    (hphi0 : 0 ≤ (α : ℝ)-(slope : ℝ)*(c.hi : ℝ))
    (hphi2 : (α : ℝ)-(slope : ℝ)*(c.hi : ℝ) ≤ 1/2)
    (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) (v w : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h))
    (hw : w.val ∈ faceVertices (s.faces.get h))
    (hv0 : s.centers v ≠ (0,0)) (hw0 : s.centers w ≠ (0,0))
    (hlo : (c.lo : ℝ) ≤ twoCoreArc ρ s i) (hhi : twoCoreArc ρ s i ≤ (c.hi : ℝ)) :
    |signedIncrement (s.centers v) (s.centers w)| <
      2*Real.pi*((α : ℝ)-(slope : ℝ)*twoCoreArc ρ s i) := by
  let a := twoCoreArc ρ s i
  have ha := twoCoreArc_bounds ρ s i
  let owner : Fin 16 := ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩
  let b := pointComplex (s.centers owner)
  let p := pointComplex (s.witness h)
  let x := pointComplex (s.centers v)
  let y := pointComplex (s.centers w)
  let θ₀ := s.boundary.angle ⟨i.val, by omega⟩
  let θ₁ := s.boundary.angle ⟨i.val+1, by omega⟩
  have hθ : θ₁-θ₀ = 2*Real.pi*a := by
    dsimp [θ₀, θ₁, a, twoCoreArc]
    field_simp
  have h₀ : ‖pointComplex (circlePoint θ₀)-b‖ ≤ ρ := by
    dsimp [θ₀, b, owner]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod i
  have h₁ : ‖pointComplex (circlePoint θ₁)-b‖ ≤ ρ := by
    dsimp [θ₁, b, owner]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.right_rod i
  have hpb : ‖p-b‖ ≤ ρ := by
    dsimp [p,b]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.witness_rods h owner hi
  have hxp : ‖x-p‖ ≤ ρ := by
    dsimp [x,p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_rods h v hv
  have hyp : ‖y-p‖ ≤ ρ := by
    dsimp [y,p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_rods h w hw
  have hr := twoCore_radius_le_sharp ρ s
  exact priceAffine_cell_edge α slope c hc hslope hphi0 hphi2
    ρ θ₀ θ₁ a b p x y s.radius_nonneg hr ha.1 ha.2 hlo hhi hθ h₀ h₁ hpb hxp hyp
    (pointComplex_ne_zero hv0) (pointComplex_ne_zero hw0)

/-- A contiguous finite family of closed rational intervals covers its
    endpoints and everything between them. -/
theorem priceAffine_cells_cover (N : ℕ) (cells : Fin (N+1) → PriceCell)
    (hstart : (cells 0).lo = 0) (hfinish : (cells (Fin.last N)).hi = 9974/100000)
    (hcont : ∀ i : Fin N, (cells i.succ).lo ≤ (cells i.castSucc).hi)
    (a : ℝ) (ha0 : 0 ≤ a) (haCap : a ≤ 9974/100000) :
    ∃ i, ((cells i).lo : ℝ) ≤ a ∧ a ≤ ((cells i).hi : ℝ) := by
  classical
  let S : Finset (Fin (N+1)) := Finset.univ.filter fun i => a ≤ ((cells i).hi : ℝ)
  have hne : S.Nonempty := by
    refine ⟨Fin.last N, ?_⟩
    simp [S, hfinish, haCap]
  let i := S.min' hne
  have hi : a ≤ ((cells i).hi : ℝ) := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  refine ⟨i, ?_, hi⟩
  by_cases hz : i.val = 0
  · have he : i = 0 := Fin.ext hz
    change ((cells i).lo : ℝ) ≤ a
    rw [he, hstart]
    simpa using ha0
  · let p : Fin N := ⟨i.val-1, by have := i.isLt; omega⟩
    have hp : p.castSucc < i := by
      change p.val < i.val
      dsimp [p]
      omega
    have hprevNot : p.castSucc ∉ S := by
      intro hm
      have hm' := Finset.min'_le S p.castSucc hm
      exact (not_le_of_gt hp) hm'
    have hprev : ((cells p.castSucc).hi : ℝ) < a := by
      by_contra hn
      apply hprevNot
      simp [S, le_of_not_gt hn]
    have hcont' : ((cells p.succ).lo : ℝ) ≤ (cells p.castSucc).hi := by
      exact_mod_cast hcont p
    have hs : p.succ = i := by
      apply Fin.ext
      dsimp [p]
      omega
    rw [hs] at hcont'
    linarith

end
end DiskCovering.N16.Lower.Classification
