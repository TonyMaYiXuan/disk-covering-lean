module

public import DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget
public import DiskCovering.Energy.SupportCapacity.SupportCircleCapacity

@[expose] public section

/-! Directional containment of two actual disks. The smaller disk is centred
at `p`, the larger at `w`. The distance between these two centres is retained
in the proof; adding two independent angular caps would lose this relation. -/

namespace DiskCovering.N23.Lower.Geometry.DiskConeInclusion
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_sq sqDist_eq vsub)

open DiskCovering.Geometry.Basic.VectorAngle Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

theorem angle_triangle (p q t : Point) :
    angle p q ≤ angle p t + angle t q := by
  simp only [Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- If the closed radius-`r` disk about `p` is contained in the
radius-`2*r` disk about `w`, its far angular endpoint is bounded by the
larger disk's tangent ray. No independently chosen polar angles occur. -/
theorem angle_add_aperture_le_of_le {w p : Point} {r t : ℝ}
    (hr : 0 < r) (hw : 2*r < length w)
    (ht : 0 ≤ t) (htr : t ≤ r)
    (hwp : sqDist w p ≤ r^2) :
    angle w p + Real.arcsin (t/length p) ≤
      Real.arcsin ((r+t)/length w) := by
  let L := length w
  let s := length p
  let α := angle w p
  let θ := Real.arcsin (t/s)
  have hL : 0 < L := by dsimp [L]; linarith
  have hnear : length (vsub w p)≤r := length_le_of_sq_le (p := vsub w p) hr.le hwp
  have hrad : L-r≤s := length_lower_of_near (le_refl (length w)) hnear
  have hp : r < s := by
    have hL2 : 2*r<L := hw
    linarith only [hrad,hL2]
  have hs : 0 < s := hr.trans hp
  have hα : α ∈ Set.Icc (0 : ℝ) Real.pi := angle_mem_Icc w p
  have hx0 : 0 ≤ t/s := div_nonneg ht hs.le
  have hx1 : t/s < 1 := (div_lt_one hs).mpr (htr.trans_lt hp)
  have hθ0 : 0 ≤ θ := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx0
  have hθhi : θ ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
  have hsinθ : Real.sin θ = t/s :=
    Real.sin_arcsin (by linarith only [hx0]) hx1.le
  have hgram : sqDist w p = L^2+s^2-2*L*s*Real.cos α := by
    rw [sqDist_eq,←length_sq w,←length_sq p,DiskCovering.Geometry.Basic.VectorAngle.gram]
    dsimp only [L,s,α]
    ring
  have hprojection : r < s*Real.cos α := by
    have hpos : 0 < L-r := by dsimp [L]; linarith only [hw,hr]
    have hsq : (L-r)^2 ≤ s^2 := pow_le_pow_left₀ hpos.le hrad 2
    rw [hgram] at hwp
    have hmul : L*(L-r) ≤ L*(s*Real.cos α) := by
      nlinarith only [hwp,hsq]
    have hpr := (mul_le_mul_iff_of_pos_left hL).mp hmul
    have hL2 : 2*r < L := hw
    linarith only [hpr,hL2]
  have hcos : t/s < Real.cos α := (div_lt_iff₀ hs).mpr (by
    nlinarith only [hprojection,htr])
  have hαθ : α+θ ≤ Real.pi/2 := by
    have hc := Real.arccos_le_arccos hcos.le
    rw [Real.arccos_cos hα.1 hα.2,
      Real.arccos_eq_pi_div_two_sub_arcsin] at hc
    change α ≤ Real.pi/2-θ at hc
    linarith only [hc]
  let x := L*Real.cos α-s
  let y := L*Real.sin α
  have hcircle := congrArg (fun z : ℝ => L^2*z) (Real.sin_sq_add_cos_sq α)
  have hθcircle := congrArg (fun z : ℝ => (x^2+y^2)*z)
    (Real.sin_sq_add_cos_sq θ)
  have hxy : x^2+y^2 ≤ r^2 := by
    have hid : x^2+y^2 = sqDist w p := by
      dsimp only [x,y]
      rw [hgram]
      nlinarith only [hcircle]
    rwa [hid]
  have hcs : (y*Real.cos θ+x*Real.sin θ)^2 ≤ r^2 := by
    have hid :
        (y*Real.cos θ+x*Real.sin θ)^2+
          (y*Real.sin θ-x*Real.cos θ)^2 = x^2+y^2 := by
      nlinarith only [hθcircle]
    nlinarith only [hid,hxy,sq_nonneg (y*Real.sin θ-x*Real.cos θ)]
  have hlinear : y*Real.cos θ+x*Real.sin θ ≤ r := by
    nlinarith only [hcs,hr]
  have hsin : Real.sin (α+θ) ≤ (r+t)/L := by
    apply (le_div_iff₀ hL).mpr
    have hsθ : s*Real.sin θ = t := by
      rw [hsinθ]
      field_simp [hs.ne']
    rw [Real.sin_add]
    dsimp only [x,y] at hlinear
    nlinarith only [hlinear,hsθ]
  have h := Real.arcsin_le_arcsin hsin
  rw [Real.arcsin_sin
    (show -(Real.pi/2) ≤ α+θ by linarith only [hα.1,hθ0,Real.pi_pos]) hαθ] at h
  exact h

theorem angle_add_aperture_le {w p : Point} {r : ℝ}
    (hr : 0 < r) (hw : 2*r < length w)
    (hwp : sqDist w p ≤ r^2) :
    angle w p + Real.arcsin (r/length p) ≤
      Real.arcsin (2*r/length w) := by
  have h := angle_add_aperture_le_of_le hr hw hr.le (le_refl r) hwp
  simpa only [two_mul] using h

end
end DiskCovering.N23.Lower.Geometry.DiskConeInclusion
