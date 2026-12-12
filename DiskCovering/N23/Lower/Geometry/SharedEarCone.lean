module

public import DiskCovering.N23.Lower.Geometry.DiskConeInclusion
public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.Geometry.Circle.CirclePairInnerPoint

@[expose] public section

/-! Unequal chord pieces and their actual containing disk cones. The
small aperture may exceed the witness radius; the precise condition is
that their sum is smaller than the witness's distance from the origin. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarCone
open DiskCovering.Geometry.Basic (blend dot length length_le_of_sq_le length_nonneg length_sq sqDist_eq sqNorm_nonneg)

open DiskCovering.Geometry.Basic.VectorAngle Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

theorem angle_add_aperture_le {w p : Point} {r t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (hw : r+t < length w)
    (hwp : sqDist w p ≤ r^2) :
    angle w p+Real.arcsin (t/length p) ≤
      Real.arcsin ((r+t)/length w) := by
  let L := length w
  let s := length p
  let α := angle w p
  let θ := Real.arcsin (t/s)
  have hL : 0 < L := by dsimp only [L]; linarith only [hr,ht,hw]
  have hrad : L-r ≤ s := length_lower_of_near (le_refl (length w))
    (length_le_of_sq_le hr.le hwp)
  have hp : t < s := by change r+t < L at hw; linarith only [hrad,hw]
  have hs : 0 < s := by linarith only [ht,hp]
  have hα : α ∈ Set.Icc (0 : ℝ) Real.pi := angle_mem_Icc w p
  have hx0 : 0 ≤ t/s := div_nonneg ht hs.le
  have hx1 : t/s < 1 := (div_lt_one hs).mpr hp
  have hθ0 : 0 ≤ θ := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx0
  have hsinθ : Real.sin θ = t/s :=
    Real.sin_arcsin (by linarith only [hx0]) hx1.le
  have hgram : sqDist w p = L^2+s^2-2*L*s*Real.cos α := by
    rw [sqDist_eq,← length_sq w,← length_sq p,DiskCovering.Geometry.Basic.VectorAngle.gram]
    dsimp only [L,s,α]
    ring
  have hprojection : t < s*Real.cos α := by
    have hpos : 0 < L-r := by change r+t < L at hw; linarith only [hw,ht]
    have hsq : (L-r)^2 ≤ s^2 := by nlinarith only [hrad,hpos,hs]
    rw [hgram] at hwp
    have hmul : L*(L-r) ≤ L*(s*Real.cos α) := by
      nlinarith only [hwp,hsq]
    have hpr := (mul_le_mul_iff_of_pos_left hL).mp hmul
    change r+t < L at hw
    linarith only [hpr,hw]
  have hcos : t/s < Real.cos α := by
    apply (div_lt_iff₀ hs).mpr
    rwa [mul_comm]
  have hαθ : α+θ ≤ Real.pi/2 := by
    have hc := Real.arccos_le_arccos hcos.le
    rw [Real.arccos_cos hα.1 hα.2,Real.arccos_eq_pi_div_two_sub_arcsin] at hc
    change α ≤ Real.pi/2-θ at hc
    linarith only [hc]
  let x := L*Real.cos α-s
  let y := L*Real.sin α
  have hcircle := congrArg (fun z : ℝ => L^2*z) (Real.sin_sq_add_cos_sq α)
  have hθcircle := congrArg (fun z : ℝ => (x^2+y^2)*z) (Real.sin_sq_add_cos_sq θ)
  have hxy : x^2+y^2 ≤ r^2 := by
    have hid : x^2+y^2 = sqDist w p := by
      dsimp only [x,y]
      rw [hgram]
      nlinarith only [hcircle]
    rwa [hid]
  have hcs : (y*Real.cos θ+x*Real.sin θ)^2 ≤ r^2 := by
    have hid : (y*Real.cos θ+x*Real.sin θ)^2+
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

theorem chord_split_angle {A B : Point} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p+q)
    (hA : p < length A) (hB : q < length B)
    (hAB : edgeLength A B ≤ p+q) :
    angle A B ≤ Real.arcsin (p/length A)+Real.arcsin (q/length B) := by
  let M := blend (q/(p+q)) A B
  have hdist : sqDist A B ≤ (p+q)^2 := by
    have hlen : (edgeLength A B)^2 = sqDist A B := length_sq _
    have hprod := mul_nonneg (sub_nonneg.mpr hAB)
      (add_nonneg hpq.le (show 0 ≤ edgeLength A B from length_nonneg _))
    nlinarith only [hlen,hprod]
  have hAM : sqDist A M = (p/(p+q))^2*sqDist A B := by
    dsimp only [M,blend,sqDist]
    field_simp [hpq.ne']; ring
  have hBM : sqDist B M = (q/(p+q))^2*sqDist A B := by
    dsimp only [M,blend,sqDist]
    field_simp [hpq.ne']; ring
  have hAc : sqDist A M ≤ p^2 := by
    rw [hAM]
    have h := mul_le_mul_of_nonneg_left hdist (sq_nonneg (p/(p+q)))
    have he : (p/(p+q))^2*(p+q)^2 = p^2 := by
      field_simp [hpq.ne']
    rwa [he] at h
  have hBc : sqDist B M ≤ q^2 := by
    rw [hBM]
    have h := mul_le_mul_of_nonneg_left hdist (sq_nonneg (q/(p+q)))
    have he : (q/(p+q))^2*(p+q)^2 = q^2 := by
      field_simp [hpq.ne']
    rwa [he] at h
  have hviewA := disk_center_view_bound hp hA (le_refl (length A)) hAc
  have hviewB := disk_center_view_bound hq hB (le_refl (length B)) hBc
  have hangleA : angle A M ≤ Real.arcsin (p/length A) :=
    (div_le_div_iff_of_pos_right (by positivity : 0 < 2*Real.pi)).mp hviewA
  have hangleB : angle M B ≤ Real.arcsin (q/length B) := by
    rw [angle_symm M B]
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2*Real.pi)).mp hviewB
  exact (DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle A B M).trans (add_le_add hangleA hangleB)

theorem disk_halfPlane {w p : Point} {r : ℝ}
    (hr : 0 ≤ r) (hw : r < length w) (hp : sqDist w p ≤ r^2) :
    0 < dot w p := by
  have hgap : r^2 < (length w)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hw)
      (show 0 < length w+r by linarith only [hw,hr])]
  rw [length_sq] at hgap
  rw [sqDist_eq] at hp
  nlinarith only [hp,hgap,sqNorm_nonneg p]

theorem merge_turns {O A S H : Point} {r : ℝ}
    (hr : 0 ≤ r) (hO : r < length O)
    (hA : sqDist O A ≤ r^2) (hS : sqDist O S ≤ r^2) (hH : sqDist O H ≤ r^2) :
    DiskCovering.Geometry.Basic.SignedAngle.turn A S+DiskCovering.Geometry.Basic.SignedAngle.turn S H = DiskCovering.Geometry.Basic.SignedAngle.turn A H :=
  DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane (disk_halfPlane hr hO hA)
    (disk_halfPlane hr hO hS) (disk_halfPlane hr hO hH)

end
end DiskCovering.N23.Lower.Geometry.SharedEarCone
