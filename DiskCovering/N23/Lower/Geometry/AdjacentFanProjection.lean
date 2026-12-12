module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.Basic.EndpointMidpoint

@[expose] public section

/-! The two original end anchors and the same central face witness give
one coupled projection. All calculations keep the small radius U; no
inverse-radius parameter or independent midpoint is introduced. -/
namespace DiskCovering.N23.Lower.Geometry.AdjacentFanProjection
open Root (U U_lt_quarter U_pos)
open DiskCovering.Geometry.Basic (blend dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

def halfChord (p q : Point) : Point := vsmul (1/2) (vsub q p)

theorem halfChord_length (p q : Point) :
    length (halfChord p q) = edgeLength p q/2 := by
  have hsq : (length (halfChord p q))^2 = (edgeLength p q/2)^2 := by
    simp only [edgeLength,div_pow,length_sq]
    unfold halfChord vsmul vsub sqNorm
    ring
  have hleft := length_nonneg (halfChord p q)
  have hright : 0 ≤ edgeLength p q/2 := div_nonneg (length_nonneg _) (by norm_num)
  nlinarith only [hsq,hleft,hright]

theorem end_pair_identity (x₀ x₁ s₀ s₁ : Point) :
    sqDist (edgeMidpoint s₀ s₁) (edgeMidpoint x₀ x₁)+
      sqDist (halfChord s₀ s₁) (halfChord x₀ x₁) =
      (sqDist x₀ s₀+sqDist x₁ s₁)/2 := by
  unfold edgeMidpoint halfChord vsmul vsub sqDist
  ring

theorem boundary_halfChord_length {lo hi : ℝ}
    (hspan : hi-lo ∈ Set.Icc (0 : ℝ) (1/2)) :
    length (halfChord (boundaryPoint lo) (boundaryPoint hi)) =
      Real.sin (Real.pi*(hi-lo)) := by
  have hs : 0 ≤ Real.sin (Real.pi*(hi-lo)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hspan.1)
      (by nlinarith [Real.pi_pos,hspan.2])
  have hsq : (edgeLength (boundaryPoint lo) (boundaryPoint hi)/2)^2 =
      (Real.sin (Real.pi*(hi-lo)))^2 := by
    simp only [edgeLength,div_pow,length_sq]
    change sqDist (boundaryPoint lo) (boundaryPoint hi)/2^2 = _
    rw [boundaryPoint_chord_sq,
      show Real.pi*(lo-hi) = -(Real.pi*(hi-lo)) by ring,Real.sin_neg,neg_sq]
    ring
  rw [halfChord_length]
  have hn : 0 ≤ edgeLength (boundaryPoint lo) (boundaryPoint hi)/2 :=
    div_nonneg (length_nonneg _) (by norm_num)
  nlinarith only [hsq,hs,hn]

theorem boundary_midpoint_length {lo hi : ℝ}
    (hspan : hi-lo ∈ Set.Icc (0 : ℝ) (1/2)) :
    length (edgeMidpoint (boundaryPoint lo) (boundaryPoint hi)) =
      Real.cos (Real.pi*(hi-lo)) := by
  have hc : 0 ≤ Real.cos (Real.pi*(hi-lo)) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos,hspan.1],by nlinarith [Real.pi_pos,hspan.2]⟩
  have he : edgeMidpoint (boundaryPoint lo) (boundaryPoint hi) =
      DiskCovering.Geometry.Basic.EndpointMidpoint.midpoint lo hi := by
    apply Prod.ext <;> unfold edgeMidpoint DiskCovering.Geometry.Basic.EndpointMidpoint.midpoint blend <;> ring
  rw [he,DiskCovering.Geometry.Basic.EndpointMidpoint.midpoint_polar]
  unfold length
  rw [DiskCovering.Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint,Real.sqrt_sq_eq_abs,abs_of_nonneg hc]

theorem witness_midpoint {p : ℝ} {S₀ S₁ W : Point}
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hw₀ : sqDist W S₀ ≤ U^2) (hw₁ : sqDist W S₁ ≤ U^2)
    (hchord : edgeLength S₀ S₁ = 2*U*Real.sin (Real.pi*p)) :
    length (vsub W (edgeMidpoint S₀ S₁)) ≤ U*Real.cos (Real.pi*p) := by
  have hc : 0 ≤ Real.cos (Real.pi*p) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos,hp.1],by nlinarith [Real.pi_pos,hp.2]⟩
  have h := midpoint_lens_square hw₀ hw₁
  rw [hchord] at h
  have hcircle : (U*Real.sin (Real.pi*p))^2+(U*Real.cos (Real.pi*p))^2 = U^2 := by
    calc
      _ = U^2*((Real.sin (Real.pi*p))^2+(Real.cos (Real.pi*p))^2) := by ring
      _ = U^2 := by rw [Real.sin_sq_add_cos_sq]; ring
  apply length_le_of_sq_le (mul_nonneg U_pos.le hc)
  change sqDist W (edgeMidpoint S₀ S₁) ≤ (U*Real.cos (Real.pi*p))^2
  nlinarith only [h,hcircle]

theorem disk_projection {a b r γ : ℝ}
    (hr : 0 ≤ r) (hab : a^2+b^2 ≤ r^2) :
    a*Real.cos γ+b*Real.sin γ ≤ r := by
  have hdir : length (Real.cos γ,Real.sin γ) = 1 := by
    unfold length sqNorm
    rw [Real.cos_sq_add_sin_sq]
    norm_num
  have hnorm : length (a,b) ≤ r := length_le_of_sq_le hr hab
  have hd := dot_le_length_mul (a,b) (Real.cos γ,Real.sin γ)
  rw [hdir,mul_one] at hd
  exact hd.trans hnorm

theorem projection {lo hi p l : ℝ} {S₀ S₁ W : Point}
    (hspan : hi-lo ∈ Set.Icc (401/1000 : ℝ) (21/50))
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hl : U*l ≤ length W)
    (ha : sqDist (boundaryPoint lo) S₀ ≤ (3*U)^2)
    (hb : sqDist (boundaryPoint hi) S₁ ≤ (3*U)^2)
    (hw₀ : sqDist W S₀ ≤ U^2) (hw₁ : sqDist W S₁ ≤ U^2)
    (hchord : edgeLength S₀ S₁ = 2*U*Real.sin (Real.pi*p)) :
    4*Real.sin (Real.pi*((hi-lo)-1/20))+l*Real.sin (Real.pi/20) ≤
      3+Real.sin (Real.pi*(p+1/20)) := by
  let M := edgeMidpoint S₀ S₁
  let K := edgeMidpoint (boundaryPoint lo) (boundaryPoint hi)
  let v := halfChord S₀ S₁
  let H := halfChord (boundaryPoint lo) (boundaryPoint hi)
  let a := length (vsub v H)
  let b := length (vsub M K)
  have hshort : hi-lo ∈ Set.Icc (0 : ℝ) (1/2) := by
    constructor <;> linarith [hspan.1,hspan.2]
  have hc : 0 ≤ Real.cos (Real.pi/20) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hs : 0 ≤ Real.sin (Real.pi/20) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hab : a^2+b^2 ≤ (3*U)^2 := by
    have he := end_pair_identity (boundaryPoint lo) (boundaryPoint hi) S₀ S₁
    change sqDist M K+sqDist v H = _ at he
    have h₀ : a^2 = sqDist v H := length_sq _
    have h₁ : b^2 = sqDist M K := length_sq _
    nlinarith only [he,ha,hb,h₀,h₁]
  have hproject := disk_projection (γ:=Real.pi/20)
    (mul_nonneg (by norm_num : 0 ≤ (3 : ℝ)) U_pos.le) hab
  have hv : length v = U*Real.sin (Real.pi*p) := by
    rw [show v = halfChord S₀ S₁ from rfl,halfChord_length,hchord]
    ring
  have hH : length H = Real.sin (Real.pi*(hi-lo)) := boundary_halfChord_length hshort
  have hK : length K = Real.cos (Real.pi*(hi-lo)) := boundary_midpoint_length hshort
  have hdelta : Real.sin (Real.pi*(hi-lo)) ≤ a+U*Real.sin (Real.pi*p) := by
    have ht := length_vsub_triangle H v (0,0)
    have ht' : length H ≤ length (vsub H v)+length v := by
      simpa only [vsub,sub_zero] using ht
    rw [length_vsub_swap H v,hH,hv] at ht'
    exact ht'
  have hWM := witness_midpoint hp hw₀ hw₁ hchord
  have hlower : U*l ≤ b+Real.cos (Real.pi*(hi-lo))+U*Real.cos (Real.pi*p) := by
    have ht₀ := length_vsub_triangle W M (0,0)
    have ht₁ := length_vsub_triangle M K (0,0)
    have he₀ : length W ≤ length (vsub W M)+length M := by
      simpa only [vsub,sub_zero] using ht₀
    have he₁ : length M ≤ b+length K := by
      change length M ≤ length (vsub M K) + length K
      simpa only [vsub,sub_zero] using ht₁
    rw [hK] at he₁
    change length (vsub W M) ≤ U*Real.cos (Real.pi*p) at hWM
    linarith only [hl,he₀,he₁,hWM]
  have hleft := mul_le_mul_of_nonneg_right hdelta hc
  have hright := mul_le_mul_of_nonneg_right hlower hs
  have hscaled : Real.sin (Real.pi*((hi-lo)-1/20))+
      U*l*Real.sin (Real.pi/20) ≤ U*(3+Real.sin (Real.pi*(p+1/20))) := by
    rw [show Real.pi*((hi-lo)-1/20) = Real.pi*(hi-lo)-Real.pi/20 by ring,
      show Real.pi*(p+1/20) = Real.pi*p+Real.pi/20 by ring,
      Real.sin_sub,Real.sin_add]
    nlinarith only [hleft,hright,hproject]
  have hsin : 0 ≤ Real.sin (Real.pi*((hi-lo)-1/20)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (by linarith [hspan.1]))
      (by nlinarith [Real.pi_pos,hspan.2])
  have hfour := mul_le_mul_of_nonneg_right
    (show 4*U ≤ 1 by linarith [U_lt_quarter]) hsin
  apply (mul_le_mul_iff_of_pos_left U_pos).mp
  nlinarith only [hscaled,hfour]

end
end DiskCovering.N23.Lower.Geometry.AdjacentFanProjection
