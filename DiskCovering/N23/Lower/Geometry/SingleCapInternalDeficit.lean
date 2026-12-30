module

public import DiskCovering.N23.Lower.Geometry.SingleCapSpan
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc

@[expose] public section

/-! Two original internal arcs with small total deficit force their
same shallow center to be tall. The outer two anchors give a chord
bound at least as strong as the two tangent projections. The original
handoff anchor and original OOI witness then share the same chord lens. -/
namespace DiskCovering.N23.Lower.Geometry.SingleCapInternalDeficit
open Root (U U_pos gapCap upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry.SingleCapSpanData DiskCovering.N23.Lower.Geometry.SingleCapSpanCheck
noncomputable section

theorem sine_lower {δ : ℝ}
    (hδ : δ∈Set.Icc (2*(gapCap : ℝ)-3/1250) (2*(gapCap : ℝ))) :
    (191/50 : ℝ)*U≤2*Real.sin (Real.pi*δ) := by
  have hlo : 2*Real.pi*((gapCap : ℝ)-3/1250)∈Set.Icc (0 : ℝ) Real.pi := by
    norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat]
    constructor <;> nlinarith only [Real.pi_pos]
  have hhi : 2*Real.pi*(gapCap : ℝ)∈Set.Icc (0 : ℝ) Real.pi := by
    norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat]
    constructor <;> nlinarith only [Real.pi_pos]
  have hs:=DiskCovering.N23.Lower.Geometry.SingleCapSpan.sine_concave.2 hlo hhi
    (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (0 : ℝ)≤1/2)
    (by norm_num : (1/2 : ℝ)+1/2=1)
  simp only [smul_eq_mul] at hs
  rw [show (1/2 : ℝ)*(2*Real.pi*((gapCap : ℝ)-3/1250))+
      (1/2)*(2*Real.pi*(gapCap : ℝ))=Real.pi*(2*(gapCap : ℝ)-3/1250) by ring] at hs
  have hl:=Energy.SupportCapacity.TangentCertificate.checkSinPi_sound deficitLeft_checked
  have hh:=Energy.SupportCapacity.TangentCertificate.checkSinPi_sound deficitRight_checked
  have hl' : (deficitLeft.lo : ℝ)≤Real.sin (2*Real.pi*((gapCap : ℝ)-3/1250)) := by
    convert hl.1 using 1; norm_num [gapCap]; ring_nf
  have hh' : (deficitRight.lo : ℝ)≤Real.sin (2*Real.pi*(gapCap : ℝ)) := by
    convert hh.1 using 1; norm_num [gapCap]; ring_nf
  have hgate : 2*U*(191/100 : ℝ)≤(deficitLeft.lo : ℝ)+(deficitRight.lo : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr fixed_comparisons.2.2.2.2.2.2.2.2
    norm_num only [U, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
    exact hcast
  have hm:=Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤Real.pi*(2*(gapCap : ℝ)-3/1250) by
      norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat]
      nlinarith only [Real.pi_pos])
    (show Real.pi*δ≤Real.pi/2 by
      have hcap : 2*(gapCap : ℝ)≤1/2 := by norm_num [gapCap]
      nlinarith only [hδ.2,hcap,Real.pi_pos])
    (show Real.pi*(2*(gapCap : ℝ)-3/1250)≤Real.pi*δ from
      mul_le_mul_of_nonneg_left hδ.1 Real.pi_pos.le)
  nlinarith only [hs,hl',hh',hgate,hm]

theorem tall {lo mid hi : ℝ} {A B W S : Point}
    (hspan : hi-lo∈Set.Icc (2*(gapCap : ℝ)-3/1250) (2*(gapCap : ℝ)))
    (hlo : sqDist (boundaryPoint lo) A≤U^2)
    (hmA : sqDist (boundaryPoint mid) A≤U^2)
    (hmB : sqDist (boundaryPoint mid) B≤U^2)
    (hhi : sqDist (boundaryPoint hi) B≤U^2)
    (hwA : sqDist W A≤U^2) (hwB : sqDist W B≤U^2)
    (hwS : sqDist W S≤U^2) : DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U<length S := by
  have hl:=length_le_of_sq_le U_pos.le (show sqNorm (vsub (boundaryPoint lo) (A)) ≤ U^2 from hlo)
  have hh:=length_le_of_sq_le U_pos.le (show sqNorm (vsub (boundaryPoint hi) (B)) ≤ U^2 from hhi)
  have h₁:=length_vsub_triangle (boundaryPoint lo) A (boundaryPoint hi)
  have h₂:=length_vsub_triangle A B (boundaryPoint hi)
  rw [length_vsub_swap B (boundaryPoint hi)] at h₂
  have hpath : length (vsub (boundaryPoint lo) (boundaryPoint hi))≤edgeLength A B+2*U := by
    change length (vsub (boundaryPoint lo) (boundaryPoint hi)) ≤ length (vsub A B)+2*U
    linarith only [hl,hh,h₁,h₂]
  have hd0 : 0 ≤ hi-lo :=
    (show (0 : ℝ) ≤ 2*(gapCap : ℝ)-3/1250 by norm_num [gapCap]).trans hspan.1
  have hd1 : hi-lo ≤ 1 :=
    hspan.2.trans (show 2*(gapCap : ℝ) ≤ 1 by norm_num [gapCap])
  have hs := DiskCovering.Geometry.FiniteComplex.FiniteRodArc.chord_sine_le hd0 hd1 hpath
  have hsin:=sine_lower hspan
  have hchord : (91/50 : ℝ)*U≤edgeLength A B := by linarith only [hs,hsin]
  have hhalf : ((91/100 : ℝ)*U)^2≤(edgeLength A B/2)^2 := by
    have hnonneg : (0 : ℝ) ≤ (91/100)*U := mul_nonneg (by norm_num) U_pos.le
    have hdist : 0 ≤ edgeLength A B/2 := div_nonneg (length_nonneg _) (by norm_num)
    exact (sq_le_sq₀ hnonneg hdist).mpr (by linarith only [hchord])
  have hlens (p : Point) (hA : sqDist p A≤U^2) (hB : sqDist p B≤U^2) :
      length (vsub p (edgeMidpoint A B))≤(83/200 : ℝ)*U := by
    have h:=midpoint_lens_square hA hB
    change sqNorm (vsub p (edgeMidpoint A B))+(edgeLength A B/2)^2 ≤ U^2 at h
    apply length_le_of_sq_le (mul_nonneg (by norm_num) U_pos.le)
    nlinarith only [h,hhalf,sq_nonneg U]
  have hx:=hlens (boundaryPoint mid) hmA hmB
  have hw:=hlens W hwA hwB
  have hS:=length_le_of_sq_le U_pos.le (show sqNorm (vsub (W) (S)) ≤ U^2 from hwS)
  have h₃:=length_vsub_triangle (boundaryPoint mid) (edgeMidpoint A B) W
  rw [length_vsub_swap (edgeMidpoint A B) W] at h₃
  have h₄:=length_vsub_triangle (boundaryPoint mid) W S
  have hnear : length (vsub (boundaryPoint mid) S)≤U+2*((83/200 : ℝ)*U) := by
    linarith only [hx,hw,hS,h₃,h₄]
  have hx1 : length (boundaryPoint mid)=1 := by
    unfold length
    rw [boundaryPoint_sqNorm]
    norm_num
  have hrad:=length_lower_of_near (show (1 : ℝ)≤length (boundaryPoint mid) by rw [hx1]) hnear
  have hmargin : DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U<1-(U+2*((83/200 : ℝ)*U)) := by
    norm_num [DiskCovering.N23.Lower.Geometry.TallFanPhase.tall,U,upperRadiusQ]
  exact hmargin.trans_le hrad

end
end DiskCovering.N23.Lower.Geometry.SingleCapInternalDeficit
