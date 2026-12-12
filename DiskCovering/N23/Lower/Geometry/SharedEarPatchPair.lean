module

public import DiskCovering.N23.Lower.Geometry.SharedEarCollision

@[expose] public section

/-! Two short ears at one repeated owner. Both paths use the same
shallow endpoint S and the same merged pair of ear tips H,K. The far
endpoints keep their separate original outside witnesses. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarPatchPair
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

theorem split_bound {O A H S K B W₀ W₁ : Point}
    {r p₀ q₀ p₁ q₁ d₀ d₁ dS m : ℝ}
    (hr : 0 < r) (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁)
    (hsum₀ : 0 < p₀+q₀) (hsum₁ : 0 < p₁+q₁)
    (hd₀ : r+q₀ < d₀) (hd₁ : r+q₁ < d₁)
    (hpS₀ : p₀ < dS) (hpS₁ : p₁ < dS)
    (hW₀ : d₀ ≤ length W₀) (hW₁ : d₁ ≤ length W₁) (hS : dS ≤ length S)
    (hO : 2*r < length O)
    (hOH : sqDist O H ≤ (2*r)^2) (hOS : sqDist O S ≤ (2*r)^2)
    (hOK : sqDist O K ≤ (2*r)^2)
    (hW₀A : sqDist W₀ A ≤ r^2) (hW₀H : sqDist W₀ H ≤ r^2)
    (hW₁K : sqDist W₁ K ≤ r^2) (hW₁B : sqDist W₁ B ≤ r^2)
    (hAS : edgeLength S A ≤ p₀+q₀) (hSB : edgeLength S B ≤ p₁+q₁)
    (hleft : DiskCovering.Geometry.Basic.SignedAngle.turn A H+DiskCovering.Geometry.Basic.SignedAngle.turn H S=DiskCovering.Geometry.Basic.SignedAngle.turn A S)
    (hright : DiskCovering.Geometry.Basic.SignedAngle.turn S K+DiskCovering.Geometry.Basic.SignedAngle.turn K B=DiskCovering.Geometry.Basic.SignedAngle.turn S B)
    (hmerge : angle H K ≤ m) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn A S+DiskCovering.Geometry.Basic.SignedAngle.turn S B| ≤
      (m+Real.arcsin (p₀/dS)+Real.arcsin ((r+q₀)/d₀)+Real.arcsin (r/d₀)+
        Real.arcsin (p₁/dS)+Real.arcsin ((r+q₁)/d₁)+Real.arcsin (r/d₁))/(4*Real.pi) := by
  have hpi : 0 < 2*Real.pi := by positivity
  have hdS : 0 < dS := by linarith only [hp₀,hpS₀]
  have hAnear := length_lower_of_near (le_refl (length W₀))
    (length_le_of_sq_le hr.le hW₀A)
  have hBnear := length_lower_of_near (le_refl (length W₁))
    (length_le_of_sq_le hr.le hW₁B)
  have hqA : q₀ < length A := by linarith only [hAnear,hW₀,hd₀]
  have hqB : q₁ < length B := by linarith only [hBnear,hW₁,hd₁]
  have hchord₀ := DiskCovering.N23.Lower.Geometry.SharedEarCone.chord_split_angle hp₀ hq₀ hsum₀ (hpS₀.trans_le hS) hqA hAS
  have hchord₁ := DiskCovering.N23.Lower.Geometry.SharedEarCone.chord_split_angle hp₁ hq₁ hsum₁ (hpS₁.trans_le hS) hqB hSB
  rw [angle_symm S A] at hchord₀
  have hratio₀ := Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hp₀ hdS hS)
  have hratio₁ := Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hp₁ hdS hS)
  have hfirst := abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.turn A S) (DiskCovering.Geometry.Basic.SignedAngle.turn S B)
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,←add_div] at hfirst
  have hfirst' := (le_div_iff₀ hpi).mp hfirst
  have htelescope := DiskCovering.N23.Lower.Geometry.SharedEarCone.merge_turns (by positivity : 0 ≤ 2*r)
    hO hOH hOS hOK
  have hturn : DiskCovering.Geometry.Basic.SignedAngle.turn A S+DiskCovering.Geometry.Basic.SignedAngle.turn S B=
      DiskCovering.Geometry.Basic.SignedAngle.turn A H+DiskCovering.Geometry.Basic.SignedAngle.turn H K+DiskCovering.Geometry.Basic.SignedAngle.turn K B := by
    rw [←hleft,←hright]
    linarith only [htelescope]
  have hsecond := (abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.turn A H+DiskCovering.Geometry.Basic.SignedAngle.turn H K)
      (DiskCovering.Geometry.Basic.SignedAngle.turn K B)).trans
    (add_le_add_left (abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.turn A H) (DiskCovering.Geometry.Basic.SignedAngle.turn H K)) _)
  rw [←hturn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,
    ←add_div,←add_div] at hsecond
  have hsecond' := (le_div_iff₀ hpi).mp hsecond
  have hcone₀ := DiskCovering.N23.Lower.Geometry.SharedEarCone.angle_add_aperture_le hr hq₀ (hd₀.trans_le hW₀) hW₀A
  have hcone₁ := DiskCovering.N23.Lower.Geometry.SharedEarCone.angle_add_aperture_le hr hq₁ (hd₁.trans_le hW₁) hW₁B
  rw [angle_symm W₀ A] at hcone₀
  have hconeRatio₀ := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ r+q₀)
      (by linarith only [hr,hq₀,hd₀] : 0 < d₀) hW₀)
  have hconeRatio₁ := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ r+q₁)
      (by linarith only [hr,hq₁,hd₁] : 0 < d₁) hW₁)
  have hH : angle W₀ H ≤ Real.arcsin (r/d₀) := by
    exact (div_le_div_iff_of_pos_right hpi).mp
      (disk_center_view_bound hr.le (by linarith only [hd₀,hq₀]) hW₀ hW₀H)
  have hK : angle K W₁ ≤ Real.arcsin (r/d₁) := by
    rw [angle_symm K W₁]
    exact (div_le_div_iff_of_pos_right hpi).mp
      (disk_center_view_bound hr.le (by linarith only [hd₁,hq₁]) hW₁ hW₁K)
  have hpath₀ := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle A H W₀
  have hpath₁ := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle K B W₁
  apply (le_div_iff₀ (by positivity : 0 < 4*Real.pi)).mpr
  linarith only [hfirst',hsecond',hchord₀,hchord₁,hratio₀,hratio₁,hcone₀,hcone₁,
    hconeRatio₀,hconeRatio₁,hH,hK,hpath₀,hpath₁,hmerge]

def far (σ b : ℝ) : ℝ :=
  (2*Real.arcsin (3/(σ+radialT U b-1))+
    Real.arcsin (1/(radialT U b-1)))/(4*Real.pi)

def capacity (σ z b c : ℝ) : ℝ := basicCapacity .G U z/2+far σ b+far σ c

def nearPart (σ b : ℝ) : ℝ := 3*σ/(σ+(radialT U b-1))

theorem nearPart_bounds {σ b : ℝ} (hσ : 1 < σ) (hσup : σ ≤ 17/8)
    (hb : b ∈ physicalDomain U) :
    0 ≤ nearPart σ b ∧ nearPart σ b < 2 ∧ nearPart σ b < σ ∧
      0 ≤ 2-nearPart σ b ∧ 3-nearPart σ b < radialT U b-1 := by
  let L := radialT U b-1
  have hL : 2 < L := by
    have h := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb).2.2.1
    dsimp only [L]
    linarith only [h]
  have hd : 0 < σ+L := by linarith only [hσ,hL]
  have hpos : 0 ≤ nearPart σ b := by
    change 0 ≤ 3*σ/(σ+L)
    positivity
  have htwo : nearPart σ b < 2 := by
    change 3*σ/(σ+L) < 2
    apply (div_lt_iff₀ hd).mpr
    linarith only [hσup,hL]
  have hnear : nearPart σ b < σ := by
    change 3*σ/(σ+L) < σ
    apply (div_lt_iff₀ hd).mpr
    nlinarith only [mul_pos (show 0 < σ by linarith only [hσ])
      (show 0 < σ+L-3 by linarith only [hσ,hL])]
  have hfar : 3-nearPart σ b < L := by
    apply (mul_lt_mul_iff_of_pos_right hd).mp
    have he : (3-nearPart σ b)*(σ+L)=3*L := by
      change (3-3*σ/(σ+L))*(σ+L)=3*L
      field_simp [hd.ne']
      ring
    rw [he]
    nlinarith only [mul_pos (show 0 < L by linarith only [hL])
      (show 0 < σ+L-3 by linarith only [hσ,hL])]
  exact ⟨hpos,htwo,hnear,by linarith only [htwo],hfar⟩

theorem nearPart_ratios {σ b : ℝ} (hσ : 1 < σ) (hb : b ∈ physicalDomain U) :
    nearPart σ b/σ=3/(σ+radialT U b-1) ∧
      (3-nearPart σ b)/(radialT U b-1)=3/(σ+radialT U b-1) := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb).2.2.1
  let L := radialT U b-1
  have hL : 2 < L := by dsimp only [L]; linarith only [hT]
  have hden : 0 < σ+L := by linarith only [hσ,hL]
  have he : σ+radialT U b-1=σ+L := by dsimp only [L]; ring
  rw [he]
  have hp : nearPart σ b = 3*σ/(σ+L) := rfl
  rw [hp]
  constructor
  · field_simp [show σ ≠ 0 by linarith only [hσ], hden.ne']
  · change (3-3*σ/(σ+L))/L=3/(σ+L)
    field_simp [show L ≠ 0 by linarith only [hL], hden.ne']
    ring

theorem coarse_bound {O A H S K B W₀ W₁ : Point} {σ z b c : ℝ}
    (hσ : 1 < σ) (hσup : σ ≤ 17/8)
    (hz : z ∈ physicalDomain U) (hb : b ∈ physicalDomain U) (hc : c ∈ physicalDomain U)
    (hS : U*σ ≤ length S) (hO : U*radialT U z ≤ length O)
    (hW₀ : U*(radialT U b-1) ≤ length W₀)
    (hW₁ : U*(radialT U c-1) ≤ length W₁)
    (hOH : sqDist O H ≤ (2*U)^2) (hOS : sqDist O S ≤ (2*U)^2)
    (hOK : sqDist O K ≤ (2*U)^2)
    (hW₀A : sqDist W₀ A ≤ U^2) (hW₀H : sqDist W₀ H ≤ U^2)
    (hW₁K : sqDist W₁ K ≤ U^2) (hW₁B : sqDist W₁ B ≤ U^2)
    (hAS : edgeLength S A ≤ 2*U) (hSB : edgeLength S B ≤ 2*U)
    (hleft : DiskCovering.Geometry.Basic.SignedAngle.turn A H+DiskCovering.Geometry.Basic.SignedAngle.turn H S=DiskCovering.Geometry.Basic.SignedAngle.turn A S)
    (hright : DiskCovering.Geometry.Basic.SignedAngle.turn S K+DiskCovering.Geometry.Basic.SignedAngle.turn K B=DiskCovering.Geometry.Basic.SignedAngle.turn S B) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn A S+DiskCovering.Geometry.Basic.SignedAngle.turn S B| ≤ capacity σ z b c := by
  obtain ⟨hp₀,hp₀two,hp₀S,hq₀,hq₀T⟩ := nearPart_bounds hσ hσup hb
  obtain ⟨hp₁,hp₁two,hp₁S,hq₁,hq₁T⟩ := nearPart_bounds hσ hσup hc
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hz).2.2.1
  have hscaledO := mul_lt_mul_of_pos_left (show 2 < radialT U z by linarith only [hT]) U_pos
  have hscaled₀ := mul_lt_mul_of_pos_left hq₀T U_pos
  have hscaled₁ := mul_lt_mul_of_pos_left hq₁T U_pos
  have hOfar : 2*U < length O := by linarith only [hO,hscaledO]
  have hview := disk_view_bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le)
    (show 2*U < U*radialT U z by linarith only [hscaledO]) hO hOH hOK
  have hrO : (2*U)/(U*radialT U z)=2/radialT U z := by
    field_simp [U_pos.ne',show radialT U z ≠ 0 by linarith only [hT]]
  rw [hrO] at hview
  have hmerge : angle H K ≤ 2*Real.arcsin (2/radialT U z) := by
    change angle H K/(2*Real.pi) ≤ _ at hview
    have h := (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mp hview
    have he : (Real.arcsin (2/radialT U z)/Real.pi)*(2*Real.pi)=
        2*Real.arcsin (2/radialT U z) := by field_simp [Real.pi_ne_zero]
    rwa [he] at h
  have h := split_bound U_pos
    (mul_nonneg U_pos.le hp₀) (mul_nonneg U_pos.le hq₀)
    (mul_nonneg U_pos.le hp₁) (mul_nonneg U_pos.le hq₁)
    (show 0 < U*nearPart σ b+U*(2-nearPart σ b) by nlinarith only [U_pos])
    (show 0 < U*nearPart σ c+U*(2-nearPart σ c) by nlinarith only [U_pos])
    (show U+U*(2-nearPart σ b) < U*(radialT U b-1) by nlinarith only [hscaled₀])
    (show U+U*(2-nearPart σ c) < U*(radialT U c-1) by nlinarith only [hscaled₁])
    (mul_lt_mul_of_pos_left hp₀S U_pos) (mul_lt_mul_of_pos_left hp₁S U_pos)
    hW₀ hW₁ hS hOfar hOH hOS hOK hW₀A hW₀H hW₁K hW₁B
    (by nlinarith only [hAS]) (by nlinarith only [hSB]) hleft hright hmerge
  have hrat (x : ℝ) (hx : x ∈ physicalDomain U) :
      (U*nearPart σ x)/(U*σ)=3/(σ+radialT U x-1) ∧
      (U+U*(2-nearPart σ x))/(U*(radialT U x-1))=3/(σ+radialT U x-1) ∧
      U/(U*(radialT U x-1))=1/(radialT U x-1) := by
    obtain ⟨ha,hb'⟩ := nearPart_ratios hσ hx
    have hX := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hx).2.2.1
    refine ⟨?_,?_,?_⟩
    · calc
        _=nearPart σ x/σ := mul_div_mul_left _ _ U_pos.ne'
        _=_ := ha
    · have he : (U+U*(2-nearPart σ x))/(U*(radialT U x-1))=
          (3-nearPart σ x)/(radialT U x-1) := by
        field_simp [U_pos.ne',show radialT U x-1 ≠ 0 by linarith only [hX]]
        ring
      exact he.trans hb'
    · field_simp [U_pos.ne',show radialT U x-1 ≠ 0 by linarith only [hX]]
  rw [(hrat b hb).1,(hrat b hb).2.1,(hrat b hb).2.2,
    (hrat c hc).1,(hrat c hc).2.1,(hrat c hc).2.2] at h
  convert h using 1
  unfold capacity far basicCapacity profile
  norm_num only [Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,sub_zero]
  ring

end
end DiskCovering.N23.Lower.Geometry.SharedEarPatchPair
