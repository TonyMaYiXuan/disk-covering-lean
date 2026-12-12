module

public import DiskCovering.N23.Lower.Geometry.SharedEarPatchPair
public import DiskCovering.N23.Lower.Geometry.SharedOwnerLens

@[expose] public section

/-! The optimal deterministic split of the same length-two root
chord. The two arcsines are angles of one triangle with sides s,l,3;
the common altitude proves their exact arccosine sum. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarTriangleSplit
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

def nearPart (s l : ℝ) : ℝ := (9+s^2-l^2)/6
def triangleAngle (s l : ℝ) : ℝ := Real.arccos ((l^2+(s^2-9))/(2*s*l))

theorem split_bounds {s l : ℝ} (hs : 1 < s) (hsup : s ≤ 3/2)
    (hl : 2 < l) (hlup : l < 23/8) :
    0 < nearPart s l ∧ nearPart s l < s ∧
      0 < 2-nearPart s l ∧ 0 < 3-nearPart s l ∧ 3-nearPart s l < l := by
  have hl3 : l < 3 := by linarith only [hlup]
  have hs0 : 0 < s := by linarith only [hs]
  have hlow := mul_pos (show 0 < 3-l by linarith only [hl3])
    (show 0 < 3+l by linarith only [hl])
  have hnear := mul_pos (show 0 < l-(3-s) by linarith only [hl,hs])
    (show 0 < l+(3-s) by linarith only [hl,hsup])
  have hfar := mul_pos (show 0 < s-(3-l) by linarith only [hl,hs])
    (show 0 < s+(3-l) by linarith only [hs,hl3])
  dsimp only [nearPart]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith only [hlow,hnear,hfar,hsup,sq_nonneg s]

theorem arcsin_sum {s l : ℝ} (hs : 1 < s) (hsup : s ≤ 3/2)
    (hl : 2 < l) (hlup : l < 23/8) :
    Real.arcsin (nearPart s l/s)+Real.arcsin ((3-nearPart s l)/l)=triangleAngle s l := by
  let p := nearPart s l
  let h := Real.sqrt (s^2-p^2)
  obtain ⟨hp,hps,hq,hq3,hql⟩ := split_bounds hs hsup hl hlup
  have hs0 : 0 < s := by linarith only [hs]
  have hl0 : 0 < l := by linarith only [hl]
  have hu0 : 0 ≤ p/s := (div_pos hp hs0).le
  have hu1 : p/s < 1 := (div_lt_one hs0).mpr hps
  have hv0 : 0 ≤ (3-p)/l := (div_pos hq3 hl0).le
  have hv1 : (3-p)/l < 1 := (div_lt_one hl0).mpr hql
  have hheight : s^2-p^2=l^2-(3-p)^2 := by dsimp only [p,nearPart]; ring
  have hrad : 0 ≤ s^2-p^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hps) (show 0 < s+p by linarith only [hs0,hp])]
  have hsq : h^2=s^2-p^2 := Real.sq_sqrt hrad
  have huCos : Real.cos (Real.arcsin (p/s))=h/s := by
    rw [Real.cos_arcsin]
    simpa only [profileRoot,sub_zero,h] using arcsin_root_normalize (j:=0) hp (by simpa only [sub_zero] using hps)
  have hvCos : Real.cos (Real.arcsin ((3-p)/l))=h/l := by
    rw [Real.cos_arcsin]
    have hr := arcsin_root_normalize (j:=0) (c:=3-p) (T:=l)
      (show 0 < 3-p from hq3) (by simpa only [sub_zero] using hql)
    simp only [profileRoot,sub_zero] at hr
    rw [← hheight] at hr
    exact hr
  have huSin : Real.sin (Real.arcsin (p/s))=p/s :=
    Real.sin_arcsin (by linarith only [hu0]) hu1.le
  have hvSin : Real.sin (Real.arcsin ((3-p)/l))=(3-p)/l :=
    Real.sin_arcsin (by linarith only [hv0]) hv1.le
  have hcos : Real.cos (Real.arcsin (p/s)+Real.arcsin ((3-p)/l))=
      (l^2+(s^2-9))/(2*s*l) := by
    rw [Real.cos_add,huCos,hvCos,huSin,hvSin]
    field_simp [hs0.ne',hl0.ne']
    have he : 6*p=9+s^2-l^2 := by dsimp only [p,nearPart]; ring
    nlinarith only [hsq,he]
  have h₀ : 0 ≤ Real.arcsin (p/s)+Real.arcsin ((3-p)/l) :=
    add_nonneg (Real.arcsin_nonneg.mpr hu0) (Real.arcsin_nonneg.mpr hv0)
  have hπ : Real.arcsin (p/s)+Real.arcsin ((3-p)/l) ≤ Real.pi := by
    linarith only [Real.arcsin_le_pi_div_two (p/s),Real.arcsin_le_pi_div_two ((3-p)/l)]
  have he := Real.arccos_cos h₀ hπ
  rw [hcos] at he
  exact he.symm

def capacity (s t b c : ℝ) : ℝ :=
  (2*Real.arcsin (DiskCovering.N23.Lower.Geometry.SharedOwnerLens.ratio s t)+
    triangleAngle s (radialT U b-1)+Real.arcsin (1/(radialT U b-1))+
    triangleAngle s (radialT U c-1)+Real.arcsin (1/(radialT U c-1)))/(4*Real.pi)

theorem bound {O A H S K B W₀ W₁ : Point} {s t b c : ℝ}
    (hs : 1 < s) (hsup : s ≤ 3/2)
    (hb : b ∈ physicalDomain U) (hc : c ∈ physicalDomain U)
    (hS : U*s ≤ length S) (hO : 2*U < length O)
    (hW₀ : U*(radialT U b-1) ≤ length W₀)
    (hW₁ : U*(radialT U c-1) ≤ length W₁)
    (hOH : sqDist O H ≤ (2*U)^2) (hOS : sqDist O S ≤ (2*U)^2)
    (hOK : sqDist O K ≤ (2*U)^2)
    (hW₀A : sqDist W₀ A ≤ U^2) (hW₀H : sqDist W₀ H ≤ U^2)
    (hW₁K : sqDist W₁ K ≤ U^2) (hW₁B : sqDist W₁ B ≤ U^2)
    (hAS : edgeLength S A ≤ 2*U) (hSB : edgeLength S B ≤ 2*U)
    (hleft : DiskCovering.Geometry.Basic.SignedAngle.turn A H+DiskCovering.Geometry.Basic.SignedAngle.turn H S=DiskCovering.Geometry.Basic.SignedAngle.turn A S)
    (hright : DiskCovering.Geometry.Basic.SignedAngle.turn S K+DiskCovering.Geometry.Basic.SignedAngle.turn K B=DiskCovering.Geometry.Basic.SignedAngle.turn S B)
    (hmerge : angle H K ≤ 2*Real.arcsin (DiskCovering.N23.Lower.Geometry.SharedOwnerLens.ratio s t)) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn A S+DiskCovering.Geometry.Basic.SignedAngle.turn S B| ≤ capacity s t b c := by
  have hTb := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb
  have hTc := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hc
  have hLb : 2 < radialT U b-1 := by linarith only [hTb.2.2.1]
  have hLc : 2 < radialT U c-1 := by linarith only [hTc.2.2.1]
  have hLbup : radialT U b-1 < 23/8 := by linarith only [hTb.2.1]
  have hLcup : radialT U c-1 < 23/8 := by linarith only [hTc.2.1]
  obtain ⟨hp₀,hpS₀,hq₀,_,hqL₀⟩ := split_bounds hs hsup hLb hLbup
  obtain ⟨hp₁,hpS₁,hq₁,_,hqL₁⟩ := split_bounds hs hsup hLc hLcup
  have hqScaled₀ := mul_lt_mul_of_pos_left hqL₀ U_pos
  have hqScaled₁ := mul_lt_mul_of_pos_left hqL₁ U_pos
  have h := DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.split_bound U_pos
    (mul_nonneg U_pos.le hp₀.le) (mul_nonneg U_pos.le hq₀.le)
    (mul_nonneg U_pos.le hp₁.le) (mul_nonneg U_pos.le hq₁.le)
    (show 0 < U*nearPart s (radialT U b-1)+U*(2-nearPart s (radialT U b-1)) by nlinarith only [U_pos])
    (show 0 < U*nearPart s (radialT U c-1)+U*(2-nearPart s (radialT U c-1)) by nlinarith only [U_pos])
    (show U+U*(2-nearPart s (radialT U b-1)) < U*(radialT U b-1) by nlinarith only [hqScaled₀])
    (show U+U*(2-nearPart s (radialT U c-1)) < U*(radialT U c-1) by nlinarith only [hqScaled₁])
    (mul_lt_mul_of_pos_left hpS₀ U_pos) (mul_lt_mul_of_pos_left hpS₁ U_pos)
    hW₀ hW₁ hS hO hOH hOS hOK hW₀A hW₀H hW₁K hW₁B
    (by nlinarith only [hAS]) (by nlinarith only [hSB]) hleft hright hmerge
  have hrat (l : ℝ) (hl : 2 < l) :
      (U*nearPart s l)/(U*s)=nearPart s l/s ∧
      (U+U*(2-nearPart s l))/(U*l)=(3-nearPart s l)/l ∧
      U/(U*l)=1/l := by
    refine ⟨mul_div_mul_left _ _ U_pos.ne',?_,?_⟩
    · field_simp [U_pos.ne',show l ≠ 0 by linarith only [hl]]
      ring
    · field_simp [U_pos.ne',show l ≠ 0 by linarith only [hl]]
  rw [(hrat _ hLb).1,(hrat _ hLb).2.1,(hrat _ hLb).2.2,
    (hrat _ hLc).1,(hrat _ hLc).2.1,(hrat _ hLc).2.2] at h
  have hbAngle := arcsin_sum hs hsup hLb hLbup
  have hcAngle := arcsin_sum hs hsup hLc hLcup
  unfold capacity
  convert h using 1
  congr 1
  linarith only [hbAngle,hcAngle]

end
end DiskCovering.N23.Lower.Geometry.SharedEarTriangleSplit
