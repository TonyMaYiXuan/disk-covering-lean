module

public import DiskCovering.N23.Lower.Geometry.SharedEarCone
public import DiskCovering.Energy.SupportCapacity.SupportCapacityLength

@[expose] public section

/-! A common-owner/common-shallow-point lens for the two actual
outside witnesses. Each witness lies in both original radius-r disks.
The midpoint radius and its viewing cone are bounded together; they
are never optimized independently. -/

namespace DiskCovering.N23.Lower.Geometry.SharedOwnerLens
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

def ratio (s t : ℝ) : ℝ := (1+lengthRoot (t-s))/(s+(t-s)/2)

theorem lengthRoot_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    lengthRoot b ≤ lengthRoot a := by
  apply Real.sqrt_le_sqrt
  have h := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a+b by linarith only [ha,hab])
  nlinarith only [h]

theorem height_ratio_square {B x y : ℝ} (hB : 1 ≤ B)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (1+x)^2*(B+y^2) ≤ (1+y)^2*(B+x^2) := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hx1 : x ≤ 1 := hxy.trans hy
  have hprod : x*y ≤ 1 := by
    exact (mul_le_mul hx1 hy hy0 (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (by norm_num)
  have h₀ := mul_nonneg (show 0 ≤ B-1 by linarith only [hB]) (add_nonneg hx hy0)
  have h₁ : 0 ≤ B-x*y := by linarith only [hprod,hB]
  have h₂ := mul_nonneg (sub_nonneg.mpr hxy)
    (show 0 ≤ 2*(B-x*y)+(B-1)*(x+y) by linarith only [h₀,h₁])
  have he : (1+y)^2*(B+x^2)-(1+x)^2*(B+y^2)=
      (y-x)*(2*(B-x*y)+(B-1)*(x+y)) := by ring
  linarith only [he,h₂]

theorem scalar_ratio_bound {s t a d m : ℝ}
    (hs : 1 < s) (hsup : s ≤ 3/2) (ht : 3 < t) (hta : t ≤ a)
    (hd : d ∈ Set.Icc (0 : ℝ) 2) (hsep : a-s ≤ d) (hm : 0 ≤ m)
    (hmid : m^2=(a^2+s^2)/2-(d/2)^2) :
    1+lengthRoot d < m ∧ (1+lengthRoot d)/m ≤ ratio s t := by
  let x := lengthRoot d
  let y := lengthRoot (a-s)
  let B := (a^2+s^2)/2-1
  have ha : 3 < a := ht.trans_le hta
  have has : 0 < a-s := by linarith only [ha,hsup]
  have hts : 0 ≤ t-s := by linarith only [ht,hsup]
  have hxd : x^2=1-(d/2)^2 := lengthRoot_sq hd
  have hyd : y^2=1-((a-s)/2)^2 := lengthRoot_sq ⟨has.le,hsep.trans hd.2⟩
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx1 : x ≤ 1 := lengthRoot_le_one d
  have hy1 : y ≤ 1 := lengthRoot_le_one (a-s)
  have hxy : x ≤ y := lengthRoot_antitone has.le hsep
  have hB : 4 < B := by
    have ha2 := mul_pos (show 0 < a-3 by linarith only [ha])
      (show 0 < a+3 by linarith only [ha])
    have hs2 := mul_pos (sub_pos.mpr hs) (show 0 < s+1 by linarith only [hs])
    dsimp only [B]
    nlinarith only [ha2,hs2]
  have hmx : m^2=B+x^2 := by dsimp only [B]; nlinarith only [hmid,hxd]
  have hm2 : 2 < m := by nlinarith only [hm,hmx,hB,sq_nonneg x]
  have hfar : 1+x < m := by linarith only [hm2,hx1]
  have hmpos : 0 < m := by linarith only [hm2]
  have hsum : 0 < a+s := by linarith only [ha,hs]
  have hsumT : 0 < t+s := by linarith only [ht,hs]
  have hmean : B+y^2=((a+s)/2)^2 := by
    dsimp only [B]
    nlinarith only [hyd]
  have hsq := height_ratio_square (show 1 ≤ B by linarith only [hB]) hx hxy hy1
  rw [hmean,←hmx] at hsq
  have hlinear : (1+x)*((a+s)/2) ≤ (1+y)*m := by
    apply nonneg_le_of_sq_le (by positivity) (by positivity)
    nlinarith only [hsq]
  have hratio : (1+x)/m ≤ 2*(1+y)/(a+s) := by
    apply (div_le_div_iff₀ hmpos hsum).mpr
    nlinarith only [hlinear]
  have hyT : y ≤ lengthRoot (t-s) :=
    lengthRoot_antitone hts (by linarith only [hta])
  have hnum : 2*(1+y) ≤ 2*(1+lengthRoot (t-s)) := by linarith only [hyT]
  have h₁ := div_le_div_of_nonneg_right hnum hsum.le
  have h₂ := div_le_div_of_nonneg_left
    (show 0 ≤ 2*(1+lengthRoot (t-s)) by
      have hh := Real.sqrt_nonneg (1-((t-s)/2)^2)
      change 0 ≤ lengthRoot (t-s) at hh
      positivity) hsumT (show t+s ≤ a+s by linarith only [hta])
  have he : 2*(1+lengthRoot (t-s))/(t+s)=ratio s t := by
    unfold ratio
    rw [show s+(t-s)/2=(t+s)/2 by ring]
    field_simp [hsumT.ne']
  exact ⟨hfar,hratio.trans ((h₁.trans h₂).trans_eq he)⟩

theorem merged_tip_bound {O S H K W₀ W₁ : Point} {r s t : ℝ}
    (hr : 0 < r) (hs : 1 < s) (hsup : s ≤ 3/2) (ht : 3 < t)
    (hS : length S=r*s) (hO : r*t ≤ length O)
    (hW₀O : sqDist W₀ O ≤ r^2) (hW₀S : sqDist W₀ S ≤ r^2)
    (hW₀H : sqDist W₀ H ≤ r^2)
    (hW₁O : sqDist W₁ O ≤ r^2) (hW₁S : sqDist W₁ S ≤ r^2)
    (hW₁K : sqDist W₁ K ≤ r^2) :
    angle H K ≤ 2*Real.arcsin (ratio s t) := by
  let M := edgeMidpoint O S
  let a := length O/r
  let d := edgeLength O S/r
  let m := length M/r
  have hta : t ≤ a := by
    apply (le_div_iff₀ hr).mpr
    nlinarith only [hO]
  have hd : d ∈ Set.Icc (0 : ℝ) 2 := normalizedLength_mem hr hW₀O hW₀S
  have hsep : a-s ≤ d := by
    have hnear := length_lower_of_near (le_refl (length O))
      (le_refl (length (vsub O S)))
    rw [hS] at hnear
    apply (le_div_iff₀ hr).mpr
    have he : (a-s)*r=length O-r*s := by dsimp only [a]; field_simp [hr.ne']
    rw [he]
    change length O - length (vsub O S) ≤ _ at hnear
    change length O - r*s ≤ length (vsub O S)
    linarith only [hnear]
  have hm : 0 ≤ m := div_nonneg (length_nonneg _) hr.le
  have hmid : m^2=(a^2+s^2)/2-(d/2)^2 := by
    have hp := midpoint_parallelogram O S
    rw [hS] at hp
    dsimp only [m,a,d,M]
    field_simp [hr.ne']
    nlinarith only [hp]
  obtain ⟨hfar,hratio⟩ := scalar_ratio_bound hs hsup ht hta hd hsep hm hmid
  have hM : r*(1+lengthRoot d) < length M := by
    have h := (lt_div_iff₀ hr).mp hfar
    nlinarith only [h]
  have hMR : 0 ≤ r*(1+lengthRoot d) := by
    have hx : 0 ≤ lengthRoot d := Real.sqrt_nonneg _
    positivity
  have hmid₀ := midpoint_lens hr hW₀O hW₀S
  have hmid₁ := midpoint_lens hr hW₁O hW₁S
  have htip₀ : sqDist M H ≤ (r*(1+lengthRoot d))^2 := by
    have hrod := length_le_of_sq_le (p:=vsub W₀ H) hr.le hW₀H
    have htri := length_vsub_triangle M W₀ H
    rw [length_vsub_swap M W₀] at htri
    have hlen : length (vsub M H) ≤ r*(1+lengthRoot d) := by
      change length (vsub W₀ M) ≤ r*lengthRoot d at hmid₀
      nlinarith only [hrod,htri,hmid₀]
    have hh := (sq_le_sq₀ (length_nonneg _) hMR).mpr hlen
    rw [length_sq] at hh
    exact hh
  have htip₁ : sqDist M K ≤ (r*(1+lengthRoot d))^2 := by
    have hrod := length_le_of_sq_le (p:=vsub W₁ K) hr.le hW₁K
    have htri := length_vsub_triangle M W₁ K
    rw [length_vsub_swap M W₁] at htri
    have hlen : length (vsub M K) ≤ r*(1+lengthRoot d) := by
      change length (vsub W₁ M) ≤ r*lengthRoot d at hmid₁
      nlinarith only [hrod,htri,hmid₁]
    have hh := (sq_le_sq₀ (length_nonneg _) hMR).mpr hlen
    rw [length_sq] at hh
    exact hh
  have hview := disk_view_bound hMR hM (le_refl (length M)) htip₀ htip₁
  have he : r*(1+lengthRoot d)/length M=(1+lengthRoot d)/m := by
    dsimp only [m]
    field_simp [hr.ne',show length M ≠ 0 by linarith only [hM,hMR]]
  rw [he] at hview
  have harc := Real.arcsin_le_arcsin hratio
  have hshare := hview.trans (div_le_div_of_nonneg_right harc Real.pi_pos.le)
  change angle H K/(2*Real.pi) ≤ Real.arcsin (ratio s t)/Real.pi at hshare
  have h := (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mp hshare
  have hpi : (Real.arcsin (ratio s t)/Real.pi)*(2*Real.pi)=
      2*Real.arcsin (ratio s t) := by field_simp [Real.pi_ne_zero]
  rwa [hpi] at h

end
end DiskCovering.N23.Lower.Geometry.SharedOwnerLens
