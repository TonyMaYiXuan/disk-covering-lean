module

public import DiskCovering.N23.Lower.Geometry.SharedEarCone
public import DiskCovering.N23.Lower.Geometry.SharedEarShadow
public import DiskCovering.N23.Lower.Geometry.SharedEarJoint

@[expose] public section

/-! The two actual paths through a colliding normal face and a short
ear are compared before taking their average. The chord is split at
one physical point. The far aperture is then joined to the same far
outside witness, so its radial denominator is not used independently.
-/

namespace DiskCovering.N23.Lower.Geometry.SharedEarCollision
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le sqNorm vsub)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

theorem normal_patch_split {O Y S H B Wz Wb : Point}
    {r p q dO dz db dS : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p+q)
    (hdO : 2*r < dO) (hdz : r < dz) (hdb : r+q < db) (hdS : p < dS)
    (hO : dO ≤ length O) (hWz : dz ≤ length Wz) (hWb : db ≤ length Wb)
    (hS : dS ≤ length S)
    (hOY : sqDist O Y ≤ (2*r)^2) (hOS : sqDist O S ≤ (2*r)^2)
    (hOH : sqDist O H ≤ (2*r)^2)
    (hWzY : sqDist Wz Y ≤ r^2) (hWzS : sqDist Wz S ≤ r^2)
    (hWbH : sqDist Wb H ≤ r^2) (hWbB : sqDist Wb B ≤ r^2)
    (hSB : edgeLength S B ≤ p+q)
    (hear : DiskCovering.Geometry.Basic.SignedAngle.turn S H+DiskCovering.Geometry.Basic.SignedAngle.turn H B=DiskCovering.Geometry.Basic.SignedAngle.turn S B) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B| ≤
      (2*Real.arcsin (r/dz)+2*Real.arcsin (2*r/dO)+
        Real.arcsin (p/dS)+Real.arcsin ((r+q)/db)+Real.arcsin (r/db))/(4*Real.pi) := by
  have hpi : 0 < 2*Real.pi := by positivity
  have hSO : 0 < dS := by linarith only [hp,hdS]
  have hBnear := length_lower_of_near (le_refl (length Wb))
    (length_le_of_sq_le hr.le hWbB)
  have hBq : q < length B := by linarith only [hBnear,hWb,hdb]
  have hchord := DiskCovering.N23.Lower.Geometry.SharedEarCone.chord_split_angle hp hq hpq (hdS.trans_le hS) hBq hSB
  have hSratio := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_left hp hSO hS)
  have hnormal := disk_view_bound hr.le hdz hWz hWzY hWzS
  have hnormal' : angle Y S ≤ 2*Real.arcsin (r/dz) := by
    change angle Y S/(2*Real.pi) ≤ Real.arcsin (r/dz)/Real.pi at hnormal
    have h := (div_le_iff₀ hpi).mp hnormal
    have he : (Real.arcsin (r/dz)/Real.pi)*(2*Real.pi)=
        2*Real.arcsin (r/dz) := by field_simp [Real.pi_ne_zero]
    rwa [he] at h
  have hfirst := abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.turn Y S) (DiskCovering.Geometry.Basic.SignedAngle.turn S B)
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn] at hfirst
  change |DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B| ≤
    angle Y S/(2*Real.pi)+angle S B/(2*Real.pi) at hfirst
  rw [← add_div] at hfirst
  have hfirst' := (le_div_iff₀ hpi).mp hfirst
  have hturn := DiskCovering.N23.Lower.Geometry.SharedEarCone.merge_turns (by positivity : 0 ≤ 2*r)
    (hdO.trans_le hO) hOY hOS hOH
  have hmerged : DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B=
      DiskCovering.Geometry.Basic.SignedAngle.turn Y H+DiskCovering.Geometry.Basic.SignedAngle.turn H B := by
    rw [←hear,←add_assoc,hturn]
  have howner := disk_view_bound (by positivity : 0 ≤ 2*r) hdO hO hOY hOH
  have howner' : angle Y H ≤ 2*Real.arcsin (2*r/dO) := by
    change angle Y H/(2*Real.pi) ≤ Real.arcsin (2*r/dO)/Real.pi at howner
    have h := (div_le_iff₀ hpi).mp howner
    have he : (Real.arcsin (2*r/dO)/Real.pi)*(2*Real.pi)=
        2*Real.arcsin (2*r/dO) := by field_simp [Real.pi_ne_zero]
    rwa [he] at h
  have hsecond := abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.turn Y H) (DiskCovering.Geometry.Basic.SignedAngle.turn H B)
  rw [←hmerged,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn] at hsecond
  change |DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B| ≤
    angle Y H/(2*Real.pi)+angle H B/(2*Real.pi) at hsecond
  rw [←add_div] at hsecond
  have hsecond' := (le_div_iff₀ hpi).mp hsecond
  have hHb : angle H Wb ≤ Real.arcsin (r/db) := by
    rw [angle_symm H Wb]
    have h := disk_center_view_bound hr.le (by linarith only [hdb,hq]) hWb hWbH
    exact (div_le_div_iff_of_pos_right hpi).mp h
  have hcone := DiskCovering.N23.Lower.Geometry.SharedEarCone.angle_add_aperture_le hr hq (hdb.trans_le hWb) hWbB
  have hconeRatio := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ r+q)
      (by linarith only [hr,hq,hdb] : 0 < db) hWb)
  have hpath := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle H B Wb
  apply (le_div_iff₀ (by positivity : 0 < 4*Real.pi)).mpr
  nlinarith only [hfirst',hsecond',hnormal',howner',hchord,hSratio,
    hHb,hcone,hconeRatio,hpath]

def normalPatch (z b : ℝ) : ℝ :=
  (2*DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal z+2*basicCapacity .G U z+
    2*DiskCovering.N23.Lower.Geometry.SharedEarJoint.value (3/2) z b+DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal b)/4

private theorem ratio_scale {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    (r*x)/(r*y)=x/y := by
  exact mul_div_mul_left x y hr.ne'

theorem normal_patch_bound {O Y S H B Wz Wb : Point} {z b : ℝ}
    (hz : z ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hO : U*radialT U z ≤ length O)
    (hWz : U*(radialT U z-1) ≤ length Wz)
    (hWb : U*(radialT U b-1) ≤ length Wb)
    (hOY : sqDist O Y ≤ (2*U)^2) (hOS : sqDist O S ≤ (2*U)^2)
    (hOH : sqDist O H ≤ (2*U)^2)
    (hWzY : sqDist Wz Y ≤ U^2) (hWzS : sqDist Wz S ≤ U^2)
    (hWbH : sqDist Wb H ≤ U^2) (hWbB : sqDist Wb B ≤ U^2)
    (hSB : edgeLength S B ≤ 2*U)
    (hear : DiskCovering.Geometry.Basic.SignedAngle.turn S H+DiskCovering.Geometry.Basic.SignedAngle.turn H B=DiskCovering.Geometry.Basic.SignedAngle.turn S B) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B| ≤ normalPatch z b := by
  let T := radialT U z
  let V := radialT U b
  let d := T+V-3
  let p := 3*(T-2)/d
  let q := 2-p
  have hT : 3 < T := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hz).2.2.1
  have hTup : T < 31/8 := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hz).2.1
  have hV : 3 < V := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb).2.2.1
  have hd : 3 < d := by dsimp only [d]; linarith only [hT,hV]
  have hp : 0 ≤ p := div_nonneg (by linarith only [hT]) (by linarith only [hd])
  have hp2 : p < 2 := by
    apply (div_lt_iff₀ (by linarith only [hd] : 0 < d)).mpr
    dsimp only [d]
    linarith only [hTup,hV]
  have hq : 0 ≤ q := by dsimp only [q]; linarith only [hp2]
  have hpq : p+q=2 := by dsimp only [q]; ring
  have hpT : p < T-2 := by
    have hpos : 0 < T-2 := by linarith only [hT]
    apply (div_lt_iff₀ (by linarith only [hd] : 0 < d)).mpr
    nlinarith only [mul_pos hpos (show 0 < d-3 by linarith only [hd])]
  have hqV : 1+q < V-1 := by
    have hratio : (1+q)*d=3*(V-1) := by
      dsimp only [q,p,d]
      field_simp [show T+V-3 ≠ 0 by linarith only [hT,hV]]
      ring
    have hdpos : 0 < d := by linarith only [hd]
    apply (mul_lt_mul_iff_of_pos_right hdpos).mp
    rw [hratio]
    nlinarith only [mul_pos (show 0 < V-1 by linarith only [hV])
      (show 0 < d-3 by linarith only [hd])]
  have hS : U*(T-2) ≤ length S := by
    have hnear := length_lower_of_near hO
      (length_le_of_sq_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le)
        (show sqNorm (vsub O S) ≤ (2*U)^2 from hOS))
    change U*T-2*U ≤ length S at hnear
    nlinarith only [hnear]
  have hscaledO := mul_lt_mul_of_pos_left (show 2 < T by linarith only [hT]) U_pos
  have hscaledZ := mul_lt_mul_of_pos_left (show 1 < T-1 by linarith only [hT]) U_pos
  have hscaledB := mul_lt_mul_of_pos_left hqV U_pos
  have h := normal_patch_split U_pos
    (mul_nonneg U_pos.le hp) (mul_nonneg U_pos.le hq)
    (show 0 < U*p+U*q by rw [←mul_add,hpq]; exact mul_pos U_pos (by norm_num))
    (show 2*U < U*T by linarith only [hscaledO])
    (show U < U*(T-1) by simpa only [mul_one] using hscaledZ)
    (show U+U*q < U*(V-1) by nlinarith only [hscaledB])
    (mul_lt_mul_of_pos_left hpT U_pos) hO hWz hWb hS
    hOY hOS hOH hWzY hWzS hWbH hWbB
    (by simpa only [←mul_add,hpq,mul_comm U 2] using hSB) hear
  have hpRatio : p/(T-2)=3/d := by
    dsimp only [p]
    field_simp [show T-2 ≠ 0 by linarith only [hT],
      show d ≠ 0 by linarith only [hd]]
  have hqRatio : (1+q)/(V-1)=3/d := by
    dsimp only [q,p,d]
    field_simp [show T+V-3 ≠ 0 by linarith only [hT,hV],
      show V-1 ≠ 0 by linarith only [hV]]
    ring
  have hjoint : (3/2)/(DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean (3/2) z b-0)=3/d := by
    change (3/2)/(((T-3/2)+(V-3/2))/2-0)=3/d
    rw [show ((T-3/2)+(V-3/2))/2-0=d/2 by dsimp only [d]; ring]
    field_simp [show d ≠ 0 by linarith only [hd]]
  have h1z : U/(U*(T-1))=1/(T-1) := by
    simpa only [mul_one] using ratio_scale U_pos 1 (T-1)
  have h2z : 2*U/(U*T)=2/T := by
    simpa only [mul_comm U 2] using ratio_scale U_pos 2 T
  have h1b : U/(U*(V-1))=1/(V-1) := by
    simpa only [mul_one] using ratio_scale U_pos 1 (V-1)
  have hqr : (U+U*q)/(U*(V-1))=(1+q)/(V-1) := by
    rw [show U+U*q=U*(1+q) by ring]
    exact ratio_scale U_pos (1+q) (V-1)
  rw [h1z,h2z,ratio_scale U_pos p (T-2),hpRatio,hqr,hqRatio,h1b] at h
  convert h using 1
  unfold normalPatch DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal basicCapacity DiskCovering.N23.Lower.Geometry.SharedEarJoint.value profile
  rw [hjoint]
  norm_num only [Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,sub_zero]
  dsimp only [T,V]
  ring

end
end DiskCovering.N23.Lower.Geometry.SharedEarCollision
