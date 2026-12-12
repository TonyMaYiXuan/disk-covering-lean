module

public import DiskCovering.N23.Lower.Geometry.SharedEarCone
public import DiskCovering.N23.Lower.Geometry.SharedEarShadow

@[expose] public section

/-! The second, actual route through one or two short ears. The two
near rim edges cancel at their common point inside one original owner
disk. Every remaining edge uses its own original outside witness. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarMixedPath
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

theorem owner_turn {O A B : Point} {a : ℝ}
    (ha : a ∈ physicalDomain U)
    (hO : U*radialT U a ≤ length O)
    (hA : sqDist O A ≤ (2*U)^2) (hB : sqDist O B ≤ (2*U)^2) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn A B| ≤ basicCapacity .G U a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hstrict : 2*U < U*radialT U a := by nlinarith only [U_pos,hT]
  have h := disk_view_bound (by linarith only [U_pos] : 0 ≤ 2*U) hstrict hO hA hB
  have he : 2*U/(U*radialT U a)=2/radialT U a := by
    rw [mul_comm 2 U]
    exact mul_div_mul_left 2 (radialT U a) U_pos.ne'
  rw [he] at h
  simpa only [DiskCovering.Geometry.Basic.SignedAngle.abs_turn,viewShare,basicCapacity,profile,Energy.SupportCapacity.BasicKind.shift,
    Energy.SupportCapacity.BasicKind.span,Nat.cast_zero,Nat.cast_ofNat,sub_zero] using h

theorem witness_turn {W A B : Point} {a : ℝ}
    (ha : a ∈ physicalDomain U)
    (hW : U*(radialT U a-1) ≤ length W)
    (hA : sqDist W A ≤ U^2) (hB : sqDist W B ≤ U^2) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn A B| ≤ DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hstrict : U < U*(radialT U a-1) := by nlinarith only [U_pos,hT]
  have h := disk_view_bound U_pos.le hstrict hW hA hB
  have he : U/(U*(radialT U a-1))=1/(radialT U a-1) := by
    simpa only [mul_one] using mul_div_mul_left 1 (radialT U a-1) U_pos.ne'
  rw [he] at h
  simpa only [DiskCovering.Geometry.Basic.SignedAngle.abs_turn,viewShare,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,basicCapacity,Energy.SupportCapacity.BasicKind.shift,
    Energy.SupportCapacity.BasicKind.span,Nat.cast_one,profile] using h

theorem normal_patch {O Y S H B W : Point} {z b : ℝ}
    (hz : z ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hO : U*radialT U z ≤ length O)
    (hW : U*(radialT U b-1) ≤ length W)
    (hOY : sqDist O Y ≤ (2*U)^2) (hOS : sqDist O S ≤ (2*U)^2)
    (hOH : sqDist O H ≤ (2*U)^2)
    (hWH : sqDist W H ≤ U^2) (hWB : sqDist W B ≤ U^2)
    (hear : DiskCovering.Geometry.Basic.SignedAngle.turn S H+DiskCovering.Geometry.Basic.SignedAngle.turn H B=DiskCovering.Geometry.Basic.SignedAngle.turn S B) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B| ≤
      basicCapacity .G U z+DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal b := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hz).2.2.1
  have hOstrict : 2*U < length O := by nlinarith only [U_pos,hT,hO]
  have hmerge := DiskCovering.N23.Lower.Geometry.SharedEarCone.merge_turns (by linarith only [U_pos] : 0 ≤ 2*U)
    hOstrict hOY hOS hOH
  have he : DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B=
      DiskCovering.Geometry.Basic.SignedAngle.turn Y H+DiskCovering.Geometry.Basic.SignedAngle.turn H B := by
    rw [←hear,←add_assoc,hmerge]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (owner_turn hz hO hOY hOH)
    (witness_turn hb hW hWH hWB))

theorem patch_pair {O A H S K B W₀ W₁ : Point} {z b c : ℝ}
    (hz : z ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hc : c ∈ physicalDomain U)
    (hO : U*radialT U z ≤ length O)
    (hW₀ : U*(radialT U b-1) ≤ length W₀)
    (hW₁ : U*(radialT U c-1) ≤ length W₁)
    (hOH : sqDist O H ≤ (2*U)^2) (hOS : sqDist O S ≤ (2*U)^2)
    (hOK : sqDist O K ≤ (2*U)^2)
    (hW₀A : sqDist W₀ A ≤ U^2) (hW₀H : sqDist W₀ H ≤ U^2)
    (hW₁K : sqDist W₁ K ≤ U^2) (hW₁B : sqDist W₁ B ≤ U^2)
    (hleft : DiskCovering.Geometry.Basic.SignedAngle.turn A H+DiskCovering.Geometry.Basic.SignedAngle.turn H S=DiskCovering.Geometry.Basic.SignedAngle.turn A S)
    (hright : DiskCovering.Geometry.Basic.SignedAngle.turn S K+DiskCovering.Geometry.Basic.SignedAngle.turn K B=DiskCovering.Geometry.Basic.SignedAngle.turn S B) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn A S+DiskCovering.Geometry.Basic.SignedAngle.turn S B| ≤
      basicCapacity .G U z+DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal b+DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal c := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hz).2.2.1
  have hOstrict : 2*U < length O := by nlinarith only [U_pos,hT,hO]
  have hmerge := DiskCovering.N23.Lower.Geometry.SharedEarCone.merge_turns (by linarith only [U_pos] : 0 ≤ 2*U)
    hOstrict hOH hOS hOK
  have he : DiskCovering.Geometry.Basic.SignedAngle.turn A S+DiskCovering.Geometry.Basic.SignedAngle.turn S B=
      DiskCovering.Geometry.Basic.SignedAngle.turn A H+DiskCovering.Geometry.Basic.SignedAngle.turn H K+DiskCovering.Geometry.Basic.SignedAngle.turn K B := by
    rw [←hleft,←hright]
    linarith only [hmerge]
  rw [he]
  have hfirst := witness_turn hb hW₀ hW₀A hW₀H
  have hmiddle := owner_turn hz hO hOH hOK
  have hlast := witness_turn hc hW₁ hW₁K hW₁B
  have h := (abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.turn A H+DiskCovering.Geometry.Basic.SignedAngle.turn H K)
    (DiskCovering.Geometry.Basic.SignedAngle.turn K B)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hfirst hmiddle)) hlast)
  linarith only [h]

end
end DiskCovering.N23.Lower.Geometry.SharedEarMixedPath
