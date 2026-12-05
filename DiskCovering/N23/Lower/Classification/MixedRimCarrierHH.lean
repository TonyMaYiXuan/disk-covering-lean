module

public import DiskCovering.N23.Lower.Classification.R1OppositeZeroCarriers

@[expose] public section

/-! One actual H-H transition shares the original intervening shallow
point. Its two half-view bounds give half of each endpoint's G profile.
No new joint H-H curvature theorem or angle parameter is required. -/
namespace DiskCovering.N23.Classification.StrictVoronoiCover

open UnitDiskVoronoi VoronoiAnnulusLink SupportCapacity SupportCapacityGeometry
noncomputable section
variable (D : StrictVoronoiCover)

private theorem mixedCarrier_marked_half_bound
    (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) (hi : i∈D.mixedCarrierMarked Z)
    {p : Point} (hp : sqDist (D.mixedCarrier Z i) p≤(U*2)^2) :
    viewShare (D.mixedCarrier Z i) p≤basicCapacity .G U (D.arc (D.supportOwner i))/2 := by
  have ht:=D.owner_radius_gt_three (D.supportOwner i)
  have hfar : U*2<U*radialT U (D.arc (D.supportOwner i)) := by
    nlinarith only [ht,U_pos]
  have hlower : U*radialT U (D.arc (D.supportOwner i))≤
      length (D.mixedCarrier Z i) := by
    rw [D.mixedCarrier_owner Z i hi]
    exact D.owner_radius_lower _
  have h:=disk_center_view_bound (mul_nonneg U_pos.le (by norm_num : (0 : ℝ)≤2)) hfar hlower hp
  have ht0 : radialT U (D.arc (D.supportOwner i))≠0 := by linarith only [ht]
  have hratio : (U*2)/(U*radialT U (D.arc (D.supportOwner i)))=
      2/radialT U (D.arc (D.supportOwner i)) := by
    field_simp [U_pos.ne',ht0]
  rw [hratio] at h
  simp only [basicCapacity,profile,BasicKind.shift,BasicKind.span,Nat.cast_ofNat,Nat.cast_zero,sub_zero]
  convert h using 1; field_simp [Real.pi_ne_zero]

theorem mixedCarrier_HH_turn_bound
    (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size)
    (hi : i∈D.mixedCarrierMarked Z)
    (hn : finRotate D.centralBoundary.size i∈D.mixedCarrierMarked Z) :
    D.mixedCarrierTurn Z i≤
      (basicCapacity .G U (D.arc (D.supportOwner i))+
        basicCapacity .G U (D.arc (D.supportOwner (finRotate D.centralBoundary.size i))))/2 := by
  let p:=D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))
  have hp : sqDist (D.mixedCarrier Z i) p≤(U*2)^2 := by
    have h:=(D.mixedCarrier_rods Z i).2
    simpa only [mixedCarrierRadius,mixedCarrierFactor,ite_eq_left hi] using h
  have hq : sqDist (D.mixedCarrier Z (finRotate D.centralBoundary.size i)) p≤(U*2)^2 := by
    have h:=(D.mixedCarrier_rods Z (finRotate D.centralBoundary.size i)).1
    simpa only [mixedCarrierRadius,mixedCarrierFactor,ite_eq_left hn] using h
  have hleft:=D.mixedCarrier_marked_half_bound Z i hi hp
  have hright:=D.mixedCarrier_marked_half_bound Z _ hn hq
  have hl := (le_abs_self (SignedAngle.turn (D.mixedCarrier Z i) p)).trans_eq
    (SignedAngle.abs_turn _ _)
  have hr := (le_abs_self (SignedAngle.turn p
    (D.mixedCarrier Z (finRotate D.centralBoundary.size i)))).trans_eq
    (SignedAngle.abs_turn _ _)
  change SignedAngle.turn (D.mixedCarrier Z i) p≤viewShare (D.mixedCarrier Z i) p at hl
  change SignedAngle.turn p (D.mixedCarrier Z (finRotate D.centralBoundary.size i))≤
    viewShare p (D.mixedCarrier Z (finRotate D.centralBoundary.size i)) at hr
  have hsym : viewShare p (D.mixedCarrier Z (finRotate D.centralBoundary.size i))=
      viewShare (D.mixedCarrier Z (finRotate D.centralBoundary.size i)) p := by
    unfold viewShare
    rw [VectorAngle.angle_symm]
  rw [hsym] at hr
  have he:=CyclicCarrierWinding.carrier_edge_insert
    (σ:=finRotate D.centralBoundary.size)
    (p:=fun j=>D.center (D.centralBoundary.vertex j)) (c:=D.mixedCarrier Z)
    (fun j=>(D.mixedCarrier_endpoint_dots Z j).1)
    (fun j=>(D.mixedCarrier_endpoint_dots Z j).2) i
  change SignedAngle.turn (D.mixedCarrier Z i) p+
    SignedAngle.turn p (D.mixedCarrier Z (finRotate D.centralBoundary.size i))=
      D.mixedCarrierTurn Z i at he
  linarith only [he,hl,hr,hleft,hright]

end
end DiskCovering.N23.Classification.StrictVoronoiCover
