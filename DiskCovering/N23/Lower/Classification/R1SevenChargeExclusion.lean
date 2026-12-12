module

public import DiskCovering.N23.Lower.Classification.R1SevenChargeSharedEndpoint
public import DiskCovering.N23.Lower.Geometry.SevenChargeSharedEndpointPriceInput

@[expose] public section

/-! The actual C7 parent is impossible. The unique long patch, actual
repeated mate, four remaining original rim charges and exact six-arc
resource are produced by the preceding geometric chain. The fixed
norm-polynomial price consumes those same objects and gives a strict
upper bound below the original signed winding demand.

Consequently every original B14 single-deep star has all eight charges,
and every original patch is short. The C8 parent is still a remaining
mathematical problem; this file does not assert its exclusion.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

namespace SevenChargeSharedEndpoint
variable {D S} {hz : ShellNeighbors D S} (P : SevenChargeSharedEndpoint D S hz)

include P in
theorem impossible (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hc : Fintype.card (Charge D S)=7) : False := by
  have h:=DiskCovering.N23.Lower.Geometry.SevenChargeSharedEndpointPriceInput.finite_strict
    P.remaining P.farMate P.farMate_mem_remaining (P.remaining_card hc) P.arc
    (P.arc_mem P.nearCharge) (P.arc_mem P.farCharge)
    (fun c _=>P.arc_mem c) (P.six_arc_resource hB hs hq hc)
  exact (not_lt_of_ge P.capacity_demand) h

end SevenChargeSharedEndpoint

/-- All three original C7 N/P rows are excluded together. No cyclic
face ordering, root degree or short-patch placement is assumed.
-/
theorem r1_seven_charge_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)=7) : False := by
  obtain ⟨P⟩:=r1_seven_charge_shared_endpoint_exists D S hB hs hd hq hc
  exact P.impossible hB hs hq hc

/-- The whole original B14 single-deep parent now has a complete
eight-charge map. This conclusion includes either original repeat count.
-/
theorem r1_charge_count_eq_eight
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) :
    Fintype.card (Charge D S)=8 := by
  have hlo:=r1_charge_count_ge_seven D S hB hs hd hq
  have hhi:=charge_count D S (single_deep_shell_neighbors D S hd)
  rw [hs,←charge_card D S] at hhi
  by_contra hnot
  have hc : Fintype.card (Charge D S)=7:=by omega
  exact r1_seven_charge_impossible D S hB hs hd hq hc

theorem r1_all_patches_short
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (f : PatchFace D S) : ShortPatch D S (single_deep_shell_neighbors D S hd) f := by
  exact full_charge_short_patch D S (single_deep_shell_neighbors D S hd) hd
    (by rw [r1_charge_count_eq_eight D S hB hs hd hq,hs]) f

/-- Actual complete-charge and patch data retained for the remaining
C8 parent, including its true root degree and original charge edges.
-/
theorem r1_complete_charge_parent
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) :
    Fintype.card (Charge D S)=8 ∧
      Function.Bijective (chargeEdge D S (single_deep_shell_neighbors D S hd)) ∧
      (∀ f : PatchFace D S,ShortPatch D S (single_deep_shell_neighbors D S hd) f) ∧
      D.rootDegree+Fintype.card (PatchFace D S)=8 := by
  have hc:=r1_charge_count_eq_eight D S hB hs hd hq
  exact ⟨hc,r1_chargeEdge_bijective D S hs (single_deep_shell_neighbors D S hd) hc,
    r1_all_patches_short D S hB hs hd hq,
    r1_full_charge_degree_patch_identity D S hd hc⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
