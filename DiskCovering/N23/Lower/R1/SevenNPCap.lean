module

public import DiskCovering.N23.Lower.R1.SevenNPCapBudget
public import DiskCovering.N23.Lower.Classification.SharedNPCapSource
public import DiskCovering.N23.Lower.Classification.R1SevenChargeExclusion

@[expose] public section

/-! The remaining seven-root capped N/P collision. The normal and
patch use their actual common endpoint and original three witnesses;
the far owner's full footprint is used exactly when it is a cap endpoint.
The four supplied support planes exhaust the close/far alternatives. -/
namespace DiskCovering.N23.R1.SevenNPCap

open Classification Classification.StrictVoronoiCover OriginEarStar SupportCapacity
open CappedOwnerResource
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D) (E : D.B14Ear)

theorem excludes (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) (hm : D.rootDegree=7)
    (n : NormalFace D S) (f : PatchFace D S) (j : Fin 2)
    (he : chargeOwner D S (single_deep_shell_neighbors D S hd) (.inl n)=
      chargeOwner D S (single_deep_shell_neighbors D S hd) (.inr (f,j)))
    (hj : ((selectedUsedOwners D S (single_deep_shell_neighbors D S hd)) ∩ E.capIndices).card=2)
    (hout : chargeOwner D S (single_deep_shell_neighbors D S hd) (.inr (f,j)) ∉ E.capIndices) : False := by
  let hz := single_deep_shell_neighbors D S hd
  let k := SharedNormalPatch.otherPort j
  have hjk : j≠k := SharedNormalPatch.otherPort_ne j
  have hfull := r1_charge_count_eq_eight D S hB hs hd hq
  have hdegree := r1_full_charge_degree_patch_identity D S hd hfull
  have hcard := charge_card D S
  have hn : Fintype.card (NormalFace D S)=6 := by omega
  have hp : Fintype.card (PatchFace D S)=1 := by omega
  let b := arcs E (chargeOwner D S hz (.inr (f,k)))
  have hb : b∈physicalDomain U := arcs_physical E _
  have hrad : U*radialT U b≤length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val k)))) := arcs_radial E _
  obtain ⟨close,hpacket⟩ := SharedNPCapSource.packet_bound D S hz hB hd hq n f
    (r1_all_patches_short D S hB hs hd hq f) j k hjk he hb hrad
  have hphase := CappedMixed.SevenNPCommonPrice.phase_bound
    (D.physical_arc (chargeOwner D S hz (.inr (f,j))))
  have hpacket' : edgeTurn D S n.val+edgeTurn D S f.val-
      (123/1000 : ℝ)*edgePhase D S n.val-(123/1000 : ℝ)*edgePhase D S f.val≤
    Geometry.SharedNPPhase.packet close (D.arc (chargeOwner D S hz (.inr (f,j)))) b+
      (CappedMixed.SevenNPCommonData.phaseBound : ℝ) := by
    change edgeTurn D S n.val+edgeTurn D S f.val-
        (123/1000 : ℝ)*edgePhase D S n.val-(123/1000 : ℝ)*edgePhase D S f.val≤
      Geometry.SharedNPPhase.packet close (D.arc (chargeOwner D S hz (.inr (f,j)))) b-
        123/2000+Geometry.SharedEarPhase.phaseMaximum (123/1000) (63/1000) at hpacket
    linarith only [hpacket,hphase]
  exact SevenNPCapBudget.excludes_of_packet D S hz E hs hq hfull hn hp hj
    n f j k hjk he hout ⟨close,hpacket'⟩

end
end DiskCovering.N23.R1.SevenNPCap
