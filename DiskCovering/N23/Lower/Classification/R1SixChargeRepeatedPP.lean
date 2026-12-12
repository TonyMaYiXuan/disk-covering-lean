module

public import DiskCovering.N23.Lower.Classification.R1IncompletePatchResidual
public import DiskCovering.N23.Lower.Classification.R1SelectedCollisionMate
public import DiskCovering.N23.Lower.Classification.SixChargeAdjacentCapacity
public import DiskCovering.N23.Lower.Classification.B15AdjacentNPCap
public import DiskCovering.N23.Lower.Geometry.SixChargeRepeatedPPPriceInput

@[expose] public section

/-! A true PP mate collision cannot occur in the six-charge R1 row.
The four original faces remain P,P,N,N. The repeated physical owner
is counted once in the five-arc resource and is the same endpoint of
both whole common-chord bounds. The other two patch endpoints keep
their actual normal mates and their original paired maxima.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.EarJointEnvelope
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

namespace SixChargeAdjacentCycle
variable {D S} {fC : PatchFace D S} (C : SixChargeAdjacentCycle D S fC)

/-- The original charge deficit identity removes exactly the one
duplicate PP arc. The remaining five entries are all original arcs;
no auxiliary radius or replacement responsibility is introduced.
-/
theorem repeated_pp_arc_resource
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S)
    (hc : Fintype.card (Charge D S)=6)
    (he : C.portOwner hz 0 (C.outgoing 0)=C.portOwner hz 1 (C.incoming 1)) :
    1-9*(gapCap : ℝ)≤C.arcs hz 0+C.arcs hz 1+
      C.arcs hz 4+C.arcs hz 5+C.arcs hz 2 := by
  let c : Charge D S:=.inr (⟨C.face 0,C.patch_zero⟩,C.outgoing 0)
  let d : Charge D S:=.inr (⟨C.face 1,C.patch_one⟩,C.incoming 1)
  have hcd : c≠d := by
    intro h
    have hf : C.face 0=C.face 1:=
      congrArg (fun p : PatchFace D S×Fin 2=>p.1.val) (Sum.inr.inj h)
    exact (by decide : (0 : Fin 4)≠1) (C.face.injective hf)
  have hrepeat:=selectedRepeatDeficit_eq_of_collision D S hz
    (b14_selected_repeat_count_le_one D S hB hs hq hz) c d hcd he
  change selectedRepeatDeficit D S hz=(gapCap : ℝ)-C.arcs hz 3 at hrepeat
  have hd:=selected_deficit_bound D S hz
  rw [hB,hrepeat] at hd
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat] at hd
  rw [C.charge_arc_sum hz, sum_six] at hd
  linarith only [hd]

/-- The shared PP owner is retained in both actual joint envelopes.
The prescribed supporting plane consumes the five-arc resource.
-/
theorem repeated_pp_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S)
    (hc : Fintype.card (Charge D S)=6)
    (he : C.portOwner hz 0 (C.outgoing 0)=C.portOwner hz 1 (C.incoming 1)) :
    False := by
  have ha : C.arcs hz 3=C.arcs hz 2:=(congrArg (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) he).symm
  have hη : (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10):=by norm_num
  have h0:=patch_joint_priced_reorder D S hz hη (C.face 0)
    (C.incoming 0) (C.outgoing 0) (C.ports_ne 0)
  have h1:=patch_joint_priced_reorder D S hz hη (C.face 1)
    (C.outgoing 1) (C.incoming 1) (C.ports_ne 1).symm
  rw [C.paired_left_np,C.paired_left_pp,ha,max_self] at h0
  rw [C.paired_right_np,C.paired_right_pp,ha,max_self] at h1
  have hd:=C.priced_demand_of_patch_bounds hz hη h0 h1
  simp only [zero_mul,add_zero] at hd
  have hresource:=C.repeated_pp_arc_resource hB hs hq hz hc he
  have hresource' : 1-9*(gapCap : ℝ)≤C.arcs hz 1+C.arcs hz 0+
      C.arcs hz 4+C.arcs hz 5+C.arcs hz 2 := by
    linarith only [hresource]
  have hb:=DiskCovering.N23.Lower.Geometry.SixChargeRepeatedPPPriceInput.envelope_strict
    (C.arcs_mem hz 1) (C.arcs_mem hz 0)
    (C.arcs_mem hz 4) (C.arcs_mem hz 5) (C.arcs_mem hz 2) hresource'
  simp only [DiskCovering.N23.Lower.Geometry.SixChargeRepeatedPPPrice.capacity] at hb
  linarith only [hd,hb]

end SixChargeAdjacentCycle

/-- The counts, the original four-face ordering and the location of
the displayed PP mate are all produced from the actual six-charge
star. The caller supplies only the two original ports and their real
mate/owner equalities.
-/
theorem r1_six_charge_patch_mate_repeat_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)=6)
    (f g : PatchFace D S) (j k : Fin 2)
    (hm : mate D S (f.val,j)=(g.val,k))
    (he : chargeOwner D S (single_deep_shell_neighbors D S hz) (.inr (f,j))=
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inr (g,k))) : False := by
  let hsn:=single_deep_shell_neighbors D S hz
  obtain ⟨hn,hp,_⟩:=r1_six_charge_patches_long D S hB hs hz hq hc
  have hadj : patchAdjacent D S:=
    ⟨f,g,(spokeSystem_adj D S f.val g.val).mpr ⟨j,congrArg Prod.fst hm⟩⟩
  obtain ⟨C⟩:=sixChargeAdjacentCycle_exists D S hn hp hadj f
  obtain ⟨hj,hg,hk⟩:=C.patch_mate_position g j k hm
  have he' : C.portOwner hsn 0 (C.outgoing 0)=
      C.portOwner hsn 1 (C.incoming 1) := by
    change D.supportOwner (portEdge D S hsn f.val j)=
      D.supportOwner (portEdge D S hsn g.val k) at he
    change D.supportOwner (portEdge D S hsn (C.face 0) (C.outgoing 0))=
      D.supportOwner (portEdge D S hsn (C.face 1) (C.incoming 1))
    rw [C.cap_face,←hj,←hg,←hk]
    exact he
  exact C.repeated_pp_impossible hB hs hq hsn hc he'

/-- The real selected-collision topology produces the mate equality.
The six-charge exclusion therefore applies to any original PP owner
collision between different patches, without a mate premise.
-/
theorem r1_six_charge_patch_repeat_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)=6)
    (f g : PatchFace D S) (j k : Fin 2) (hfg : f≠g)
    (he : chargeOwner D S (single_deep_shell_neighbors D S hz) (.inr (f,j))=
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inr (g,k))) : False :=
  r1_six_charge_patch_mate_repeat_impossible D S hB hs hz hq hc f g j k
    (patch_collision_mate_b14 D S (single_deep_shell_neighbors D S hz)
      hB hz hq f g j k hfg he) he

/-- All four original P-port owners in the six-charge row are distinct.
Ports on one patch use its old terminal-owner injection; different
patches use the actual PP exclusion just proved.
-/
theorem r1_six_charge_patch_owner_injective
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)=6) :
    Function.Injective (fun p : PatchFace D S×Fin 2=>
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inr p)) := by
  rintro ⟨f,j⟩ ⟨g,k⟩ he
  by_cases hfg : f=g
  · subst g
    exact Prod.ext rfl (patch_terminal_owner_injective D S
      (single_deep_shell_neighbors D S hz) f he)
  · exact (r1_six_charge_patch_repeat_impossible D S hB hs hz hq hc
      f g j k hfg he).elim

/-- The remaining six-charge collision is a true NP collision. Both
the N face and the P port are original objects produced internally.
The complete six-charge row is not asserted impossible here.
-/
theorem r1_six_charge_normal_patch_repeat_exists
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)=6) :
    ∃ n : NormalFace D S,∃ f : PatchFace D S,∃ j : Fin 2,
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inl n)=
        chargeOwner D S (single_deep_shell_neighbors D S hz) (.inr (f,j)) := by
  obtain ⟨f,j,d,hne,he⟩:=r1_incomplete_repeated_patch_exists D S
    hB hs hz hq (by omega : Fintype.card (Charge D S)≤7)
  rcases d with n | p
  · exact ⟨n,f,j,he.symm⟩
  · have hp:=r1_six_charge_patch_owner_injective D S hB hs hz hq hc he
    exact (hne (congrArg Sum.inr hp)).elim

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
