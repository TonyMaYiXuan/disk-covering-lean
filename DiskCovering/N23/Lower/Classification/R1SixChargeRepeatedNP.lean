module

public import DiskCovering.N23.Lower.Classification.R1SixChargeRepeatedPP
public import DiskCovering.N23.Lower.Classification.SixChargeAlternatingCapacity
public import DiskCovering.N23.Lower.Geometry.SixChargeRepeatedNPPriceInput

@[expose] public section

/-! Close the complete six-charge R1 row. A true selected collision
must be NP after the preceding NN and PP exclusions. Its real mate
comes from the original zero-fan topology. The original spoke cycle is
then either P,P,N,N or P,N,P,N; both exact five-owner prices are consumed.
No choice of an adjacency pattern or of a mate remains as a hypothesis.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.EarJointEnvelope
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- An actual displayed collision removes precisely its second
original occurrence from the six-charge sum. The original owner's
deficit is identified before any supporting plane is applied.
-/
theorem b14_six_charge_deduplicated_arc_resource
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S)
    (hc : Fintype.card (Charge D S)=6)
    (c d : Charge D S) (hne : c≠d)
    (he : chargeOwner D S hz c=chargeOwner D S hz d) :
    1-9*(gapCap : ℝ)≤(∑ e : Charge D S,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz e))-
      (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz d) := by
  have hr:=selectedRepeatDeficit_eq_of_collision D S hz
    (b14_selected_repeat_count_le_one D S hB hs hq hz) c d hne he
  have hd:=selected_deficit_bound D S hz
  rw [hB,hr] at hd
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat] at hd
  linarith only [hd]

namespace SixChargeAdjacentCycle
variable {D S} {fC : PatchFace D S} (C : SixChargeAdjacentCycle D S fC)

/-- True adjacent P faces. The repeated NP owner is N3=P0 incoming;
the two distinct PP owner arcs remain in the SAME original max in both
whole-patch terms.
-/
theorem repeated_np_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S)
    (hc : Fintype.card (Charge D S)=6)
    (he : chargeOwner D S hz (.inl ⟨C.face 3,C.normal_three⟩)=
      chargeOwner D S hz (.inr (⟨C.face 0,C.patch_zero⟩,C.incoming 0))) : False := by
  have ha : C.arcs hz 4=C.arcs hz 1 := by
    have hh:=congrArg (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) he
    change (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (normalIndex D S (C.face 3) C.normal_three))=
      C.arcs hz 4 at hh
    rw [←normal_portArc D S hz (C.face 3) C.normal_three 0] at hh
    exact hh.symm
  have hr:=b14_six_charge_deduplicated_arc_resource D S hB hs hq hz hc
    (.inl ⟨C.face 3,C.normal_three⟩)
    (.inr (⟨C.face 0,C.patch_zero⟩,C.incoming 0)) (by intro h;cases h) he
  change 1-9*(gapCap : ℝ)≤(∑ e : Charge D S,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz e))-
    C.arcs hz 4 at hr
  rw [C.charge_arc_sum hz,sum_six] at hr
  have hresource : 1-9*(gapCap : ℝ)≤C.arcs hz 1+C.arcs hz 0+
      C.arcs hz 2+C.arcs hz 3+C.arcs hz 5 := by linarith only [hr]
  have hη : (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10):=by norm_num
  have h0:=patch_joint_priced_reorder D S hz hη (C.face 0)
    (C.incoming 0) (C.outgoing 0) (C.ports_ne 0)
  have h1:=patch_joint_priced_reorder D S hz hη (C.face 1)
    (C.incoming 1) (C.outgoing 1) (C.ports_ne 1)
  rw [C.paired_left_np,C.paired_left_pp,ha,max_self] at h0
  rw [C.paired_right_pp,C.paired_right_np] at h1
  have hd:=C.priced_demand_of_patch_bounds hz hη h0 h1
  simp only [zero_mul,add_zero] at hd
  have hb:=DiskCovering.N23.Lower.Geometry.SixChargeRepeatedNPPriceInput.adjacent_strict
    (C.arcs_mem hz 1) (C.arcs_mem hz 0) (C.arcs_mem hz 2)
    (C.arcs_mem hz 3) (C.arcs_mem hz 5) hresource
  simp only [DiskCovering.N23.Lower.Geometry.SixChargeRepeatedNPPrice.adjacentCapacity] at hb
  linarith only [hd,hb]

end SixChargeAdjacentCycle

namespace SixChargeAlternatingCycle
variable {D S} {fC : PatchFace D S} {jC : Fin 2}
variable (C : SixChargeAlternatingCycle D S fC jC)

/-- True alternating P,N,P,N faces. The repeated NP arc is N3=P0
incoming. Each of the other three endpoint maxima is its original mate
maximum; the second patch has no invented PP endpoint.
-/
theorem repeated_np_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S)
    (hc : Fintype.card (Charge D S)=6)
    (he : chargeOwner D S hz (.inl ⟨C.face 3,C.normal_three⟩)=
      chargeOwner D S hz (.inr (⟨C.face 0,C.patch_zero⟩,C.incoming 0))) : False := by
  have ha : C.arcs hz 2=C.arcs hz 0 := by
    have hh:=congrArg (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) he
    change (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (normalIndex D S (C.face 3) C.normal_three))=
      C.arcs hz 2 at hh
    rw [←normal_portArc D S hz (C.face 3) C.normal_three 0] at hh
    exact hh.symm
  have hr:=b14_six_charge_deduplicated_arc_resource D S hB hs hq hz hc
    (.inl ⟨C.face 3,C.normal_three⟩)
    (.inr (⟨C.face 0,C.patch_zero⟩,C.incoming 0)) (by intro h;cases h) he
  change 1-9*(gapCap : ℝ)≤(∑ e : Charge D S,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz e))-
    C.arcs hz 2 at hr
  rw [C.charge_arc_sum hz, DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SixChargeAdjacentCycle.sum_six] at hr
  have hresource : 1-9*(gapCap : ℝ)≤C.arcs hz 0+C.arcs hz 1+
      C.arcs hz 3+C.arcs hz 4+C.arcs hz 5 := by linarith only [hr]
  have hη : (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10):=by norm_num
  have h0:=patch_joint_priced_reorder D S hz hη (C.face 0)
    (C.incoming 0) (C.outgoing 0) (C.ports_ne 0)
  have h2:=patch_joint_priced_reorder D S hz hη (C.face 2)
    (C.incoming 2) (C.outgoing 2) (C.ports_ne 2)
  rw [C.paired_cap_in,C.paired_cap_out,ha,max_self] at h0
  rw [C.paired_other_in,C.paired_other_out] at h2
  have hd:=C.priced_demand_of_patch_bounds hz hη h0 h2
  simp only [zero_mul,add_zero] at hd
  have hb:=DiskCovering.N23.Lower.Geometry.SixChargeRepeatedNPPriceInput.alternating_strict
    (C.arcs_mem hz 0) (C.arcs_mem hz 1) (C.arcs_mem hz 3)
    (C.arcs_mem hz 4) (C.arcs_mem hz 5) hresource
  simp only [DiskCovering.N23.Lower.Geometry.SixChargeRepeatedNPPrice.alternatingCapacity] at hb
  exact (not_lt_of_ge hd) hb

end SixChargeAlternatingCycle

/-- Every actual NP collision in C6 is excluded. The original cycle
itself decides whether the P faces are adjacent. Both possible orders
are explicitly consumed, and the original normal port is produced by
the selected-collision topology.
-/
theorem r1_six_charge_normal_patch_repeat_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)=6)
    (n : NormalFace D S) (f : PatchFace D S) (j : Fin 2)
    (he : chargeOwner D S (single_deep_shell_neighbors D S hz) (.inl n)=
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inr (f,j))) : False := by
  let hsn:=single_deep_shell_neighbors D S hz
  obtain ⟨hn,hp,_⟩:=r1_six_charge_patches_long D S hB hs hz hq hc
  obtain ⟨jN,hm⟩:=normal_patch_collision_mate_b14 D S hsn hB hz hq n f j he
  by_cases hadj : patchAdjacent D S
  · obtain ⟨C⟩:=sixChargeAdjacentCycle_exists D S hn hp hadj f
    obtain ⟨hj,hface⟩:=C.normal_mate_position n jN j hm
    have hnormal : (⟨C.face 3,C.normal_three⟩ : NormalFace D S)=n:=
      Subtype.ext hface.symm
    have hpatch : (⟨C.face 0,C.patch_zero⟩ : PatchFace D S)=f:=
      Subtype.ext C.cap_face
    have he' : chargeOwner D S hsn (.inl ⟨C.face 3,C.normal_three⟩)=
        chargeOwner D S hsn (.inr (⟨C.face 0,C.patch_zero⟩,C.incoming 0)) := by
      rw [hnormal,hpatch,←hj]
      exact he
    exact C.repeated_np_impossible hB hs hq hsn hc he'
  · obtain ⟨C⟩:=sixChargeAlternatingCycle_exists D S hn hp
      (noPatchPairs_of_not_adjacent D S hadj) f j
    have hback : mate D S (f.val,j)=(n.val,jN) := by
      rw [←hm]
      exact mate_involutive D S (n.val,jN)
    have hnormal : (⟨C.face 3,C.normal_three⟩ : NormalFace D S)=n:=
      Subtype.ext (C.cap_mate.trans (congrArg Prod.fst hback))
    have hpatch : (⟨C.face 0,C.patch_zero⟩ : PatchFace D S)=f:=
      Subtype.ext C.cap_face
    have he' : chargeOwner D S hsn (.inl ⟨C.face 3,C.normal_three⟩)=
        chargeOwner D S hsn (.inr (⟨C.face 0,C.patch_zero⟩,C.incoming 0)) := by
      rw [hnormal,hpatch,C.cap_incoming]
      exact he
    exact C.repeated_np_impossible hB hs hq hsn hc he'

/-- Unconditional within the original B14 single-deep parent: the
entire six-charge row is impossible, including both cap counts, both
long-patch arrangements and every actual selected owner collision.
-/
theorem r1_six_charge_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)=6) : False := by
  obtain ⟨n,f,j,he⟩:=r1_six_charge_normal_patch_repeat_exists D S hB hs hz hq hc
  exact r1_six_charge_normal_patch_repeat_impossible D S hB hs hz hq hc n f j he

/-- The real parent now has at least seven original charges. -/
theorem r1_charge_count_ge_seven
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) :
    7≤Fintype.card (Charge D S) := by
  have hlo:=r1_charge_count_ge_six D S hB hs hz hq
  by_contra hnot
  have hc : Fintype.card (Charge D S)=6:=by omega
  exact r1_six_charge_impossible D S hB hs hz hq hc

/-- The incomplete parent has exactly seven charges and only the
three actual remaining N/P rows. The C6,N2,P2 row has been removed by
its complete genuine-collision proof, not by a new premise.
-/
theorem r1_incomplete_seven_charge_face_counts
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)≤7) :
    Fintype.card (Charge D S)=7 ∧
      ((D.rootDegree=4 ∧ Fintype.card (NormalFace D S)=1 ∧
          Fintype.card (PatchFace D S)=3) ∨
       (D.rootDegree=5 ∧ Fintype.card (NormalFace D S)=3 ∧
          Fintype.card (PatchFace D S)=2) ∨
       (D.rootDegree=6 ∧ Fintype.card (NormalFace D S)=5 ∧
          Fintype.card (PatchFace D S)=1)) := by
  have hlo:=r1_charge_count_ge_seven D S hB hs hz hq
  have hrows:=r1_incomplete_charge_face_counts D S hB hs hz hq hc
  constructor
  · omega
  · omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
