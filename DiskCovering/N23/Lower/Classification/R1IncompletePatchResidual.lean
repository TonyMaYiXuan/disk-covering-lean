module

public import DiskCovering.N23.Lower.Classification.R1IncompleteNormalCollision
public import DiskCovering.N23.Lower.Classification.ShortPatchPairCapacity
public import DiskCovering.N23.Lower.Geometry.SixChargePairedShortPrice
public import DiskCovering.N23.Lower.Classification.ShortPatchIncidenceBudget

@[expose] public section

/-! The actual incomplete R1 residual has a repeated P port.
For six charges, every original P is long: a short one would consume
the existing paired-short price with the exact one-repeat resource.
No short-patch existence or all-normal collision premise is invented.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- A fourteen-owner boundary with at most one repeated selected
owner supplies the same six-charge arc lower bound as fifteen
different owners. The six arcs here are original charge occurrences;
the duplicated arc is counted by the proved exact deficit correction.
-/
theorem b14_short_pair_arc_resource
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2)
    (f g : PatchFace D S) (hfg : f≠g) :
    1-9*(gapCap : ℝ)≤
      (∑ e : ShortPairECharge D S,shortPairArc D S hz g e)+
        ∑ j : Fin 2,portArc D S hz (f.val,j) := by
  have hc : Fintype.card (Charge D S)=6 := by rw [charge_card D S,hn,hp]
  have hd:=selected_deficit_bound D S hz
  have hr:=b14_selected_repeat_deficit_le_gap D S hB hs hq hz
  rw [hB] at hd
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat] at hd
  rw [short_pair_arc_sum D S hz hp f g hfg]
  linarith only [hd,hr]

/-- One genuine short P suffices to exclude N=2, P=2 in B14,
including its unique-repeated-owner branch. Both mates of the other
P are mapped injectively to the original two N / two short-rim charges.
This is charge-index injectivity, not a false distinct-owner premise.
-/
theorem r1_two_normal_two_patch_short_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2)
    (g : PatchFace D S) (hg : ShortPatch D S hz g) : False := by
  have hother : ((Finset.univ : Finset (PatchFace D S)).erase g).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ g),Finset.card_univ,hp]
    norm_num
  obtain ⟨f,hf⟩:=hother
  have hfg : f≠g:=(Finset.mem_erase.mp hf).1
  have hcard : Fintype.card (ShortPairECharge D S)=4 := by
    simp only [ShortPairECharge,Fintype.card_sum,Fintype.card_fin,hn]
  have hsum:=b14_short_pair_arc_resource D S hB hs hq hz hn hp f g hfg
  have hbudget:=DiskCovering.N23.Lower.Geometry.SixChargePairedShortPrice.envelope_strict
    hcard (shortPairMateIndex D S f) (shortPairMateIndex_injective D S hp f g hfg)
    (shortPairArc D S hz g) (fun j=>portArc D S hz (f.val,j))
    (shortPairArc_mem D S hz g) (fun j=>portArc_mem D S hz (f.val,j)) hsum
  have hdemand:=short_pair_envelope_demand D S hz hp f g hfg hg
  exact (not_lt_of_ge hdemand) hbudget

/-- The actual six-charge row has two genuinely long patches.
The N/P counts and the absence of short patches are produced inside.
-/
theorem r1_six_charge_patches_long
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)=6) :
    Fintype.card (NormalFace D S)=2 ∧ Fintype.card (PatchFace D S)=2 ∧
      ∀f : PatchFace D S,¬ShortPatch D S (single_deep_shell_neighbors D S hz) f := by
  have hrows:=r1_incomplete_charge_face_counts D S hB hs hz hq (by omega :
    Fintype.card (Charge D S)≤7)
  have hn : Fintype.card (NormalFace D S)=2 := by omega
  have hp : Fintype.card (PatchFace D S)=2 := by omega
  exact ⟨hn,hp,fun f hf=>r1_two_normal_two_patch_short_impossible D S
    hB hs hq (single_deep_shell_neighbors D S hz) hn hp f hf⟩

/-- The remaining repeated owner includes an actual P endpoint.
The companion is an original charge and remains distinct. This is
an existence conclusion, not an NP/PP condition required by the parent.
-/
theorem r1_incomplete_repeated_patch_exists
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)≤7) :
    ∃ f : PatchFace D S,∃ j : Fin 2,∃ d : Charge D S,
      (.inr (f,j) : Charge D S)≠d ∧
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inr (f,j))=
        chargeOwner D S (single_deep_shell_neighbors D S hz) d := by
  let hsn:=single_deep_shell_neighbors D S hz
  have hr : D.centralAngularCycle.repeatedOwners.card=1 := by
    have hle:=D.b14_repeated_support_count_le_one hB hs hq
    by_contra hn
    have hzero : D.centralAngularCycle.repeatedOwners.card=0 := by omega
    have hfull:=r1_full_charge_of_original_repeat_zero D S hB hs hz hq hzero
    omega
  have hselected:=r1_selected_repeat_one_of_original_repeat_one D S hB hs hz hq hr
  obtain ⟨o,ho⟩:=Finset.card_pos.mp (show
    0<(selectedRepeatedOwners D S hsn).card by omega)
  have htwo:=(mem_selectedRepeatedOwners D S hsn o).mp ho
  obtain ⟨c,hc',d,hd',hne⟩:=Finset.one_lt_card.mp
    (Nat.lt_of_succ_le htwo)
  have he : chargeOwner D S hsn c=chargeOwner D S hsn d:=
    ((mem_selectedFiber D S hsn o c).mp hc').trans
      ((mem_selectedFiber D S hsn o d).mp hd').symm
  cases c with
  | inr p => exact ⟨p.1,p.2,d,hne,he⟩
  | inl n =>
    cases d with
    | inr p => exact ⟨p.1,p.2,.inl n,hne.symm,he.symm⟩
    | inl m =>
      have hnm:=r1_incomplete_normal_owner_injective D S hB hs hz hq hc he
      exact (hne (congrArg Sum.inl hnm)).elim

/-- A single outlet on the original incomplete star. The true repeat
involves a P port; all N owners are distinct. Six charges force two
long P partners. Seven charges allow at most one long P partner, with
the actual short partners produced by the rim incidence budget.
-/
theorem r1_incomplete_patch_structure
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)≤7) :
    Function.Injective (fun n : NormalFace D S=>
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inl n)) ∧
    (∃ f : PatchFace D S,∃ j : Fin 2,∃ d : Charge D S,
      (.inr (f,j) : Charge D S)≠d ∧
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inr (f,j))=
        chargeOwner D S (single_deep_shell_neighbors D S hz) d) ∧
    ((Fintype.card (Charge D S)=6 ∧
      Fintype.card (NormalFace D S)=2 ∧ Fintype.card (PatchFace D S)=2 ∧
      ∀f : PatchFace D S,¬ShortPatch D S (single_deep_shell_neighbors D S hz) f) ∨
    (Fintype.card (Charge D S)=7 ∧
      (longPatchFaces D S (single_deep_shell_neighbors D S hz)).card≤1 ∧
      (2≤Fintype.card (PatchFace D S) →
        ∃f : PatchFace D S,ShortPatch D S (single_deep_shell_neighbors D S hz) f) ∧
      (Fintype.card (PatchFace D S)=3 →
        ∃f g : PatchFace D S,f≠g ∧
          ShortPatch D S (single_deep_shell_neighbors D S hz) f ∧
          ShortPatch D S (single_deep_shell_neighbors D S hz) g))) := by
  refine ⟨r1_incomplete_normal_owner_injective D S hB hs hz hq hc,
    r1_incomplete_repeated_patch_exists D S hB hs hz hq hc,?_⟩
  have hlo:=r1_charge_count_ge_six D S hB hs hz hq
  by_cases h6 : Fintype.card (Charge D S)=6
  · exact Or.inl ⟨h6,r1_six_charge_patches_long D S hB hs hz hq h6⟩
  · have h7 : Fintype.card (Charge D S)=7 := by omega
    exact Or.inr ⟨h7,eight_rim_seven_charge_at_most_one_long D S
      (single_deep_shell_neighbors D S hz) hz hs h7,
      fun hp=>eight_rim_seven_charge_two_patch_has_short D S
        (single_deep_shell_neighbors D S hz) hz hs h7 hp,
      fun hp=>eight_rim_seven_charge_three_patch_two_short D S
        (single_deep_shell_neighbors D S hz) hz hs h7 hp⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
