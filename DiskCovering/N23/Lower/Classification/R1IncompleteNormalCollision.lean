module

public import DiskCovering.N23.Lower.Classification.R1IncompleteChargeExclusions
public import DiskCovering.N23.Lower.Geometry.RepeatedOwnerNormalComparison

@[expose] public section

/-! A genuine NN collision in an incomplete R1 star is impossible.
The two original signed turns are merged at their common physical
owner, using the already-proved same-arc H0 <= F0 + 1/15 comparison.
The exact one-owner deficit then cancels the duplicated charge once.
Every other patch keeps its original mate and paired max bound.

This does not promote arbitrary charge collisions to NN collisions.
The final injectivity assertion concerns NormalFace owners only.
No new numerical record, angle subdivision or completion premise occurs.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- The unique actual repeated charge owner pays its deficit exactly
once. Both members of the displayed collision are original charges.
-/
theorem selectedRepeatDeficit_eq_of_collision (hz : ShellNeighbors D S)
    (hle : (selectedRepeatedOwners D S hz).card<=1)
    (c d : Charge D S) (hcd : c≠d)
    (he : chargeOwner D S hz c=chargeOwner D S hz d) :
    selectedRepeatDeficit D S hz=ownerDeficit D (chargeOwner D S hz d) := by
  let o:=chargeOwner D S hz d
  have hsub : ({c,d} : Finset (Charge D S))⊆selectedFiber D S hz o := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · rw [h]
      exact (mem_selectedFiber D S hz o c).mpr he
    · rw [Finset.mem_singleton.mp h]
      exact (mem_selectedFiber D S hz o d).mpr rfl
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_pair hcd] at hcard
  have ho : o∈selectedRepeatedOwners D S hz:=
    (mem_selectedRepeatedOwners D S hz o).mpr hcard
  have hsingleton : selectedRepeatedOwners D S hz={o} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ho)
    simpa only [Finset.card_singleton] using hle
  rw [selectedRepeatDeficit,hsingleton,Finset.sum_singleton]

private theorem sum_le_drop_pair {α : Type*} [Fintype α] [DecidableEq α]
    (v b : α→ℝ) (i j : α) (hij : i≠j) {ε : ℝ}
    (hrest : ∀ k,k≠i→k≠j→v k≤b k)
    (hpair : v i+v j≤b i+ε) :
    (∑ k : α,v k)≤(∑ k : α,b k)-b j+ε := by
  have hj : j∈(Finset.univ : Finset α).erase i:=
    Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hvi:=Finset.sum_erase_add (Finset.univ : Finset α) v (Finset.mem_univ i)
  have hvj:=Finset.sum_erase_add ((Finset.univ : Finset α).erase i) v hj
  have hbi:=Finset.sum_erase_add (Finset.univ : Finset α) b (Finset.mem_univ i)
  have hbj:=Finset.sum_erase_add ((Finset.univ : Finset α).erase i) b hj
  have hsum:=Finset.sum_le_sum (s:=((Finset.univ : Finset α).erase i).erase j)
    (fun k hk=>hrest k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1)
  linarith only [hvi,hvj,hbi,hbj,hsum,hpair]

namespace NormalPair
variable {D S} (P : NormalPair D S)

/-- Same-owner signed-turn merging precedes pricing. The right side
contains only one copy of the common original responsibility arc.
-/
theorem zero_coarse_price (hz : ShellNeighbors D S) :
    edgeTurn D S P.left.val+edgeTurn D S P.right.val≤
      coarseCost D S hz (.inl P.left)+1/15 := by
  have hnet:=P.net_bound (η:=0)
    (by norm_num : (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
  simp only [zero_mul,sub_zero] at hnet
  change edgeTurn D S P.left.val+edgeTurn D S P.right.val≤
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 P.arc at hnet
  have hcompare:=DiskCovering.N23.Lower.Geometry.RepeatedOwnerNormalComparison.zero_repeated_le_normal
    P.physical_arc
  have hprice:=DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice.normal_envelope_bound P.physical_arc
  have hline : DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice.normalCost+
      DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice.price*((gapCap : ℝ)-P.arc)=
        coarseCost D S hz (.inl P.left) := rfl
  rw [hline] at hprice
  linarith only [hnet,hcompare,hprice]

end NormalPair

private theorem patch_turn_coarse (hz : ShellNeighbors D S) (f : PatchFace D S) :
    edgeTurn D S f.val≤∑ j : Fin 2,coarseCost D S hz (.inr (f,j)) := by
  have hp:=paired_patch_capacity D S hz f.val
  change edgeView D S f.val≤
    (J U (pairedArc D S hz (f.val,0)) (edgePhase D S f.val)+
      J U (pairedArc D S hz (f.val,1)) (edgePhase D S f.val))/2 at hp
  have h0:=DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice.half_patch_bound
    (portArc_mem D S hz (f.val,0)) (pairedArc_mem D S hz (f.val,0))
    (le_max_left _ _) (edgePhase_mem D S f.val)
  have h1:=DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice.half_patch_bound
    (portArc_mem D S hz (f.val,1)) (pairedArc_mem D S hz (f.val,1))
    (le_max_left _ _) (edgePhase_mem D S f.val)
  change J U (pairedArc D S hz (f.val,0)) (edgePhase D S f.val)/2≤
    coarseCost D S hz (.inr (f,0)) at h0
  change J U (pairedArc D S hz (f.val,1)) (edgePhase D S f.val)/2≤
    coarseCost D S hz (.inr (f,1)) at h1
  have ht:=edgeTurn_le_edgeView D S f.val
  simp only [Fin.sum_univ_two]
  linarith only [hp,h0,h1,ht]

/-- The original face demand with one NN pair merged. The subtraction
is exactly one original charge cost; it is not a discount applied to
an independently maximized owner-envelope sum.
-/
theorem normal_pair_coarse_demand (hz : ShellNeighbors D S) (P : NormalPair D S) :
    1≤(∑ c : Charge D S,coarseCost D S hz c)-
      coarseCost D S hz (.inl P.right)+1/15 := by
  have hN:=sum_le_drop_pair
    (fun n : NormalFace D S=>edgeTurn D S n.val)
    (fun n : NormalFace D S=>coarseCost D S hz (.inl n))
    P.left P.right P.left_ne_right
    (fun n _ _=>(edgeTurn_le_edgeView D S n.val).trans
      ((normal_capacity D S n).trans
        (DiskCovering.N23.Lower.Geometry.EarSevenPrice.normal3_bound (D.physical_arc _)
          (edgePhase_mem D S n.val)))) (P.zero_coarse_price hz)
  have hP:=Finset.sum_le_sum (s:=(Finset.univ : Finset (PatchFace D S)))
    (fun f _=>patch_turn_coarse D S hz f)
  have hd:=edgeTurn_sum D S hz
  rw [sum_faces D S] at hd
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  linarith only [hd,hN,hP]

/-- After the true NN merge, the sole repeated deficit cancels. The
other original patches retain both raw arcs and paired max capacities.
-/
theorem b14_normal_pair_coarse_budget
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S)
    (P : NormalPair D S) :
    1≤((Fintype.card (NormalFace D S) : ℝ)-1)*
        (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*
        (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*(14*(gapCap : ℝ)-1)+1/15 := by
  have hne : (Sum.inl P.left : Charge D S)≠.inl P.right:=
    fun h=>P.left_ne_right (Sum.inl.inj h)
  have he : chargeOwner D S hz (.inl P.left)=chargeOwner D S hz (.inl P.right):=
    P.repeated
  have hrepeat:=selectedRepeatDeficit_eq_of_collision D S hz
    (b14_selected_repeat_count_le_one D S hB hs hq hz)
    (.inl P.left) (.inl P.right) hne he
  have h:=normal_pair_coarse_demand D S hz P
  have hp:=mul_le_mul_of_nonneg_left (selected_deficit_bound D S hz)
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3] :
      (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ))
  rw [hB,hrepeat] at hp
  simp only [coarseCost,Finset.sum_add_distrib,←Finset.mul_sum] at h
  have hconst : (∑ c : Charge D S,match c with
      | .inl _=>(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
      | .inr _=>(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ))=
      (Fintype.card (NormalFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  change 1≤(∑ c : Charge D S,match c with
    | .inl _=>(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
    | .inr _=>(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ))+
    (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
      ∑ c,((gapCap : ℝ)-(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)) -
    ((DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
        ((gapCap : ℝ)-(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inl P.right))))+1/15 at h
  rw [hconst] at h
  dsimp only [ownerDeficit] at hp
  norm_num only [Nat.cast_ofNat] at hp
  linarith only [h,hp]

/-- Every incomplete actual R1 star has distinct N-face owners.
If two N owners coincide, the original annulus supplies the real
NormalPair, whose same-owner bound contradicts the old coarse prices.
The surviving repeated owner must therefore involve a genuine P port.
-/
theorem r1_incomplete_normal_owner_injective
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)≤7) :
    Function.Injective (fun n : NormalFace D S=>
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inl n)) := by
  let hsn:=single_deep_shell_neighbors D S hz
  intro f g he
  by_contra hfg
  obtain ⟨P,_⟩:=normalPair_of_collision_b14 D S hsn hB hq f g hfg he
  have hb:=b14_normal_pair_coarse_budget D S hB hs hq hsn P
  have hP : 1≤Fintype.card (PatchFace D S) := by
    by_contra hn
    have hzero : Fintype.card (PatchFace D S)=0 := by omega
    exact r1_incomplete_no_patch_impossible D S hB hs hz hq hc hzero
  have hcount:=charge_card D S
  have hcharge : (Fintype.card (NormalFace D S) : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)≤7 := by
    exact_mod_cast (show Fintype.card (NormalFace D S)+
      2*Fintype.card (PatchFace D S)≤7 by omega)
  have hpatch : (1 : ℝ)≤(Fintype.card (PatchFace D S) : ℝ) := by
    exact_mod_cast hP
  norm_num [-Fintype.card_subtype_compl,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap] at hb
  nlinarith only [hb,hcharge,hpatch]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
