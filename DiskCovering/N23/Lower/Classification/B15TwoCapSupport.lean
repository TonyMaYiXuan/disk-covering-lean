module

public import DiskCovering.N23.Lower.Classification.B15TwoCapOwners
public import DiskCovering.N23.Lower.Classification.B15CapSupport
public import DiskCovering.N23.Lower.Classification.NormalOwnerGrouping
public import DiskCovering.N23.Lower.Classification.R1EarEnergy

@[expose] public section

/-! The original two-cap collar has thirteen actual OOI faces. Their
starting-owner map covers exactly the union of all actual shallow fans.
The original outer-star count gives at least thirteen owners in that
union, hence this map is injective. This avoids introducing a second
cover or an independently labelled polygon after removing cap tips.

The image statement and the cardinality-to-injectivity bridge apply to
any cap count. Only the proved thirteen-owner lower bound specializes
the final corollaries to two caps. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem fanPosition_image (hq : D.outsideCentral.card=0) :
    Finset.univ.image (D.fanPosition hq)=D.fanOwnerUnion hq := by
  ext o
  constructor
  · intro ho
    obtain ⟨⟨i,k⟩,_,rfl⟩:=Finset.mem_image.mp ho
    apply (D.mem_fanOwnerUnion hq _).mpr
    exact ⟨i,Finset.mem_image.mpr ⟨k.castSucc,Finset.mem_univ _,rfl⟩⟩
  · intro ho
    obtain ⟨i,hi⟩:=(D.mem_fanOwnerUnion hq o).mp ho
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hi
    by_cases hk : k.val<D.fanLength i
    · let l : Fin (D.fanLength i):=⟨k.val,hk⟩
      refine Finset.mem_image.mpr ⟨⟨i,l⟩,Finset.mem_univ _,?_⟩
      change D.fanOwner hq i l.castSucc=D.fanOwner hq i k
      congr 1
    · have hlast : k=Fin.last (D.fanLength i) := by
        apply Fin.ext
        have h:=k.isLt
        simp only [Fin.val_last]
        omega
      rw [hlast,D.fanOwner_last]
      obtain ⟨j,hj,hfirst⟩:=D.support_as_positive_fan_first hq i
      let l : Fin (D.fanLength j):=⟨0,hj⟩
      refine Finset.mem_image.mpr ⟨⟨j,l⟩,Finset.mem_univ _,?_⟩
      change D.fanOwner hq j l.castSucc=D.supportOwner i
      have hl : l.castSucc=0:=Fin.ext rfl
      rw [hl]
      exact hfirst

private theorem injective_of_image_card_lower {α β : Type*}
    [Fintype α] [DecidableEq α] [DecidableEq β] (f : α→β)
    (hc : Fintype.card α≤(Finset.univ.image f).card) : Function.Injective f := by
  intro a b hab
  by_contra hne
  have he : (Finset.univ.erase b).image f=Finset.univ.image f := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
    · rintro hy
      obtain ⟨x,_,hx⟩:=Finset.mem_image.mp hy
      by_cases hxb : x=b
      · exact Finset.mem_image.mpr
          ⟨a,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,hab.trans (hxb ▸ hx)⟩
      · exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨hxb,Finset.mem_univ _⟩,hx⟩
  have h:=Finset.card_image_le (s:=Finset.univ.erase b) (f:=f)
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ b),Finset.card_univ] at h
  have hpos : 0<Fintype.card α := by
    simpa only [Finset.card_univ] using
      (Finset.card_pos.mpr ⟨b,Finset.mem_univ b⟩ : 0<(Finset.univ : Finset α).card)
  omega

theorem fanPosition_injective_of_union_card (hq : D.outsideCentral.card=0)
    (hcard : (∑ i : Fin D.centralBoundary.size,D.fanLength i)≤(D.fanOwnerUnion hq).card) :
    Function.Injective (D.fanPosition hq) := by
  apply injective_of_image_card_lower
  rw [D.fanPosition_image hq,Fintype.card_sigma]
  simpa only [Fintype.card_fin] using hcard

theorem b15_two_cap_fanPosition_injective (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) : Function.Injective (D.fanPosition hq) := by
  apply D.fanPosition_injective_of_union_card hq
  have hs:=D.fanLength_sum_add_caps hq
  have hu:=D.b15_two_cap_fanOwnerUnion_card hB hc hq
  rw [hB,hc] at hs
  omega

theorem b15_two_cap_fanOwnerUnion_card_eq (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) : (D.fanOwnerUnion hq).card=13 := by
  rw [←D.fanPosition_image hq,
    Finset.card_image_of_injective _ (D.b15_two_cap_fanPosition_injective hB hc hq),
    Finset.card_univ,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hs:=D.fanLength_sum_add_caps hq
  rw [hB,hc] at hs
  omega

theorem b15_two_cap_missed_owner_card_eq (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) : (D.missedFanOwners hq).card=2 := by
  rw [missedFanOwners,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin,D.b15_two_cap_fanOwnerUnion_card_eq hB hc hq]
  omega

theorem support_mem_fanOwnerUnion (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : D.supportOwner i∈D.fanOwnerUnion hq :=
  (D.mem_fanOwnerUnion hq _).mpr ⟨i,D.support_mem_left_fan hq i⟩

theorem interior_fan_owner_not_support_of_injective (hq : D.outsideCentral.card=0)
    (hinj : Function.Injective (D.fanPosition hq))
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1))
    (hk0 : 0<k.val) (hk1 : k.val<D.fanLength i)
    (j : Fin D.centralBoundary.size) : D.fanOwner hq i k≠D.supportOwner j := by
  intro he
  obtain ⟨n,hn,hfirst⟩:=D.support_as_positive_fan_first hq j
  let ki : Fin (D.fanLength i):=⟨k.val,hk1⟩
  let kn : Fin (D.fanLength n):=⟨0,hn⟩
  have hik : ki.castSucc=k:=Fin.ext rfl
  have hnk : kn.castSucc=0:=Fin.ext rfl
  have hp : D.fanPosition hq ⟨i,ki⟩=D.fanPosition hq ⟨n,kn⟩ := by
    change D.fanOwner hq i ki.castSucc=D.fanOwner hq n kn.castSucc
    rw [hik,hnk,hfirst,he]
  have hv:=congrArg (fun p : Σ i : Fin D.centralBoundary.size,Fin (D.fanLength i)=>p.2.val)
    (hinj hp)
  change k.val=0 at hv
  omega

theorem support_equal_after_positive_fans_of_injective (hq : D.outsideCentral.card=0)
    (hinj : Function.Injective (D.fanPosition hq))
    (i j : Fin D.centralBoundary.size)
    (hi : 0<D.fanLength (finRotate D.centralBoundary.size i))
    (hj : 0<D.fanLength (finRotate D.centralBoundary.size j))
    (he : D.supportOwner i=D.supportOwner j) : i=j := by
  let ni:=finRotate D.centralBoundary.size i
  let nj:=finRotate D.centralBoundary.size j
  let ki : Fin (D.fanLength ni):=⟨0,hi⟩
  let kj : Fin (D.fanLength nj):=⟨0,hj⟩
  have hk0 : ki.castSucc=0:=Fin.ext rfl
  have hl0 : kj.castSucc=0:=Fin.ext rfl
  have hp : D.fanPosition hq ⟨ni,ki⟩=D.fanPosition hq ⟨nj,kj⟩ := by
    change D.fanOwner hq ni ki.castSucc=D.fanOwner hq nj kj.castSucc
    rw [hk0,hl0,D.fanOwner_first,D.fanOwner_first]
    simpa only [ni,nj,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply] using he
  exact (finRotate D.centralBoundary.size).injective (congrArg Sigma.fst (hinj hp))

theorem support_collision_zero_of_injective (hq : D.outsideCentral.card=0)
    (hinj : Function.Injective (D.fanPosition hq))
    {i j : Fin D.centralBoundary.size} (hne : i≠j)
    (he : D.supportOwner i=D.supportOwner j) :
    (D.fanLength (finRotate D.centralBoundary.size i)=0 ∧
      j=finRotate D.centralBoundary.size i) ∨
    (D.fanLength (finRotate D.centralBoundary.size j)=0 ∧
      i=finRotate D.centralBoundary.size j) := by
  by_cases hi : D.fanLength (finRotate D.centralBoundary.size i)=0
  · exact Or.inl ⟨hi,OriginEarStar.repeated_support_next_of_zero D hq hne he hi⟩
  · have hj : D.fanLength (finRotate D.centralBoundary.size j)=0 := by
      by_contra hj
      exact hne (D.support_equal_after_positive_fans_of_injective hq hinj i j
        (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj) he)
    exact Or.inr ⟨hj,OriginEarStar.repeated_support_next_of_zero D hq hne.symm he.symm hj⟩

namespace OriginEarStar
variable (S : OriginStar D)

theorem normalPair_of_collision_b15_two_cap (hB : D.B=15) (hc : D.capCount=2)
    (hz : ShellNeighbors D S) (hq : D.outsideCentral.card=0)
    (f g : NormalFace D S) (hne : f≠g)
    (he : chargeOwner D S hz (.inl f)=chargeOwner D S hz (.inl g)) :
    ∃ P : NormalPair D S,(P.left=f ∧ P.right=g) ∨ (P.left=g ∧ P.right=f) := by
  have hidx : normalIndex D S f.val f.property≠normalIndex D S g.val g.property := by
    intro hi
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    exact (normalIndex_face D S f.val f.property).symm.trans
      ((congrArg D.centralBoundary.insideFace hi).trans (normalIndex_face D S g.val g.property))
  rcases D.support_collision_zero_of_injective hq
    (D.b15_two_cap_fanPosition_injective hB hc hq) hidx he with h | h
  · exact ⟨⟨f,g,h.2,he⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨g,f,h.2,he.symm⟩,Or.inr ⟨rfl,rfl⟩⟩

theorem b15_seven_wheel_normal_count (hB : D.B=15) (hd : D.rootDegree=7) :
    Fintype.card (NormalFace D S)=7 ∧ Fintype.card (PatchFace D S)=0 := by
  have hz:=(D.fifteen_owner_central_counts hB).2.1
  have hs:=(D.fifteen_owner_central_counts hB).1
  have hface : Fintype.card (Face D S)=7 := by
    rw [←r1_rootDegree_eq_star D S hz]
    exact hd
  have hsplit:=Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsplit
  have hports:=charge_count D S (single_deep_shell_neighbors D S hz)
  rw [hs] at hports
  omega

theorem b15TwoCapNormalGrouping (hB : D.B=15) (hc : D.capCount=2)
    (hd : D.rootDegree=7) : NormalOwnerGrouping.Data D S := {
  shell_neighbors:=single_deep_shell_neighbors D S (D.fifteen_owner_central_counts hB).2.1
  no_patch:=(b15_seven_wheel_normal_count D S hB hd).2
  collision:=normalPair_of_collision_b15_two_cap D S hB hc _
    (D.fifteen_owner_central_counts hB).2.2 }

theorem b15TwoCapNormalGrouping_normalCount (hB : D.B=15) (hc : D.capCount=2)
    (hd : D.rootDegree=7) : (b15TwoCapNormalGrouping D S hB hc hd).normalCount=7 :=
  (b15_seven_wheel_normal_count D S hB hd).1

theorem b15TwoCapNormalGrouping_repeatCount (hB : D.B=15) (hc : D.capCount=2)
    (hd : D.rootDegree=7) :
    (b15TwoCapNormalGrouping D S hB hc hd).repeatCount=D.centralAngularCycle.repeatedOwners.card := by
  apply NormalOwnerGrouping.complete_repeated_card D S
  have hcard:=b15_seven_wheel_normal_count D S hB hd
  rw [charge_card D S,hcard.1,hcard.2,D.centralBoundary_size,
    (D.fifteen_owner_central_counts hB).1]

theorem b15TwoCapNormalGrouping_two_counts (hB : D.B=15) (hc : D.capCount=2)
    (hd : D.rootDegree=7) (hr : D.centralAngularCycle.repeatedOwners.card=2) :
    Fintype.card (b15TwoCapNormalGrouping D S hB hc hd).SingleOwner=3 ∧
      Fintype.card (b15TwoCapNormalGrouping D S hB hc hd).PairOwner=2 ∧
      (b15TwoCapNormalGrouping D S hB hc hd).usedOwners.card=5 := by
  let G:=b15TwoCapNormalGrouping D S hB hc hd
  have hn : G.normalCount=7:=b15TwoCapNormalGrouping_normalCount D S hB hc hd
  have hd' : G.repeatCount=2:=(b15TwoCapNormalGrouping_repeatCount D S hB hc hd).trans hr
  have hp:=G.pair_type_count
  have hs:=G.single_pair_count
  have hu:=G.used_count
  omega

end OriginEarStar

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
