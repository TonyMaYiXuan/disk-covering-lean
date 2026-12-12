module

public import DiskCovering.N23.Lower.Classification.B15ZeroFanRimBudget
public import DiskCovering.N23.Lower.Classification.NormalCapBudget
public import DiskCovering.N23.Lower.Geometry.SixOwnerOneRepeatPrice

@[expose] public section

/-! A single repeated physical rim owner, represented by a real zero
fan, is impossible in B15.  Removing the predecessor edge of that fan
leaves six original rim indices.  The exact two-element support fiber
and uniqueness of the original repeated owner prove that their physical
owners are distinct.  Their original arcs therefore sum to at least
1-9*gapCap.  The same zero-fan turn pair is priced once by H, then by
E+1/15; the other five original rim turns retain their own E capacities.

The repeated-owner count is that of the complete original central rim,
not merely a count of zero fans or of selected origin-star charges.
Producing a zero fan from an arbitrary collision is a separate actual
collar theorem, and is not silently assumed here.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def zeroFanCollapsedRim (i : Fin D.centralBoundary.size) : Finset (Fin D.centralBoundary.size) :=
  Finset.univ.erase (previous D.centralBoundary i)

private theorem support_collision_repeated {j k : Fin D.centralBoundary.size}
    (hne : j≠k) (he : D.supportOwner j=D.supportOwner k) :
    D.centralSupportSlot j∈D.centralAngularCycle.repeatedOwners := by
  have hj : j∈D.centralAngularCycle.supportFiber (D.centralSupportSlot j) := by
    apply (D.centralAngularCycle.mem_supportFiber j (D.centralSupportSlot j)).mpr
    rw [D.centralAngularCycle_support,D.centralSupportSlot_spec]
  have hk : k∈D.centralAngularCycle.supportFiber (D.centralSupportSlot j) := by
    apply (D.centralAngularCycle.mem_supportFiber k (D.centralSupportSlot j)).mpr
    rw [D.centralAngularCycle_support,D.centralSupportSlot_spec]
    exact he.symm
  have hsub : ({j,k} : Finset (Fin D.centralBoundary.size))⊆
      D.centralAngularCycle.supportFiber (D.centralSupportSlot j) := by
    intro n hn
    rcases Finset.mem_insert.mp hn with hn | hn
    · simpa only [hn] using! hj
    · simpa only [Finset.mem_singleton.mp hn] using! hk
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩

/-- Every collision must lie in the one actual two-edge support
fiber. The result does not use a cap-dependent adjacency assertion.
-/
theorem single_repeat_collision_in_zero_pair
    (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0)
    {j k : Fin D.centralBoundary.size} (hne : j≠k)
    (he : D.supportOwner j=D.supportOwner k) :
    j∈D.zeroFanRimPair i ∧ k∈D.zeroFanRimPair i := by
  have hjrep := D.support_collision_repeated hne he
  have hirep := D.zero_support_repeated hq i hi
  have hle : D.centralAngularCycle.repeatedOwners.card≤1 := by omega
  have hslot : D.centralSupportSlot j=D.centralSupportSlot i :=
    Finset.card_le_one.mp hle _ hjrep _ hirep
  have hj : j∈D.centralAngularCycle.supportFiber (D.centralSupportSlot j) := by
    apply (D.centralAngularCycle.mem_supportFiber j (D.centralSupportSlot j)).mpr
    rw [D.centralAngularCycle_support,D.centralSupportSlot_spec]
  have hk : k∈D.centralAngularCycle.supportFiber (D.centralSupportSlot j) := by
    apply (D.centralAngularCycle.mem_supportFiber k (D.centralSupportSlot j)).mpr
    rw [D.centralAngularCycle_support,D.centralSupportSlot_spec]
    exact he.symm
  rw [hslot,D.zero_support_fiber hq i hi] at hj hk
  exact ⟨hj,hk⟩

theorem zeroFanCollapsedRim_support_injOn
    (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    Set.InjOn D.supportOwner (D.zeroFanCollapsedRim i) := by
  intro j hj k hk he
  by_contra hne
  have hpair := D.single_repeat_collision_in_zero_pair hq hr i hi hne he
  have hjne : j≠previous D.centralBoundary i := (Finset.mem_erase.mp hj).1
  have hkne : k≠previous D.centralBoundary i := (Finset.mem_erase.mp hk).1
  have hji : j=i := by
    have hh : j=previous D.centralBoundary i ∨ j=i := by
      simpa only [zeroFanRimPair,Finset.mem_insert,Finset.mem_singleton] using hpair.1
    exact hh.resolve_left hjne
  have hki : k=i := by
    have hh : k=previous D.centralBoundary i ∨ k=i := by
      simpa only [zeroFanRimPair,Finset.mem_insert,Finset.mem_singleton] using hpair.2
    exact hh.resolve_left hkne
  exact hne (hji.trans hki.symm)

theorem b15_zeroFanCollapsedRim_card (hB : D.B=15)
    (i : Fin D.centralBoundary.size) : (D.zeroFanCollapsedRim i).card=6 := by
  rw [zeroFanCollapsedRim,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin,D.centralBoundary_size,
    (D.fifteen_owner_central_counts hB).1]

/-- The six-owner resource uses the original fifteen-owner arc sum.
The deleted predecessor and the retained zero-fan edge represent the
same physical owner; none of its arc is discarded from the owner set.
-/
theorem b15_single_zero_arc_resource (hB : D.B=15)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    1-9*(gapCap : ℝ)≤
      ∑ j∈D.zeroFanCollapsedRim i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner j) := by
  have hq := (D.fifteen_owner_central_counts hB).2.2
  have hinj := D.zeroFanCollapsedRim_support_injOn hq hr i hi
  let I := D.zeroFanCollapsedRim i
  let K := I.image D.supportOwner
  have hI : I.card=6 := D.b15_zeroFanCollapsedRim_card hB i
  have hK : K.card=6 := (Finset.card_image_iff.mpr hinj).trans hI
  have h := OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D K ∅ (by simp)
  simp only [hB,hK] at h
  norm_num only [Finset.card_empty,Finset.sum_empty,Nat.cast_ofNat,
    Nat.cast_zero,sub_zero] at h
  have hsum : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=∑ j∈I,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner j) := by
    dsimp only [K]
    rw [Finset.sum_image]
    exact fun _ hj _ hk he=>hinj hj hk he
  rw [hsum] at h
  exact h

/-- The original signed turn sum is split into the true merged pair
and the other five rim edges. Only after this exact split is the H-F
comparison used, once, at the retained physical support arc.
-/
theorem zeroFanCollapsedRim_envelope_demand
    (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    1≤(∑ j∈D.zeroFanCollapsedRim i,
      pricedEnvelope .E U 0 ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner j)))+1/15 := by
  let I := D.zeroFanCollapsedRim i
  let F : Fin D.centralBoundary.size→ℝ :=
    fun j=>pricedEnvelope .E U 0 ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner j))
  have hiI : i∈I := Finset.mem_erase.mpr
    ⟨(D.previous_ne_self i).symm,Finset.mem_univ _⟩
  have htotal := Finset.sum_erase_add
    (Finset.univ : Finset (Fin D.centralBoundary.size)) D.centralRimTurn
    (Finset.mem_univ (previous D.centralBoundary i))
  change (∑ j∈I,D.centralRimTurn j)+
    D.centralRimTurn (previous D.centralBoundary i)=(∑ j,D.centralRimTurn j) at htotal
  rw [D.centralRimTurn_sum] at htotal
  have hturn := Finset.sum_erase_add I D.centralRimTurn hiI
  have hnormal := Finset.sum_erase_add I F hiI
  have hrest := Finset.sum_le_sum (s:=I.erase i)
    (fun j _=>D.centralRimTurn_le_normal j)
  have hpair := (D.zero_fan_rim_pair_bound hq i hi).trans
    (DiskCovering.N23.Lower.Geometry.RepeatedOwnerNormalComparison.zero_repeated_le_normal
      (D.physical_arc (D.supportOwner i)))
  change (∑ j∈I,F j)+1/15≥1
  change (∑ j∈I.erase i,D.centralRimTurn j)≤∑ j∈I.erase i,F j at hrest
  change D.centralRimTurn (previous D.centralBoundary i)+D.centralRimTurn i≤F i+1/15 at hpair
  linarith only [htotal,hturn,hnormal,hrest,hpair]

theorem b15_one_repeat_zero_fan_impossible (hB : D.B=15)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) : False := by
  have hq := (D.fifteen_owner_central_counts hB).2.2
  have hd := D.zeroFanCollapsedRim_envelope_demand hq i hi
  have hp := DiskCovering.N23.Lower.Geometry.SixOwnerOneRepeatPrice.finset_strict
    (D.zeroFanCollapsedRim i) (D.b15_zeroFanCollapsedRim_card hB i)
    (fun j=>(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner j)) (fun j _=>D.physical_arc (D.supportOwner j))
    (D.b15_single_zero_arc_resource hB hr i hi)
  exact (not_lt_of_ge hd) hp

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
