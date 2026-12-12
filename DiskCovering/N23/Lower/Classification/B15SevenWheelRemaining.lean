module

public import DiskCovering.N23.Lower.Classification.B15OneRepeatCapBudget
public import DiskCovering.N23.Lower.Classification.B15OneEndpointBudget

@[expose] public section

/-! Necessary conditions on the original positive-cap degree-seven
cover after the continuous exclusions. The cap count is one or two;
all original fans are positive, every actual short cap has a unit base
fan, and any two distinct caps share exactly one original owner.
These restrictions do not assert that the remaining unit-fan geometry
is impossible and do not supply B15OuterCapsGoal.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b15_positive_caps_seven_wheel_cap_count
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7) :
    D.capCount=1 ∨ D.capCount=2 := by
  have hle:=D.b15_capCount_le_three hB
  have hne : D.capCount≠3 := by
    intro h
    exact D.b15_three_cap_seven_wheel_impossible hB h hd
  omega

theorem b15_positive_caps_seven_wheel_fans_positive
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7)
    (i : Fin D.centralBoundary.size) : 0<D.fanLength i := by
  have hr:=D.b15_positive_caps_seven_wheel_no_repeat hB hc hd
  have he : D.centralAngularCycle.repeatedOwners=∅:=Finset.card_eq_zero.mp hr
  by_contra hn
  have hz : D.fanLength i=0 := by omega
  have hm:=D.zero_support_repeated (D.fifteen_owner_central_counts hB).2.2 i hz
  rw [he] at hm
  exact Finset.notMem_empty _ hm

theorem b15_positive_caps_seven_wheel_no_zero_fans
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7) :
    D.zeroFans.card=0 := by
  have he : D.zeroFans=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hz:=(Finset.mem_filter.mp hi).2
    have hp:=D.b15_positive_caps_seven_wheel_fans_positive hB hc hd i
    omega
  rw [he,Finset.card_empty]

/-- The two endpoints and their original physical fan indices are
retained; this is not just an assertion about an abstract fan word. -/
theorem b15_positive_caps_seven_wheel_short_cap_unit_fan
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) :
    ∃ i : Fin D.centralBoundary.size,∃ k : Fin (D.fanLength i),D.fanLength i=1 ∧
      ({a,advance a 2} : Finset (Fin D.B))=
        {D.fanOwner (D.fifteen_owner_central_counts hB).2.2 i k.castSucc,
          D.fanOwner (D.fifteen_owner_central_counts hB).2.2 i k.succ} :=
  D.b15_zero_repeat_short_cap_unit_fan hB hd
    (D.b15_positive_caps_seven_wheel_no_repeat hB hc hd) ha

theorem b15_positive_caps_seven_wheel_unit_fan_exists
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7) :
    ∃ i : Fin D.centralBoundary.size,D.fanLength i=1 := by
  have hl:=D.b15_seven_wheel_no_long hB hd
  have hcount:=D.b15_cap_count_eq hB
  have hs : 0<D.shortEarStarts.card := by omega
  obtain ⟨a,ha⟩:=Finset.card_pos.mp hs
  obtain ⟨i,k,hi,_⟩:=D.b15_positive_caps_seven_wheel_short_cap_unit_fan hB hc hd ha
  exact ⟨i,hi⟩

theorem b15_positive_caps_seven_wheel_cap_intersection_one
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7)
    {a b : Fin D.B} (ha : a∈D.shortEarStarts) (hb : b∈D.shortEarStarts)
    (hab : a≠b) : (window a∩window b).card=1 := by
  have hle:=D.short_ear_inter_le_one hB ha hb hab
  have hnd:=D.b15_positive_caps_seven_wheel_short_caps_not_disjoint hB hc hd ha hb
  have hn : (window a∩window b).card≠0 := by
    intro hz
    exact hnd (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz))
  omega

/-- A small count identity replaces an enumeration of positive fan
words. All excess over length two is charged to the actual unit fans
and the actual cap count. -/
theorem b15_positive_caps_seven_wheel_fan_excess
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7) :
    (∑ i : Fin D.centralBoundary.size, (D.fanLength i - 2))+D.capCount=
      ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun i=>D.fanLength i=1)).card+1 := by
  have hsize : D.centralBoundary.size=7:=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts hB).1
  have hsum:=D.fanLength_sum_add_caps (D.fifteen_owner_central_counts hB).2.2
  rw [hB] at hsum
  have hpoint (i : Fin D.centralBoundary.size) :
      D.fanLength i+(if D.fanLength i=1 then 1 else 0)=2+(D.fanLength i-2) := by
    have hp:=D.b15_positive_caps_seven_wheel_fans_positive hB hc hd i
    split_ifs <;> omega
  have hones : (∑ i : Fin D.centralBoundary.size,if D.fanLength i=1 then 1 else 0)=
      ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun i=>D.fanLength i=1)).card := by simp
  have htwo : (∑ _i : Fin D.centralBoundary.size,(2 : ℕ))=14 := by simp [hsize]
  have he :
      (∑ i : Fin D.centralBoundary.size, D.fanLength i) +
        ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter (fun i => D.fanLength i = 1)).card =
      14 + (∑ i : Fin D.centralBoundary.size, (D.fanLength i - 2)) := by
    simpa only [Finset.sum_add_distrib, hones, htwo] using
      (Finset.sum_congr (show Finset.univ = (Finset.univ : Finset (Fin D.centralBoundary.size)) from rfl)
        (fun i _ => hpoint i))
  omega

theorem b15_single_cap_seven_wheel_longer_fan_exists
    (hB : D.B=15) (hc : D.capCount=1) (hd : D.rootDegree=7) :
    ∃ i : Fin D.centralBoundary.size,3≤D.fanLength i := by
  obtain ⟨i,hi⟩:=D.b15_positive_caps_seven_wheel_unit_fan_exists hB (by omega) hd
  have hsize : D.centralBoundary.size=7:=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts hB).1
  have hsum:=D.fanLength_sum_add_caps (D.fifteen_owner_central_counts hB).2.2
  rw [hB,hc] at hsum
  by_contra hn
  push Not at hn
  have hle (j : Fin D.centralBoundary.size) : D.fanLength j≤2 := by
    have h:=hn j
    omega
  have hs : (∑ j : Fin D.centralBoundary.size,D.fanLength j)<
      (∑ _j : Fin D.centralBoundary.size,(2 : ℕ)) :=
    Finset.sum_lt_sum (fun j _=>hle j) ⟨i,Finset.mem_univ _,by omega⟩
  have htwo : (∑ _j : Fin D.centralBoundary.size,(2 : ℕ))=14 := by simp [hsize]
  rw [htwo] at hs
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
