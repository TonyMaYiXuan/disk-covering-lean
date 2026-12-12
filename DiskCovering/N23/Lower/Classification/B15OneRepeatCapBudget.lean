module

public import DiskCovering.N23.Lower.Classification.NormalSevenRepeatedCapCredit
public import DiskCovering.N23.Lower.Classification.B15SevenWheelCaps

@[expose] public section

/-! One actual short cap excludes any complete seven-wheel with exactly
one repeated supporter. Its five N and one NN packets use eta=1/8 and
retain their original phases. A positive-cap seven-wheel has no long cap,
so it has a short cap and cannot have any repeated supporter at all.
No cap-location premise or finite pattern catalogue remains in the result.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar OriginEarStar.NormalOwnerGrouping
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b15_short_cap_seven_wheel_one_repeat_impossible
    (hB : D.B=15) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) : False := by
  let S:=D.chosenOriginStar
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  let G:=b15NormalGroupingOfFanPosition D S hB hd hq
    (D.b15_fanPosition_injective hB hq)
  have hn : G.normalCount=7:=(b15_seven_wheel_normal_count D S hB hd).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := by
    have hcard:=b15_seven_wheel_normal_count D S hB hd
    rw [charge_card D S,hcard.1,hcard.2,D.centralBoundary_size,
      (D.fifteen_owner_central_counts hB).1]
  have hrepeat : G.repeatCount=1 := by
    change (selectedRepeatedOwners D S G.shell_neighbors).card=1
    rw [OriginEarStar.NormalOwnerGrouping.complete_repeated_card D S G.shell_neighbors hfull,hr]
  have hp : Fintype.card G.PairOwner=1:=G.pair_type_count.trans hrepeat
  have hs : Fintype.card G.SingleOwner=5 := by
    have h:=G.single_pair_count
    rw [hn,hp] at h
    omega
  have hu : G.usedOwners.card=6 := by
    have h:=G.used_count
    rw [hn,hrepeat] at h
    omega
  have hcredit:=G.seven_mixed_short_cap_credit hB hq ha
  have hbudget:=G.seven_mixed_credit_budget (window a)
  have hbase : G.sevenMixedBudget=(5089944287/5000000000 : ℝ) := by
    dsimp only [OriginEarStar.NormalOwnerGrouping.Data.sevenMixedBudget,
      OriginEarStar.NormalOwnerGrouping.Data.sevenMixedBaseCost]
    rw [hu,hs,hp,hB]
    norm_num [gapCap]
  rw [hbase] at hbudget
  linarith only [hbudget,hcredit]

/-- The existing whole-seven-wheel long-cap exclusion and the actual
cap census supply a short cap whenever the original cap count is positive. -/
theorem b15_positive_caps_seven_wheel_one_repeat_impossible
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=1) : False := by
  have hl:=D.b15_seven_wheel_no_long hB hd
  have hcount:=D.b15_cap_count_eq hB
  have hs : 0<D.shortEarStarts.card := by omega
  obtain ⟨a,ha⟩:=Finset.card_pos.mp hs
  exact D.b15_short_cap_seven_wheel_one_repeat_impossible hB hd hr ha

/-- Every remaining actual positive-cap full seven-wheel has no repeated
physical supporter.  This includes the one-cap and intersecting-two-cap
branches which the earlier disjoint-cap argument did not cover. -/
theorem b15_positive_caps_seven_wheel_no_repeat
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7) :
    D.centralAngularCycle.repeatedOwners.card=0 := by
  have hle:=D.b15_positive_caps_seven_wheel_repeated_le_one hB hc hd
  by_contra hn
  exact D.b15_positive_caps_seven_wheel_one_repeat_impossible hB hc hd (by omega)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
