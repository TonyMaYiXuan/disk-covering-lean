module

public import DiskCovering.N23.Lower.Classification.NormalSevenCapCredit
public import DiskCovering.N23.Lower.Classification.B15CapRemaining

@[expose] public section

/-! Two disjoint original short caps exclude the remaining zero-repeat
full seven-wheel, using eta = 1/8.  The previously proved positive-cap
double-repeat and one-repeat exclusions then give the whole three-cap
seven-wheel exclusion.  Lower root degrees and the one-cap parent remain
separate mathematical obligations. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar OriginEarStar.NormalOwnerGrouping
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b15_two_disjoint_short_seven_wheel_zero_repeat_impossible
    (hB : D.B=15) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=0)
    {a b : Fin D.B} (ha : a∈D.shortEarStarts) (hb : b∈D.shortEarStarts)
    (hdis : Disjoint (window a) (window b)) : False := by
  let S:=D.chosenOriginStar
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  let G:=b15NormalGroupingOfFanPosition D S hB hd hq
    (D.b15_fanPosition_injective hB hq)
  have hn : G.normalCount=7:=(b15_seven_wheel_normal_count D S hB hd).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := by
    have hcard:=b15_seven_wheel_normal_count D S hB hd
    rw [charge_card D S,hcard.1,hcard.2,D.centralBoundary_size,
      (D.fifteen_owner_central_counts hB).1]
  have hrepeat : G.repeatCount=0 := by
    change (selectedRepeatedOwners D S G.shell_neighbors).card=0
    rw [OriginEarStar.NormalOwnerGrouping.complete_repeated_card D S G.shell_neighbors hfull,hr]
  have hu : G.usedOwners.card=7 := by
    have h:=G.used_count
    rw [hn,hrepeat] at h
    omega
  have hca:=G.seven_short_cap_credit hB hq hrepeat ha
  have hcb:=G.seven_short_cap_credit hB hq hrepeat hb
  have hbudget:=G.seven_two_credit_budget hrepeat (window a) (window b) hdis
  have hbase : G.sevenOrdinaryBudget=(660452143/625000000 : ℝ) := by
    dsimp only [OriginEarStar.NormalOwnerGrouping.Data.sevenOrdinaryBudget]
    rw [hu,hB]
    norm_num [gapCap]
  rw [hbase] at hbudget
  linarith only [hbudget,hca,hcb]

/-- All positive-cap full seven-wheels have at most one repeated owner;
both remaining values are incompatible with two disjoint short caps. -/
theorem b15_positive_caps_seven_wheel_short_caps_not_disjoint
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7)
    {a b : Fin D.B} (ha : a∈D.shortEarStarts) (hb : b∈D.shortEarStarts) :
    ¬Disjoint (window a) (window b) := by
  intro hdis
  have hle:=D.b15_positive_caps_seven_wheel_repeated_le_one hB hc hd
  by_cases hr : D.centralAngularCycle.repeatedOwners.card=0
  · exact D.b15_two_disjoint_short_seven_wheel_zero_repeat_impossible hB hd hr ha hb hdis
  · exact D.b15_two_disjoint_short_seven_wheel_one_repeat_impossible hB hd
      (by omega) ha hb hdis

/-- Entire actual B15, three-cap, root-degree-seven branch.  Long caps
were already excluded geometrically; three short caps have two disjoint
end windows.  No residual price or cap-placement premise is introduced. -/
theorem b15_three_cap_seven_wheel_impossible
    (hB : D.B=15) (hc : D.capCount=3) (hd : D.rootDegree=7) : False := by
  have hl:=D.b15_seven_wheel_no_long hB hd
  obtain ⟨a,ha,b,hb,hdis⟩:=D.b15_three_cap_no_long_disjoint_short_pair hB hc hl
  exact D.b15_positive_caps_seven_wheel_short_caps_not_disjoint hB (by omega) hd ha hb hdis

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
