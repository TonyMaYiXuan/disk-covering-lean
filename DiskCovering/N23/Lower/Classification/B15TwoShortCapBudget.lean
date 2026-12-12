module

public import DiskCovering.N23.Lower.Classification.B15ShortCapCredit
public import DiskCovering.N23.Lower.Classification.B15ShortCapOwners
public import DiskCovering.N23.Lower.Classification.B15PositiveCapsNN

@[expose] public section

/-! Two disjoint actual short caps exclude a full seven-wheel with one
repeated physical supporter.  The local cap credits are added only after
proving their original owner windows disjoint.  Three short caps always
have such a pair by the actual three-ear chain. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar OriginEarStar.NormalOwnerGrouping
open DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b15_two_disjoint_short_seven_wheel_one_repeat_impossible
    (hB : D.B=15) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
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
  have hca:=G.short_cap_credit hB hq hrepeat.le ha
  have hcb:=G.short_cap_credit hB hq hrepeat.le hb
  have hbudget:=G.two_cap_credit_budget (window a) (window b) hdis
  have hbase : G.ordinaryBudget=(392457710099/375000000000 : ℝ) := by
    dsimp only [OriginEarStar.NormalOwnerGrouping.Data.ordinaryBudget,OriginEarStar.NormalOwnerGrouping.Data.baseCost]
    simp only [hB,hu,hs,hp]
    norm_num [CE,CH,eta,gapCap]
  rw [hbase] at hbudget
  linarith only [hbudget,hca,hcb]

theorem b15_three_cap_no_long_seven_wheel_one_repeat_impossible
    (hB : D.B=15) (hc : D.capCount=3) (hl : D.longChordStarts.card=0)
    (hd : D.rootDegree=7) (hr : D.centralAngularCycle.repeatedOwners.card=1) : False := by
  obtain ⟨a,ha,b,hb,hdis⟩:=D.b15_three_cap_no_long_disjoint_short_pair hB hc hl
  exact D.b15_two_disjoint_short_seven_wheel_one_repeat_impossible hB hd hr ha hb hdis

/-- This is a necessary condition on the actual surviving branch. The
zero-repeat branch remains a mathematical obligation. -/
theorem b15_three_cap_no_long_seven_wheel_no_repeat
    (hB : D.B=15) (hc : D.capCount=3) (hl : D.longChordStarts.card=0)
    (hd : D.rootDegree=7) : D.centralAngularCycle.repeatedOwners.card=0 := by
  have hle:=D.b15_positive_caps_seven_wheel_repeated_le_one hB (by omega) hd
  by_contra hn
  exact D.b15_three_cap_no_long_seven_wheel_one_repeat_impossible hB hc hl hd (by omega)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
