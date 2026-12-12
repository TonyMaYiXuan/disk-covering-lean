module

public import DiskCovering.N23.Lower.Classification.NormalCapCredit
public import DiskCovering.N23.Lower.Classification.B15CapMixedEndpoint
public import DiskCovering.N23.Lower.Classification.B15TwoCapShortSupport

@[expose] public section

/-! Every actual short cap saves a fixed positive amount in a normal
owner grouping with at most one NN owner.  The original cap tip cannot
support a root face.  Zero or one selected endpoint uses the zero-arc
prices; two selected endpoints use the coupled physical endpoint theorem.
The credit is defined on the original three arcs, not on a peeled cover.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {S : OriginStar D} (G : DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data D S)

/-- This part is algebraic and also works for an arbitrary original
three-owner set whose complete responsibility arc sum is at most 1/6. -/
theorem three_owner_small_inter_credit (K : Finset (Fin D.B))
    (hk : K.card=3) (hj : (G.exceptionalOwners K).card≤1)
    (ha : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤1/6) : (123/5000 : ℝ)≤G.capCredit K := by
  let n:=(G.exceptionalSingles K).card
  let h:=(G.exceptionalPairs K).card
  have hn : (0 : ℝ)≤(n : ℝ):=Nat.cast_nonneg n
  have hh : (0 : ℝ)≤(h : ℝ):=Nat.cast_nonneg h
  have hnh : n+h≤1 := by
    rw [G.exceptional_count] at hj
    exact hj
  have hnhR : (n : ℝ)+(h : ℝ)≤1 := by exact_mod_cast hnh
  have hz:=G.exceptional_zero_net K
  have hl : (n : ℝ)*(CE : ℝ)+(h : ℝ)*(CH : ℝ)-
      (n : ℝ)*(21/200)-(h : ℝ)*(137/1000)+
      (3-(n : ℝ)-(h : ℝ))*(gapCap : ℝ)-1/6≤G.capCredit K := by
    dsimp only [capCredit]
    rw [G.exceptional_cost_sum,G.exceptional_count,hk,Nat.cast_add]
    change (n : ℝ)*(CE : ℝ)+(h : ℝ)*(CH : ℝ)-
        (n : ℝ)*(21/200)-(h : ℝ)*(137/1000)+
        (3-(n : ℝ)-(h : ℝ))*(gapCap : ℝ)-1/6≤
      (n : ℝ)*(CE : ℝ)+(h : ℝ)*(CH : ℝ)-
        (∑ o∈G.exceptionalOwners K,G.ownerNet (eta : ℝ) o)+
        (3-((n : ℝ)+(h : ℝ)))*(gapCap : ℝ)-(∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)
    change (∑ o∈G.exceptionalOwners K,G.ownerNet (eta : ℝ) o)≤
      (n : ℝ)*(21/200)+(h : ℝ)*(137/1000) at hz
    linarith only [hz,ha]
  norm_num [CE,CH,gapCap] at hl
  linarith only [hl,hn,hh,hnhR]

theorem short_cap_exceptional_subset (hq : D.outsideCentral.card=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) :
    G.exceptionalOwners (window a)⊆{a,advance a 2} := by
  intro o ho
  obtain ⟨hou,how⟩:=Finset.mem_inter.mp ho
  obtain ⟨c,_,hc⟩:=Finset.mem_image.mp hou
  have htip : o≠advance a 1 := by
    intro he
    exact D.short_ear_tip_not_support hq ha (chargeEdge D S G.shell_neighbors c)
      (hc.trans he)
  have hw : window a={a,advance a 1,advance a 2} := by
    simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
  rw [hw] at how
  simp only [Finset.mem_insert,Finset.mem_singleton] at how ⊢
  rcases how with he | he | he
  · exact Or.inl he
  · exact (htip he).elim
  · exact Or.inr he

theorem short_cap_credit (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (hr : G.repeatCount≤1) {a : Fin D.B} (ha : a∈D.shortEarStarts) :
    (123/5000 : ℝ)≤G.capCredit (window a) := by
  have hk : (window a).card=3 := by
    rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  by_cases hj : (G.exceptionalOwners (window a)).card≤1
  · exact G.three_owner_small_inter_credit (window a) hk hj
      (D.short_ear_block_short hB ha).le
  have hne : a≠advance a 2:=(DiskCovering.N23.Lower.Classification.B15LongCaps.middle_distinct_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a).1
  have hjset : G.exceptionalOwners (window a)={a,advance a 2} := by
    apply Finset.eq_of_subset_of_card_le (G.short_cap_exceptional_subset hq ha)
    have hc : ({a,advance a 2} : Finset (Fin D.B)).card=2 := by simp [hne]
    rw [hc]
    omega
  have hu0 : a∈G.usedOwners := by
    have h : a∈G.exceptionalOwners (window a) := by rw [hjset];simp
    exact (Finset.mem_inter.mp h).1
  have hu2 : advance a 2∈G.usedOwners := by
    have h : advance a 2∈G.exceptionalOwners (window a) := by rw [hjset];simp
    exact (Finset.mem_inter.mp h).1
  have unique {o p : Fin D.B} (ho : o∈G.repeatedOwners)
      (hp : p∈G.repeatedOwners) : o=p :=
    Finset.card_le_one.mp hr o ho p hp
  have mixed (s : G.SingleOwner) (p : G.PairOwner)
      (hends : (s.val=a ∧ p.val=advance a 2) ∨ (s.val=advance a 2 ∧ p.val=a)) :
      (123/5000 : ℝ)≤G.capCredit (window a) := by
    have howners :
        (D.supportOwner (normalIndex D S (G.single s).val (G.single s).property)=a ∧
          (G.pair p).owner=advance a 2) ∨
        (D.supportOwner (normalIndex D S (G.single s).val (G.single s).property)=advance a 2 ∧
          (G.pair p).owner=a) := by
      rcases hends with ⟨hs,hp⟩ | ⟨hs,hp⟩
      · exact Or.inl ⟨(G.single_owner s).trans hs,(G.pair_owner p).trans hp⟩
      · exact Or.inr ⟨(G.single_owner s).trans hs,(G.pair_owner p).trans hp⟩
    have hgeom:=normal_pair_short_cap_net D S hB ha (G.single s) (G.pair p) howners
    have hnet : G.ownerNet (eta : ℝ) s.val+G.ownerNet (eta : ℝ) p.val+
        (∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤543863/1500000 := by
      rw [G.ownerNet_single,G.ownerNet_pair]
      unfold singleNet pairNet
      norm_num only [eta,Rat.cast_div,Rat.cast_ofNat]
      linarith only [hgeom]
    have hpair : G.exceptionalOwners (window a)={s.val,p.val} := by
      rcases hends with ⟨hs,hp⟩ | ⟨hs,hp⟩
      · rw [hs,hp]
        exact hjset
      · rw [hs,hp,Finset.pair_comm]
        exact hjset
    have hcs : G.ownerCost s.val=(CE : ℝ) :=
      ite_eq_right (Finset.mem_sdiff.mp s.property).2
    have hcp : G.ownerCost p.val=(CH : ℝ) := ite_eq_left p.property
    have hcredit : G.capCredit (window a)=(CE : ℝ)+(CH : ℝ)-
        G.ownerNet (eta : ℝ) s.val-G.ownerNet (eta : ℝ) p.val+
          (gapCap : ℝ)-(∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
      simp only [capCredit,hpair,hk,Finset.sum_insert,
        Finset.mem_singleton,not_false_eq_true,G.single_pair_ne s p,
        Finset.sum_singleton,Finset.card_insert_of_notMem,Finset.card_singleton,
        hcs,hcp]
      norm_num only [Nat.cast_ofNat]
      ring
    rw [hcredit]
    norm_num [CE,CH,gapCap]
    linarith only [hnet]
  by_cases h0 : a∈G.repeatedOwners
  · have h2 : advance a 2∉G.repeatedOwners := fun h2=>hne (unique h0 h2)
    exact mixed ⟨advance a 2,Finset.mem_sdiff.mpr ⟨hu2,h2⟩⟩ ⟨a,h0⟩
      (Or.inr ⟨rfl,rfl⟩)
  · by_cases h2 : advance a 2∈G.repeatedOwners
    · exact mixed ⟨a,Finset.mem_sdiff.mpr ⟨hu0,h0⟩⟩ ⟨advance a 2,h2⟩
        (Or.inl ⟨rfl,rfl⟩)
    · let s : G.SingleOwner:=⟨a,Finset.mem_sdiff.mpr ⟨hu0,h0⟩⟩
      let t : G.SingleOwner:=⟨advance a 2,Finset.mem_sdiff.mpr ⟨hu2,h2⟩⟩
      have hgeom:=two_normal_short_cap_net D S hB ha (G.single s) (G.single t)
        (G.single_owner s) (G.single_owner t)
      have hnet : G.ownerNet (eta : ℝ) a+G.ownerNet (eta : ℝ) (advance a 2)+
          (∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<1/3 := by
        rw [show G.ownerNet (eta : ℝ) a=G.singleNet (eta : ℝ) s from G.ownerNet_single _ s,
          show G.ownerNet (eta : ℝ) (advance a 2)=G.singleNet (eta : ℝ) t from
            G.ownerNet_single _ t]
        unfold singleNet
        norm_num only [eta,Rat.cast_div,Rat.cast_ofNat]
        linarith only [hgeom]
      have hcredit : G.capCredit (window a)=2*(CE : ℝ)-
          G.ownerNet (eta : ℝ) a-G.ownerNet (eta : ℝ) (advance a 2)+
            (gapCap : ℝ)-(∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
        simp [capCredit,hjset,hk,hne,ownerCost,h0,h2]
        ring
      rw [hcredit]
      norm_num [CE,gapCap]
      linarith only [hnet]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
