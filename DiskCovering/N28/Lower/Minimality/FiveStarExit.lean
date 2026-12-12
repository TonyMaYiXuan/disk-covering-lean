module

public import DiskCovering.N28.Lower.Minimality.FiveStarPrices
public import DiskCovering.N28.Lower.Minimality.FiveStarSettlement
public import DiskCovering.N28.Lower.Minimality.FlatChart15
public import DiskCovering.N28.Lower.Minimality.FourStar15

@[expose] public section

/-! The actual five-degree exclusion and the complete 27-site,
fifteen-owner layer. -/
namespace DiskCovering.N28.Lower.Minimality.FiveStarExit
open Root (upperRadius)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarArea
open DiskCovering.N28.Lower.Minimality.FiveStarPatch DiskCovering.N28.Lower.Minimality.FiveStarSettlement
open scoped BigOperators Classical
noncomputable section

variable {d : Fin 27 → Point} {z : Fin 27} {r : ℝ} {C : BoundaryCycle d}
variable {h : NormalizedCover d upperRadius} {hz : z ∉ unitBoundaryCells d}

private theorem marked_edges (S : Star h hz) :
    ∃ T : Finset (Fin C.count), T.card=(S.marked C).card ∧
      (∑ a∈T,edgeSquare d (C.owner a) (C.owner (C.next a))) =
        ∑ j∈S.marked C, edgeSquare d (S.vertex j) (S.vertex (j+1)) := by
  have locate (j : ↥(S.marked C)) : ∃ a : Fin C.count,
      (C.owner a,C.owner (C.next a))=S.side j.val := by
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (Finset.mem_filter.mp j.property).2
    exact ⟨a,ha⟩
  choose locate hor using locate
  have inj : Function.Injective locate := by
    intro j k he
    have same := congrArg (fun a => (C.owner a,C.owner (C.next a))) he
    have eq : S.side j.val = S.side k.val := (hor j).symm.trans (same.trans (hor k))
    exact Subtype.ext (S.vertex_injective (congrArg Prod.fst eq))
  let e : ↥(S.marked C) ↪ Fin C.count := ⟨locate,inj⟩
  refine ⟨(S.marked C).attach.map e,by simp,?_⟩
  rw [Finset.sum_map]
  have same (j : ↥(S.marked C)) :
      edgeSquare d (C.owner (e j)) (C.owner (C.next (e j))) =
        edgeSquare d (S.vertex j.val) (S.vertex (j.val+1)) := by
    have ha : C.owner (e j) = S.vertex j.val := congrArg Prod.fst (hor j)
    have hb : C.owner (C.next (e j)) = S.vertex (j.val+1) := congrArg Prod.snd (hor j)
    rw [ha,hb]
  simp_rw [same]
  exact Finset.sum_attach (S.marked C) (fun j => edgeSquare d (S.vertex j) (S.vertex (j+1)))

private def slope (m : Bool) : ℝ := if m then 143735/10000 else 139286/10000
private def plain (m : Bool) : ℝ := if m then 2858/1000 else 267285/100000
private def chosen (m : Bool) : ℝ := if m then 347215/100000 else 281446/100000
private def cost (m : Bool) : ℝ := if m then rate else outerRate

private theorem sum_prices (C : BoundaryCycle d) (h : NormalizedCover d upperRadius)
    (hr : upperRadius<1/2) (h15 : C.count=15) (m : Bool) (T : Finset (Fin C.count)) :
    slope m*(2*Real.pi) ≤ 15*plain m+(T.card:ℝ)*(chosen m-plain m) +
      (∑ f : VoronoiFace d, faceArea f) -
      cost m*(∑ j∈T,edgeSquare d (C.owner j) (C.owner (C.next j))) := by
  let base (i : Fin C.count) := cross (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius (d (C.owner i)))
    (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius (d (C.owner (C.next i)))) / 2
  let extra (i : Fin C.count) := chosen m-plain m-cost m*edgeSquare d (C.owner i) (C.owner (C.next i))
  have one (i : Fin C.count) : slope m*DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.delta C i ≤ plain m+base i+
      (if i∈T then extra i else 0) := by
    by_cases hi : i∈T
    · rw [ite_eq_left hi]
      cases m
      · have hh := DiskCovering.N28.Lower.Minimality.FiveStar.price_row 1 C h i
        rw [scaled_square] at hh
        norm_num [FiveStar.Secant.row] at hh
        dsimp [slope,plain,chosen,cost,base,outerRate,extra]
        linarith only [hh]
      · have hh := DiskCovering.N28.Lower.Minimality.FiveStar.price_row 3 C h i
        rw [scaled_square] at hh
        have hrow : FiveStar.Secant.row 3 = (143735/10000,347215/100000,21266/100000) := by
          decide +kernel
        rw [hrow] at hh
        norm_num at hh
        dsimp [slope,plain,chosen,cost,base,rate,extra]
        linarith only [hh]
    · rw [ite_eq_right hi,add_zero]
      cases m
      · simpa [slope,plain,base,FiveStar.Secant.row] using DiskCovering.N28.Lower.Minimality.FiveStar.price_row 0 C h i
      · simpa [slope,plain,base,FiveStar.Secant.row] using DiskCovering.N28.Lower.Minimality.FiveStar.price_row 2 C h i
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  have hw : ∑ i, Classification.OwnerJensen.edgeTurn C i = 1 :=
    Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C h hr
  have turns : ∑ i,DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.delta C i=2*Real.pi := by
    simp only [DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.delta,←Finset.mul_sum,hw,mul_one]
  have area_sum : ∑ i,base i = ∑ f : VoronoiFace d, faceArea f := by
    simp only [base,scaled_cross,faceArea,area,←Finset.sum_div]
    rw [Classification.FaceBudget.owner_eq_faces C h hr]
    ring
  have sum_extra : (∑ i : Fin C.count, if i∈T then extra i else 0) =
      (T.card:ℝ)*(chosen m-plain m)-cost m*(∑ i∈T,edgeSquare d (C.owner i) (C.owner (C.next i))) := by
    rw [←Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,extra,Finset.sum_sub_distrib,
      ←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    ring
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,turns,area_sum,sum_extra,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,h15,nsmul_eq_mul,Nat.cast_ofNat] at H
  linarith only [H]

private theorem five_excluded (A : DiskCovering.N28.Lower.Classification.ActualCompetitor d r)
    (hp : PrivateWitnesses d r) (h15 : A.diagram.cycle.count=15)
    (hc : DiskCovering.N28.Lower.Minimality.OwnerChords15.NoChord A.diagram.cycle h15) (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) : False := by
  let C := A.diagram.cycle
  have hC : C.count=15 := h15
  have hr := A.diagram.radius_lt_half
  let h := A.diagram.normalized
  obtain ⟨S⟩ := exists_star (h:=h) (hz:=hz) hd
  obtain ⟨outer,he⟩ := perimeter C h hr hC hc
  have backPay (j : S.Unmarked C) :
      faceArea (S.back C hr j) + rate * edgeSquare d (S.vertex j.val) (S.vertex (j.val+1)) ≤ intercept := by
    obtain ⟨k,ha,hb,hk,area_eq⟩ := face_from_side h _ (S.back_edge C hr j)
    have H := (DiskCovering.N28.Lower.Minimality.FiveStar.original_face_prices h _ ha hb hk).1
    rw [area_eq,scaled_square] at H
    have e : edgeSquare d (S.vertex (j.val+1)) (S.vertex j.val) =
        edgeSquare d (S.vertex j.val) (S.vertex (j.val+1)) := by unfold edgeSquare sqDist; ring
    change faceArea (S.back C hr j) + (21266/100000)*_ ≤ _ at H
    rw [e] at H
    norm_num [rate,intercept] at H ⊢
    exact H
  have outerPay (a : Fin C.count) :
      faceArea (outer a) + rebate - outerRate * edgeSquare d (C.owner a) (C.owner (C.next a)) ≤ Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
    obtain ⟨k,hi,hj,hk,area_eq⟩ := face_from_side h (outer a) (he a)
    have H := (DiskCovering.N28.Lower.Minimality.FiveStar.original_face_prices h _ hi hj hk).2
    rw [area_eq,scaled_square] at H
    norm_num [rebate,outerRate,DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.A,Geometry.UnitDiskVoronoi.VoronoiStarArea.A] at H ⊢
    exact H
  have sqrt3 : Real.sqrt 3≤173206/100000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  by_cases h0 : (S.marked C).card=0
  · obtain ⟨T,hT,free⟩ := S.free_perimeter C hr hC outer he h0
    have upper := budget S A.normalized hp hd hC hr outer T free backPay (fun a _ => outerPay a)
    have lower := sum_prices C h hr hC false T
    rw [Finset.card_eq_zero.mp h0] at upper
    simp only [Finset.sum_empty,Finset.card_empty,Finset.sum_sub_distrib,←Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul,hT] at upper
    norm_num [slope,plain,chosen,cost,rate,outerRate,intercept,starBase,rebate,Geometry.UnitDiskVoronoi.VoronoiStarArea.A,hT]
      at upper lower
    linarith only [upper,lower,sqrt3,Real.pi_gt_d6]
  · obtain ⟨T,hT,hzT⟩ := marked_edges (C:=C) S
    have upper := budget S A.normalized hp hd hC hr outer ∅ (by simp) backPay (by simp)
    have lower := sum_prices C h hr hC true T
    rw [hT,hzT] at lower
    have hm : (S.marked C).card≤5 := by simpa using Finset.card_le_univ (S.marked C)
    have hpos := Nat.pos_of_ne_zero h0
    generalize (S.marked C).card=b at upper lower hm hpos
    interval_cases b <;>
      norm_num [slope,plain,chosen,cost,rate,outerRate,intercept,starBase,rebate,Geometry.UnitDiskVoronoi.VoronoiStarArea.A]
        at upper lower <;>
      linarith only [upper,lower,sqrt3,Real.pi_gt_d6]

/-- No 27-site comparison competitor with fifteen actual boundary owners. -/
theorem exclude : ∀ {d : Fin 27 → Point} {r : ℝ} (A : DiskCovering.N28.Lower.Classification.ActualCompetitor d r),
    PrivateWitnesses d r → A.diagram.cycle.count = 15 → False := by
  intro d r A hp h15
  by_cases hd : ∀ z ∉ unitBoundaryCells d, 6 ≤ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card
  · exact DiskCovering.N28.Lower.Minimality.FlatChart15.exclude A hp h15 hd
  push Not at hd
  obtain ⟨z,hz,hz6⟩ := hd
  have hz5 := DiskCovering.N28.Lower.Minimality.FourStar15.five_le A.diagram.cycle A.diagram.normalized A.normalized hp h15 z hz
  exact five_excluded A hp h15
    (DiskCovering.N28.Lower.Minimality.OwnerChords15.chordless A.diagram.cycle A.diagram.normalized h15) hz (by omega)

end
end DiskCovering.N28.Lower.Minimality.FiveStarExit
