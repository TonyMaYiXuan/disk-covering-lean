module

public import DiskCovering.N24.Lower.B14.SupportCircle
public import DiskCovering.N24.Lower.Minimality.CapacityBounds
public import DiskCovering.Energy.SupportCapacity.BoundaryArcResource
meta import DiskCovering.N24.Lower.B14.SupportCircle
meta import DiskCovering.N24.Lower.Minimality.CapacityBounds

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality.OriginalCapacity
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open B14.SupportCircle DiskCovering.N24.Lower.Minimality.SupportPrices TangentData.SupportPrices Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {Q : Finset (Fin D.m)} (S : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data D.center Q)

private theorem groups_pos : 0 < (used D S).card := by
  apply Finset.card_pos.mpr
  let i : Fin S.size := ⟨0,by have := S.size_ge_three; omega⟩
  exact ⟨owner D S i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem groups_le_shells : (used D S).card ≤ S.size := by
  simpa only [used,Finset.card_univ,Fintype.card_fin] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin S.size))) (f := owner D S))

def repeated := (used D S).filter (fun j => (hits D S j).card ≠ 1)

/-- A second use of a physical owner consumes a second original rim edge. -/
theorem repeat_count : (repeated D S).card ≤ min (used D S).card (S.size-(used D S).card) := by
  classical
  have hb (j) (hj : j ∈ used D S) : 0 < (hits D S j).card := by
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hj
    exact Finset.card_pos.mpr ⟨a,by simp [hits,ha]⟩
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin S.size))) (t := used D S) (f := owner D S)
    (by intro i hi; exact Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  have htotal : S.size = ∑ j ∈ used D S, (hits D S j).card := by
    simpa only [hits,Finset.card_univ,Fintype.card_fin] using hsum
  have hs := Finset.sum_le_sum (s := used D S) (fun j hj =>
    show 1 + (if (hits D S j).card ≠ 1 then 1 else 0) ≤ (hits D S j).card from by
      have := hb j hj
      split_ifs <;> omega)
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←htotal] at hs
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hs
  change (used D S).card + (repeated D S).card ≤ S.size at hs
  exact le_min (Finset.card_le_card (Finset.filter_subset _ _)) (by omega)

/-- The arcs in the resource budget belong to the very same boundary owners used by the rim. -/
theorem used_arc_budget (hr : D.rho ≤ comparisonRadius) :
    ((max 0 (1-(D.B-(used D S).card:ℕ)*capQ):ℚ):ℝ) ≤ ∑ j∈used D S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) j := by
  have hc : (used D S).card ≤ D.B := by simpa using Finset.card_le_univ (used D S)
  have hlo := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) (used D S)
    (fun j _ => (actual_arc_domain D hr j).2.trans coarse_arc_bound)
  have hpos : 0 ≤ ∑ j∈used D S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) j :=
    Finset.sum_nonneg (fun j _ => ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j).le)
  simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one, Rat.cast_mul,
    Rat.cast_natCast, Nat.cast_sub hc]
  exact max_le hpos hlo

/-- Every numeric row applies to the actual outside-face owner map, including nonconsecutive repetitions. -/
theorem excludes_with_repetitions (hr : D.rho ≤ comparisonRadius)
    (hw : (∑ i : Fin S.size, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (S.vertex i))
      (D.center (S.vertex (finRotate S.size i)))) = 1)
    (i : Fin 68) (hb : D.B ≤ (capacityRow i).B) 
    (hc : (capacityRow i).groups = (used D S).card)
    (budget : (repeated D S).card ≤ min (capacityRow i).groups ((capacityRow i).shells-(capacityRow i).groups)) : False := by
  classical
  let d := capacityRow i
  let f := tangent d.single
  let g := tangent d.repeated
  let P : ℝ := f.price
  let A : ℝ := f.intercept
  let H : ℝ := max (f.intercept:ℝ) (g.intercept:ℝ)
  let N := min d.groups (d.shells-d.groups)
  let M := max 0 (1-(d.B-d.groups:ℕ)*capQ)
  obtain ⟨hf,hg,hp,hp0,hnum⟩ := capacityCheck_sound d f g (prices_checked i)
  change (d.groups - N : ℕ) * f.intercept + (N : ℚ) * max f.intercept g.intercept -
    f.price * M < 1 at hnum
  have hphys := mixed_widths D S hr hw
  have hpoint j : (if (hits D S j).card = 1 then F (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j) else G (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j)) ≤
      (A + (if (hits D S j).card ≠ 1 then H-A else 0)) - P*(Energy.Analytic.RadialStrictVoronoiCover.arc D) j := by
    by_cases h : (hits D S j).card = 1
    · simp only [h,ite_true,ne_eq,not_true_eq_false,ite_false,add_zero]
      have l := line_sound (tangent_checked d.single) (Or.inl hf) (actual_arc_domain D hr j)
      change basicCapacity f.kind _ _ ≤ _ at l
      rwa [hf] at l
    · simp only [h,ite_false,ne_eq,not_false_eq_true,ite_true,add_sub_cancel]
      have l := line_sound (tangent_checked d.repeated) (Or.inr (Or.inl hg)) (actual_arc_domain D hr j)
      change basicCapacity g.kind _ _ ≤ (g.intercept:ℝ)-(g.price:ℝ)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) j at l
      rw [hg,←hp] at l
      exact l.trans (sub_le_sub_right (le_max_right _ _) _)
  have hs := hphys.trans (Finset.sum_le_sum (fun j _ => hpoint j))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.mul_sum] at hs
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  have hpay : (M:ℝ) ≤ ∑ j∈used D S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j := by
    have count : ((D.B-(used D S).card:ℕ):ℚ) ≤ ((d.B-d.groups:ℕ):ℚ) := by
      rw [←hc]
      exact_mod_cast Nat.sub_le_sub_right hb d.groups
    have raw : M ≤ max 0 (1-(D.B-(used D S).card:ℕ)*capQ) := max_le_max le_rfl
      (sub_le_sub_left (mul_le_mul_of_nonneg_right count (by norm_num [capQ])) 1)
    have cast : (M:ℝ) ≤ ((max 0 (1-(D.B-(used D S).card:ℕ)*capQ):ℚ):ℝ) := by exact_mod_cast raw
    exact cast.trans (used_arc_budget D S hr)
  have hrp : (repeated D S).card ≤ N := budget
  have hsize : N ≤ d.groups := min_le_left _ _
  have hnR : ((d.groups-N:ℕ):ℝ) = (d.groups:ℝ)-(N:ℝ) := Nat.cast_sub hsize
  have ht : ((d.groups-N:ℕ):ℝ)*A+(N:ℝ)*H-P*(M:ℝ)<1 := by
    have cast := (Rat.cast_lt (K := ℝ)).mpr hnum
    simpa only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast, Rat.cast_max, A, H, P] using cast
  rw [hnR] at ht
  have hcountR : ((repeated D S).card:ℝ) ≤ (N:ℝ) := by exact_mod_cast hrp
  have hcost := mul_le_mul_of_nonneg_right hcountR (sub_nonneg.mpr (le_max_left _ _) : 0≤H-A)
  have hbudget := mul_le_mul_of_nonneg_left hpay (show 0≤P from (Rat.cast_nonneg (K := ℝ)).mpr hp0)
  change 1 ≤ ((used D S).card:ℝ)*A+((repeated D S).card:ℝ)*(H-A)-P*(_) at hs
  rw [←hc] at hs
  linarith only [hs,ht,hcost,hbudget,sub_mul (d.groups:ℝ) (N:ℝ) A]

theorem excludes_le (hr : D.rho ≤ comparisonRadius)
    (hw : (∑ i : Fin S.size, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (S.vertex i))
      (D.center (S.vertex (finRotate S.size i)))) = 1)
    (i : Fin 68) (hb : D.B ≤ (capacityRow i).B) (hk : (capacityRow i).shells = S.size)
    (hc : (capacityRow i).groups = (used D S).card) : False := by
  exact excludes_with_repetitions D S hr hw i hb hc (by
    simpa only [hc,hk] using repeat_count D S)

theorem excludes (hr : D.rho ≤ comparisonRadius)
    (hw : (∑ i : Fin S.size, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (S.vertex i))
      (D.center (S.vertex (finRotate S.size i)))) = 1)
    (i : Fin 68) (hb : (capacityRow i).B = D.B) (hk : (capacityRow i).shells = S.size)
    (hc : (capacityRow i).groups = (used D S).card) : False :=
  excludes_le D S hr hw i hb.symm.le hk hc

private theorem seven_table_fourteen (g : Fin 8) (hg : 0 < g.val) :
    ∃ i : Fin 68, (capacityRow i).B=14 ∧ (capacityRow i).shells=7 ∧ (capacityRow i).groups=g.val := by
  have t : ∀ j : Fin 8, 0 < j.val → ∃ i : Fin 68, (capacityRow i).B=14 ∧
    (capacityRow i).shells=7 ∧ (capacityRow i).groups=j.val := by native_decide
  exact t g hg

private theorem seven_table_fifteen (g : Fin 7) (hg : 0 < g.val) :
    ∃ i : Fin 68, (capacityRow i).B=15 ∧ (capacityRow i).shells=7 ∧ (capacityRow i).groups=g.val := by
  have t : ∀ j : Fin 7, 0 < j.val → ∃ i : Fin 68, (capacityRow i).B=15 ∧
    (capacityRow i).shells=7 ∧ (capacityRow i).groups=j.val := by native_decide
  exact t g hg

theorem fourteen_no_seven (hr : D.rho ≤ comparisonRadius) (hb : D.B=14) (hk : S.size=7)
    (hw : (∑ i : Fin S.size, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (S.vertex i))
      (D.center (S.vertex (finRotate S.size i)))) = 1) : False := by
  have h := groups_le_shells D S
  let g : Fin 8 := ⟨(used D S).card,by omega⟩
  obtain ⟨i,hi,hj,hl⟩ := seven_table_fourteen g (groups_pos D S)
  exact excludes D S hr hw i (hi.trans hb.symm) (hj.trans hk.symm) hl

theorem fifteen_seven_distinct (hr : D.rho ≤ comparisonRadius) (hb : D.B=15) (hk : S.size=7)
    (hw : (∑ i : Fin S.size, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (S.vertex i))
      (D.center (S.vertex (finRotate S.size i)))) = 1) : (used D S).card=7 := by
  have h := groups_le_shells D S
  by_contra hn
  let g : Fin 7 := ⟨(used D S).card,by omega⟩
  obtain ⟨i,hi,hj,hl⟩ := seven_table_fifteen g (groups_pos D S)
  exact excludes D S hr hw i (hi.trans hb.symm) (hj.trans hk.symm) hl

private theorem seven_table_sixteen (g : Fin 7) (hg : 0 < g.val) :
    ∃ i : Fin 68, (capacityRow i).B=16 ∧ (capacityRow i).shells=7 ∧ (capacityRow i).groups=g.val := by
  have t : ∀ j : Fin 7, 0 < j.val → ∃ i : Fin 68, (capacityRow i).B=16 ∧
    (capacityRow i).shells=7 ∧ (capacityRow i).groups=j.val := by native_decide
  exact t g hg

theorem sixteen_seven_distinct (hr : D.rho ≤ comparisonRadius) (hb : D.B=16) (hk : S.size=7)
    (hw : (∑ i : Fin S.size, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (S.vertex i))
      (D.center (S.vertex (finRotate S.size i)))) = 1) : (used D S).card=7 := by
  have h := groups_le_shells D S
  by_contra hn
  let g : Fin 7 := ⟨(used D S).card,by omega⟩
  obtain ⟨i,hi,hj,hl⟩ := seven_table_sixteen g (groups_pos D S)
  exact excludes D S hr hw i (hi.trans hb.symm) (hj.trans hk.symm) hl

end
end DiskCovering.N24.Lower.Minimality.OriginalCapacity
