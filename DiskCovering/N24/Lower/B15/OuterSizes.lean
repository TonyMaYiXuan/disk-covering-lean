module

public import DiskCovering.N24.Lower.B15.OuterTotals

@[expose] public section

namespace DiskCovering.N24.Lower.B15.OuterSizes
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.OuterPrices
open scoped BigOperators Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
variable (H : ActualLayer D C)

def ears := Finset.univ.filter (fun p : positions D C=>DiskCovering.N24.Lower.B15.OuterPrices.span D C H p=2)
def steps (s : Fin C.rim.size) := (star D C s).length-3
def earCount (s : Fin C.rim.size) :=
  (Finset.univ.filter (fun k : Fin (steps D C s)=>DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨s,k⟩=2)).card

private def gain (m : ℕ) : ℝ := if m=1 then 0 else if m=2 then 967633/1000000 else 2915487/1000000
private theorem exact_gain (m : ℕ) (lo : 1≤m) (hi : m≤3) :
    (if m=1 then (-2471829/10^6:ℝ) else if m=2 then -3976025/10^6 else -9/2)=
      (-2471829/10^6)*(m:ℝ)+gain m := by
  interval_cases m <;> norm_num [gain]
private theorem nn (m : ℕ) : 0≤gain m := by unfold gain;split_ifs <;> norm_num

structure Facts : Prop where
  short : ∀ p : positions D C,DiskCovering.N24.Lower.B15.OuterPrices.span D C H p≤2
  count : (ears D C H).card≤2
  byFan : ∀ s : Fin C.rim.size,steps D C s+earCount D C H s=B14.OwnerFan.span D C s
  total : (∑ s,earCount D C H s)=(ears D C H).card
  sum : (∑ s,steps D C s)+(ears D C H).card=15

theorem actual (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) : Facts D C H := by
  let m (p : positions D C):=DiskCovering.N24.Lower.B15.OuterPrices.span D C H p
  let E:=ears D C H
  obtain ⟨spans,angles⟩:=DiskCovering.N24.Lower.B15.OuterTotals.both D C H hr hb
  have cap:=DiskCovering.N24.Lower.B15.OuterCapacity.total D C H hr hb hm
  have bounds:=DiskCovering.N24.Lower.B15.OuterPrices.caps D C H hr hb
  have gp (p : positions D C) : (-2471829/10^6)*(m p:ℝ)+gain (m p)+(15/2)*angle D C H p≤
      charge D C H p (5/8) := by
    have sh:=DiskCovering.N24.Lower.B15.OuterPrices.short D C H hr hb p
    rw [←exact_gain (m p) sh.1 sh.2]
    exact bounds p
  have summed:=Finset.sum_le_sum (s:=Finset.univ) (fun p _=>gp p)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum] at summed
  change (∑ p,m p)=15 at spans
  rw [spans,angles] at summed
  have budget : (∑ p : positions D C,gain (m p))<216/100 := by
    push_cast at summed
    linarith only [summed,cap,Real.pi_gt_d20]
  have short (p : positions D C) : m p≤2 := by
    by_contra! bad
    have ge:=Finset.single_le_sum (s:=Finset.univ) (f:=fun p=>gain (m p)) (fun p _=>nn (m p)) (Finset.mem_univ p)
    have costly : gain (m p) = 2915487/1000000 := by
      unfold gain
      rw [ite_eq_right (by omega : m p ≠ 1), ite_eq_right (by omega : m p ≠ 2)]
    rw [costly] at ge
    linarith only [ge, budget]
  have EC : E.card≤2 := by
    have sub:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (f:=fun p=>gain (m p)) (fun p _ _=>nn (m p))
    have fixed (p) (hp : p∈E) : gain (m p)=967633/1000000 := by
      have h : m p=2 := (Finset.mem_filter.mp hp).2
      rw [h];norm_num [gain]
    rw [Finset.sum_congr rfl fixed,Finset.sum_const,nsmul_eq_mul] at sub
    by_contra! bad
    have v : (3:ℝ)≤E.card := by exact_mod_cast bad
    linarith
  have fan (s : Fin C.rim.size) : steps D C s+earCount D C H s=B14.OwnerFan.span D C s := by
    have add (k : Fin (steps D C s)) : m ⟨s,k⟩=1+(if m ⟨s,k⟩=2 then 1 else 0) := by
      have lo:=(DiskCovering.N24.Lower.B15.OuterPrices.short D C H hr hb ⟨s,k⟩).1
      change 1≤m ⟨s,k⟩ at lo
      have hi:=short ⟨s,k⟩
      split_ifs <;> omega
    have fanTotal:=(DiskCovering.N24.Lower.B15.OuterTotals.sequence D C H hr hb s).1
    change (∑ k : Fin (steps D C s),m ⟨s,k⟩)=B14.OwnerFan.span D C s at fanTotal
    calc
      steps D C s + earCount D C H s =
          ∑ k : Fin (steps D C s), (1 + if m ⟨s,k⟩ = 2 then 1 else 0) := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.mul_one,Finset.sum_boole,earCount,m]
        rfl
      _ = ∑ k : Fin (steps D C s), m ⟨s,k⟩ := Finset.sum_congr rfl (fun k _ => (add k).symm)
      _ = B14.OwnerFan.span D C s := fanTotal
  have ec : (∑ s,earCount D C H s)=E.card := by
    change (∑ s, earCount D C H s) = (ears D C H).card
    rw [ears, Finset.card_filter, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro s _
    exact Finset.card_filter _ _
  refine ⟨short,EC,fan,ec,?_⟩
  have all:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun s _=>fan s)
  rw [Finset.sum_add_distrib,ec,DiskCovering.N24.Lower.B15.OriginalWord.span_sum D C H hr hb] at all
  exact all

end
end DiskCovering.N24.Lower.B15.OuterSizes
