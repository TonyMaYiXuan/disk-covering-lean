module

public import DiskCovering.N29.Lower.Classification.SupportProfileData
public import DiskCovering.N29.Lower.Classification.ShellCone
meta import DiskCovering.N29.Lower.Classification.SupportProfileData
meta import DiskCovering.N29.Lower.Classification.ShellCone

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (sqNorm unitDisk_iff)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N29.Lower.Classification.ShellCone
open scoped BigOperators Classical
noncomputable section

/-- Effective support counts on the original ring. The second filter counts
owners, so a repeatedly used label pays its target footprint only once. -/
def singles {α : Type*} [Fintype α] (m : α → ℕ) := Finset.univ.filter fun o => m o=1
def repeated {α : Type*} [Fintype α] (m : α → ℕ) := Finset.univ.filter fun o => 2≤m o

theorem profile_budget {n : ℕ} {e : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover e ρ) (C : BoundaryCycle e) (root : InteriorVertex e)
    (hd : deepSites e ⊆ originalBlock root) (P : Data e (originalBlock root))
    (small : (ShellPrice.q:ℝ)*ρ ≤ 1) (T : ShellPrice.Tree) {p c k : ℚ} (hp : 0≤p)
    (check : T.profile p c k (ShellPrice.q-1) ShellPrice.q=true) :
    (1+(p:ℝ))*Real.pi ≤ ((singles (mult P)).card:ℝ)*c+((repeated (mult P)).card:ℝ)*k+
      (p:ℝ)*(unitBoundaryCells e).card*ShellPrice.angleCap := by
  let O := ↥(unitBoundaryCells e)
  let m := mult P
  let t (o : O) := scaled e o.val
  let H (o : O) := min ((m o:ℝ)*ShellPrice.h (t o)) (ShellPrice.k (t o))
  have one (o : O) : H o+(p:ℝ)*ShellPrice.beta (t o) ≤
      (if m o=1 then (c:ℝ) else 0)+(if 2≤m o then (k:ℝ) else 0)+(p:ℝ)*ShellPrice.angleCap := by
    have hr := T.profile_sound hp (t:=t o) (by push_cast; exact scaled_mem h small o) check
    by_cases z : m o=0
    · have hz : H o≤0 := by simp [H,z]
      have fee := mul_le_mul_of_nonneg_left hr.1 (by exact_mod_cast hp : 0 ≤ (p:ℝ))
      simpa [z] using add_le_add hz fee
    by_cases a : m o=1
    · have bound : H o≤ShellPrice.h (t o) := by simp [H,a]
      simpa [a] using (add_le_add bound le_rfl).trans hr.2.1
    · have hh : 2≤m o := by omega
      simp only [ite_eq_right a,ite_eq_left hh,zero_add]
      have bound : H o ≤ ShellPrice.k (t o) := min_le_right _ _
      exact (add_le_add bound le_rfl).trans hr.2.2
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun o _ => one o)
  have singleSum : (∑ o : O,if m o=1 then (c:ℝ) else 0) = ((singles m).card:ℝ)*c := by
    rw [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, singles]
  have repeatSum : (∑ o : O,if 2≤m o then (k:ℝ) else 0) = ((repeated m).card:ℝ)*k := by
    rw [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, repeated]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,singleSum,repeatSum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at bound
  rw [show Fintype.card O = (unitBoundaryCells e).card from Fintype.card_coe _] at bound
  have hull : Real.pi ≤ ∑ o,H o := joint_budget h small C root hd P
  obtain ⟨i, _⟩ := h.covering.2 (0, 0) (by simp [unitDisk_iff, sqNorm])
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt i.isLt)⟩
  have rim : Real.pi ≤ ∑ o : O,ShellPrice.beta (t o) := circle_budget h small
  have weightedRim := mul_le_mul_of_nonneg_left rim (by exact_mod_cast hp : 0 ≤ (p:ℝ))
  calc
    _ = Real.pi + (p:ℝ)*Real.pi := by ring
    _ ≤ _ := add_le_add hull weightedRim
    _ ≤ _ := by simpa only [m, mul_assoc] using bound

private theorem truncated_count {n : ℕ} {e : Fin n → Point} {Q : Finset (Fin n)} (P : Data e Q) :
    (singles (mult P)).card+2*(repeated (mult P)).card ≤ P.size := by
  let O := ↥(unitBoundaryCells e)
  let m := mult P
  have hm : (∑ o : O, m o) = P.size := by exact_mod_cast mult_sum P
  have each (o : O) :
      (if m o=1 then 1 else 0) + (if 2≤m o then 2 else 0) ≤ m o := by
    split_ifs <;> omega
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun o _ => each o)
  have h1 : (∑ o : O,if m o=1 then 1 else 0)=(singles m).card := by
    rw [←Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one, singles]
  have h2 : (∑ o : O,if 2≤m o then 2 else 0)=2*(repeated m).card := by
    rw [←Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm, repeated]
  rw [Finset.sum_add_distrib, h1, h2, hm] at H
  exact H

private theorem rational_profile_bound (s j B : ℕ) (p c k : ℚ)
    (h : (1+(p:ℝ))*(31415/10000) ≤ (s:ℝ)*c+(j:ℝ)*k+(p:ℝ)*B*ShellPrice.angleCap) :
    (1+p)*(31415/10000) ≤ (s:ℚ)*c+(j:ℚ)*k+p*B*ShellPrice.angleCap := by
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h

/-- All four lower-bound profiles hold for the same normalized sample.
Equality of the truncated count with the number of edges forbids triples. -/
theorem support_profile {n : ℕ} {e : Fin n → Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (C : BoundaryCycle e) (root : InteriorVertex e) (hd : deepSites e ⊆ originalBlock root)
    (P : Data e (originalBlock root)) (small : (ShellPrice.q:ℝ)*ρ ≤ 1) :
    let B := (unitBoundaryCells e).card
    let s := (singles (mult P)).card
    let j := (repeated (mult P)).card
    (B=15 → P.size=10 → s+2*j=10 ∧ j≤1) ∧
    (B=16 → P.size=9 → s=9 ∧ j=0) ∧
    (B=17 → P.size=9 → s+2*j=9 ∧ j≤1) ∧
    (B=18 → P.size=9 → s+2*j=9 ∧ j≤2) := by
  let S := (singles (mult P)).card
  let J := (repeated (mult P)).card
  have hcnt : S+2*J ≤ P.size := truncated_count P
  have hzero : J=0 → S=P.size := by
    intro hJ
    have hem : repeated (mult P)=∅ := Finset.card_eq_zero.mp hJ
    have cap (o : ↥(unitBoundaryCells e)) : mult P o≤1 := by
      by_contra! bad
      have hmem : o∈repeated (mult P) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      simp [hem] at hmem
    have eq (o : ↥(unitBoundaryCells e)) : (mult P o:ℝ)=(if mult P o=1 then 1 else 0) := by
      by_cases hy : mult P o=1
      · simp [hy]
      · have hz : mult P o=0 := by have := cap o; omega
        simp [hz]
    have H := mult_sum P
    simp_rw [eq] at H
    rw [←Finset.sum_filter] at H
    exact_mod_cast (show (S:ℝ)=(P.size:ℝ) by simpa [S,singles] using H)
  have p15 := profile_budget h C root hd P small ShellPrice.profile15 (by norm_num) ShellPrice.profile15_check
  have p16 := profile_budget h C root hd P small ShellPrice.profile16 (by norm_num) ShellPrice.profile16_check
  have p17 := profile_budget h C root hd P small ShellPrice.profile17 (by norm_num) ShellPrice.profile17_check
  have p18 := profile_budget h C root hd P small ShellPrice.profile18 (by norm_num) ShellPrice.profile18_check
  dsimp only
  change (_ → _ → S+2*J=10 ∧ J≤1) ∧ (_ → _ → S=9 ∧ J=0) ∧
    (_ → _ → S+2*J=9 ∧ J≤1) ∧ (_ → _ → S+2*J=9 ∧ J≤2)
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro owners size
    rw [size] at hcnt
    by_cases hj : J=0
    · have hS := (hzero hj).trans size
      omega
    have hj' : 0 < J := Nat.pos_of_ne_zero hj
    let s : Fin 11 := ⟨S, by omega⟩
    let j : Fin 6 := ⟨J, by omega⟩
  · have numeric : ∀ (s : Fin 11) (j : Fin 6), s.val+2*j.val≤10 → 0<j.val →
        (1+96/100:ℚ)*(31415/10000) ≤ s.val*(3202/10000)+j.val*(5056/10000)+
          (96/100)*15*ShellPrice.angleCap → s.val+2*j.val=10 ∧ j.val≤1 := by native_decide
    rw [owners] at p15
    have bound : (1+96/100:ℝ)*(31415/10000) ≤ (S:ℝ)*(3202/10000)+(J:ℝ)*(5056/10000)+
        (96/100)*15*(ShellPrice.angleCap:ℝ) := by
      change _ ≤ (S:ℝ)*_+(J:ℝ)*_+_ at p15
      norm_num at p15 ⊢
      linarith only [p15,Real.pi_gt_d4]
    exact numeric s j hcnt hj' (rational_profile_bound S J 15 (96/100) _ _ (by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using bound))
  · have numeric : ∀ (s : Fin 11) (j : Fin 6), s.val+2*j.val≤9 → 0<j.val →
        (1+62/100:ℚ)*(31415/10000) ≤ s.val*(3323/10000)+j.val*(5222/10000)+
          (62/100)*16*ShellPrice.angleCap → s.val=9 ∧ j.val=0 := by native_decide
    rw [owners] at p16
    have bound : (1+62/100:ℝ)*(31415/10000) ≤ (S:ℝ)*(3323/10000)+(J:ℝ)*(5222/10000)+
        (62/100)*16*(ShellPrice.angleCap:ℝ) := by
      change _ ≤ (S:ℝ)*_+(J:ℝ)*_+_ at p16
      norm_num at p16 ⊢
      linarith only [p16,Real.pi_gt_d4]
    exact numeric s j hcnt hj' (rational_profile_bound S J 16 (62/100) _ _ (by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using bound))
  · have numeric : ∀ (s : Fin 11) (j : Fin 6), s.val+2*j.val≤9 → 0<j.val →
        (1+42/100:ℚ)*(31415/10000) ≤ s.val*(3462/10000)+j.val*(5391/10000)+
          (42/100)*17*ShellPrice.angleCap → s.val+2*j.val=9 ∧ j.val≤1 := by native_decide
    rw [owners] at p17
    have bound : (1+42/100:ℝ)*(31415/10000) ≤ (S:ℝ)*(3462/10000)+(J:ℝ)*(5391/10000)+
        (42/100)*17*(ShellPrice.angleCap:ℝ) := by
      change _ ≤ (S:ℝ)*_+(J:ℝ)*_+_ at p17
      norm_num at p17 ⊢
      linarith only [p17,Real.pi_gt_d4]
    exact numeric s j hcnt hj' (rational_profile_bound S J 17 (42/100) _ _ (by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using bound))
  · have numeric : ∀ (s : Fin 11) (j : Fin 6), s.val+2*j.val≤9 → 0<j.val →
        (1+24/100:ℚ)*(31415/10000) ≤ s.val*(3666/10000)+j.val*(5618/10000)+
          (24/100)*18*ShellPrice.angleCap → s.val+2*j.val=9 ∧ j.val≤2 := by native_decide
    rw [owners] at p18
    have bound : (1+24/100:ℝ)*(31415/10000) ≤ (S:ℝ)*(3666/10000)+(J:ℝ)*(5618/10000)+
        (24/100)*18*(ShellPrice.angleCap:ℝ) := by
      change _ ≤ (S:ℝ)*_+(J:ℝ)*_+_ at p18
      norm_num at p18 ⊢
      linarith only [p18,Real.pi_gt_d4]
    exact numeric s j hcnt hj' (rational_profile_bound S J 18 (24/100) _ _ (by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using bound))

end
end DiskCovering.N29.Lower.Classification
