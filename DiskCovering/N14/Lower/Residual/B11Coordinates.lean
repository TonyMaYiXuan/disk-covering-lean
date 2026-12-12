module

public import DiskCovering.N14.Lower.Residual.PhaseBudget
public import DiskCovering.N14.Lower.Residual.AffineTaylorCertificate
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

namespace DiskCovering.N14.Lower.Residual.B11Coordinates
open scoped BigOperators

def cap : ℚ := 2691/25000
def deficit : ℚ := 4601/25000
def coordinateCap : ℚ := 2691/4601

def constantRow (j : Fin 11) : ℚ := if j.val=0 then 1 else 0

def alphaRow (i j : Fin 11) : ℚ :=
  if i.val=10 then (if j.val=0 then 1 else -1)
  else if j.val=i.val+1 then 1 else 0

def slackRow {c : ℕ} (mask : Fin c → Finset (Fin 11)) (bound : Fin c → ℚ)
    (l : Fin (23+c)) (j : Fin 11) : ℚ :=
  if h0 : l.val=0 then constantRow j
  else if h1 : l.val<12 then alphaRow ⟨l.val-1,by omega⟩ j
  else if h2 : l.val<23 then coordinateCap*constantRow j-alphaRow ⟨l.val-12,by omega⟩ j
  else (∑ i ∈ mask ⟨l.val-23,by omega⟩, alphaRow i j)-
    bound ⟨l.val-23,by omega⟩*constantRow j

noncomputable section

def alpha (g : Fin 11 → ℝ) (i : Fin 11) : ℝ :=
  DiskCovering.Energy.Analytic.GapSimplex.coordinate (cap : ℝ) (deficit : ℝ) g i

def homogenize (a : Fin 11 → ℝ) : Fin 11 → ℝ :=
  Fin.cons 1 (fun i : Fin 10 => a i.castSucc)

theorem alpha_domain (g : Fin 11 → ℝ)
    (hg0 : ∀ i, 0 ≤ g i) (hgcap : ∀ i, g i ≤ (cap : ℝ))
    (hsum : ∑ i, g i=1) :
    (∀ i, 0 ≤ alpha g i) ∧ (∀ i, alpha g i ≤ (coordinateCap : ℝ)) ∧
      ∑ i, alpha g i=1 := by
  refine ⟨?_,?_,?_⟩
  · exact DiskCovering.Energy.Analytic.GapSimplex.coordinate_nonneg _ _ g (by norm_num [deficit]) hgcap
  · intro i
    have h := DiskCovering.Energy.Analytic.GapSimplex.coordinate_cap (cap : ℝ) (deficit : ℝ) g
      (by norm_num [deficit]) hg0 i
    norm_num [alpha,cap,deficit,coordinateCap] at h ⊢
    exact h
  · exact DiskCovering.Energy.Analytic.GapSimplex.coordinate_sum (cap : ℝ) 1 (deficit : ℝ) g
      (by norm_num [deficit]) (by norm_num [cap,deficit]) hsum

theorem reconstruct (g : Fin 11 → ℝ) (i : Fin 11) :
    g i=(cap : ℝ)-(deficit : ℝ)*alpha g i :=
  DiskCovering.Energy.Analytic.GapSimplex.gap_reconstruct _ _ g (by norm_num [deficit]) i

theorem constant_linear (a : Fin 11 → ℝ) :
    DiskCovering.N14.Lower.Residual.PhaseBudget.linear constantRow (homogenize a)=1 := by
  have hhead : constantRow 0=1 := by decide +kernel
  have htail (i : Fin 10) : constantRow i.succ=0 := by simp [constantRow]
  rw [DiskCovering.N14.Lower.Residual.PhaseBudget.linear,Fin.sum_univ_succ]
  simp only [hhead,htail,Rat.cast_one,Rat.cast_zero,zero_mul,
    Finset.sum_const_zero,add_zero,one_mul]
  rfl

/-- The eliminated last coordinate is recovered using the exact sum-one
equation. This finite identity is independent of any strict inequalities. -/
theorem alpha_linear (a : Fin 11 → ℝ) (hsum : ∑ i, a i=1) (i : Fin 11) :
    DiskCovering.N14.Lower.Residual.PhaseBudget.linear (alphaRow i) (homogenize a)=a i := by
  rw [DiskCovering.N14.Lower.Residual.PhaseBudget.linear,Fin.sum_univ_succ]
  by_cases hi : i.val=10
  · have he : i=(10 : Fin 11) := Fin.ext hi
    have hhead : alphaRow i 0=1 := by simp [alphaRow,hi]
    have htail (j : Fin 10) : alphaRow i j.succ = -1 := by simp [alphaRow,hi]
    simp only [hhead,htail,homogenize,Fin.cons_zero,Fin.cons_succ,
      Rat.cast_one,Rat.cast_neg,mul_one,neg_one_mul,Finset.sum_neg_distrib]
    have hs := hsum
    rw [Fin.sum_univ_castSucc] at hs
    change (∑ j : Fin 10, a j.castSucc)+a (10 : Fin 11)=1 at hs
    rw [he]
    linarith
  · let k : Fin 10 := ⟨i.val,by have := i.isLt; omega⟩
    have he : k.castSucc=i := Fin.ext rfl
    have hhead : alphaRow i 0=0 := by simp [alphaRow,hi]
    have htail (j : Fin 10) : (alphaRow i j.succ : ℝ)=if j=k then 1 else 0 := by
      by_cases hj : j=k
      · subst j
        simp [alphaRow,hi,k]
      · have hval : j.val≠i.val := fun hv => hj (Fin.ext hv)
        simp only [alphaRow,ite_eq_right hi,Fin.val_succ,Nat.add_right_cancel_iff,
          ite_eq_right hval,Rat.cast_zero,ite_eq_right hj]
    simp only [hhead,htail,homogenize,Fin.cons_zero,Fin.cons_succ,Rat.cast_zero,
      zero_mul,zero_add,ite_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact congrArg a he

theorem linear_sub (a b : Fin 11 → ℚ) (x : Fin 11 → ℝ) :
    DiskCovering.N14.Lower.Residual.PhaseBudget.linear (fun i => a i-b i) x =
      DiskCovering.N14.Lower.Residual.PhaseBudget.linear a x-DiskCovering.N14.Lower.Residual.PhaseBudget.linear b x := by
  simp [DiskCovering.N14.Lower.Residual.PhaseBudget.linear,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem linear_scale (q : ℚ) (a : Fin 11 → ℚ) (x : Fin 11 → ℝ) :
    DiskCovering.N14.Lower.Residual.PhaseBudget.linear (fun i => q*a i) x = (q : ℝ)*DiskCovering.N14.Lower.Residual.PhaseBudget.linear a x := by
  simp only [DiskCovering.N14.Lower.Residual.PhaseBudget.linear,Rat.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem linear_finite_sum (S : Finset (Fin 11)) (a : Fin 11 → Fin 11 → ℚ)
    (x : Fin 11 → ℝ) :
    DiskCovering.N14.Lower.Residual.PhaseBudget.linear (fun j => ∑ i ∈ S, a i j) x =
      ∑ i ∈ S, DiskCovering.N14.Lower.Residual.PhaseBudget.linear (a i) x := by
  simp only [DiskCovering.N14.Lower.Residual.PhaseBudget.linear,Rat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem slacks_nonneg {c : ℕ} (mask : Fin c → Finset (Fin 11)) (bound : Fin c → ℚ)
    (a : Fin 11 → ℝ) (ha0 : ∀ i, 0 ≤ a i)
    (hcap : ∀ i, a i ≤ (coordinateCap : ℝ)) (hsum : ∑ i, a i=1)
    (hcut : ∀ k, (bound k : ℝ) ≤ ∑ i ∈ mask k, a i) :
    ∀ l, 0 ≤ DiskCovering.N14.Lower.Residual.PhaseBudget.linear (slackRow mask bound l) (homogenize a) := by
  intro l
  unfold slackRow
  split_ifs with h0 h1 h2
  · rw [constant_linear]
    norm_num
  · rw [alpha_linear a hsum]
    exact ha0 _
  · rw [linear_sub,linear_scale,constant_linear,alpha_linear a hsum,mul_one]
    exact sub_nonneg.mpr (hcap _)
  · rw [linear_sub,linear_finite_sum,linear_scale,constant_linear,mul_one]
    simp_rw [alpha_linear a hsum]
    exact sub_nonneg.mpr (hcut _)

theorem cut_from_gap_budget (g : Fin 11 → ℝ) (S : Finset (Fin 11)) (bound : ℚ)
    (hbudget : (∑ i ∈ S, g i) ≤
      (S.card : ℝ)*(cap : ℝ)-(deficit : ℝ)*(bound : ℝ)) :
    (bound : ℝ) ≤ ∑ i ∈ S, alpha g i := by
  have hsum : (∑ i ∈ S, g i) =
      (S.card : ℝ)*(cap : ℝ)-(deficit : ℝ)*(∑ i ∈ S, alpha g i) := by
    simp_rw [reconstruct g,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp
  rw [hsum] at hbudget
  norm_num [deficit] at hbudget
  linarith

theorem prefix_reconstruct (g : Fin 11 → ℝ) (j : Fin 10) :
    (∑ i : Fin 11, if i.val < j.val+1 then g i else 0) =
      ((j.val+1 : ℕ) : ℝ)*(cap : ℝ)-
        (deficit : ℝ)*(∑ i : Fin 10, if i.val ≤ j.val then alpha g i.castSucc else 0) := by
  have hcount : ∀ j : Fin 10,
      (∑ i : Fin 11, if i.val < j.val+1 then (1 : ℚ) else 0) = (j.val+1 : ℕ) := by
    decide +kernel
  have hprefix : (∑ i : Fin 11, if i.val < j.val+1 then alpha g i else 0) =
      ∑ i : Fin 10, if i.val ≤ j.val then alpha g i.castSucc else 0 := by
    fin_cases j <;> norm_num [Fin.sum_univ_succ]
  have hsplit : (∑ i : Fin 11, if i.val < j.val+1 then g i else 0) =
      (cap : ℝ)*(∑ i : Fin 11, if i.val < j.val+1 then (1 : ℝ) else 0)-
      (deficit : ℝ)*(∑ i : Fin 11, if i.val < j.val+1 then alpha g i else 0) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · simpa only [mul_one] using reconstruct g i
    · simp
  rw [hsplit,hprefix]
  have hc : (∑ i : Fin 11, if i.val < j.val+1 then (1 : ℝ) else 0)=
      ((j.val+1 : ℕ) : ℝ) := by exact_mod_cast hcount j
  rw [hc]
  ring

theorem affine_angle {m s : ℕ} (c : DiskCovering.N14.Lower.Residual.AffineTaylor.Certificate 11 10 m s)
    (hzero : ∀ j, c.base j+c.direction 0 j=((j.val+1 : ℕ) : ℚ)*cap)
    (htail : ∀ i j : Fin 10, c.direction i.succ j=
      if i.val ≤ j.val then -deficit else 0)
    (a : Fin 11 → ℝ) (j : Fin 10) :
    DiskCovering.N14.Lower.Residual.AffineTaylor.angle c (homogenize a) j =
      2*Real.pi*(((j.val+1 : ℕ) : ℝ)*(cap : ℝ)-
        (deficit : ℝ)*(∑ i : Fin 10, if i.val ≤ j.val then a i.castSucc else 0)) := by
  have hz : (c.base j : ℝ)+(c.direction 0 j : ℝ) =
      ((j.val+1 : ℕ) : ℝ)*(cap : ℝ) := by exact_mod_cast hzero j
  have ht (i : Fin 10) : (c.direction i.succ j : ℝ)=
      if i.val ≤ j.val then -(deficit : ℝ) else 0 := by
    rw [htail]
    split_ifs <;> simp only [Rat.cast_neg,Rat.cast_zero]
  have hs : (∑ i : Fin 10, (c.direction i.succ j : ℝ)*a i.castSucc) =
      -(deficit : ℝ)*(∑ i : Fin 10, if i.val ≤ j.val then a i.castSucc else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ht]
    split_ifs <;> ring
  dsimp only [DiskCovering.N14.Lower.Residual.AffineTaylor.angle]
  rw [Fin.sum_univ_succ]
  simp only [homogenize,Fin.cons_zero,Fin.cons_succ,mul_one]
  rw [hs]
  congr 1
  linarith

end
end DiskCovering.N14.Lower.Residual.B11Coordinates
