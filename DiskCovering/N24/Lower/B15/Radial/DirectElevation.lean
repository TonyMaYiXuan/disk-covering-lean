module

public import DiskCovering.N24.Lower.B15.Radial.DirectCheck
public import Mathlib.Algebra.BigOperators.Fin
meta import DiskCovering.N24.Lower.B15.Radial.DirectCheck

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.DirectPrice
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.Radial.SevenResponseData DiskCovering.N24.Lower.B15.Radial.SevenHessian Energy.Simplex.QuinticSimplex
open scoped BigOperators
noncomputable section

section
variable {P : Type*} [Fintype P]

def expect {d : ℕ} (x : P → ℝ) (F : (Fin d → P) → ℝ) : ℝ :=
  ∑ v,(∏ j,x (v j))*F v

theorem expect_split {d : ℕ} (x : P → ℝ) (j : Fin (d+1)) (F : (Fin (d+1) → P) → ℝ) :
    expect x F=∑ i,x i*expect x (fun q : Fin d → P => F (j.insertNth i q)) := by
  unfold expect
  rw [← (Fin.insertNthEquiv (fun _ : Fin (d+1) => P) j).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change (∏ k, x (j.insertNth (α := fun _ => P) i v k)) * _ = _
  rw [Fin.prod_univ_succAbove _ j,Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove, Fin.insertNthEquiv_apply, mul_assoc]

theorem expect_zero (x : P → ℝ) (f : (Fin 0 → P) → ℝ) :
    expect x f=f (fun i => i.elim0) := by
  unfold expect
  simp
  exact congrArg f (Subsingleton.elim _ _)

theorem expect_const {d : ℕ} (x : P → ℝ) (hs : ∑ i,x i=1) (z : ℝ) :
    expect x (fun _ : Fin d → P => z)=z := by
  induction d with
  | zero => exact expect_zero _ _
  | succ d ih =>
    rw [expect_split x 0]; simp only [ih,←Finset.sum_mul,hs,one_mul]

theorem expect_joint {d : ℕ} (x : P → ℝ) (hx : ∀i,0≤x i)
    {f h : (Fin d → P) → ℝ} (hh : ∀ v,f v≤h v) : expect x f≤expect x h :=
  Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hh v) (Finset.prod_nonneg (fun _ _ => hx _)))

theorem expect_add {d : ℕ} (x : P → ℝ) (f h : (Fin d → P) → ℝ) :
    expect x (fun v => f v+h v)=expect x f+expect x h := by simp [expect,mul_add,Finset.sum_add_distrib]
theorem expect_scale {d : ℕ} (x : P → ℝ) (z : ℝ) (f : (Fin d → P) → ℝ) :
    expect x (fun v => z*f v)=z*expect x f := by
  simp only [expect,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _; ring
theorem expect_sum {d : ℕ} {J : Type*} [Fintype J] (x : P → ℝ) (f : J → (Fin d → P) → ℝ) :
    expect x (fun v => ∑ j,f j v)=∑ j,expect x (f j) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_five (x : P → ℝ) (f : (Fin 5 → P) → ℝ) :
    expect x f=average5 x (fun i j k l m => f ![i,j,k,l,m]) := by
  conv_lhs => rw [expect_split x (0:Fin 5)]
  simp_rw [expect_split x (0:Fin 4),expect_split x (0:Fin 3),
    expect_split x (0:Fin 2),expect_split x (0:Fin 1),expect_zero]
  unfold average5
  simp only [Finset.mul_sum,mul_assoc]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro m _
  congr 6
  funext z
  fin_cases z <;> rfl

theorem drop_expect {d : ℕ} (x : P → ℝ) (hs : ∑ i,x i=1) (j : Fin (d+1)) (f : (Fin d → P) → ℝ) :
    expect x (fun v : Fin (d+1) → P => f (j.removeNth v))=expect x f := by
  rw [expect_split x j]
  simp only [Fin.removeNth_insertNth,←Finset.sum_mul,hs,one_mul]

end

private def tally6 (F : Fin 6 → Bool) := ((List.ofFn F).filter id).length
private theorem deletion (m : Pair) (b : Fin 6 → Bool) :
    ∑ j : Fin 6,pick m false (tally (j.removeNth b)) =
    (tally6 b:Int)*pick m false (tally6 b-1)+(6-(tally6 b:Int))*pick m false (tally6 b) := by
  have h : ∀ (m : Pair) (b : Fin 6 → Bool), ∑ j : Fin 6,pick m false (tally (j.removeNth b)) =
    (tally6 b:Int)*pick m false (tally6 b-1)+(6-(tally6 b:Int))*pick m false (tally6 b) := by native_decide
  exact h m b

theorem top_eq (v : Six) (m : Pair) :
    (top v m:ℝ)/(sixScale:ℝ)=
      (1/6)*∑ j : Fin 6,(angleInt m false (j.removeNth v):ℝ)/10^12 +1/200000 := by
  let b := fun i => inside m (v i)
  have h6 : count v m=tally6 b := by
    simp only [b,count,tally6,List.ofFn_eq_map,List.filter_map,List.length_map]; rfl
  have at5 (j : Fin 6) : angleInt m false (j.removeNth v)=pick m false (tally (j.removeNth b)) := by
    rw [pick_eq]; rfl
  have h := deletion m b
  simp_rw [at5]
  unfold top
  rw [h6]
  dsimp only
  rw [←h]
  push_cast
  rw [←Finset.sum_div]
  norm_num [sixScale]
  ring

def cosPhase (x : Port → ℝ) (m : Pair) := Real.cos (center m false+∑ i,x i*shift m i)

/-- Elevating the quintic envelope preserves its whole-simplex average:
deleting any of six independent draws leaves five draws with the same law. -/
theorem top_majorizes (x : Port → ℝ) (hx : ∀ i,0≤x i) (hs : ∑ i,x i=1) (m : Pair) :
    cosPhase x m ≤ expect x (fun v => (top v m:ℝ)/(sixScale:ℝ)) := by
  simp_rw [top_eq]
  rw [expect_add,expect_const _ hs,expect_scale,expect_sum]
  have h (j : Fin 6) : expect x (fun v : Six => (angleInt m false (j.removeNth v):ℝ)/10^12)=
      expect x (fun b : Index => (angleInt m false b:ℝ)/10^12) :=
    drop_expect (d := 5) x hs j (fun b : Index => (angleInt m false b : ℝ) / 10^12)
  simp_rw [h]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [expect_five]
  simp only [Nat.cast_ofNat]
  have q := (abs_le.mp (mode_error x hx hs m false)).2
  dsimp only [cosPhase, tuple] at ⊢ q
  linarith only [q]

end
end DiskCovering.N24.Lower.B15.Radial.DirectPrice
