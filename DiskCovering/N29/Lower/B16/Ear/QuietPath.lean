module

public import DiskCovering.N29.Lower.B16.Ear.QuietGrid
public import DiskCovering.N29.Lower.B16.Ear.QuietSigned
public import DiskCovering.N29.Lower.B16.SingleEarMatrixPath
meta import DiskCovering.N29.Lower.B16.Ear.QuietGrid
meta import DiskCovering.N29.Lower.B16.Ear.QuietSigned

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (η)
open Exact.Interval Geometry.Circle.HarmonicCapTree
open scoped BigOperators Classical
noncomputable section
theorem consume {v w t:ℝ} {i j:Bin} {jump:Bool} {Goal:Prop}
    (accept : ∀ {V W T:Bounds},Contains V v → Contains W w → Contains T t → test jump i j V W T=true → Goal)
    (k:ℕ) {V W T:Bounds} (sv:Contains V v) (sw:Contains W w) (st:Contains T t) (ok:run jump i j V W T k=true) : Goal := by
  induction k generalizing V W T with
  | zero=>exact accept sv sw st ok
  | succ k ih=>
    rw [run,Bool.or_eq_true_iff] at ok;rcases ok with leaf|both
    · exact accept sv sw st leaf
    split at both
    · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
      exact (midpoint_cases st).elim (fun h=>ih sv sw h l) (fun h=>ih sv sw h r)
    · split at both
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
        exact (midpoint_cases sv).elim (fun h=>ih h sw st l) (fun h=>ih h sw st r)
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
        exact (midpoint_cases sw).elim (fun h=>ih sv h st l) (fun h=>ih sv h st r)

theorem path {v : Fin 15→ℝ} {state : Fin 15→Bin} {fee : Fin 15→ℝ}
    (diag : (minimum:ℝ)-line 7 (state 0) (v 0)-line 7 (state 1) (v 1)≤fee 0)
    (edges : ∀ k:Fin 15,k≠0 → ∀ s:Fin 7,
      line (s.val+1) (state k) (v k)-line s.val (state (k+1)) (v (k+1))≤fee k ∧
      line (s.val+1) (state (k+1)) (v (k+1))-line s.val (state k) (v k)≤fee k) : (minimum:ℝ)≤∑ k,fee k := by
  let cash:=fun k:Fin 15=>line (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.height k).val (state k) (v k)
  have root : cash 8=0:=zero _ _
  have circle : ∑ k,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.charge (minimum:ℝ) cash k=(minimum:ℝ)-2*cash 8:=by
    norm_num [Fin.sum_univ_succ,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.charge]; ring
  have levels : ∀ k:Fin 15,k≠0 → ∃ s:Fin 7,if k.val≤7 then
      (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.height k).val=s.val+1 ∧ (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.height (k+1)).val=s.val
    else (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.height (k+1)).val=s.val+1 ∧ (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.height k).val=s.val:=by native_decide
  have each (k : Fin 15) : DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.charge (minimum:ℝ) cash k≤fee k:=by
    by_cases z:k=0
    · subst k;exact diag
    obtain ⟨s,g⟩:=levels k z
    by_cases low:k.val≤7
    · rw [ite_eq_left low] at g;simp only [DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.charge,ite_eq_right z,ite_eq_left low,cash,g.1,g.2];exact (edges k z s).1
    · rw [ite_eq_right low] at g;simp only [DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.charge,ite_eq_right z,ite_eq_right low,cash,g.1,g.2];exact (edges k z s).2
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>each k)
  simpa only [circle,root,mul_zero,sub_zero] using all

theorem actual_eq (l r : Bool) (v w δ D χ ψ : ℝ) :
    actual l r v w δ D ((χ-ψ)/2)=lower (v*w*Real.sin δ/2) D δ χ ψ h η totalRate (bval l) (bval r)+
      ((rebate*(bval l+bval r)/2:ℚ):ℝ) := by
  cases l <;> cases r <;> norm_num [actual,lower,rate,bval,h,η,totalRate] <;> ring
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
