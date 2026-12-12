module

public import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid
meta import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix
open scoped BigOperators
def height : Fin 15→Fin 8 := ![7,7,6,5,4,3,2,1,0,1,2,3,4,5,6]
noncomputable section
def charge (m : ℝ) (v : Fin 15→ℝ) (k : Fin 15) :=
  if k=0 then m-v k-v (k+1) else if k.val≤7 then v k-v (k+1) else v (k+1)-v k

private theorem heights : ∀ k : Fin 15,k≠0 → ∃ s : Fin 7,
    if k.val≤7 then (height k).val=s.val+1 ∧ (height (k+1)).val=s.val
    else (height (k+1)).val=s.val+1 ∧ (height k).val=s.val := by native_decide

private theorem cancel (m : ℝ) (v : Fin 15→ℝ) : (∑ k,charge m v k)=m-2*v 8 := by
  norm_num [Fin.sum_univ_succ,charge]; ring

/-- The forward seven ordinary edges run from slot 1 to 8. The other seven
are traversed backwards from slot 0 to 8. Their actual endpoint bins are
exactly those of the sole diagonal, and their far endpoint has level zero. -/
theorem path_of {B : Type} (level : ℕ→B→ℚ) (statePrice : ℚ) (threshold : Bool→B→B→ℚ)
    (floors : ∀ b,level 0 b=0) (delta : ∀ (k:Fin 7) i j,level (k.val+1) i-level k.val j≤threshold false i j ∧
      level (k.val+1) j-level k.val i≤threshold false i j)
    (jump : ∀ i j,threshold true i j=statePrice-level 7 i-level 7 j) (bins : Fin 15→B) :
    (statePrice:ℝ)≤∑ k:Fin 15,(threshold (decide (k=0)) (bins k) (bins (k+1)):ℝ) := by
  let v:=fun k:Fin 15=>(level (height k).val (bins k):ℝ)
  have zero : v 8=0 := by change (level 0 (bins 8):ℝ)=0;rw [floors];norm_num
  have one (k:Fin 15) : charge (statePrice:ℝ) v k≤(threshold (decide (k=0)) (bins k) (bins (k+1)):ℝ) := by
    by_cases start : k=0
    · subst k
      change (if (0 : Fin 15) = 0 then (statePrice : ℝ) - v 0 - v (0+1) else _) ≤
        (threshold true (bins 0) (bins 1) : ℝ)
      rw [ite_eq_left rfl, jump]
      change (statePrice : ℝ) - (level 7 (bins 0) : ℝ) - (level 7 (bins 1) : ℝ) ≤
        ((statePrice - level 7 (bins 0) - level 7 (bins 1) : ℚ) : ℝ)
      push_cast
      exact le_rfl
    obtain ⟨s,h⟩:=heights k start
    have a:=delta s (bins k) (bins (k+1))
    by_cases down : k.val≤7
    · rw [ite_eq_left down] at h
      simp only [charge,ite_eq_right start,ite_eq_left down,v,h.1,h.2,show decide (k=0)=false by simp [start]]
      exact_mod_cast a.1
    · rw [ite_eq_right down] at h
      simp only [charge,ite_eq_right start,ite_eq_right down,v,h.1,h.2,show decide (k=0)=false by simp [start]]
      exact_mod_cast a.2
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>one k)
  simpa only [cancel,zero,mul_zero,sub_zero] using all

theorem path (bins : Fin 15→Bin) :
    (statePrice:ℝ)≤∑ k:Fin 15,(threshold (decide (k=0)) (bins k) (bins (k+1)):ℝ) :=
  path_of level statePrice threshold floors delta (fun _ _=>rfl) bins

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix
