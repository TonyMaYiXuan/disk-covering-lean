module

public import DiskCovering.N27.Lower.B17.Area17.Ports
public import DiskCovering.N27.Lower.Classification.PhysicalFaces

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open PhaseClosure Classification.SupportWordEncoding UnitDiskVoronoi
open scoped BigOperators

theorem sum_range (n : Nat) (f : Nat → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem rim_sum (n : Nat) (z : Port → Point) :
    area (rim n) z = ∑ i : Fin n, cross (z (.shell i.val)) (z (.shell ((i.val+1)%n))) := by
  simp only [area,rim,List.map_map,Function.comp_def]
  rw [sum_range]
  let f : Nat → ℝ := fun i => cross (z (.shell i)) (z (.shell ((i+1)%n)))
  exact (Fin.sum_univ_eq_sum_range f n).symm

theorem switch_sum (z : Port → Point) :
    area switches z = 2*area17 (fun i => z (.anchor i)) := by
  unfold area switches area17
  simp only [List.map_map,Function.comp_def]
  have he : (List.finRange 17).map (fun i => cross (z (.anchor i)) (z (.anchor (successor i)))) =
      List.ofFn (fun i => cross (z (.anchor i)) (z (.anchor (successor i)))) := by
    rw [List.finRange, List.map_ofFn]; rfl
  rw [he,List.sum_ofFn]
  ring

theorem shell_reframe {k : Nat} (lo : 3≤k) (hi : k≤12) (shift : Fin k) (rev r : Bool)
    (v : Fin k → Point) :
    (∑ i : Fin k, cross (mirror r (v (shellVertex shift rev i)))
      (mirror r (v (shellVertex shift rev (finRotate k i))))) =
    if rev=r then ∑ i : Fin k, cross (v i) (v (finRotate k i))
    else -(∑ i : Fin k, cross (v i) (v (finRotate k i))) := by
  let edge := shellEdge shift rev
  let f := fun i : Fin k => cross (v i) (v (finRotate k i))
  have injective : Function.Injective edge := shellEdge_injective hi shift rev
  have perm : (∑ i, f (edge i)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.ofBijective edge ⟨injective,Finite.surjective_of_injective injective⟩) f
  have reindex (i : Fin k) :
     cross (mirror r (v (shellVertex shift rev i)))
       (mirror r (v (shellVertex shift rev (finRotate k i)))) =
     if rev=r then f (edge i) else -f (edge i) := by
    have h := (of_decide_eq_true shellFrame_checked) (⟨k,by omega⟩ : Fin 13)
      lo shift i rev
    dsimp only [f,edge]
    cases hv : rev <;> cases hr : r
    all_goals simp only [hv,Bool.false_eq_true,ite_true,ite_false] at h
    all_goals rw [h.1,h.2]
    all_goals simp [mirror,cross]
    all_goals ring
  simp only [reindex]
  by_cases h : rev=r
  · simp only [h,ite_true]
    exact perm
  · simp only [h,ite_false,Finset.sum_neg_distrib]
    exact congrArg Neg.neg perm

theorem actual_shell_budget {R : ℝ} (C : ActualCompetitor R)
    (D : CentralPatchBoundary.Data C.centers C.block) (hB : C.owners.card=17)
    (shift : Fin D.size) (rev r : Bool) :
    (∑ i : Fin D.size, cross (mirror r (C.centers (D.vertex (shellVertex shift rev i))))
      (mirror r (C.centers (D.vertex (shellVertex shift rev (finRotate D.size i)))))) ≤
      2*((18-D.size : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*C.coveringRadius^2 := by
  rw [shell_reframe D.size_ge_three (ShellChordFilling.shell_size_le_twelve C D)
    shift rev r (fun i => C.centers (D.vertex i))]
  have hbudget := C.actual_budget
  have hblock := Finset.card_le_card C.block_subset_nonowners
  have hf := Area14.shell_face_count C D
  have hc : (CentralPatchBoundary.faces C.centers C.block).card ≤ 18-D.size := by omega
  have cap : 0≤Area14.faceCap*C.coveringRadius^2 := by
    apply mul_nonneg (by norm_num [Area14.faceCap]) (sq_nonneg _)
  have hcR : ((CentralPatchBoundary.faces C.centers C.block).card : ℝ) ≤
      ((18-D.size : Nat) : ℝ) := by exact_mod_cast hc
  have up := (Area14.shell_area_le C D).trans (mul_le_mul_of_nonneg_right hcR cap)
  have pos := Area14.shell_area_nonneg C D
  have he : (∑ i : Fin D.size, Area14.edgeArea C (D.vertex i,D.vertex (finRotate D.size i))) =
      (∑ i : Fin D.size, cross (C.centers (D.vertex i))
       (C.centers (D.vertex (finRotate D.size i))))/2 := by
    simp only [Area14.edgeArea,←Finset.sum_div]
  rw [he] at up pos
  unfold Area14.faceCap at up
  split <;> linarith only [up,pos]

end DiskCovering.N27.Classification.Area17
