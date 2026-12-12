module

public import DiskCovering.N24.Lower.Candidate.Bernstein.AllIndices
public import DiskCovering.N24.Lower.Candidate.Bernstein.Rounding
public import Mathlib.Data.List.Enum
public import DiskCovering.Energy.Analytic.CosineComparison

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open Geometry.Basic (length)
open scoped BigOperators
open DiskCovering.Energy.Analytic.CosinePolynomial DiskCovering.Energy.Simplex.QuinticSimplex
noncomputable section

private theorem sparse_fold {α : Type*} (xs : List (α × Nat)) (f k : α → Int) (v : Array Int)
    (h : ∀ p ∈ xs, v.getD p.2 0 = f p.1) (z : Int) :
    ((xs.filterMap (fun p => if k p.1=0 then none else some (p.2,k p.1))).foldl
      (fun sum p => sum+v.getD p.1 0*p.2) z) = z+(xs.map (fun p => f p.1*k p.1)).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons p xs ih =>
    have ht : ∀ q ∈ xs,v.getD q.2 0=f q.1 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have he := h p (List.mem_cons_self ..)
    by_cases hz : k p.1=0
    · simp only [List.filterMap_cons, hz, ite_true, List.map_cons, List.sum_cons, mul_zero, zero_add]
      exact ih ht z
    · simp only [List.filterMap_cons, hz, ite_false, List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih ht, he, add_assoc]

private theorem matrix_iter (s : Source) (β : Index) (i j : Direction) :
    matrix s β i j = (s.hessian.toList.map (fun m =>
      m.value.low (trigAt s β m.phase)*(projected m i*projected m j))).sum := by
  let f := fun m : HessianMode => m.value.low (trigAt s β m.phase)
  let k := fun m : HessianMode => projected m i * projected m j
  have hl : ∀ p ∈ s.hessian.toList.zipIdx, (modeValues s β).getD p.2 0=f p.1 := by
    refine (List.forall_mem_zipIdx' (l := s.hessian.toList)
      (p := fun p => (modeValues s β).getD p.2 0 = f p.1)).2 ?_
    intro n hn
    simp [modeValues,f,Array.getD_eq_getD_getElem?,show n<s.hessian.size by simpa using hn]
  have he := sparse_fold s.hessian.toList.zipIdx f k (modeValues s β) hl 0
  simp only [zero_add] at he
  have hmap : s.hessian.toList.zipIdx.map (fun p => f p.1*k p.1) =
      s.hessian.toList.map (fun p => f p*k p) := by
    calc
      _ = (s.hessian.toList.zipIdx.map Prod.fst).map (fun m => f m*k m) := by rw [List.map_map]; rfl
      _ = _ := by rw [List.zipIdx_map_fst]
  rw [hmap] at he
  simpa [matrix,atEntry,matrixTable,prepareCells,Array.getD_eq_getD_getElem?,i.isLt,j.isLt,f,k] using he

private theorem zipped_labels {A B C : Type*} (f : A → C) (g : B → C) (as : List A) (bs : List B)
    (h : as.map f=bs.map g) : ∀ p∈as.zip bs, f p.1=g p.2 := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      obtain ⟨head,tail⟩ := List.cons.inj h
      intro p hp
      rcases List.mem_cons.mp hp with rfl|rest
      · exact head
      · exact ih bs tail p rest

private theorem scalar_iter (β : Index) (e : Rod) :
    scalar source β e = (scalarRows.map (fun p =>
      (p.2.rods.getD e.val ⟨0,0,0⟩).high (trigAt source β p.1.phase))).sum := by
  have sizes : scalarFrequencyRows.length=source.scalar.toList.length := by
    simpa using congrArg List.length scalar_phases
  have eqphase : ∀ p∈scalarRows, p.1.phase=p.2.phase :=
    zipped_labels HessianMode.phase ScalarMode.phase _ _ scalar_phases
  have eqmap : scalarRows.map (fun p => (p.2.rods.getD e.val ⟨0,0,0⟩).high (trigAt source β p.1.phase)) =
      scalarRows.map (fun p => (p.2.rods.getD e.val ⟨0,0,0⟩).high (trigAt source β p.2.phase)) :=
    List.map_congr_left (fun p hp => by rw [eqphase p hp])
  rw [eqmap]
  have proj : scalarRows.map Prod.snd=source.scalar.toList := by
    exact List.map_snd_zip (by omega)
  let f := fun m : ScalarMode => (m.rods.getD e.val ⟨0,0,0⟩).high (trigAt source β m.phase)
  have rest : scalarRows.map (fun p => f p.2)=source.scalar.toList.map f := by
    calc
      _ = (scalarRows.map Prod.snd).map f := by simp [List.map_map,Function.comp_def]
      _ = _ := by rw [proj]
  change scalar source β e = (scalarRows.map (fun p => f p.2)).sum
  rw [rest]
  simp [scalar,scalarTable,Array.getD_eq_getD_getElem?,e.isLt,List.map_map,Function.comp_def,f]

private theorem projected_coord (m : HessianMode) (i : Direction) :
    projected m i = atCoord m i.succ := by
  let L := m.frequency
  change ((L.filter (fun p => p.1.val=i.val+1)).map Prod.snd).sum =
    (L.map (fun p => if p.1=i.succ then p.2 else 0)).sum
  induction L with
  | nil => simp
  | cons a L ih =>
    have heq : a.1.val=i.val+1 ↔ a.1=i.succ := by simp [Fin.ext_iff]
    by_cases ha : a.1=i.succ
    · simp [ha,ih]
    · simp [ha,heq,ih]

private theorem proj_phase (m : HessianMode) (h : Anchor → ℝ) (hz : h 0=0) :
    modePhase m h=∑ i : Direction, (projected m i:ℝ)*h i.succ := by
  unfold modePhase DiskCovering.Energy.Analytic.CosinePolynomial.phase
  rw [Fin.sum_univ_succ]
  simp only [hz,mul_zero,zero_add,projected_coord]

theorem mode_power (m : HessianMode) (h : Anchor → ℝ) (hz : h 0=0) :
    (modePhase m h)^2 ≤ (frequencyNorm m:ℝ) * ∑ i, h i^2 := by
  rw [proj_phase m h hz]
  have t := DiskCovering.Energy.Analytic.CosineComparison.phase_sq_le (fun i : Direction => (projected m i:ℝ)) (fun i => h i.succ)
    (frequencyNorm m:ℝ) (by simp [frequencyNorm])
  have he : (∑ i : Anchor,h i^2)=∑ i : Direction,h i.succ^2 := by
    rw [Fin.sum_univ_succ]; simp [hz]
  rw [he]
  exact t

private theorem fromTable (ms : List HessianMode) (v : Index) (h : Direction → ℝ) :
    (∑ i,∑ j, (((ms.map (fun m => m.value.low (trigAt source v m.phase)*
        (projected m i*projected m j))).sum : Int):ℝ)*h i*h j) =
      (ms.map (fun m => (m.value.low (trigAt source v m.phase):ℝ)*
        (∑ d, (projected m d:ℝ)*h d)^2)).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_mul,Finset.sum_add_distrib,ih,
      Int.cast_mul]
    congr 1
    let c : ℝ := m.value.low (trigAt source v m.phase)
    let w (i : Direction) : ℝ := (projected m i : ℝ) * h i
    calc
      _ = ∑ i, ∑ j, w i * (c * w j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [c, w]
        ring
      _ = _ := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
        ring

def lowValue (r : Rounded) (cs : Int × Int) : ℝ := (r.low cs:ℝ)/10^18
def highValue (r : Rounded) (cs : Int × Int) : ℝ := (r.high cs:ℝ)/10^18

theorem low_eq (r : Rounded) (cs : Int × Int) :
    lowValue r cs=roundedValue r cs-(r.error:ℝ)/10^10 := by
  simp [lowValue,roundedValue,Rounded.low,trigScale]; ring

theorem high_eq (r : Rounded) (cs : Int × Int) :
    highValue r cs=roundedValue r cs+(r.error:ℝ)/10^10 := by
  simp [highValue,roundedValue,Rounded.high,trigScale]; ring

theorem rank_lower (v : Index) (h : Anchor → ℝ) (hz : h 0=0) :
    (1/10000:ℝ)*(∑ i,h i^2) ≤ (hModes.map (fun m =>
      lowValue m.value (trigAt source v m.phase) * (modePhase m h)^2)).sum := by
  have q := coefficient_lower v (fun i => h i.succ)
  simp only [matrix_iter,fromTable] at q
  have he : (∑ i : Anchor,h i^2)=∑ i : Direction,h i.succ^2 := by rw [Fin.sum_univ_succ]; simp [hz]
  simp only [proj_phase _ h hz,he]
  have r := div_le_div_of_nonneg_right q (by norm_num : (0:ℝ)≤10^18)
  have hs : ∀ (L : List HessianMode),
      (L.map (fun m => lowValue m.value (trigAt source v m.phase)*
        (∑ i : Direction,(projected m i:ℝ)*h i.succ)^2)).sum =
      (L.map (fun m => (m.value.low (trigAt source v m.phase):ℝ)*
        (∑ i : Direction,(projected m i:ℝ)*h i.succ)^2)).sum/10^18 := by
    intro L
    induction L with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      unfold lowValue
      ring
  rw [hs]
  convert r using 1 <;> norm_num [safety,hModes]; ring

theorem rank_upper (v : Index) (e : Rod) :
    (scalarRows.map (fun p => highValue (p.2.rods.getD e.val ⟨0,0,0⟩) (trigAt source v p.1.phase))).sum ≤
      (2707:ℝ)/10000 := by
  have h := coefficient_rod_upper v e
  rw [scalar_iter] at h
  have z : (((scalarRows.map (fun p => (p.2.rods.getD e.val ⟨0,0,0⟩).high
      (trigAt source v p.1.phase))).sum : Int) : ℝ) ≤ (rodLimit:ℝ) := Int.cast_le.mpr h
  have q := div_le_div_of_nonneg_right z (by norm_num : (0:ℝ)≤10^18)
  have hs : ∀ (L : List (HessianMode × ScalarMode)),
      (L.map (fun p => highValue (p.2.rods.getD e.val ⟨0,0,0⟩) (trigAt source v p.1.phase))).sum =
      (((L.map (fun p => (p.2.rods.getD e.val ⟨0,0,0⟩).high (trigAt source v p.1.phase))).sum:Int):ℝ)/10^18 := by
    intro L
    induction L with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rw [ih]
      unfold highValue
      ring
  rw [hs]
  convert q using 1
  norm_num [rodLimit]

end
end DiskCovering.N24.Lower.Candidate.Bernstein
