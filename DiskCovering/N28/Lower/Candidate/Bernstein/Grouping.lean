module

public import DiskCovering.N28.Lower.Candidate.Bernstein.GroupingData
public import DiskCovering.N28.Lower.Candidate.Bernstein.WholeSimplex
public import DiskCovering.N28.Lower.Energy.IntegerGramSound

@[expose] public section

namespace DiskCovering.N28.Lower.Candidate.Bernstein.Grouping
open scoped BigOperators
open DiskCovering.Energy.Harmonic.HarmonicFourier DiskCovering.N28.Lower.Candidate.ChordBudget DiskCovering.N28.Lower.Candidate.Response DiskCovering.N28.Lower.Candidate.Fourier DiskCovering.Energy.Analytic.CosinePolynomial
open DiskCovering.Energy.Graph.RationalGramRemainder
noncomputable section

def scalarPolynomial (m : Mode) (x : Fin 16 → ℝ) :=
  ∑ i, ∑ j, x i*x j*(scalar m (min i j,max i j) : ℝ)/10^30

private theorem full_cast (v : Fin 71) (i : Fin 16) :
    (fullNum v i : ℝ) = (Q : ℝ)*(fullQ v i : ℝ) := by
  rw [fullQ_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow]
  norm_num [Q]
  ring

private theorem d_cast (e : Fin 113) (i : Fin 16) :
    (dNum e i : ℝ) = (Q : ℝ)*proposalD e i := by
  simp only [dNum, diffNum, Int.cast_sub, full_cast, proposalD, diff, Rat.cast_sub, mul_sub]

private theorem w_cast (e : Fin 113) : (wNum e : ℝ) = (Q : ℝ)*proposalW e := by
  simp [wNum,Q,proposalW,weightDyadicQ,ration]
  ring

private theorem target_cast : (target : ℝ) = (Q : ℝ)*(radiusSqQ : ℝ) := by
  simp [target,Q,radiusSqQ,ration]
  ring

private theorem raw_cast (r : Raw) : (rawNum r : ℝ) = (denominator : ℝ)*dyadicCoefficients r := by
  have hQ : (Q : ℝ) ≠ 0 := by norm_num [Q]
  have ht : (radiusSqQ : ℝ) ≠ 0 := by
    intro hz
    have hh := target_cast
    rw [hz,mul_zero] at hh
    exact target_pos.ne' (by exact_mod_cast hh)
  rcases r with p | ⟨p,q⟩
  all_goals
    simp only [rawNum,denominator,pairVec,Int.cast_sum,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,target_cast,d_cast,w_cast,dyadicCoefficients,DiskCovering.N28.Lower.Candidate.Fourier.coefficients,
      Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadraticMoment,
      DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quarticMoment,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.weighted,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic,
      DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.tensor,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    field_simp [ht]

private theorem coeff_sum (m : Mode) (hm : m ∈ actualModes) :
    (coeffQ m : ℝ) = ((bucket m).map dyadicCoefficients).sum := by
  have hc := of_decide_eq_true (List.all_eq_true.mp numerators_checked m hm)
  have hd : (denominator : ℝ) ≠ 0 := by
    have h : (target : ℝ) ≠ 0 := by exact_mod_cast target_pos.ne'
    simp [denominator,Q,h]
  have hsum (L : List Raw) : ((L.map rawNum).sum : ℝ) =
      (denominator : ℝ)*(L.map dyadicCoefficients).sum := by
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons,List.sum_cons,Int.cast_add,ih,raw_cast,mul_add]
  simp only [coeffQ,Rat.cast_div,Rat.cast_intCast,hc]
  rw [hsum]
  field_simp [hd]

private theorem flat_sum {A B : Type*} (L : List A) (bucket : A → List B) (f : B → ℝ) :
    ((L.flatMap bucket).map f).sum = (L.map fun a => ((bucket a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

private theorem pairs_sum (f : Fin 16 × Fin 16 → ℝ) : (pairs.map f).sum = ∑ i, f i := by
  simp [pairs,flat_sum,List.map_map,Function.comp_def,← Fin.sum_univ_def,Fintype.sum_prod_type]

private theorem all_sum (f : Raw → ℝ) : (allRaw.map f).sum = ∑ r, f r := by
  rw [Fintype.sum_sum_type]
  simp only [allRaw,List.map_append,List.sum_append,flat_sum,List.map_map,
    Function.comp_apply,pairs_sum,Fintype.sum_prod_type]

private theorem mode_test (m : Mode) (hm : m∈actualModes) (r : Raw) (hr : r∈bucket m)
    (θ h : Fin 16 → ℝ) :
    Real.cos (phase (rawFrequencyReal r) θ)*(phase (rawFrequencyReal r) h)^2 =
    Real.cos (modePhase m θ)*(modePhase m h)^2 := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp frequencies_checked m hm) r hr
  rcases of_decide_eq_true hh with hp | hn
  · simp only [modePhase,integerPhase,phase,rawFrequencyReal,hp]
  · simp only [modePhase,integerPhase,phase,rawFrequencyReal,hn,Int.cast_neg,
      neg_mul,Finset.sum_neg_distrib,Real.cos_neg,neg_sq]

theorem grouped_second (θ h : Fin 16 → ℝ) :
    second rawFrequencyReal dyadicCoefficients θ h =
      (actualModes.map fun m => -(coeffQ m : ℝ)*Real.cos (modePhase m θ)*(modePhase m h)^2).sum := by
  let f (r : Raw) := -dyadicCoefficients r * Real.cos (phase (rawFrequencyReal r) θ) *
    (phase (rawFrequencyReal r) h)^2
  have ha := List.mergeSort_perm allRaw rawOrder
  rw [← partition_checked] at ha
  have perm : (actualModes.flatMap bucket ++ constantBucket).Perm allRaw :=
    (List.mergeSort_perm _ rawOrder).symm.trans ha
  have hsums := (perm.map f).sum_eq
  have hz : (constantBucket.map f).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have ht : ∀ i, rawFrequency r i=0 := of_decide_eq_true (List.mem_filter.mp hr).2
    simp [f,phase,rawFrequencyReal,ht]
  simp only [List.map_append,List.sum_append,hz,add_zero,flat_sum] at hsums
  change (∑ r, f r) = _
  rw [← all_sum f,← hsums]
  congr 1
  apply List.map_congr_left
  intro m hm
  let t := Real.cos (modePhase m θ)*(modePhase m h)^2
  have hf : ((bucket m).map f) = (bucket m).map (fun r => dyadicCoefficients r * (-t)) := by
    apply List.map_congr_left
    intro r hr
    change -dyadicCoefficients r * Real.cos (phase (rawFrequencyReal r) θ) *
        (phase (rawFrequencyReal r) h)^2 = _
    rw [mul_assoc,mode_test m hm r hr θ h]
    dsimp [t]
    ring
  rw [hf,List.sum_map_mul_right,← coeff_sum m hm]
  dsimp [t]
  ring

private theorem sparse_phase (m : Mode) (θ : Fin 16 → ℝ) :
    modePhase m θ = (m.frequency.map fun a => (a.2 : ℝ)*θ a.1).sum := by
  let L := m.frequency
  change (∑ i : Fin 16, (((L.map fun t => if t.1=i then t.2 else 0).sum : Int) : ℝ)*θ i) =
      (L.map fun a => (a.2 : ℝ)*θ a.1).sum
  generalize L = terms
  induction terms with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_mul,Finset.sum_add_distrib,ih]
    simp [Int.cast_ite,ite_mul]

private theorem live_phase (m : Mode) (v : Fin 15 → ℝ) :
    DiskCovering.N28.Lower.Energy.Area.IntegerGram.linear (live m) v = modePhase m (Fin.cases 0 v) := by
  rw [sparse_phase]
  unfold live DiskCovering.N28.Lower.Energy.Area.IntegerGram.linear
  generalize m.frequency = terms
  induction terms with
  | nil => simp
  | cons a s ih =>
    rcases a with ⟨i,t⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
      simpa using ih
    · simp
      simpa using ih

private theorem quad_form (ms : List Mode) (k : Key) (v : Fin 15 → ℝ) :
    scalarQuad (coefficient ms k) v = (ms.map fun m =>
      (scalar m k : ℝ) * (modePhase m (Fin.cases 0 v))^2).sum := by
  let s := ms.flatMap (fun m => modeForm m k)
  have hentry (i j : Fin 15) : (coefficient ms k i j : ℝ) =
      (DiskCovering.N28.Lower.Energy.Area.IntegerGram.coefficient s i j : ℝ) := by
    unfold coefficient evaluate
    rw [DiskCovering.N28.Lower.Energy.Area.IntegerGram.table_read]
    push_cast
    rfl
  change (∑ i, ∑ j, (coefficient ms k i j : ℝ)*v i*v j) = _
  simp_rw [hentry]
  rw [show (∑ i, ∑ j, (DiskCovering.N28.Lower.Energy.Area.IntegerGram.coefficient s i j : ℝ)*v i*v j) = _ from
    DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_eq_quad s v]
  unfold s
  clear hentry s
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons,DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_append,modeForm,DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_scale,
      DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_outer,live_phase,← pow_two,ih]
    rfl

private theorem whole_sum (x : Fin 16 → ℝ) (v : Fin 15 → ℝ) :
    wholeValue x v = (actualModes.map fun m => scalarPolynomial m x * (modePhase m (Fin.cases 0 v))^2).sum := by
  unfold wholeValue
  simp_rw [quad_form]
  generalize actualModes = terms
  induction terms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,add_div,Finset.sum_add_distrib,ih]
    congr 1
    unfold scalarPolynomial
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem hessian_minorant (x : Fin 16 → ℝ) (v : Fin 15 → ℝ) (θ : Fin 16 → ℝ)
    (hmode : ∀ m ∈ actualModes, scalarPolynomial m x ≤ -(coeffQ m : ℝ)*Real.cos (modePhase m θ)) :
    wholeValue x v ≤ second rawFrequencyReal dyadicCoefficients θ (Fin.cases 0 v) := by
  rw [whole_sum,grouped_second]
  have aux (L : List Mode) (hL : ∀ m ∈ L, scalarPolynomial m x ≤ -(coeffQ m : ℝ)*Real.cos (modePhase m θ)) :
      (L.map fun m => scalarPolynomial m x*(modePhase m (Fin.cases 0 v))^2).sum ≤
      (L.map fun m => -(coeffQ m : ℝ)*Real.cos (modePhase m θ)*(modePhase m (Fin.cases 0 v))^2).sum := by
    induction L with
    | nil => simp
    | cons m ms ih =>
      exact add_le_add (mul_le_mul_of_nonneg_right (hL m (by simp)) (sq_nonneg _))
        (ih (fun r hr => hL r (by simp [hr])))
  exact aux _ hmode

end
end DiskCovering.N28.Lower.Candidate.Bernstein.Grouping
