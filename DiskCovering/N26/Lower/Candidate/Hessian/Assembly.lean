module

public import DiskCovering.N26.Lower.Candidate.Hessian.Accepted
public import DiskCovering.Exact.Matrix.FiniteQuadraticForm

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
open Energy.Simplex.SimplexBernstein
noncomputable section

def entries (m : Mode) := m.frequency.filter fun p => decide (0<p.1 ∧ p.1<16)
def component (L : List (Nat × Int)) (i : Fin 15) : Int :=
  (L.map fun r => if r.1=i.val+1 then r.2 else 0).sum

def vector (m : Mode) (i : Fin 15) : ℝ := component (entries m) i

private theorem key_eq {a b : Nat} (ha : 0<a ∧ a<16) (hb : 0<b ∧ b<16) (i j : Fin 15) :
    (a-1)*15+(b-1)=15*i.val+j.val ↔ a=i.val+1 ∧ b=j.val+1 := by
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem project_append (A B : List (Nat × Int)) (i : Nat) :
    DiskCovering.Exact.Matrix.SparseAccum.sparseProjection (A++B) i =
      DiskCovering.Exact.Matrix.SparseAccum.sparseProjection A i+DiskCovering.Exact.Matrix.SparseAccum.sparseProjection B i := by
  simp [DiskCovering.Exact.Matrix.SparseAccum.sparseProjection]

private theorem inner_row (a : Nat×Int) {L : List (Nat×Int)} (h : ∀ b∈L, 0<b.1 ∧ b.1<16)
    (ha : 0<a.1 ∧ a.1<16) (s : Int) (i j : Fin 15) :
    DiskCovering.Exact.Matrix.SparseAccum.sparseProjection (L.map fun b => ((a.1-1)*15+(b.1-1),s*a.2*b.2)) (15*i.val+j.val) =
      s*(if a.1=i.val+1 then a.2 else 0)*component L j := by
  induction L with
  | nil => simp [DiskCovering.Exact.Matrix.SparseAccum.sparseProjection,component]
  | cons b l ih =>
    have hh := key_eq ha (h b (by simp)) i j
    have tail := ih (fun c hc => h c (by simp [hc]))
    change (if (a.1-1)*15+(b.1-1)=15*i.val+j.val then s*a.2*b.2 else 0) +
      DiskCovering.Exact.Matrix.SparseAccum.sparseProjection (l.map fun d => ((a.1-1)*15+(d.1-1),s*a.2*d.2)) (15*i.val+j.val) =
      s*(if a.1=i.val+1 then a.2 else 0)*((if b.1=j.val+1 then b.2 else 0)+component l j)
    have hrow :
        (if (a.1-1)*15+(b.1-1)=15*i.val+j.val then s*a.2*b.2 else 0) =
          s*(if a.1=i.val+1 then a.2 else 0)*(if b.1=j.val+1 then b.2 else 0) := by
      by_cases hx : a.1=i.val+1
      · by_cases hy : b.1=j.val+1
        · rw [ite_eq_left (hh.mpr ⟨hx,hy⟩),ite_eq_left hx,ite_eq_left hy]
        · have hn := fun eq => hy (hh.mp eq).2
          simp only [ite_eq_right hn,ite_eq_left hx,ite_eq_right hy,mul_zero]
      · have hn := fun eq => hx (hh.mp eq).1
        simp only [ite_eq_right hn,ite_eq_right hx,mul_zero,zero_mul]
    rw [tail,hrow]
    ring

private theorem outer_rows (L R : List (Nat×Int)) (hL : ∀ a∈L, 0<a.1 ∧ a.1<16)
    (hR : ∀ a∈R, 0<a.1 ∧ a.1<16) (s : Int) (i j : Fin 15) :
    DiskCovering.Exact.Matrix.SparseAccum.sparseProjection (L.flatMap fun a =>
      R.map fun b => ((a.1-1)*15+(b.1-1),s*a.2*b.2)) (15*i.val+j.val) =
      s*component L i*component R j := by
  induction L with
  | nil => simp [DiskCovering.Exact.Matrix.SparseAccum.sparseProjection,component]
  | cons a l ih =>
    rw [List.flatMap_cons,project_append,inner_row a hR (hL a (by simp)) s i j,
      ih (fun b hb => hL b (by simp [hb]))]
    by_cases hx : a.1=i.val+1 <;> simp [component,List.sum_cons,hx]; ring

private theorem mode_outer (m : Mode) (s : Int) (i j : Fin 15) :
    DiskCovering.Exact.Matrix.SparseAccum.sparseProjection (outer m s) (15*i.val+j.val) =
      s*component (entries m) i*component (entries m) j := by
  have filtered (a) (ha : a∈entries m) : 0<a.1 ∧ a.1<16 :=
    of_decide_eq_true (List.mem_filter.mp ha).2
  exact outer_rows _ _ filtered filtered s i j

private theorem modes_sum (L : List Mode) (f : Mode → Int) (i j : Fin 15) :
    DiskCovering.Exact.Matrix.SparseAccum.sparseProjection (L.flatMap fun m => outer m (f m)) (15*i.val+j.val) =
      (L.map fun m => f m*component (entries m) i*component (entries m) j).sum := by
  induction L with
  | nil => simp [DiskCovering.Exact.Matrix.SparseAccum.sparseProjection]
  | cons m l ih =>
    rw [List.flatMap_cons,project_append,mode_outer,ih]
    rfl

private theorem shift_entry (p : Packet) (i j : Fin 15) :
    (shift p).getD (15*i.val+j.val) 0 = if i=j then -p.safety else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have bound : 15*i.val+j.val<225 := by omega
  have eq : (15*i.val+j.val)%16=0 ↔ i=j := by
    rw [Fin.ext_iff]
    omega
  simp [shift,Array.getD_eq_getD_getElem?,bound,eq]

private theorem sum_product (L : List Mode) (f : Mode → Int) (v : Fin 15 → ℝ) :
    DiskCovering.Exact.Matrix.FiniteQuadraticForm.quad (fun i j =>
      (L.map (fun m => (f m:ℝ)*vector m i*vector m j)).sum) v =
      (L.map fun m => (f m:ℝ)*(∑ i, vector m i*v i)^2).sum := by
  induction L with
  | nil => simp [DiskCovering.Exact.Matrix.FiniteQuadraticForm.quad]
  | cons m t ih =>
    simp only [List.map_cons,List.sum_cons]
    unfold DiskCovering.Exact.Matrix.FiniteQuadraticForm.quad at ih ⊢
    simp only [add_mul,Finset.sum_add_distrib,ih]
    congr 1
    rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem cast_sum (L : List Mode) (f : Mode → ℤ) :
    (((L.map f).sum:ℤ):ℝ)=(L.map fun m => (f m:ℝ)).sum := by
  induction L with
  | nil => simp
  | cons m l ih => simp [ih]

/-- This equality ties the sparse matrix replay to directional Fourier
    factors and to the one diagonal safety payment at every coefficient. -/
theorem direction_expand (k : List Nat) (v : Fin 15 → ℝ) :
    directionValue k v =
      (actual.modes.map fun m => (scaleFor actual m k : ℝ)*(∑ i, vector m i*v i)^2).sum -
      (actual.safety:ℝ)*(∑ i, v i^2) := by
  let f := fun m => scaleFor actual m k
  have entry (i j : Fin 15) : realEntries (plainMatrix actual k) i j =
      (actual.modes.map fun m => (f m:ℝ)*vector m i*vector m j).sum -
        (if i=j then (actual.safety:ℝ) else 0) := by
    dsimp [realEntries,rationalEntries,Matrix.map_apply]
    rw [plain_entry,shift_entry,modes_sum]
    change ((((_ : ℤ) + (actual.modes.map fun m =>
        f m * component (entries m) i * component (entries m) j).sum : ℤ) : ℚ) : ℝ) = _
    rw [Rat.cast_intCast,Int.cast_add,cast_sum]
    by_cases he : i=j <;> simp [he,vector,Int.cast_mul]; ring
  have equal : directionValue k v = DiskCovering.Exact.Matrix.FiniteQuadraticForm.quad (realEntries (plainMatrix actual k)) v := by
    rw [directionValue_eq]
    unfold quadraticForm DiskCovering.Exact.Matrix.FiniteQuadraticForm.quad Matrix.mulVec dotProduct
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [equal]
  unfold DiskCovering.Exact.Matrix.FiniteQuadraticForm.quad
  simp_rw [entry]
  simp only [sub_mul,Finset.sum_sub_distrib]
  have hsum := sum_product actual.modes f v
  unfold DiskCovering.Exact.Matrix.FiniteQuadraticForm.quad at hsum
  rw [hsum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul,pow_two,mul_assoc]

end
end DiskCovering.N26.Lower.Candidate.Hessian
