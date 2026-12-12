module

public import DiskCovering.Energy.Schur.TwoCurrentParallelKernel
public import DiskCovering.N26.Lower.Candidate.Hessian.Checked
public import DiskCovering.N26.Lower.Candidate.Hessian.Approximation

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
open Energy.Simplex.SimplexBernstein
noncomputable section

/-- All matrices share the gauge obtained by deleting anchor zero. -/
def realEntries (a : Array Int) : Matrix (Fin 15) (Fin 15) ℝ :=
  (rationalEntries a).map ((↑) : ℚ → ℝ)

def originalMatrix (a : Array Int) : Matrix (Fin 15) (Fin 15) ℤ :=
  fun i j => a.getD (15*i.val+j.val) 0

def directionValue (k : List Nat) (v : Fin 15 → ℝ) : ℝ :=
  Energy.Schur.TwoCurrentParallelKernel.energy (originalMatrix (plainMatrix actual k)) v

theorem directionValue_eq (k : List Nat) (v : Fin 15 → ℝ) :
    directionValue k v=quadraticForm (realEntries (plainMatrix actual k)) v := by
  have eq (a : Array Int) : Energy.Schur.TwoCurrentParallelKernel.castMatrix (originalMatrix a)=realEntries a := by
    ext i j
    simp [Energy.Schur.TwoCurrentParallelKernel.castMatrix,originalMatrix,realEntries,rationalEntries,Matrix.map_apply]
  simp only [directionValue,Energy.Schur.TwoCurrentParallelKernel.energy,eq,quadraticForm]

def ordinary := indices.filter fun k => !(inPair k 0 8 || inPair k 6 14)

private theorem ordinary_value_nonneg {k : List Nat} (hk : k∈ordinary) (v : Fin 15 → ℝ) :
    0 ≤ directionValue k v := by
  have hj : Job.plain k ∈ jobs := by
    simp only [jobs,List.mem_append,List.mem_map]
    exact Or.inl (Or.inl ⟨k,hk,rfl⟩)
  rw [directionValue_eq]
  exact (actual_job _ hj).posSemidef.dotProduct_mulVec_nonneg v

private theorem pair_jobs (a b : Nat) (hp : (a=0 ∧ b=8) ∨ (a=6 ∧ b=14)) (j : Fin 6) :
    Job.elevated a b j.val ∈ jobs := by
  have member : j.val ∈ List.range 6 := List.mem_range.mpr j.isLt
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,member,rfl⟩))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,member,rfl⟩)

private theorem elevated_matrix (p : Packet) (a b : Nat) (k : Fin 6) :
    realEntries (jobMatrix p (.elevated a b k.val)) =
      ((5-k.val : Nat) : ℝ) • realEntries (plainMatrix p (pairIndex a b k.val)) +
        (k.val : ℝ) • realEntries (plainMatrix p (pairIndex a b (k.val-1))) := by
  ext i j
  have hij : 15*i.val+j.val < 225 := by have := i.isLt; have := j.isLt; omega
  fin_cases k <;>
    simp [jobMatrix,realEntries,rationalEntries,Matrix.map_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Array.getD_eq_getD_getElem?,hij]

private theorem quad_smul_add (A B : Matrix (Fin 15) (Fin 15) ℝ) (a b : ℝ) (v : Fin 15 → ℝ) :
    quadraticForm (a • A + b • B) v = a * quadraticForm A v + b * quadraticForm B v := by
  simp [quadraticForm,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul]

private theorem elevated_value (a b : Nat) (hp : (a=0 ∧ b=8) ∨ (a=6 ∧ b=14)) (j : Fin 6)
    (v : Fin 15 → ℝ) :
    0 ≤ ((5-j.val : Nat) : ℝ)*directionValue (pairIndex a b j.val) v +
      (j.val : ℝ)*directionValue (pairIndex a b (j.val-1)) v := by
  have h := (actual_job _ (pair_jobs a b hp j)).posSemidef.dotProduct_mulVec_nonneg v
  change 0 ≤ quadraticForm (realEntries _) v at h
  simpa only [directionValue_eq,elevated_matrix,quad_smul_add] using h

def faceValue (a b : Nat) (x y : ℝ) (v : Fin 15 → ℝ) : ℝ :=
  faceQuartic x y (directionValue (pairIndex a b 0) v)
    (directionValue (pairIndex a b 1) v) (directionValue (pairIndex a b 2) v)
    (directionValue (pairIndex a b 3) v) (directionValue (pairIndex a b 4) v)

theorem faceValue_nonneg (a b : Nat) (hp : (a=0 ∧ b=8) ∨ (a=6 ∧ b=14)) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (v : Fin 15 → ℝ) : 0 ≤ faceValue a b x y v := by
  apply elevated_nonneg hx hy
  · simpa using elevated_value a b hp 0 v
  · simpa using elevated_value a b hp 1 v
  · simpa using elevated_value a b hp 2 v
  · simpa using elevated_value a b hp 3 v
  · simpa using elevated_value a b hp 4 v
  · simpa using elevated_value a b hp 5 v

def basis (x : Anchor → ℝ) (k : List Nat) : ℝ :=
  ((k : Multiset Nat).countPerms : ℝ)*(k.map fun j => if h : j<16 then x ⟨j,h⟩ else 0).prod

private theorem basis_nonneg (x : Anchor → ℝ) (hx : ∀ i, 0 ≤ x i) (k : List Nat) : 0 ≤ basis x k := by
  apply mul_nonneg (Nat.cast_nonneg _)
  induction k with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_nonneg (by split <;> simp [hx]) ih

/-- The actual 3876 degree-four terms, with the two complete edge polynomials
    kept together so that their degree-five certificates apply at every point. -/
def checkedQuartic (x : Anchor → ℝ) (v : Fin 15 → ℝ) : ℝ :=
  (∑ k ∈ ordinary.toFinset, basis x k * directionValue k v) +
    faceValue 0 8 (x 0) (x 8) v + faceValue 6 14 (x 6) (x 14) v

theorem checkedQuartic_nonneg (x : Anchor → ℝ) (hx : ∀ i, 0 ≤ x i) (v : Fin 15 → ℝ) :
    0 ≤ checkedQuartic x v := by
  unfold checkedQuartic
  apply add_nonneg
  · apply add_nonneg
    · exact Finset.sum_nonneg fun k hk => mul_nonneg (basis_nonneg x hx k)
        (ordinary_value_nonneg (List.mem_toFinset.mp hk) v)
    · exact faceValue_nonneg _ _ (Or.inl ⟨rfl,rfl⟩) _ _ (hx 0) (hx 8) v
  · exact faceValue_nonneg _ _ (Or.inr ⟨rfl,rfl⟩) _ _ (hx 6) (hx 14) v

end
end DiskCovering.N26.Lower.Candidate.Hessian
