module

public import DiskCovering.N30.Lower.Candidate.Bernstein.Envelope
public import DiskCovering.N30.Lower.Candidate.Bernstein.All
public import DiskCovering.Energy.Analytic.BernsteinCosine
meta import DiskCovering.N30.Lower.Candidate.Bernstein.Envelope
meta import DiskCovering.N30.Lower.Candidate.Bernstein.All
meta import DiskCovering.Energy.Analytic.BernsteinCosine

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Bernstein

open DiskCovering.N30.Lower.Candidate.Stress DiskCovering.Exact.Matrix.SparseAccum Energy.Graph.GramDomination
open scoped BigOperators

def ordered (i j k : Anchor) : Anchor × Anchor × Anchor :=
  if i≤j then
    if j≤k then (i,j,k) else if i≤k then (i,k,j) else (k,i,j)
  else if i≤k then (j,i,k) else if j≤k then (j,k,i) else (k,j,i)

def key (i j k : Anchor) : Index := let b := ordered i j k; (b.1.val,b.2.1.val,b.2.2.val)
theorem key_checked : ∀ i j k : Anchor, let b := ordered i j k; b.1≤b.2.1 ∧ b.2.1≤b.2.2 := by native_decide

theorem key_count (a : Nat) (i j k : Anchor) : count a (key i j k) = count a (i.val,j.val,k.val) := by
  unfold key ordered
  split_ifs <;> simp [count, add_assoc, add_comm, add_left_comm]

theorem permuted_weights (m : Masks) (i j k : Anchor) :
    weights roundedModes m (key i j k)=weights roundedModes m (i.val,j.val,k.val) := by
  simp only [weights,key_count]

theorem checked_form (i j k : Anchor) : CoefficientBound roundedModes (key i j k) :=
  all_coefficients _ _ _ (key_checked i j k).1 (key_checked i j k).2

theorem projection_append (a b : List (Nat × Int)) (j : Nat) :
    sparseProjection (a++b) j = sparseProjection a j + sparseProjection b j := by
  simp only [sparseProjection,List.map_append,List.sum_append]
theorem projection_flat {α : Type} (xs : List α) (terms : α → List (Nat × Int)) (j : Nat) :
    sparseProjection (xs.flatMap terms) j = (xs.map fun a => sparseProjection (terms a) j).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [projection_append,ih]
theorem projection_scaled (xs : List (Nat × Int)) (c : Int) (j : Nat) :
    sparseProjection (scaledEntries c xs) j = c*sparseProjection xs j := by
  induction xs with
  | nil => simp [scaledEntries,sparseProjection]
  | cons a xs ih =>
    change (if a.1=j then c*a.2 else 0)+sparseProjection (scaledEntries c xs) j =
      c*((if a.1=j then a.2 else 0)+sparseProjection xs j)
    rw [ih,mul_add,mul_ite,mul_zero]

def address (i j : I15) := 15*min i.val j.val+max i.val j.val
def identityEntry (i j : I15) : Int := if i=j then 1 else 0
def incidenceColumn (k : Anchor) (i : I15) : Int :=
  if k.val=i.val then 1 else if k.val=i.val+1 then -1 else 0
def lapEntry (i j : I15) : Int :=
  if i=j then 2 else if i.val+1=j.val ∨ j.val+1=i.val then -1 else 0

theorem outer_checked : ∀ (m : Bucket) (i j : I15),
    sparseProjection (upperProducts (modeAt m)) (address i j) = freqTable.get m i.succ*freqTable.get m j.succ := by
  native_decide
theorem lap_checked : ∀ i j : I15, lapEntry i j = ∑ k : Anchor, incidenceColumn k i*incidenceColumn k j := by
  native_decide
theorem initial_checked :
    (∀ i j : I15, address i j < (initial roundedModes).size) ∧
    (∀ i j : I15, (initial roundedModes).getD (address i j) 0 =
      -roundedModes.shift*identityEntry i j-roundedModes.lap*lapEntry i j) ∧
    0 ≤ roundedModes.lap ∧ 166667/10^9 ≤ (roundedModes.shift : ℚ)/10^18 - 5999/10^9 := by native_decide

theorem reconstruct (b : Index) (i j : I15) : entry (hessianTable roundedModes b) i j =
    -roundedModes.shift*identityEntry i j-roundedModes.lap*lapEntry i j +
      ∑ m : Bucket, hessianFactor roundedModes b (modeAt m)*frequency m i.succ*frequency m j.succ := by
  have position : address i j = 15 * min i.val j.val + max i.val j.val := rfl
  simp only [entry, hessianTable, ← position]
  rw [sparseFold_read _ _ _ (initial_checked.1 i j),initial_checked.2.1,projection_flat]
  simp only [projection_scaled,← Fin.sum_univ_def]
  apply congrArg ((-roundedModes.shift*identityEntry i j-roundedModes.lap*lapEntry i j) + ·)
  apply Finset.sum_congr rfl
  intro m _
  change hessianFactor roundedModes b (modeAt m)*sparseProjection (upperProducts (modeAt m)) (address i j) = _
  rw [outer_checked,freqTable,DiskCovering.Exact.Certificate.FiniteTable.materialize_get,mul_assoc]

def freqQ (m : Bucket) (i : I15) : ℚ := frequency m i.succ
def rounded (m : Bucket) (i j k : Anchor) : ℚ :=
  roundedQ m (modeAt m).factor (kind m i,kind m j,kind m k)
def remainderQ (m : Bucket) := remQ (modeAt m).factor
def gramCoeff (i j k : Anchor) := Energy.Analytic.BernsteinCosine.coefficientMatrix freqQ rounded remainderQ i j k

theorem coefficient_identity (m : Bucket) (i j k : Anchor) :
    (hessianFactor roundedModes (key i j k) (modeAt m) : ℝ) =
      (10^18:ℝ)*((rounded m i j k : ℝ)-(remainderQ m : ℝ)) := by
  simp only [hessianFactor,permuted_weights,weights_pattern,rounded,roundedQ,remainderQ,remQ]
  push_cast
  ring

theorem reconstruct_real (i j k : Anchor) (u v : I15) :
    (entry (hessianTable roundedModes (key i j k)) u v : ℝ) =
      -(roundedModes.shift : ℝ)*(identityEntry u v : ℝ) - (roundedModes.lap : ℝ)*(lapEntry u v : ℝ) +
      (10^18:ℝ)*((gramCoeff i j k u v : ℚ) : ℝ) := by
  rw [reconstruct]
  simp only [gramCoeff,Energy.Analytic.BernsteinCosine.coefficientMatrix,freqQ,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_intCast,Int.cast_sum,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,
    coefficient_identity,Finset.mul_sum]
  apply congrArg ((-(roundedModes.shift : ℝ)*(identityEntry u v : ℝ) - (roundedModes.lap : ℝ)*(lapEntry u v : ℝ)) + ·)
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem lap_nonneg (h : I15 → ℝ) : 0 ≤ quad (fun i j : I15 => (lapEntry i j : ℝ)) h := by
  apply quad_nonneg_of_gram _ (fun k i => (incidenceColumn k i : ℝ)) (fun _ : Anchor => (1:ℝ))
  · intro i j
    simp only [one_mul]
    exact_mod_cast lap_checked i j
  · exact fun _ => zero_le_one

theorem identity_quad (h : I15 → ℝ) : quad (fun i j : I15 => (identityEntry i j : ℝ)) h = ∑ i, h i^2 := by
  simp [quad,identityEntry,apply_ite,ite_mul,pow_two]

theorem quadratic_bind (i j k : Anchor) (h : I15 → ℝ) :
    (roundedModes.shift : ℝ)/10^18*(∑ u, h u^2) ≤
    Energy.Simplex.SimplexBernstein.quadraticForm ((gramCoeff i j k).map ((↑) : ℚ → ℝ)) h := by
  have hh := (checked_form i j k).1 h
  have hnon := mul_nonneg (show (0:ℝ)≤(roundedModes.lap : ℝ) by exact_mod_cast initial_checked.2.2.1) (lap_nonneg h)
  let g : ℝ := Energy.Simplex.SimplexBernstein.quadraticForm ((gramCoeff i j k).map ((↑) : ℚ → ℝ)) h
  have hg : g = quad (fun u v : I15 => ((gramCoeff i j k u v : ℚ) : ℝ)) h := by
    simp only [g,Energy.Simplex.SimplexBernstein.quadraticForm,quad,dotProduct,Matrix.mulVec,
      Matrix.map_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hterm (u v : I15) :
      (entry (hessianTable roundedModes (key i j k)) u v : ℝ)*h u*h v =
      -(roundedModes.shift : ℝ)*((identityEntry u v : ℝ)*h u*h v) -
      (roundedModes.lap : ℝ)*((lapEntry u v : ℝ)*h u*h v) +
      10^18*(((gramCoeff i j k u v : ℚ) : ℝ)*h u*h v) := by
    rw [reconstruct_real]
    ring
  have hrep : quad (fun u v : I15 => (entry (hessianTable roundedModes (key i j k)) u v : ℝ)) h =
      -(roundedModes.shift : ℝ)*quad (fun u v : I15 => (identityEntry u v : ℝ)) h -
      (roundedModes.lap : ℝ)*quad (fun u v : I15 => (lapEntry u v : ℝ)) h + 10^18*g := by
    rw [hg]
    simp only [quad,hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [hrep,identity_quad] at hh
  change _ ≤ g
  linarith only [hh,hnon]

end DiskCovering.N30.Lower.Candidate.Bernstein
