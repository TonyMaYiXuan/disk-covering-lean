module

public import DiskCovering.N29.Lower.Candidate.FlowPacked
public import DiskCovering.N29.Lower.Candidate.FlowIntegerRows
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Exact change of basis for the packed sextic coefficients. The polynomial
variables here encode the three original modal codes. No physical angles or
rounded matrix entries are changed by this basis conversion. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex

open DiskCovering.N29.Lower.Candidate.FlowVariance
open scoped BigOperators

noncomputable section

abbrev CodePolynomial := Polynomial ℤ

/-- Apply a mode's original scalar table to the coefficients of a code polynomial. -/
def modeValue (m : Active) : CodePolynomial →+ ℤ where
  toFun p := ∑ a : Fin 43, p.coeff a.val * scalarTable.get m a
  map_zero' := by simp
  map_add' p q := by simp only [Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

def packedValue : (Active → CodePolynomial) →+ ℤ where
  toFun p := ∑ m : Active, modeValue m (p m) * packedModes.get m
  map_zero' := by simp
  map_add' p q := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

set_option maxRecDepth 16384 in
private theorem packedValue_apply (p : Active → CodePolynomial) :
    packedValue p = ∑ m : Active, modeValue m (p m) * packedModes.get m := rfl

def anchorMonomial (m : Active) (j : Anchor) : CodePolynomial :=
  Polynomial.X ^ codeTable.get m j

private theorem modeValue_monomial (m : Active) (a : Fin 43) :
    modeValue m (Polynomial.X ^ a.val) = scalarTable.get m a := by
  change (∑ b : Fin 43, (Polynomial.X ^ a.val : CodePolynomial).coeff b.val * scalarTable.get m b) = _
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    have hval : b.val ≠ a.val := fun h => hb (Fin.ext h)
    simp [Polynomial.coeff_X_pow, hval]
  · simp

set_option maxRecDepth 4096 in
private theorem integerRow_eq_polynomial (t : Fin 6 → Anchor) :
    integerRow t = packedValue (fun m => ∏ i, anchorMonomial m (t i)) := by
  rw [integerRow, packedValue_apply]
  apply Finset.sum_congr rfl
  intro m _
  apply congrArg (fun a => a * packedModes.get m)
  let address : Fin 43 := ⟨getCode t m, code_bound t m⟩
  change scalarTable.get m address = modeValue m (∏ i, anchorMonomial m (t i))
  have powers : (∏ i, anchorMonomial m (t i)) = (Polynomial.X : CodePolynomial) ^ address.val :=
    Finset.prod_pow_eq_pow_sum Finset.univ (fun i => codeTable.get m (t i)) Polynomial.X
  rw [powers]
  exact (modeValue_monomial m address).symm

def previousAnchor (j : Anchor) : Anchor := ⟨j.val - 1, by omega⟩

def adjacentChange (m : Active) (j : Anchor) : CodePolynomial :=
  if j.val = 0 then anchorMonomial m j
  else anchorMonomial m j - anchorMonomial m (previousAnchor j)

/-- Anchor zero and the positions where the original modal code changes. -/
def transitionKnots (m : Active) : Finset Anchor :=
  Finset.univ.filter (fun j => j.val = 0 ∨ codeTable.get m j ≠ codeTable.get m (previousAnchor j))

/-- One mode's contribution to a row in the adjacent-change basis. -/
def seedTerm (m : Active) (t : Fin 6 → Anchor) : ℤ :=
  modeValue m (∏ i, adjacentChange m (t i)) * packedModes.get m

/-- Coefficients through degree 42 suffice because the seed uses only shifts
by nonnegative powers and the actual scalar table ends at degree 42. -/
def shiftedCoefficient (row : Vector ℤ 43) (power : ℕ) (a : Fin 43) : ℤ :=
  if h : power ≤ a.val then row.get ⟨a.val - power, by omega⟩ else 0

abbrev SeedFactor := Nat × Option Nat

/-- The positive and optional negative monomials at a mode's adjacent knot. -/
def seedFactor (codes : Vector ℕ 17) (j : Anchor) : SeedFactor :=
  (codes.get j, if j.val = 0 then none else some (codes.get (previousAnchor j)))

def multiplySeedFactor (row : Vector ℤ 43) (factor : SeedFactor) : Vector ℤ 43 :=
  Vector.ofFn fun a => shiftedCoefficient row factor.1 a -
    factor.2.elim 0 (fun power => shiftedCoefficient row power a)

private def seedStep (codes : Vector ℕ 17) (row : Vector ℤ 43) (j : Anchor) : Vector ℤ 43 :=
  multiplySeedFactor row (seedFactor codes j)

private theorem shiftedCoefficient_eq (row : Vector ℤ 43) (p : CodePolynomial)
    (agrees : ∀ a : Fin 43, row.get a = p.coeff a.val) (power : ℕ) (a : Fin 43) :
    shiftedCoefficient row power a = (Polynomial.X ^ power * p).coeff a.val := by
  rw [shiftedCoefficient, Polynomial.coeff_X_pow_mul']
  split <;> simp [*]

set_option maxRecDepth 4096 in
private theorem seedStep_eq (m : Active) (row : Vector ℤ 43) (p : CodePolynomial) (j : Anchor)
    (agrees : ∀ a : Fin 43, row.get a = p.coeff a.val) (a : Fin 43) :
    (seedStep (codeTable.rows.get m) row j).get a = (adjacentChange m j * p).coeff a.val := by
  by_cases h : j.val = 0 <;>
    simp [seedStep, multiplySeedFactor, seedFactor, Exact.Certificate.FiniteTable.vector_get_ofFn,
      adjacentChange, anchorMonomial, Exact.Certificate.FiniteTable.FiniteMatrix.get, h, sub_mul,
      shiftedCoefficient_eq row p agrees]

def seedOne : Vector ℤ 43 := Vector.ofFn fun a => if a.val = 0 then 1 else 0

/-- A product of adjacent changes depends only on the actual monomial pairs. -/
def seedPolynomial (factors : List SeedFactor) : Vector ℤ 43 :=
  factors.foldl multiplySeedFactor seedOne

def seedFactors (m : Active) (anchors : List Anchor) : List SeedFactor :=
  anchors.map (seedFactor (codeTable.rows.get m))

private theorem seedFold_eq (m : Active) (anchors : List Anchor) (row : Vector ℤ 43) (p : CodePolynomial)
    (agrees : ∀ a : Fin 43, row.get a = p.coeff a.val) (a : Fin 43) :
    (anchors.foldl (seedStep (codeTable.rows.get m)) row).get a =
      (((anchors.map (adjacentChange m)).prod) * p).coeff a.val := by
  induction anchors generalizing row p with
  | nil => simpa using agrees a
  | cons j rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih _ _ (seedStep_eq m row p j agrees)]
    congr 1
    ac_rfl

@[noinline] def evaluateSeedPolynomial (m : Active) (row : Vector ℤ 43) : ℤ :=
  let scalars := scalarTable.rows.get m
  ((List.finRange 43).foldl (fun acc a => acc + row.get a * scalars.get a) 0) * packedModes.get m

/-- Store only nonzero terms of the shared change polynomial. -/
def seedTerms (row : Vector ℤ 43) : List (Fin 43 × ℤ) :=
  (List.finRange 43).filterMap fun a =>
    let coeff := row.get a
    if coeff = 0 then none else some (a, coeff)

@[noinline] def evaluateSeedTerms (m : Active) (terms : List (Fin 43 × ℤ)) : ℤ :=
  let scalars := scalarTable.rows.get m
  (terms.foldl (fun acc (a, coeff) => acc + coeff * scalars.get a) 0) * packedModes.get m

theorem evaluateSeedTerms_eq (m : Active) (row : Vector ℤ 43) :
    evaluateSeedTerms m (seedTerms row) = evaluateSeedPolynomial m row := by
  let s := scalarTable.rows.get m
  have equal (indices : List (Fin 43)) :
      ((indices.filterMap fun a => if row.get a = 0 then none else some (a, row.get a)).map
        (fun (a, c) => c * s.get a)).sum = (indices.map fun a => row.get a * s.get a).sum := by
    induction indices with
    | nil => rfl
    | cons a as ih =>
      by_cases zero : row.get a = 0 <;> simp [zero, ih]
  unfold evaluateSeedTerms evaluateSeedPolynomial seedTerms
  simp only [← List.foldl_map, ← List.sum_eq_foldl]
  exact congrArg (fun a => a * packedModes.get m) (equal (List.finRange 43))

set_option maxHeartbeats 1000000 in
theorem integerPolynomial_eq (factors : List SeedFactor) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.polynomial factors = (seedPolynomial factors).toArray := by
  have step (row : Vector Int 43) (f : SeedFactor) :
      DiskCovering.N29.Lower.Candidate.FlowIntegerRows.multiply row.toArray f = (multiplySeedFactor row f).toArray := by
    have read (p : Nat) (a : Fin 43) :
        (if p ≤ a.val then row.toArray.getD (a.val-p) 0 else 0) =
          shiftedCoefficient row p a := by
      by_cases h : p ≤ a.val
      · simp only [h, ite_eq_left, shiftedCoefficient, dite_eq_left]
        exact (Array.getElem_eq_getD 0).symm
      · rw [ite_eq_right h, shiftedCoefficient, dite_eq_right h]
    unfold DiskCovering.N29.Lower.Candidate.FlowIntegerRows.multiply multiplySeedFactor
    change Array.ofFn _ = Array.ofFn _
    apply congrArg Array.ofFn
    funext a
    rw [read f.1 a]
    cases h : f.2 with
    | none => simp only [Option.elim_none]
    | some p => simpa only [h, Option.elim_some] using
        congrArg (fun x => shiftedCoefficient row f.1 a - x) (read p a)
  have equal (ks : List SeedFactor) (row : Vector Int 43) :
      ks.foldl DiskCovering.N29.Lower.Candidate.FlowIntegerRows.multiply row.toArray =
        (ks.foldl multiplySeedFactor row).toArray := by
    induction ks generalizing row with
    | nil => rfl
    | cons k ks ih => simp only [List.foldl_cons, step, ih]
  unfold DiskCovering.N29.Lower.Candidate.FlowIntegerRows.polynomial
  have one : DiskCovering.N29.Lower.Candidate.FlowIntegerRows.one = seedOne.toArray := rfl
  rw [one]
  exact equal factors seedOne

theorem integerTerms_eq (row : Vector Int 43) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.terms row.toArray =
      (seedTerms row).map (fun (a,c) => (a.val,c)) := by
  unfold DiskCovering.N29.Lower.Candidate.FlowIntegerRows.terms seedTerms
  generalize List.finRange 43 = indices
  induction indices with
  | nil => rfl
  | cons i is ih =>
    have get : row.toArray.getD i.val 0 = row.get i := (Array.getElem_eq_getD 0).symm
    by_cases zero : row.get i = 0
    · simp only [List.filterMap_cons, get, ite_eq_left zero, ih]
    · simp only [List.filterMap_cons, get, ite_eq_right zero, List.map_cons, ih]

/-- Executable seed evaluation on the original code, scalar and packed mode rows. -/
@[noinline] def seedTermExecutable (m : Active) (anchors : List Anchor) : ℤ :=
  evaluateSeedPolynomial m (seedPolynomial (seedFactors m anchors))

set_option maxRecDepth 4096 in
theorem seedTermExecutable_eq (m : Active) (t : Fin 6 → Anchor) :
    seedTermExecutable m (List.ofFn t) = seedTerm m t := by
  rw [seedTermExecutable, seedPolynomial, seedFactors, List.foldl_map]
  simp only [evaluateSeedPolynomial, seedTerm, ← List.foldl_map, ← List.sum_eq_foldl, ← Fin.sum_univ_def]
  apply congrArg (fun value => value * packedModes.get m)
  change (∑ a : Fin 43, ((List.ofFn t).foldl (seedStep (codeTable.rows.get m)) seedOne).get a *
    (scalarTable.rows.get m).get a) = ∑ a : Fin 43,
      (∏ i, adjacentChange m (t i)).coeff a.val * scalarTable.get m a
  apply Finset.sum_congr rfl
  intro a _
  rw [seedFold_eq m _ seedOne 1 (fun b => by
    simp [seedOne, Exact.Certificate.FiniteTable.vector_get_ofFn, Polynomial.coeff_one])]
  simp only [mul_one, List.map_ofFn, List.prod_ofFn, Function.comp_apply, Exact.Certificate.FiniteTable.FiniteMatrix.get]

private theorem anchorProduct_eq_of_tupleIndex_eq {M : Type*} [CommMonoid M] (f : Anchor → M)
    {t u : Fin 6 → Anchor} (same : tupleIndex t = tupleIndex u) : (∏ i, f (t i)) = ∏ i, f (u i) := by
  simpa only [tupleIndex, Sym.ofVector, Multiset.map_coe, Multiset.prod_coe,
    List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    using congrArg (fun s : CoeffIndex => (s.val.map f).prod) same

theorem seedTerm_eq_of_tupleIndex_eq (m : Active) {t u : Fin 6 → Anchor}
    (same : tupleIndex t = tupleIndex u) : seedTerm m t = seedTerm m u := by
  rw [seedTerm, seedTerm, anchorProduct_eq_of_tupleIndex_eq (adjacentChange m) same]

set_option maxRecDepth 4096 in
/-- The initial basis contains only the first anchor and actual code changes. -/
private theorem difference_mode_eq_zero (m : Active) (t : Fin 6 → Anchor) (i : Fin 6)
    (positive : 0 < (t i).val)
    (unchanged : codeTable.get m (t i) = codeTable.get m (previousAnchor (t i))) :
    modeValue m (∏ k, adjacentChange m (t k)) = 0 := by
  have h : adjacentChange m (t i) = 0 := by
    simp [adjacentChange, anchorMonomial, Nat.ne_of_gt positive, unchanged]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h, map_zero]

def stagedFactor (m : Active) (limit : ℕ) (j : Anchor) : CodePolynomial :=
  if j.val < limit then anchorMonomial m j else adjacentChange m j

/-- The packed row after restoring all anchors with index below `limit`. -/
def stageRow (limit : ℕ) (t : Fin 6 → Anchor) : ℤ :=
  packedValue (fun m => ∏ i, stagedFactor m limit (t i))

set_option maxRecDepth 16384 in
theorem stageRow_eq_of_tupleIndex_eq (limit : ℕ) {t u : Fin 6 → Anchor}
    (same : tupleIndex t = tupleIndex u) : stageRow limit t = stageRow limit u := by
  unfold stageRow
  apply congrArg (fun p : Active → CodePolynomial => packedValue p)
  funext m
  exact anchorProduct_eq_of_tupleIndex_eq (stagedFactor m limit) same

set_option maxRecDepth 16384 in
private theorem differenceRow_eq_start (t : Fin 6 → Anchor) :
    packedValue (fun m => ∏ i, adjacentChange m (t i)) = stageRow 1 t := by
  unfold stageRow
  apply congrArg (fun p : Active → CodePolynomial => packedValue p)
  funext m
  apply Finset.prod_congr rfl
  intro i _
  by_cases zero : (t i).val = 0
  · simp [stagedFactor, adjacentChange, zero]
  · have later : ¬(t i).val < 1 := by omega
    simp [stagedFactor, later]

set_option maxRecDepth 4096 in
/-- The seed row requires only modes for which every selected anchor is a knot. -/
theorem stageRow_seed (t : Fin 6 → Anchor) :
    stageRow 1 t = ∑ m : Active with ∀ i : Fin 6, t i ∈ transitionKnots m, seedTerm m t := by
  classical
  rw [← differenceRow_eq_start, packedValue_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  split
  · rfl
  · rename_i notAll
    obtain ⟨i, missing⟩ := not_forall.mp notAll
    have absent : ¬((t i).val = 0 ∨
        codeTable.get m (t i) ≠ codeTable.get m (previousAnchor (t i))) := by
      simpa [transitionKnots] using missing
    obtain ⟨notZero, same⟩ := not_or.mp absent
    rw [difference_mode_eq_zero m t i (Nat.pos_of_ne_zero notZero) (not_not.mp same), zero_mul]

theorem stageRow_eq_integerRow (t : Fin 6 → Anchor) : stageRow 17 t = integerRow t := by
  simp [integerRow_eq_polynomial, stageRow, stagedFactor]

def occurrences (t : Fin 6 → Anchor) (j : Anchor) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => t i = j)

def replaceCopies (t : Fin 6 → Anchor) (j : Anchor) (chosen : Finset (Fin 6)) : Fin 6 → Anchor :=
  fun i => if i ∈ chosen then previousAnchor j else t i

def firstCopies (t : Fin 6 → Anchor) (j : Anchor) (k : ℕ) : Finset (Fin 6) :=
  (((occurrences t j).sort (· ≤ ·)).take k).toFinset

private theorem firstCopies_valid (t : Fin 6 → Anchor) (j : Anchor) (k : ℕ)
    (le : k ≤ (occurrences t j).card) :
    firstCopies t j k ⊆ occurrences t j ∧ (firstCopies t j k).card = k := by
  refine ⟨?_, ?_⟩
  · intro i h
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp h))
  · have nodup := (List.take_sublist k _).nodup ((occurrences t j).sort_nodup (· ≤ ·))
    rw [firstCopies, List.toFinset_card_of_nodup nodup, List.length_take, Finset.length_sort, min_eq_left le]

/-- In the old basis, move `k` copies of `j` to the already restored anchor `j - 1`. -/
private def restoreTerm (m : Active) (t : Fin 6 → Anchor) (j : Anchor) (k : ℕ) : CodePolynomial :=
  (∏ i ∈ Finset.univ with t i ≠ j, stagedFactor m j.val (t i)) *
    anchorMonomial m (previousAnchor j) ^ k * adjacentChange m j ^ ((occurrences t j).card - k)

set_option maxRecDepth 4096 in
private theorem restore_mode (m : Active) (t : Fin 6 → Anchor) (j : Anchor) (hj : 0 < j.val) :
    (∏ i, stagedFactor m (j.val + 1) (t i)) =
      ∑ k ∈ Finset.range ((occurrences t j).card + 1),
        (occurrences t j).card.choose k • restoreTerm m t j k := by
  rw [← Finset.prod_filter_not_mul_prod_filter Finset.univ (fun i : Fin 6 => t i = j)]
  have untouched : (∏ i ∈ Finset.univ with t i ≠ j, stagedFactor m (j.val + 1) (t i)) =
      ∏ i ∈ Finset.univ with t i ≠ j, stagedFactor m j.val (t i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have ne := (Finset.mem_filter.mp hi).2
    have vals : (t i).val ≠ j.val := fun h => ne (Fin.ext h)
    have old : (t i).val < j.val + 1 ↔ (t i).val < j.val := by omega
    simp only [stagedFactor, old]
  have repeated : (∏ i ∈ occurrences t j, stagedFactor m (j.val + 1) (t i)) =
      (anchorMonomial m (previousAnchor j) + adjacentChange m j) ^ (occurrences t j).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
    simp [stagedFactor, adjacentChange, Nat.ne_of_gt hj]
  change ((∏ i ∈ Finset.univ with t i ≠ j, stagedFactor m (j.val + 1) (t i)) *
    ∏ i ∈ occurrences t j, stagedFactor m (j.val + 1) (t i)) = _
  rw [untouched, repeated, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [restoreTerm, nsmul_eq_mul]
  ring

private theorem stageRow_restore_polynomial (t : Fin 6 → Anchor) (j : Anchor) (hj : 0 < j.val) :
    stageRow (j.val + 1) t = ∑ k ∈ Finset.range ((occurrences t j).card + 1),
      (occurrences t j).card.choose k • packedValue (fun m => restoreTerm m t j k) := by
  have stage : (fun m => ∏ i, stagedFactor m (j.val + 1) (t i)) =
      ∑ k ∈ Finset.range ((occurrences t j).card + 1),
        (occurrences t j).card.choose k • (fun m => restoreTerm m t j k) := by
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact restore_mode m t j hj
  simp only [stageRow, stage, map_sum, map_nsmul]

set_option maxRecDepth 4096 in
private theorem restoreTerm_eq_replaced (m : Active) (t : Fin 6 → Anchor) (j : Anchor)
    (hj : 0 < j.val) (chosen : Finset (Fin 6)) (inside : chosen ⊆ occurrences t j) :
    restoreTerm m t j chosen.card = ∏ i, stagedFactor m j.val (replaceCopies t j chosen i) := by
  let f := fun i => stagedFactor m j.val (replaceCopies t j chosen i)
  change _ = ∏ i, f i
  rw [← Finset.prod_filter_not_mul_prod_filter Finset.univ (fun i : Fin 6 => t i = j) f]
  have other : (∏ i ∈ Finset.univ with t i ≠ j, f i) =
      ∏ i ∈ Finset.univ with t i ≠ j, stagedFactor m j.val (t i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have notChosen : i ∉ chosen := fun h => (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (inside h)).2
    simp [f, replaceCopies, notChosen]
  have older : (previousAnchor j).val < j.val := by
    change j.val - 1 < j.val
    omega
  have moved : (∏ i ∈ chosen, f i) = (anchorMonomial m (previousAnchor j)) ^ chosen.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun i hi => by
      simp only [f, replaceCopies, ite_eq_left hi, stagedFactor, ite_eq_left older])
  have kept : (∏ i ∈ occurrences t j \ chosen, f i) =
      (adjacentChange m j) ^ ((occurrences t j).card - chosen.card) := by
    rw [← Finset.card_sdiff_of_subset inside, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨fromJ, notChosen⟩ := Finset.mem_sdiff.mp hi
    have same := (Finset.mem_filter.mp fromJ).2
    simp [f, replaceCopies, notChosen, same, stagedFactor]
  have repeated : (∏ i ∈ occurrences t j, f i) =
      (∏ i ∈ chosen, f i) * ∏ i ∈ occurrences t j \ chosen, f i := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset inside]
  change _ = (∏ i ∈ Finset.univ with t i ≠ j, f i) * ∏ i ∈ occurrences t j, f i
  rw [other, repeated, moved, kept, restoreTerm, mul_assoc]

set_option maxRecDepth 16384 in
private theorem stageRow_restore_selected (t : Fin 6 → Anchor) (j : Anchor) (hj : 0 < j.val)
    (chosen : ℕ → Finset (Fin 6))
    (valid : ∀ k ≤ (occurrences t j).card, chosen k ⊆ occurrences t j ∧ (chosen k).card = k) :
    stageRow (j.val + 1) t = ∑ k ∈ Finset.range ((occurrences t j).card + 1),
      (occurrences t j).card.choose k • stageRow j.val (replaceCopies t j (chosen k)) := by
  rw [stageRow_restore_polynomial t j hj]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨inside, count⟩ := valid k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  apply congrArg (fun x : ℤ => (occurrences t j).card.choose k • x)
  unfold stageRow
  apply congrArg (fun p : Active → CodePolynomial => packedValue p)
  funext m
  have term := restoreTerm_eq_replaced m t j hj (chosen k) inside
  rwa [count] at term

/-- Restoring coordinate `j` uses previous-stage rows with exactly `k` copies
of `j` moved to `j - 1`, each weighted by the binomial multiplicity. -/
theorem stageRow_restore (t : Fin 6 → Anchor) (j : Anchor) (hj : 0 < j.val) :
    stageRow (j.val + 1) t = ∑ k ∈ Finset.range ((occurrences t j).card + 1),
      (occurrences t j).card.choose k • stageRow j.val (replaceCopies t j (firstCopies t j k)) :=
  stageRow_restore_selected t j hj (firstCopies t j) (firstCopies_valid t j)

/-- The original colex address of a coefficient, with a proved bound. -/
def slotOfIndex (s : CoeffIndex) : Slot := ⟨rank s, by
  obtain ⟨j, rfl⟩ := bijective.2 s
  simpa only [rank_index] using j.isLt⟩

theorem slotOfIndex_index (j : Slot) : slotOfIndex (index j) = j := Fin.ext (rank_index j)

theorem index_slotOfIndex (s : CoeffIndex) : index (slotOfIndex s) = s := by
  obtain ⟨j, rfl⟩ := bijective.2 s
  rw [slotOfIndex_index]

end
end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
