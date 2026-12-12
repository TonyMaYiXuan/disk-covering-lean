module

public import DiskCovering.N29.Lower.Candidate.FlowSparse
public import Mathlib.Data.List.Sym
meta import DiskCovering.N29.Lower.Candidate.FlowSparse

@[expose] public section

/-! Assemble the sparse initial coefficient table by visiting each mode's
supported colex indices once. The table stores packed integers throughout. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
open Geometry.Basic (length)

open DiskCovering.N29.Lower.Candidate.FlowVariance
open scoped BigOperators

private theorem mem_sym_iff_support {α : Type*} (n : ℕ) (knots : List α) (s : Sym α n) :
    s ∈ knots.sym n ↔ ∀ a ∈ s, a ∈ knots := by
  refine ⟨fun h a ha => List.mem_of_mem_of_mem_sym ha h, ?_⟩
  induction n generalizing knots with
  | zero =>
    intro _
    rw [Sym.eq_nil_of_card_zero s]
    simp [List.sym]
  | succ n smaller =>
    induction knots with
    | nil =>
      intro belongs
      obtain ⟨a,rest,rfl⟩ := s.exists_eq_cons_of_succ
      exact False.elim (List.not_mem_nil (belongs a (Sym.mem_cons_self a rest)))
    | cons a rest ih =>
      intro belongs
      rw [List.sym, List.mem_append]
      by_cases present : a ∈ s
      · obtain ⟨tail,rfl⟩ := Sym.exists_cons_of_mem present
        exact Or.inl (List.mem_map.mpr ⟨tail, smaller (a :: rest) tail
          (fun b hb => belongs b (Sym.mem_cons.mpr (Or.inr hb))), rfl⟩)
      · exact Or.inr (ih (fun b hb =>
          (List.mem_cons.mp (belongs b hb)).resolve_left (fun eq => present (eq ▸ hb))))

def supportedIndices (m : Active) : List CoeffIndex :=
  ((transitionKnots m).sort (· ≤ ·)).sym 6

private theorem supportedIndices_nodup (m : Active) : (supportedIndices m).Nodup :=
  ((transitionKnots m).sort_nodup (· ≤ ·)).sym 6

private theorem index_mem_supported (m : Active) (j : Slot) :
    index j ∈ supportedIndices m ↔ ∀ i : Fin 6, tuple j i ∈ transitionKnots m := by
  unfold supportedIndices
  rw [mem_sym_iff_support 6 ((transitionKnots m).sort (· ≤ ·)) (index j)]
  simp only [Finset.mem_sort, index, tupleIndex, Sym.ofVector]
  constructor
  · intro h i
    exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h a mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact h i

def sortedAnchors (s : CoeffIndex) : List Anchor := s.val.sort (· ≤ ·)

private theorem sortedAnchors_length (s : CoeffIndex) : (sortedAnchors s).length = 6 := by
  rw [sortedAnchors, Multiset.length_sort]
  exact s.property

private def sortedTuple (s : CoeffIndex) (i : Fin 6) : Anchor :=
  (sortedAnchors s).get (i.cast (sortedAnchors_length s).symm)

private theorem ofFn_sortedTuple (s : CoeffIndex) : List.ofFn (sortedTuple s) = sortedAnchors s := by
  apply List.ext_getElem (by rw [List.length_ofFn, sortedAnchors_length])
  intro i hi _
  simp only [List.getElem_ofFn, sortedTuple, List.get_eq_getElem, Fin.val_cast]

private theorem tupleIndex_sortedTuple (s : CoeffIndex) : tupleIndex (sortedTuple s) = s := by
  apply Subtype.ext
  change (↑(List.ofFn (sortedTuple s)) : Multiset Anchor) = s.val
  rw [ofFn_sortedTuple, sortedAnchors, Multiset.sort_eq]

def scatterSeed (m : Active) (rows : Vector ℤ 74613) (s : CoeffIndex) : Vector ℤ 74613 :=
  let j := slotOfIndex s
  rows.set j.val (rows[j.val] + seedTermExecutable m (sortedAnchors s)) j.isLt

private theorem scatterSeed_get (m : Active) (rows : Vector ℤ 74613) (s : CoeffIndex) (j : Slot) :
    (scatterSeed m rows s).get j = rows.get j + if s = index j then seedTerm m (tuple j) else 0 := by
  change (scatterSeed m rows s)[j.val] = rows[j.val] + if s = index j then seedTerm m (tuple j) else 0
  by_cases same : s = index j
  · subst s
    have value : seedTermExecutable m (sortedAnchors (index j)) = seedTerm m (tuple j) := by
      rw [← ofFn_sortedTuple, seedTermExecutable_eq]
      exact seedTerm_eq_of_tupleIndex_eq m (tupleIndex_sortedTuple (index j))
    simp [scatterSeed, slotOfIndex_index, value]
  · have different : (slotOfIndex s).val ≠ j.val := fun eq => same (by
      rw [← show slotOfIndex s = j from Fin.ext eq, index_slotOfIndex])
    simp [scatterSeed, Vector.getElem_set_ne, different, same]

private theorem scatterSeed_fold_get (m : Active) (indices : List CoeffIndex)
    (rows : Vector ℤ 74613) (j : Slot) :
    (indices.foldl (scatterSeed m) rows).get j = rows.get j +
      (indices.map fun s => if s = index j then seedTerm m (tuple j) else 0).sum := by
  induction indices generalizing rows with
  | nil => simp
  | cons s tail ih => simp [List.foldl_cons, ih, scatterSeed_get, add_assoc]

private theorem sum_at_index (indices : List CoeffIndex) (nodup : indices.Nodup)
    (target : CoeffIndex) (x : ℤ) :
    (indices.map fun s => if s = target then x else 0).sum = if target ∈ indices then x else 0 := by
  induction indices with
  | nil => simp
  | cons s tail ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons, ih rest]
    by_cases hit : s = target
    · subst s
      simp [absent]
    · simp [hit, Ne.symm hit]

@[noinline] def addModeSeed (rows : Vector ℤ 74613) (m : Active) : Vector ℤ 74613 :=
  (supportedIndices m).foldl (scatterSeed m) rows

private theorem addModeSeed_get (rows : Vector ℤ 74613) (m : Active) (j : Slot) :
    (addModeSeed rows m).get j = rows.get j + if ∀ i : Fin 6, tuple j i ∈ transitionKnots m
      then seedTerm m (tuple j) else 0 := by
  rw [addModeSeed, scatterSeed_fold_get, sum_at_index _ (supportedIndices_nodup m)]
  simp only [index_mem_supported]

/-- Scatter every supported seed contribution for the selected original modes. -/
def seedRows (modes : List Active) : Vector ℤ 74613 :=
  modes.foldl addModeSeed (Vector.replicate 74613 0)

private def seedAddress (m : Active) (s : CoeffIndex) : Nat × List SeedFactor :=
  ((slotOfIndex s).val, seedFactors m (sortedAnchors s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Bind the numerical keys to the original modal order and physical colex
addresses. This check evaluates neither the seed table nor a Schur pivot. -/
private theorem integerInputs : ∀ m : Active,
    (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.mode m.val).scalars = (scalarTable.rows.get m).toArray ∧
    (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.mode m.val).packed = packedModes.get m ∧
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.seedAddresses (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.mode m.val).codes =
      (supportedIndices m).map (seedAddress m) := by
  native_decide

private theorem seedDot_eq (scalars : Vector Int 43) (terms : List (Fin 43 × Int)) :
    (terms.map (fun (a,c) => (a.val,c))).foldl
        (fun acc (a,c) => acc + c * scalars.toArray.getD a 0) 0 =
      terms.foldl (fun acc (a,c) => acc + c * scalars.get a) 0 := by
  rw [List.foldl_map]
  apply congrArg (fun f : Int → Fin 43 × Int → Int => terms.foldl f 0)
  funext acc pair
  obtain ⟨a,c⟩ := pair
  have get : scalars.toArray.getD a.val 0 = scalars.get a :=
    (Array.getElem_eq_getD 0).symm
  simp only [get]

private theorem integerValue_eq (m : Active) (factors : List SeedFactor) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.value (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.mode m.val)
      (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.terms (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.polynomial factors)) =
        evaluateSeedPolynomial m (seedPolynomial factors) := by
  rw [integerPolynomial_eq, integerTerms_eq, ← evaluateSeedTerms_eq,
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.value, evaluateSeedTerms, (integerInputs m).1, (integerInputs m).2.1,
    seedDot_eq]

private theorem integerScatter_eq (m : Active) (rows : Vector Int 74613) (s : CoeffIndex) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addSeed (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.mode m.val) rows.toArray (seedAddress m s) =
      (scatterSeed m rows s).toArray := by
  simp only [DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addSeed, seedAddress, integerValue_eq, scatterSeed,
    seedTermExecutable, Vector.toArray_set]
  apply Array.ext
  · simp
  · intro i h₁ h₂
    rw [Array.getElem_modify h₁, Array.getElem_set]
    split <;> simp_all

private theorem integerMode_eq (rows : Vector Int 74613) (m : Active) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addMode rows.toArray m.val = (addModeSeed rows m).toArray := by
  rw [DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addMode, (integerInputs m).2.2, List.foldl_map, addModeSeed]
  generalize supportedIndices m = indices
  induction indices generalizing rows with
  | nil => rfl
  | cons i is ih => simp only [List.foldl_cons, integerScatter_eq, ih]

theorem integerSeed_eq (modes : List Active) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.seed (modes.map Fin.val) = (seedRows modes).toArray := by
  have fold (rows : Vector Int 74613) (ms : List Active) :
      ms.foldl (fun row (m : Active) => DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addMode row m.val) rows.toArray =
        (ms.foldl addModeSeed rows).toArray := by
    induction ms generalizing rows with
    | nil => rfl
    | cons m ms ih => simp only [List.foldl_cons, integerMode_eq, ih]
  simpa only [DiskCovering.N29.Lower.Candidate.FlowIntegerRows.seed, seedRows, List.foldl_map, Vector.toArray_replicate] using
    fold (Vector.replicate 74613 0) modes

def seedRowsExecutable (modes : List Active) : Vector Int 74613 :=
  ⟨DiskCovering.N29.Lower.Candidate.FlowIntegerRows.seed (modes.map Fin.val), by rw [integerSeed_eq]; simp⟩

@[csimp] theorem seedRows_eq_executable : seedRows = seedRowsExecutable := by
  funext modes
  apply Vector.toArray_inj.mp
  exact (integerSeed_eq modes).symm

theorem seedRows_get (modes : List Active) (j : Slot) :
    (seedRows modes).get j = (modes.map fun m => if ∀ i : Fin 6, tuple j i ∈ transitionKnots m
      then seedTerm m (tuple j) else 0).sum := by
  have fold (rows : Vector ℤ 74613) : (modes.foldl addModeSeed rows).get j = rows.get j +
      (modes.map fun m => if ∀ i : Fin 6, tuple j i ∈ transitionKnots m
        then seedTerm m (tuple j) else 0).sum := by
    induction modes generalizing rows with
    | nil => simp
    | cons m rest ih => simp [List.foldl_cons, ih, addModeSeed_get, add_assoc]
  rw [seedRows, fold]
  change (Vector.replicate 74613 (0 : ℤ))[j.val] + _ = _
  simp

set_option maxRecDepth 4096 in
theorem complete_seedRows_get (j : Slot) :
    (seedRows (List.finRange 9452)).get j = stageRow 1 (tuple j) := by
  rw [seedRows_get, ← Fin.sum_univ_def, stageRow_seed, Finset.sum_filter]

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
