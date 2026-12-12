module

public import DiskCovering.N24.Lower.B15.Rings.Shadows.Block000
public import DiskCovering.N24.Lower.B15.Rings.Shadows.Block001
meta import DiskCovering.N24.Lower.B15.Rings.Shadows.Block000
meta import DiskCovering.N24.Lower.B15.Rings.Shadows.Block001
import DiskCovering.Exact.Certificate.FastFin
import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Shadows
open DiskCovering.Geometry.Basic (length)

def blocks : List (DiskCovering.Exact.Certificate.IndexedBlocks.DecodedBlock (fun c=>Exact.Certificate.CompactStream.parse c (Exact.Certificate.CompactStream.readList readShadow))) := [S000.block, S001.block]
def tables := (blocks.map DiskCovering.Exact.Certificate.IndexedBlocks.DecodedBlock.rows).flatten

open DiskCovering.Exact.Root.BoundedCompositions

private theorem cons_eq_fast {n : ℕ} (x : ℕ) (tail : Fin n → ℕ) :
    Fin.cons x tail = DiskCovering.Exact.Certificate.fastVecCons x tail := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

private def wordList (cap : ℕ) : (n : ℕ) → ℕ → List (Fin n → ℕ)
  | 0, total => if total = 0 then [Fin.elim0] else []
  | n + 1, total => (List.range (min cap total + 1)).flatMap fun first =>
      (wordList cap n (total - first)).map (DiskCovering.Exact.Certificate.fastVecCons first)

private theorem wordList_all (cap n total : ℕ) (p : (Fin n → ℕ) → Bool) :
    (wordList cap n total).all p = checkAllWords cap n total p := by
  induction n generalizing total with
  | zero => by_cases h : total = 0 <;> simp [wordList, checkAllWords, h]
  | succ n ih =>
      simp only [wordList, checkAllWords, List.all_flatMap, List.all_map, Function.comp_def,
        ← cons_eq_fast, ih]

private def positivePositions (t : Word) : List (Fin 8) :=
  (List.finRange 8).filter (fun j => 0 < t j)

private def shapeAllowed (positive : List (Fin 8)) (t y : Word) : Bool :=
  let ix := List.finRange 8
  let width := fun j => t j + y j
  let starts := fun (j : Fin 8) => ((ix.take j.val).map width).sum
  let ends := fun j => (starts j + width j) % 15
  ix.all (fun j => decide (y j ≤ t j ∧ width j ≤ 4)) &&
  positive.all (fun j => if width j = 4 then positive.all fun k =>
    if j = k then true else decide (width k < 4 ∧ (width k = 3 →
      ends j = starts k % 15 ∨ ends k = starts j % 15))
    else true)

private def zeroCounts (masks : Array ℤ) (g : Fin 39) : Vector ℕ 8 :=
  Vector.ofFn fun j =>
    ((List.range 8).filter fun k => (masks.getD (8 * g.val + k) 0).toNat.testBit j.val).length

private def zerosAllowed (counts : Vector ℕ 8) (t : Word) : Bool :=
  (List.finRange 8).all fun j => if t j = 0 then decide (2 ≤ counts.get j) else true

private theorem allowed_eq (g : Fin 39) (t y : Word) :
    allowed g t y = (decide (6 ≤ (positivePositions t).length) &&
      shapeAllowed (positivePositions t) t y && zerosAllowed (zeroCounts Circle.CoreCatalogue.masks g) t) := by
  simp only [allowed, positivePositions, shapeAllowed, zerosAllowed, zeroCounts,
    DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]
  ac_rfl

private def batchFrom (batches : List Batch) (p : ℕ) : Option Batch :=
  batches.find? fun b =>
    b.rows[0]?.any (fun k => decide (k / 2048 ≤ p)) &&
      b.rows.back?.any (fun k => decide (p ≤ k / 2048))

private theorem batchFrom_eq (g : Fin 39) (p : ℕ) :
    batchFrom (inventory.val.filter (fun b => b.group == g)) p = batch g p := by
  simp only [batchFrom, List.find?_filter, batch, Bool.decide_and, Bool.decide_eq_true, Bool.and_assoc]

private def routedFrom (ss : List Shadow) (batches : List Batch) (g : Fin 39)
    (keep : Vector Bool 16) (t y : Word) : Bool :=
  let a := suggested ss g (number t y)
  let p := number (moved a t) (moved a y)
  keep.get a && ((batchFrom batches p).bind (fun b => b.selection p)).isSome

private theorem routedFrom_eq (ss : List Shadow) (g : Fin 39) (t y : Word) :
    routedFrom ss (inventory.val.filter (fun b => b.group == g)) g
      (Vector.ofFn (preserves g)) t y = routed ss g t y := by
  simp only [routedFrom, routed, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, batchFrom_eq]
  rfl

/-- Group the admissible ear words by shell word. The shape restrictions are
shared by all cores, and each core's zero-position test runs once per shell word. -/
private def shapeRows (e : Fin 3) : List (Vector ℕ 8 × List (Vector ℕ 8)) :=
  let ys := (wordList 2 8 e.val).map Vector.ofFn
  (wordList 4 8 (15 - e.val)).map fun raw =>
    let t := Vector.ofFn raw
    let positive := positivePositions t.get
    let ears := if 6 ≤ positive.length then ys.filter (fun y => shapeAllowed positive t.get y.get)
      else []
    (t, ears)

private theorem guard_eq (shape accepted : Bool) :
    (!shape || accepted) = (if shape then accepted else true) := by
  cases shape <;> rfl

private theorem verifyRows_eq (ss : List Shadow) (g : Fin 39) (e : Fin 3) :
    (shapeRows e).all (fun (t, ys) =>
      if zerosAllowed (zeroCounts Circle.CoreCatalogue.masks g) t.get then
        ys.all (fun y => routedFrom ss (inventory.val.filter (fun b => b.group == g)) g
          (Vector.ofFn (preserves g)) t.get y.get)
      else true) = verifyDomain ss g e := by
  simp only [shapeRows, List.all_map, Function.comp_def, verifyDomain, ← wordList_all,
    DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, routedFrom_eq]
  apply List.all_congr rfl
  intro t
  by_cases zeros : zerosAllowed (zeroCounts Circle.CoreCatalogue.masks g) t = true
  · simp only [allowed_eq, zeros, Bool.and_true, ite_true]
    by_cases enough : 6 ≤ (positivePositions t).length
    · simp only [ite_eq_left enough, decide_eq_true enough, Bool.true_and, List.all_filter,
        List.all_map, Function.comp_def, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, guard_eq]
    · simp only [ite_eq_right enough, decide_eq_false enough, Bool.false_and, Bool.false_eq_true,
        ite_false, List.all_nil]
      exact (List.all_eq_true.mpr (fun _ _ => rfl)).symm
  · have noZeros := Bool.eq_false_of_not_eq_true zeros
    simp only [allowed_eq, noZeros, Bool.and_false, Bool.false_eq_true, ite_false]
    exact (List.all_eq_true.mpr (fun _ _ => rfl)).symm

private def verifyCatalog (ss : List Shadow) (batches : List Batch) (masks : Array ℤ) : Bool :=
  let rows := Vector.ofFn shapeRows
  coreIds.all fun g =>
    let ownBatches := batches.filter (fun b => b.group == g)
    let counts := zeroCounts masks g
    let keep := Vector.ofFn (preserves g)
    (List.finRange 3).all fun e =>
      (rows.get e).all fun (t, ys) =>
        if zerosAllowed counts t.get then
          ys.all (fun y => routedFrom ss ownBatches g keep t.get y.get)
        else true

private theorem verifyCatalog_eq (ss : List Shadow) :
    verifyCatalog ss inventory.val Circle.CoreCatalogue.masks =
      coreIds.all (fun g => (List.finRange 3).all (verifyDomain ss g)) := by
  unfold verifyCatalog
  apply List.all_congr rfl
  intro g
  apply List.all_congr rfl
  intro e
  simpa only [DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn] using verifyRows_eq ss g e

set_option maxRecDepth 4096 in
private theorem catalog_checked :
    verifyCatalog tables inventory.val Circle.CoreCatalogue.masks = true := by native_decide

private theorem checked_group (g : Fin 39) (hg : g ∈ coreIds) :
    (List.finRange 3).all (verifyDomain tables g) = true := by
  have h := catalog_checked
  rw [verifyCatalog_eq] at h
  exact List.all_eq_true.mp h g hg

theorem checked16 : (List.finRange 3).all (verifyDomain tables 16)=true := checked_group 16 (by decide +kernel)
theorem checked17 : (List.finRange 3).all (verifyDomain tables 17)=true := checked_group 17 (by decide +kernel)
theorem checked18 : (List.finRange 3).all (verifyDomain tables 18)=true := checked_group 18 (by decide +kernel)
theorem checked19 : (List.finRange 3).all (verifyDomain tables 19)=true := checked_group 19 (by decide +kernel)
theorem checked20 : (List.finRange 3).all (verifyDomain tables 20)=true := checked_group 20 (by decide +kernel)
theorem checked23 : (List.finRange 3).all (verifyDomain tables 23)=true := checked_group 23 (by decide +kernel)
theorem checked25 : (List.finRange 3).all (verifyDomain tables 25)=true := checked_group 25 (by decide +kernel)
theorem checked26 : (List.finRange 3).all (verifyDomain tables 26)=true := checked_group 26 (by decide +kernel)
theorem checked31 : (List.finRange 3).all (verifyDomain tables 31)=true := checked_group 31 (by decide +kernel)
theorem checked32 : (List.finRange 3).all (verifyDomain tables 32)=true := checked_group 32 (by decide +kernel)
theorem checked33 : (List.finRange 3).all (verifyDomain tables 33)=true := checked_group 33 (by decide +kernel)
theorem checked34 : (List.finRange 3).all (verifyDomain tables 34)=true := checked_group 34 (by decide +kernel)
theorem checked35 : (List.finRange 3).all (verifyDomain tables 35)=true := checked_group 35 (by decide +kernel)
theorem checked36 : (List.finRange 3).all (verifyDomain tables 36)=true := checked_group 36 (by decide +kernel)
theorem checked37 : (List.finRange 3).all (verifyDomain tables 37)=true := checked_group 37 (by decide +kernel)
theorem checked38 : (List.finRange 3).all (verifyDomain tables 38)=true := checked_group 38 (by decide +kernel)

theorem coverage (k : Fin 39) (member : k∈coreIds) (e : Fin 3) : verifyDomain tables k e=true := by
  simp only [coreIds,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.all_eq_true.mp checked16 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked17 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked18 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked19 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked20 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked23 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked25 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked26 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked31 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked32 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked33 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked34 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked35 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked36 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked37 e (List.mem_finRange _)
  · exact List.all_eq_true.mp checked38 e (List.mem_finRange _)

end DiskCovering.N24.Lower.B15.Rings.Shadows
