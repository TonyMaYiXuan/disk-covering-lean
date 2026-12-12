module

public import DiskCovering.Energy.Analytic.CosineBoxCertificate
public import DiskCovering.Exact.Certificate.FiniteBucketCheck

@[expose] public section

/-! Exhaustive frontier blocks for the six-disk angle trees, reusing the
shared `CosineBoxCertificate.Lookup` direct trigonometric table index.
No actual matrix or angle domain is unfolded in the frontier proofs; Fan,
Path and Ears consume the same lookup theorem and the same frontier theorem. -/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Fast

open scoped BigOperators
open DiskCovering.Exact Exact.Certificate Exact.Interval
open Energy.Analytic.Exact.CosineBoxCertificate
open Exact.Interval.GapAngleBox

abbrev Lookup := Energy.Analytic.Exact.CosineBoxCertificate.Lookup

abbrev makeLookup (rows : Array TrigRow) (scale limit : Nat) : Lookup :=
  Energy.Analytic.Exact.CosineBoxCertificate.makeLookup rows scale limit

abbrev envelope (lookup : Lookup) {n : ℕ} (t : Term)
    (b : GapAngleBox n) (sumLo sumHi : ℚ) : Envelope :=
  lookup.envelope t b sumLo sumHi

theorem envelope_eq (lookup : Lookup) (hc : lookup.check = true)
    {n : ℕ} (t : Term) (b : GapAngleBox n) (sumLo sumHi : ℚ) :
    envelope lookup t b sumLo sumHi =
      Energy.Analytic.Exact.CosineBoxCertificate.envelope lookup.rows.toList t b sumLo sumHi :=
  lookup.envelope_eq hc t b sumLo sumHi

abbrev leafCheck (lookup : Lookup) {n m : ℕ} (terms : Fin m → Term)
    (b : GapAngleBox n) (sumLo sumHi target : ℚ) : Bool :=
  lookup.leafCheck terms b sumLo sumHi target

theorem leafCheck_eq (lookup : Lookup) (hc : lookup.check = true)
    {n m : ℕ} (terms : Fin m → Term) (b : GapAngleBox n)
    (sumLo sumHi target : ℚ) :
    leafCheck lookup terms b sumLo sumHi target =
      leafCheckCached lookup.rows.toList terms b sumLo sumHi target :=
  lookup.leafCheck_eq_cached hc terms b sumLo sumHi target

abbrev treeCheck (lookup : Lookup) {n m : ℕ} (terms : Fin m → Term)
    (sumLo sumHi target : ℚ) : Tree n → GapAngleBox n → Bool :=
  lookup.treeCheck terms sumLo sumHi target

theorem treeCheck_eq (lookup : Lookup) (hc : lookup.check = true)
    {n m : ℕ} (terms : Fin m → Term) (sumLo sumHi target : ℚ)
    (tree : Tree n) (b : GapAngleBox n) :
    treeCheck lookup terms sumLo sumHi target tree b =
      tree.checkCached lookup.rows.toList terms sumLo sumHi target b :=
  lookup.treeCheck_eq_cached hc terms sumLo sumHi target tree b

structure Task (n : ℕ) where
  tree : Tree n
  box : GapAngleBox n

/-- A frontier keeps both closed children at every split.  Empty boxes are
removed only by the same `tightenOnce?` used by the original checker. -/
def frontier {n : ℕ} (sumLo sumHi : ℚ) : Nat → Tree n → GapAngleBox n → List (Task n)
  | 0,tree,b => [⟨tree,b⟩]
  | _+1,.leaf,b => [⟨.leaf,b⟩]
  | depth+1,.split i l r,b => match tightenOnce? b sumLo sumHi with
    | none => []
    | some tight =>
      let cached := materializeBox tight
      frontier sumLo sumHi depth l (leftBox cached i) ++
        frontier sumLo sumHi depth r (rightBox cached i)

def acceptTask (lookup : Lookup) {n m : ℕ} (terms : Fin m → Term)
    (sumLo sumHi target : ℚ) (task : Task n) : Bool :=
  treeCheck lookup terms sumLo sumHi target task.tree task.box

theorem frontier_all (lookup : Lookup) {n m : ℕ} (terms : Fin m → Term)
    (sumLo sumHi target : ℚ) (depth : Nat) (tree : Tree n) (b : GapAngleBox n) :
    (frontier sumLo sumHi depth tree b).all
      (acceptTask lookup terms sumLo sumHi target) =
      treeCheck lookup terms sumLo sumHi target tree b := by
  induction depth generalizing tree b with
  | zero => simp [frontier,acceptTask]
  | succ depth ih =>
      cases tree with
      | leaf => simp [frontier,acceptTask]
      | split i l r =>
          cases ht : tightenOnce? b sumLo sumHi with
          | none => simp [frontier,treeCheck,Energy.Analytic.Exact.CosineBoxCertificate.Lookup.treeCheck,ht]
          | some tight => simp [frontier,treeCheck,Energy.Analytic.Exact.CosineBoxCertificate.Lookup.treeCheck,ht,List.all_append,ih]

def bucket {n : ℕ} (task : Task n × Nat) : Fin 8 :=
  ⟨task.2 % 8,Nat.mod_lt _ (by decide)⟩

def blockCheck (lookup : Lookup) {n m : ℕ} (terms : Fin m → Term)
    (sumLo sumHi target : ℚ) (tree : Tree n) (b : GapAngleBox n) : Fin 8 → Bool :=
  Exact.Certificate.FiniteBucketCheck.check ((frontier sumLo sumHi 14 tree b).zipIdx) bucket
    (fun task => acceptTask lookup terms sumLo sumHi target task.1)

theorem check_of_blocks (lookup : Lookup) {n m : ℕ} (terms : Fin m → Term)
    (sumLo sumHi target : ℚ) (tree : Tree n) (b : GapAngleBox n)
    (h : ∀ i, blockCheck lookup terms sumLo sumHi target tree b i = true) :
    treeCheck lookup terms sumLo sumHi target tree b = true := by
  have hall : (List.finRange 8).all
      (blockCheck lookup terms sumLo sumHi target tree b) = true := by
    apply List.all_eq_true.mpr
    intro i _
    exact h i
  unfold blockCheck at hall
  rw [Exact.Certificate.FiniteBucketCheck.check_all] at hall
  have heq : (((frontier sumLo sumHi 14 tree b).zipIdx).all
      (fun task => acceptTask lookup terms sumLo sumHi target task.1)) =
      (frontier sumLo sumHi 14 tree b).all
        (acceptTask lookup terms sumLo sumHi target) := by
    change ((frontier sumLo sumHi 14 tree b).zipIdx.all
      (acceptTask lookup terms sumLo sumHi target ∘ Prod.fst)) = _
    rw [← List.all_map (f := Prod.fst), List.zipIdx_map_fst]
  rw [heq,frontier_all] at hall
  exact hall

end DiskCovering.N21.Lower.Classification.SixDisk.Fast
