module

public import DiskCovering.Exact.Matrix.SparseAccum
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Energy.Graph.RationalGramRemainder
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Bernstein

open scoped BigOperators
abbrev Index := Nat × Nat × Nat
abbrev Parser (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α
abbrev Triple := Int × Int × Int

structure Masks where
  radius : Nat
  plus : Nat
  minus : Nat
  deriving Inhabited
structure Mode where
  masks : Masks
  factor : Triple
  frequency : Array (Nat × Int)
  deriving Inhabited
structure Scalar where
  masks : Masks
  factors : Array Triple
  deriving Inhabited
structure ModeData where
  shift : Int
  lap : Int
  table : Array (Int × Int)
  hessian : Array Mode
  limits : Array Int
  scalars : Array Scalar
  deriving Inhabited

def pairInts : Parser (Int × Int) := do
  let a ← Exact.Certificate.CompactStream.readInt
  let b ← Exact.Certificate.CompactStream.readInt
  return (a,b)

def triple : Parser Triple := do
  let a ← Exact.Certificate.CompactStream.readInt
  let b ← Exact.Certificate.CompactStream.readInt
  let c ← Exact.Certificate.CompactStream.readInt
  return (a,b,c)

def readMasks : Parser Masks := do
  let r ← Exact.Certificate.CompactStream.readNat
  let p ← Exact.Certificate.CompactStream.readNat
  let n ← Exact.Certificate.CompactStream.readNat
  return ⟨r,p,n⟩

def readTerm : Parser (Nat × Int) := do
  let i ← Exact.Certificate.CompactStream.readNat
  let a ← Exact.Certificate.CompactStream.readInt
  return (i,a)

def readMode : Parser Mode := do
  let masks ← readMasks
  let factor ← triple
  let freq ← Exact.Certificate.CompactStream.readList readTerm
  return ⟨masks,factor,freq.toArray⟩

def readScalar : Parser Scalar := do
  let masks ← readMasks
  let cs ← Exact.Certificate.CompactStream.readMany triple 104
  return ⟨masks,cs.toArray⟩

def readModes : Parser ModeData := do
  let shift ← Exact.Certificate.CompactStream.readInt
  let lap ← Exact.Certificate.CompactStream.readInt
  let ts ← Exact.Certificate.CompactStream.readMany pairInts 48
  let hs ← Exact.Certificate.CompactStream.readMany readMode 7381
  let limits ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 104
  let ss ← Exact.Certificate.CompactStream.readMany readScalar 121
  return ⟨shift,lap,ts.toArray,hs.toArray,limits.toArray,ss.toArray⟩

def decodeModes (p : Exact.Certificate.CompactStream.Payload) : Option ModeData := Exact.Certificate.CompactStream.parse p readModes

def count (mask : Nat) (b : Index) : Nat :=
  (mask.testBit b.1).toNat + (mask.testBit b.2.1).toNat + (mask.testBit b.2.2).toNat

def weights (d : ModeData) (m : Masks) (b : Index) : Int × Int :=
  d.table.getD (16*m.radius + 4*count m.plus b + count m.minus b) (0,0)

def hessianFactor (d : ModeData) (b : Index) (m : Mode) : Int :=
  let t := weights d m.masks b
  m.factor.1*t.1 + m.factor.2.1*t.2 - m.factor.2.2*100000000

def upperProducts (m : Mode) : List (Nat × Int) :=
  m.frequency.toList.flatMap fun u => m.frequency.toList.filterMap fun v =>
    if u.1≤v.1 then some (15*u.1+v.1,u.2*v.2) else none

def scaledEntries (c : Int) (xs : List (Nat × Int)) :=
  xs.map (fun p => (p.1,c*p.2))

def initial (d : ModeData) := Array.ofFn (fun k : Fin 225 =>
  let i := k.val/15
  let j := k.val%15
  if i=j then -d.shift-2*d.lap else if i+1=j then d.lap else 0)

def hessianTable (d : ModeData) (b : Index) : Array Int :=
  let terms := (List.finRange 7381).flatMap fun i =>
    let m := d.hessian.getD i.val default
    scaledEntries (hessianFactor d b m) (upperProducts m)
  Exact.Matrix.SparseAccum.sparseFold (initial d) terms

def scalarFactor (d : ModeData) (b : Index) (m : Scalar) (k : Fin 104) : Int :=
  let w := weights d m.masks b
  let t := m.factors.getD k.val (0,0,0)
  t.1*w.1 + t.2.1*w.2 + t.2.2*100000000

def scalarTable (d : ModeData) (b : Index) : Array Int :=
  Array.ofFn (fun k : Fin 104 => ((List.finRange 121).map (fun i =>
    scalarFactor d b (d.scalars.getD i.val default) k)).sum)

abbrev I15 := Fin 15

def entry (a : Array Int) (i j : I15) : Int :=
  a.getD (15 * min i.val j.val + max i.val j.val) 0

def column (c : Array Int) (k i : I15) : Int :=
  if k ≤ i then c.getD (k.val*(31-k.val)/2 + i.val-k.val) 0 else 0

def remainder (a c : Array Int) (i j : I15) : Int :=
  entry a i j - ∑ k : I15, column c k i * column c k j

def DiagonalDominance {n : Nat} (matrix : Fin n → Fin n → Int) : Prop :=
  ∀ i : Fin n, (∑ j : Fin n, if i = j then 0 else |matrix i j|) ≤ matrix i i

instance {n : Nat} (matrix : Fin n → Fin n → Int) : Decidable (DiagonalDominance matrix) := by
  unfold DiagonalDominance
  infer_instance

def checkDiagonalDominance {n : Nat} (matrix : Fin n → Fin n → Int) : Bool :=
  decide (DiagonalDominance matrix)

theorem diagonalDominance_of_check {n : Nat} (matrix : Fin n → Fin n → Int)
    (h : checkDiagonalDominance matrix = true) : DiagonalDominance matrix := by
  rw [checkDiagonalDominance] at h
  exact of_decide_eq_true h

/-- Evaluate the 225 integer Gram remainders once before testing all diagonal budgets. -/
def checkGram (a c : Array Int) : Bool :=
  checkDiagonalDominance (Exact.Certificate.FiniteTable.materialize (remainder a c)).get

attribute [local irreducible] Exact.Certificate.FiniteTable.materialize Exact.Certificate.FiniteTable.FiniteMatrix.get remainder

theorem gram_sound (a c : Array Int) (h : checkGram a c = true) (x : I15 → ℝ) :
    0 ≤ Energy.Graph.GramDomination.quad (fun i j : I15 => (entry a i j : ℝ)) x := by
  rw [checkGram] at h
  have dominance := diagonalDominance_of_check (Exact.Certificate.FiniteTable.materialize (remainder a c)).get h
  rw [Exact.Certificate.FiniteTable.materialize_get] at dominance
  have hentry (i j : I15) : entry a i j = entry a j i := by
    unfold entry
    rw [min_comm i.val j.val, max_comm i.val j.val]
  have hsymm (i j : I15) : remainder a c i j = remainder a c j i := by
    have hsum :
        (∑ k : I15, column c k i * column c k j) =
          ∑ k : I15, column c k j * column c k i :=
      Finset.sum_congr rfl (fun k _ => mul_comm (column c k i) (column c k j))
    unfold remainder
    exact congrArg₂ (· - ·) (hentry i j) hsum
  let castRem : I15 → I15 → ℝ := fun i j => (remainder a c i j : ℝ)
  have hrow (i : I15) :
      (∑ j : I15, if i = j then 0 else |castRem i j|) ≤ castRem i i := by
    have bound := dominance i
    have lift : ((↑(∑ j : I15, if i = j then 0 else |remainder a c i j|)) : ℝ) ≤
        (remainder a c i i : ℝ) := Int.cast_le.mpr bound
    simpa only [castRem, Int.cast_sum, apply_ite, Int.cast_zero, Int.cast_abs] using lift
  have hrem : 0 ≤ Energy.Graph.GramDomination.quad castRem x :=
    Energy.Graph.RationalGramRemainder.real_dd_nonneg castRem
      (fun i j => congrArg (fun value : ℤ => (value : ℝ)) (hsymm i j)) hrow x
  let G : I15 → I15 → ℝ := fun i j =>
    ∑ k : I15, (column c k i : ℝ) * (column c k j : ℝ)
  have hg := Energy.Graph.GramDomination.quad_nonneg_of_gram G
    (fun k i : I15 => (column c k i : ℝ)) (fun _ : I15 => (1 : ℝ))
    (fun i j => by simp [G]) (fun _ => zero_le_one) x
  have he : castRem = (fun i j : I15 => (entry a i j : ℝ) - G i j) := by
    funext i j
    change (remainder a c i j : ℝ) = (entry a i j : ℝ) - G i j
    simp only [remainder, G, Int.cast_sub, Int.cast_sum, Int.cast_mul]
  rw [he, Energy.Graph.GramDomination.quad_sub (fun i j : I15 => (entry a i j : ℝ)) G] at hrem
  exact hg.trans (sub_nonneg.mp hrem)

structure Row where
  beta : Index
  columns : Array Int

def readRow : Parser Row := do
  let a ← Exact.Certificate.CompactStream.readNat
  let b ← Exact.Certificate.CompactStream.readNat
  let c ← Exact.Certificate.CompactStream.readNat
  let cols ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 120
  return ⟨(a,b,c),cols.toArray⟩

def coefficientCheck (d : ModeData) (r : Row) : Bool :=
  let a := hessianTable d r.beta
  let s := scalarTable d r.beta
  checkGram a r.columns && decide (∀ k : Fin 104, s.getD k.val 0 + 10000000000000000 ≤ d.limits.getD k.val 0)

def CoefficientBound (d : ModeData) (b : Index) : Prop :=
  (∀ x : I15 → ℝ, 0 ≤ Energy.Graph.GramDomination.quad (fun i j : I15 => (entry (hessianTable d b) i j : ℝ)) x) ∧
  (∀ k : Fin 104, (scalarTable d b).getD k.val 0 + 10000000000000000 ≤ d.limits.getD k.val 0)

attribute [local irreducible] hessianTable scalarTable checkGram

theorem coefficient_sound (d : ModeData) (r : Row) (h : coefficientCheck d r = true) :
    CoefficientBound d r.beta := by
  change (checkGram (hessianTable d r.beta) r.columns && decide (∀ k : Fin 104,
    (scalarTable d r.beta).getD k.val 0 + 10000000000000000 ≤ d.limits.getD k.val 0)) = true at h
  obtain ⟨hg, hs⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨gram_sound (hessianTable d r.beta) r.columns hg, of_decide_eq_true hs⟩

def indices : List Index :=
  (List.range 16).flatMap fun a => ((List.range 16).drop a).flatMap fun b =>
    ((List.range 16).drop b).map fun c => (a,b,c)

def blockCheck (d : ModeData) (offset width : Nat) (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  match Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readMany readRow width) with
  | none => false
  | some rows => decide (rows.map Row.beta = (indices.drop offset).take width) &&
      rows.all (coefficientCheck d)

abbrev CheckedBlock (d : ModeData) := {keys : List Index // ∀ i ∈ keys, CoefficientBound d i}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
def certifyBlock (d : ModeData) (offset width : Nat) (p : Exact.Certificate.CompactStream.Payload)
    (h : blockCheck d offset width p = true) : CheckedBlock d := by
  refine ⟨(indices.drop offset).take width, ?_⟩
  intro i hi
  cases hr : Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readMany readRow width) with
  | none => simp [blockCheck,hr] at h
  | some rows =>
    rw [blockCheck,hr] at h
    obtain ⟨hk,ha⟩ := Bool.and_eq_true_iff.mp h
    rw [← of_decide_eq_true hk] at hi
    obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hi
    exact coefficient_sound d r (List.all_eq_true.mp ha r hm)

end DiskCovering.N30.Lower.Candidate.Bernstein
