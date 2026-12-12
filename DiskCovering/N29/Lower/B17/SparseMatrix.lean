module

public import DiskCovering.N29.Lower.B17.SwitchMatrix
public import DiskCovering.N29.Lower.B17.PriceTerms
public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[expose] public section

/-! The original rod prices and physical cycles of each retained row are
evaluated directly in the 85-node Hermitian form. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix
open Geometry.Basic (sqNorm)

open scoped BigOperators
open Energy.Graph.JointQuadraticForm
open DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

deriving instance DecidableEq for SparseRow

theorem nonneg_of_ldl {n : Nat} {A : QMatrix n}
    (h : Exact.Matrix.RationalLDL.check A = true) (x : Fin n → ℝ) : 0 ≤ qEval A x := by
  have hd := (Exact.Matrix.RationalLDL.check_sound A h).posSemidef.dotProduct_mulVec_nonneg x
  have same : qEval A x = dotProduct x ((Matrix.map A ((↑) : ℚ → ℝ)).mulVec x) := by
    simp only [qEval, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (A i j : ℝ) * x i * x j = x i * ((A i j : ℝ) * x j)
    ring
  rw [same]
  exact hd

def weighted (es : List Price) : List (Nat × Nat × Nat) :=
  es.map fun e => (e.start,e.stop,e.weight)

theorem energy_eq_of_weighted (p : Nat → Point) {a b : List Price} (h : weighted a = weighted b) :
    energy p a = energy p b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [weighted,energy]
  | cons e es ih =>
    cases b with
    | nil => simp [weighted] at h
    | cons f fs =>
      change (e.start,e.stop,e.weight)::weighted es = (f.start,f.stop,f.weight)::weighted fs at h
      obtain ⟨hf,hs⟩ := List.cons.inj h
      have ha : e.start = f.start := congrArg Prod.fst hf
      have hb : e.stop = f.stop := congrArg (fun t : Nat × Nat × Nat => t.2.1) hf
      have hw : e.weight = f.weight := congrArg (fun t : Nat × Nat × Nat => t.2.2) hf
      simp only [energy,ha,hb,hw,ih hs]

def diagonalMatrix (diag : List Int) : MatrixQ :=
  cycle fun i => times (diag.getD i.val 0) (normForm i.val)

def Shape (row : SparseRow) : Prop :=
  (∀ e ∈ sparsePrices row, e.start < 85 ∧ e.stop < 85) ∧
    (∑ i : Fin 17, row.diagonal.getD i.val 0) = row.diagonal.sum

instance (row : SparseRow) : Decidable (Shape row) := by unfold Shape; infer_instance

def check (row : SparseRow) : Bool := decide (Shape row) &&
  Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N29.Lower.B17.B17Unit22.PriceTerms.terms (sparsePrices row) row.scale row.ownerPrice row.diagonal)

theorem physical_lower {row : SparseRow} (hcheck : check row = true) (p : Nat → Point)
    (hu : ∀ i : Fin 17, sqNorm (p i.val) = 1) :
    (row.scale : ℝ)*cycleArea p 0 ≤
      energy p (sparsePrices row)+(row.ownerPrice : ℝ)*cycleArea p 17+(row.diagonal.sum : ℝ) := by
  obtain ⟨hshape,hpos⟩ := Bool.and_eq_true_iff.mp hcheck
  have shape : Shape row := of_decide_eq_true hshape
  exact DiskCovering.N29.Lower.B17.B17Unit22.PriceTerms.lower shape.1 shape.2 hpos p hu

def donorRow (pack : Packet) : SparseRow := sourceRows[pack.rowKeys.getD 0 61]!

def donorBinding (pack : Packet) : Bool :=
  let row := donorRow pack
  decide (row ∈ sourceRows.toList ∧ row.key ∉ retired ∧
    pack.priceScale = row.scale ∧ pack.diagonal = row.diagonal ∧
    pack.multipliers.getD 0 0 = row.ownerPrice ∧ weighted pack.priced = weighted (sparsePrices row))

end DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix
