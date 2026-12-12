module

public import DiskCovering.N29.Lower.Candidate.FlowBlockReplay
public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.Energy.Simplex.SimplexBernstein
public import Mathlib.Data.Sym.Card
meta import DiskCovering.N29.Lower.Candidate.FlowBlockReplay
meta import DiskCovering.Exact.Matrix.RationalLDL
meta import DiskCovering.Energy.Simplex.SimplexBernstein

@[expose] public section

/-! First complete colex block, including physical barycentric coordinates and the
contribution of the seven coefficients to the degree-six quadratic bound. -/
namespace DiskCovering.N29.Lower.Candidate.FlowBlock

open DiskCovering.N29.Lower.Candidate.FlowBlockData Energy.Simplex.SimplexBernstein
open scoped BigOperators Matrix

def stored : Array Int := coefficientWords.decode.getD #[]
def checkReplay : Bool := decide (stored.size = 7*136 ∧ replay = some stored)
def checkPivots : Bool := decide ((pivotWords.decode.getD #[]).size = 112 ∧
  integerPivots stored = some (pivotWords.decode.getD #[]))

theorem actual_replay : checkReplay = true := by native_decide
theorem actual_pivots : checkPivots = true := by native_decide

theorem matrices_from_rods : replay = some stored := by
  have checked := actual_replay
  unfold checkReplay at checked
  have h := of_decide_eq_true checked
  exact h.2

theorem pivots_from_rods :
    replay.bind integerPivots = some (pivotWords.decode.getD #[]) := by
  rw [matrices_from_rods, Option.bind_some]
  have checked := actual_pivots
  unfold checkPivots at checked
  have h := of_decide_eq_true checked
  exact h.2

/-- Independent exact rational LDL certifies positive definiteness of precisely
the shifted integer matrices already checked by the conservative pivot loop. -/
def rationalRow (a : Array Int) (k : Fin 7) : Matrix (Fin 16) (Fin 16) ℚ :=
  fun i j => (a.getD (k.val*136+upperSlot (min i.val j.val) (max i.val j.val)) 0 : ℚ) /
    (scale : ℚ)

def checkLDL : Bool := decide (∀ k : Fin 7, Exact.Matrix.RationalLDL.check (rationalRow stored k) = true)
theorem actual_ldl : checkLDL = true := by native_decide

/-- Use the modal assembly itself as the source, rather than using the stored
matrix as a second independent real object. -/
noncomputable def shiftedCoefficient (k : Fin 7) : Matrix (Fin 16) (Fin 16) ℝ :=
  (rationalRow (replay.getD #[]) k).map ((↑) : ℚ → ℝ)

theorem shiftedCoefficient_posDef (k : Fin 7) : (shiftedCoefficient k).PosDef := by
  have checked := actual_ldl
  unfold checkLDL at checked
  have h := of_decide_eq_true checked
  unfold shiftedCoefficient
  rw [matrices_from_rods, Option.getD_some]
  exact Exact.Matrix.RationalLDL.check_sound _ (h k)

theorem index_count : Fintype.card (Sym (Fin 17) 6) = 74613 := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  decide +kernel

/-- The global index is an unordered six-tuple in the physical 17-anchor order. -/
def blockIndex (k : Fin 7) : Sym (Fin 17) 6 :=
  Sym.mk (Multiset.replicate (6-k.val) 0 + Multiset.replicate k.val 1) (by
    simp only [Multiset.card_add, Multiset.card_replicate]
    omega)

theorem blockIndex_ones : ∀ k : Fin 7, (blockIndex k).val.count 1 = k.val := by decide +kernel

theorem blockIndex_injective : Function.Injective blockIndex := by
  intro k j heq
  apply Fin.ext
  simpa only [blockIndex_ones] using
    congrArg (fun t : Sym (Fin 17) 6 => t.val.count 1) heq

def blockSet : Finset (Sym (Fin 17) 6) := Finset.univ.image blockIndex

theorem blockSet_card : blockSet.card = 7 := by
  rw [blockSet, Finset.card_image_of_injective _ blockIndex_injective]
  simp

theorem remaining_card : (Finset.univ \ blockSet).card = 74606 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    index_count, blockSet_card]

noncomputable def cap : ℝ := 71150021 / 1000000000
noncomputable def bary (g : Fin 17 → ℝ) (i : Fin 17) : ℝ :=
  (cap-g i)/(17*cap-1)

theorem physical_to_simplex {g : Fin 17 → ℝ}
    (hc : ∀ i, g i ≤ cap) (hs : ∑ i, g i = 1) :
    (∀ i, 0 ≤ bary g i) ∧ ∑ i, bary g i = 1 := by
  have hden : 0 < 17*cap-1 := by norm_num [cap]
  constructor
  · intro i
    exact div_nonneg (sub_nonneg.mpr (hc i)) hden.le
  · simp only [bary, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, hs]
    simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hden]

noncomputable def blockWeight (g : Fin 17 → ℝ) (k : Fin 7) : ℝ :=
  simplexBernsteinWeight 6 (bary g) (blockIndex k)

private theorem weight_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (k : Sym ι d) :
    0 ≤ simplexBernsteinWeight d x k :=
  simplexBernsteinBasis_nonneg hx
    ⟨k, Finset.mem_sym_iff.mpr (fun i _ => Finset.mem_univ i)⟩

/-- Contribution of the actual seven degree-six coefficients after removing
I/10000, valid at every physical gap vector (including its boundary). -/
theorem physical_block_quadratic_nonneg {g : Fin 17 → ℝ}
    (hc : ∀ i, g i ≤ cap) (hs : ∑ i, g i = 1) (v : Fin 16 → ℝ) :
    0 ≤ ∑ k : Fin 7, blockWeight g k * quadraticForm (shiftedCoefficient k) v := by
  have hx := (physical_to_simplex hc hs).1
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg (weight_nonneg hx (blockIndex k))
  simpa [quadraticForm] using
    (shiftedCoefficient_posDef k).posSemidef.dotProduct_mulVec_nonneg v

end DiskCovering.N29.Lower.Candidate.FlowBlock
