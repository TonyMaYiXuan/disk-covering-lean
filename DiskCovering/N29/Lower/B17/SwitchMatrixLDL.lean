module

public import DiskCovering.N29.Lower.B17.SwitchMatrixData
public import DiskCovering.Energy.Graph.RationalGramRemainder
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.N29.Lower.B17.SwitchMatrixData
meta import DiskCovering.Energy.Graph.RationalGramRemainder
meta import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

/-! Realification of the full Gaussian-integer LDL proposal, before any node
elimination. All inner products are checked on real and imaginary coordinates
interleaved in the original order of the 85 physical points. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

open scoped BigOperators
open Energy.Graph.JointQuadraticForm
open DiskCovering.N29.Lower.B17.B17Unit22.SwitchData

abbrev Coord := Fin 170
abbrev MatrixQ := Energy.Graph.JointQuadraticForm.QMatrix 170

structure Tables where
  hr : Array Int
  hi : Array Int
  lr : Array Int
  li : Array Int
  pivots : Array Int

def tables (w : Witness) : Tables :=
  ⟨w.hr.decode.getD #[],w.hi.decode.getD #[],w.lr.decode.getD #[],
    w.li.decode.getD #[],w.d.decode.getD #[]⟩

def entry (re im : Array Int) (triangular : Bool) (i j : Coord) : Int :=
  let a := i.val / 2
  let b := j.val / 2
  let idx := if triangular then a*(a+1)/2+b else 85*a+b
  if triangular && decide (a < b) then 0
  else if i.val%2 = j.val%2 then re.getD idx 0
  else if i.val%2 = 0 then -(im.getD idx 0) else im.getD idx 0

def hEntry (t : Tables) := entry t.hr t.hi false
def lEntry (t : Tables) := entry t.lr t.li true
def pivot (t : Tables) (k : Coord) : Int := t.pivots.getD (k.val/2) 0

def gram (t : Tables) (i j : Coord) : Int :=
  ∑ k, pivot t k * lEntry t i k * lEntry t j k

def multiplier (w : Witness) : Int := (2:Int)^(3*w.bits)

def remEntry (w : Witness) (t : Tables) (i j : Coord) : Int :=
  multiplier w*hEntry t i j - gram t i j

structure Conditions (w : Witness) (t : Tables) : Prop where
  denPos : 0 < w.denominator
  positive : ∀ k, 0 < pivot t k
  symmetric : ∀ i j, remEntry w t i j = remEntry w t j i
  dominant : ∀ i, (∑ j, if i=j then 0 else |remEntry w t i j|) ≤ remEntry w t i i

def check (w : Witness) : Bool :=
  let t := tables w
  let r := Exact.Certificate.FiniteTable.materialize (remEntry w t)
  decide (0 < w.denominator ∧ t.hr.size=85^2 ∧ t.hi.size=85^2 ∧
    t.lr.size=85*86/2 ∧ t.li.size=85*86/2 ∧ t.pivots.size=85 ∧
    (∀ k, 0 < pivot t k) ∧ (∀ i j, r.get i j = r.get j i) ∧
    ∀ i, (∑ j, if i=j then 0 else |r.get i j|) ≤ r.get i i)

theorem conditions_of_check {w : Witness} (h : check w = true) : Conditions w (tables w) := by
  unfold check at h
  simp only [Exact.Certificate.FiniteTable.materialize_get, decide_eq_true_eq] at h
  exact ⟨h.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2⟩

def matrix (w : Witness) : MatrixQ :=
  fun i j => (hEntry (tables w) i j : ℚ)/w.denominator

theorem check_group0 : check DiskCovering.N29.Lower.B17.B17Unit22.SwitchData.group0 = true := by native_decide
theorem check_group1 : check DiskCovering.N29.Lower.B17.B17Unit22.SwitchData.group1 = true := by native_decide

theorem matrix_nonneg (w : Witness) (hc : check w = true) (x : Coord → ℝ) :
    0 ≤ qEval (matrix w) x := by
  let t := tables w
  have h : Conditions w t := conditions_of_check hc
  have hdd : 0 ≤ qEval (fun i j => (remEntry w t i j : ℚ)) x := by
    apply Energy.Graph.RationalGramRemainder.rational_dd_nonneg
    · intro i j
      exact_mod_cast h.symmetric i j
    · intro i
      have hd : ((∑ j, if i=j then (0:Int) else |remEntry w t i j| : Int) : ℚ) ≤
          (remEntry w t i i : ℚ) := by exact_mod_cast h.dominant i
      rw [Int.cast_sum] at hd
      convert hd using 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i=j <;> simp [hij, Int.cast_abs]
  have hgram : 0 ≤ qEval (fun i j => (gram t i j : ℚ)) x := by
    let col (k : Coord) (i : Coord) : ℚ := lEntry t i k
    have heq : (fun i j => (gram t i j : ℚ)) =
        (fun i j => ∑ k, (pivot t k : ℚ)*outer (col k) (col k) i j) := by
      funext i j
      simp only [gram, Int.cast_sum, Int.cast_mul, outer, col]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [heq,eval_sum]
    apply Finset.sum_nonneg
    intro k _
    rw [eval_smul,eval_outer_self]
    exact mul_nonneg (show (0:ℝ) ≤ (pivot t k : ℚ) by exact_mod_cast (h.positive k).le)
      (sq_nonneg _)
  let scale : ℚ := (multiplier w : ℚ)*w.denominator
  have hs : 0 < (scale : ℝ) := by
    have hd : (0:ℚ) < w.denominator := by exact_mod_cast h.denPos
    have hm' : (0:Int) < multiplier w := by unfold multiplier; positivity
    have hm : (0:ℚ) < (multiplier w : ℚ) := by exact_mod_cast hm'
    exact Rat.cast_pos.mpr (show 0 < scale from mul_pos hm hd)
  have heq : (fun i j => scale * matrix w i j) =
      (fun i j => (remEntry w t i j : ℚ)+(gram t i j : ℚ)) := by
    funext i j
    have hd : (w.denominator : ℚ) ≠ 0 := by exact_mod_cast h.denPos.ne'
    simp only [remEntry,Int.cast_sub,Int.cast_mul,sub_add_cancel,scale,matrix,t]
    field_simp [hd]
  have hsum := add_nonneg hdd hgram
  rw [← eval_add, ← heq,eval_smul] at hsum
  exact nonneg_of_mul_nonneg_right hsum hs

end DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix
