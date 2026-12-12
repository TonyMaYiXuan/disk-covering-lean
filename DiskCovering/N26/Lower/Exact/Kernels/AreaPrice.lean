module

public import DiskCovering.N26.Lower.Exact.Kernels.Schur
public import DiskCovering.Energy.Schur.OrientedSectorTransferKernel
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N26.Lower.Exact.Kernels.AreaPrice
open Geometry.Basic (cross)

open Energy.Schur.Exact.HermitianSchur
open DiskCovering.N26.Lower.Exact.Kernels.Schur (scale eval_scale eval_append)

variable {n : ℕ}

/-- Both endpoint orders are retained; reversing a single signed cross product changes its value. -/
def cycle (edges : List (Fin n × Fin n)) : Terms n :=
  Energy.Schur.OrientedSectorTransferKernel.areaTerms (1/2) edges

noncomputable def area (z : Fin n → Point) (edges : List (Fin n × Fin n)) : ℝ :=
  (edges.map fun (i,j) => Geometry.Basic.cross (z i) (z j) / 2).sum

theorem cycle_sound (z : Fin n → Point) (edges : List (Fin n × Fin n)) :
    eval z (cycle edges) = area z edges := by
  induction edges with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨i,j⟩ := h
    simp only [cycle, Energy.Schur.OrientedSectorTransferKernel.areaTerms, area, List.map_cons, List.sum_cons, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval] at ih ⊢
    rw [ih]
    push_cast
    ring

def chordTerms (edges : List (Fin n × Fin n)) : Terms n :=
  edges.map fun (i,j) => ((1/4 : ℚ), Atom.rod i j)

noncomputable def chordSum (z : Fin n → Point) (edges : List (Fin n × Fin n)) : ℝ :=
  (edges.map fun (i,j) => sqDist (z i) (z j)/4).sum

theorem chord_sound (z : Fin n → Point) (edges : List (Fin n × Fin n)) :
    eval z (chordTerms edges) = chordSum z edges := by
  induction edges with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨i,j⟩ := h
    simp only [chordTerms, chordSum, List.map_cons, List.sum_cons, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval] at ih ⊢
    rw [ih]
    push_cast
    ring

structure Source (n : ℕ) where
  pins : List (Fin n × Fin n)
  owners : List (Fin n × Fin n)
  selected : List (Fin n × Fin n)
  remainingCount : ℕ
  totalCount : ℕ

inductive Charge (n : ℕ) where
  | rod (i j : Fin n)
  | pinUnit (i : Fin n) (negative : Bool)
  | allFaces
  | remainingFaces
  deriving DecidableEq

abbrev Prices (n : ℕ) := List (ℕ × Charge n)

def u : ℚ := 234700091/1000000000
def perFace : ℚ := 1299038106/1000000000*u^2

def Source.row (s : Source n) : Charge n → DiskCovering.N26.Lower.Exact.Kernels.Schur.Row n
  | .rod i j => ⟨[(1,.rod i j)],u^2⟩
  | .pinUnit i neg => if neg then ⟨[(-1,.norm i)],-1⟩ else ⟨[(1,.norm i)],1⟩
  | .allFaces => ⟨cycle s.owners,s.totalCount*perFace⟩
  | .remainingFaces => ⟨cycle s.owners ++ scale (-1) (cycle s.selected),s.remainingCount*perFace⟩

def Source.form (s : Source n) : Prices n → Terms n
  | [] => []
  | (w,q)::tail => scale w (s.row q).terms ++ s.form tail

def Source.cost (s : Source n) : Prices n → ℚ
  | [] => 0
  | (w,q)::tail => w*(s.row q).upper + s.cost tail

def Source.target (s : Source n) (chord : ℚ) : Terms n :=
  cycle s.pins ++ scale chord (chordTerms s.pins)

def check (s : Source n) (den : ℕ) (chord lower : ℚ) (p : Prices n) : Bool :=
  decide (0 < den ∧ s.cost p < den*lower) &&
    Energy.Schur.Exact.HermitianSchur.check (s.form p ++ scale (-(den : ℚ)) (s.target chord))

def checkFast (s : Source n) (den : ℕ) (chord lower : ℚ) (p : Prices n) : Bool :=
  decide (0 < den ∧ s.cost p < den*lower) &&
    DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck (s.form p ++ scale (-(den : ℚ)) (s.target chord))

@[csimp] theorem check_eq_fast : @check = @checkFast := by
  funext n s den chord lower p
  simp only [check, checkFast, DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck_eq]

private theorem weighted_bound (s : Source n) (z : Fin n → Point) (p : Prices n)
    (valid : ∀ entry ∈ p, eval z (s.row entry.2).terms ≤ ((s.row entry.2).upper : ℝ)) :
    eval z (s.form p) ≤ (s.cost p : ℝ) := by
  induction p with
  | nil => simp [Source.form,Source.cost,eval]
  | cons pair tail ih =>
    obtain ⟨w,q⟩ := pair
    rw [Source.form, Source.cost, eval_append, eval_scale, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (valid (w,q) (.head _)) (Nat.cast_nonneg _))
      (ih fun a ha => valid a (.tail _ ha))

/-- Price inequalities are required only for the original rows with non-zero
stored multipliers. Equality of the pins' norms permits both signed prices. -/
theorem sound (s : Source n) (den : ℕ) (chord lower : ℚ) (p : Prices n)
    (passed : check s den chord lower p = true) (z : Fin n → Point)
    (valid : ∀ e ∈ p, eval z (s.row e.2).terms ≤ ((s.row e.2).upper : ℝ))
    (minimum : (lower : ℝ) ≤ area z s.pins+(chord : ℝ)*chordSum z s.pins) : False := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp passed
  have hd : 0 < den ∧ s.cost p < den*lower := of_decide_eq_true h₁
  have hb := Energy.Schur.Exact.HermitianSchur.check_sound _ h₂ z
  rw [eval_append,eval_scale,Source.target,eval_append,eval_scale,cycle_sound,chord_sound,
    Rat.cast_neg,Rat.cast_natCast] at hb
  have hc : (s.cost p : ℝ) < (den : ℝ)*(lower : ℝ) := by exact_mod_cast hd.2
  have hw := weighted_bound s z p valid
  have hm := mul_le_mul_of_nonneg_left minimum (Nat.cast_nonneg den : (0 : ℝ) ≤ den)
  linarith

end DiskCovering.N26.Lower.Exact.Kernels.AreaPrice
