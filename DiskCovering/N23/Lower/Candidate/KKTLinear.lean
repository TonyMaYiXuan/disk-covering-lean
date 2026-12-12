module

public import DiskCovering.N23.Lower.Candidate.Constraints
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! A constructive completion of the normalized 46-by-38 multiplier
system. It uses the original selected 38 rows and eight verified left-null
vectors. Thus the last eight equations are proved by an eight-dimensional
linear identity, never inferred from a tiny floating residual. -/
namespace DiskCovering.N23.Lower.Candidate.KKTLinear
open scoped BigOperators Matrix

variable {S O V : Type*} [Fintype S] [Fintype O] [Fintype V]
  [DecidableEq S] [DecidableEq O] [DecidableEq V]

def selected (split : S ⊕ O ≃ V) (A : Matrix V S ℝ) : Matrix S S ℝ :=
  fun i j => A (split (Sum.inl i)) j

def remaining (split : S ⊕ O ≃ V) (N : Matrix O V ℝ) : Matrix O O ℝ :=
  fun i j => N i (split (Sum.inr j))

def solution (split : S ⊕ O ≃ V) (B : Matrix S S ℝ) (b : V → ℝ) : S → ℝ :=
  B.mulVec (fun i => b (split (Sum.inl i)))

omit [DecidableEq S] [DecidableEq O] [DecidableEq V] in
theorem sum_split (split : S ⊕ O ≃ V) (f : V → ℝ) :
    (∑ v, f v) = (∑ i : S, f (split (Sum.inl i)))+
      ∑ j : O, f (split (Sum.inr j)) := by
  rw [← Equiv.sum_comp split]
  exact Fintype.sum_sum_type _

omit [DecidableEq V] in
/-- An invertible selected minor plus eight independent left-null
functionals upgrades a selected-row solution to the entire true system. -/
theorem full_system (split : S ⊕ O ≃ V) (A : Matrix V S ℝ)
    (B : Matrix S S ℝ) (N : Matrix O V ℝ) (Qinv : Matrix O O ℝ) (b : V → ℝ)
    (hselected : selected split A*B = 1)
    (hleft : N*A = 0) (htarget : N.mulVec b = 0)
    (hremaining : Qinv*remaining split N = 1) :
    A.mulVec (solution split B b) = b := by
  let w := solution split B b
  let residual : V → ℝ := b-A.mulVec w
  have hs : ∀ i : S, residual (split (Sum.inl i)) = 0 := by
    have hm := congrArg (fun M : Matrix S S ℝ =>
      M.mulVec (fun i => b (split (Sum.inl i)))) hselected
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec] at hm
    have hi (i : S) := congrFun hm i
    intro i
    change b (split (Sum.inl i))-
      (selected split A).mulVec (solution split B b) i = 0
    exact sub_eq_zero.mpr (hi i).symm
  have hn : N.mulVec residual = 0 := by
    change N.mulVec (b-A.mulVec w) = 0
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,htarget,hleft,Matrix.zero_mulVec,sub_self]
  have hsmall : (remaining split N).mulVec
      (fun j => residual (split (Sum.inr j))) = 0 := by
    funext i
    have hi := congrFun hn i
    change (∑ v, N i v*residual v) = 0 at hi
    rw [sum_split split] at hi
    change (∑ j, N i (split (Sum.inr j))*residual (split (Sum.inr j))) = 0
    simpa only [hs,mul_zero,Finset.sum_const_zero,zero_add] using hi
  have hz : (fun j => residual (split (Sum.inr j))) = 0 := by
    have hm := congrArg (fun z => Qinv.mulVec z) hsmall
    rw [Matrix.mulVec_mulVec,hremaining,Matrix.one_mulVec,Matrix.mulVec_zero] at hm
    exact hm
  have hall : residual = 0 := by
    funext v
    obtain ⟨i,rfl⟩ := split.surjective v
    rcases i with i | j
    · exact hs i
    · exact congrFun hz j
  funext v
  have hv := congrFun hall v
  change b v-A.mulVec w v = 0 at hv
  exact (sub_eq_zero.mp hv).symm

/-- The canonical residual projector supplies exact left-null vectors.
Its transpose can be projected into the reflection-odd subspace before
combining five of them with the three true chart tangents. -/
def restriction (split : S ⊕ O ≃ V) : Matrix S V ℝ :=
  fun i v => if split (Sum.inl i) = v then 1 else 0

def residualProjector (split : S ⊕ O ≃ V) (A : Matrix V S ℝ)
    (B : Matrix S S ℝ) : Matrix V V ℝ :=
  1-A*B*restriction split

omit [Fintype S] [Fintype O] [DecidableEq S] [DecidableEq O] in
theorem restriction_mul (split : S ⊕ O ≃ V) (A : Matrix V S ℝ) :
    restriction split*A = selected split A := by
  ext i j
  simp [restriction,selected,Matrix.mul_apply]

omit [Fintype O] [DecidableEq O] in
theorem projector_left_null (split : S ⊕ O ≃ V) (A : Matrix V S ℝ)
    (B : Matrix S S ℝ) (hB : B*selected split A = 1) :
    residualProjector split A B*A = 0 := by
  rw [residualProjector,Matrix.sub_mul,Matrix.one_mul]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,restriction_mul,hB,
    Matrix.mul_one,sub_self]

omit [Fintype O] [DecidableEq O] [DecidableEq V] in
/-- If reflection preserves the equation columns, an odd projection of
any left-null vector is again left-null. -/
theorem odd_left_null {C : Type*} [Fintype C] [DecidableEq C]
    (A : Matrix V C ℝ) (D : Matrix V V ℝ) (P : Matrix C C ℝ)
    (N : Matrix O V ℝ) (hN : N*A = 0) (hD : D*A = A*P) :
    (N-N*D)*A = 0 := by
  rw [Matrix.sub_mul,Matrix.mul_assoc,hD,← Matrix.mul_assoc,hN]
  simp

omit [Fintype O] [DecidableEq O] [DecidableEq V] in
/-- The normalization target is reflection-even; every odd left-null
vector therefore annihilates it without a numerical equality test. -/
theorem odd_target_zero (N : Matrix O V ℝ) (D : Matrix V V ℝ) (b : V → ℝ)
    (hb : D.mulVec b = b) : (N-N*D).mulVec b = 0 := by
  rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,hb,sub_self]

end DiskCovering.N23.Lower.Candidate.KKTLinear
