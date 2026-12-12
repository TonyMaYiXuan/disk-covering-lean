module

public import DiskCovering.N26.Lower.Candidate.Incidence
public import DiskCovering.N26.Root.Frame
public import DiskCovering.Energy.Harmonic.DirichletResponse
public import DiskCovering.Exact.Matrix.FiniteQuadraticForm
meta import DiskCovering.N26.Lower.Candidate.Incidence
meta import DiskCovering.N26.Root.Frame
meta import DiskCovering.Energy.Harmonic.DirichletResponse
meta import DiskCovering.Exact.Matrix.FiniteQuadraticForm

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate
open DiskCovering.N26.Root (anchors)
open scoped BigOperators Matrix
open Energy.Harmonic.DirichletResponse

def touching (v u : Node) : Prop :=
  ∃ e : Rod, edge e = (v,u) ∨ edge e = (u,v)

instance (v u : Node) : Decidable (touching v u) := by unfold touching; infer_instance

def reached : Nat → Finset Node
  | 0 => anchors
  | k+1 =>
    let S := reached k
    S ∪ Finset.univ.filter fun v => ∃ u ∈ S, touching v u

private theorem reached_all : reached 6 = Finset.univ := by native_decide

private theorem ground_constants (g : Node → ℝ) (hc : ∀ e, g (edge e).1 = g (edge e).2)
    (ha : ∀ i, g (anchorNode i)=0) : ∀ v, g v = 0 := by
  have step (k : Nat) : ∀ v ∈ reached k, g v = 0 := by
    induction k with
    | zero =>
      intro v hv
      obtain ⟨i,rfl⟩ := (anchor_iff v).mp hv
      exact ha i
    | succ k ih =>
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact ih v hv
      · obtain ⟨u,hu,e,he⟩ := (Finset.mem_filter.mp hv).2
        have h := hc e
        rcases he with he | he
        · rw [he] at h
          exact h.trans (ih _ hu)
        · rw [he] at h
          exact h.symm.trans (ih _ hu)
  intro v
  apply step 6 v
  rw [reached_all]
  exact Finset.mem_univ v

noncomputable section

private def zeroExtend (f : Fin 46 → ℝ) : Node → ℝ :=
  fun i => Fin.addCases (motive := fun _ => ℝ) (fun _ : Anchor => 0) f i

private theorem freeInc_action (f : Fin 46 → ℝ) (e : Rod) :
    (∑ i, incidence edge e (Fin.natAdd 16 i) * f i) =
      zeroExtend f (edge e).1-zeroExtend f (edge e).2 := by
  have h := incidence_action edge e (zeroExtend f)
  rw [Fin.sum_univ_add (a := 16) (b := 46)] at h
  simpa [zeroExtend] using h

def groundedMatrix (w : Rod → ℝ) : Matrix (Fin 46) (Fin 46) ℝ :=
  freeLaplacian (a:=16) (f:=46) edge w

theorem grounded_unit (w : Rod → ℝ) (hw : ∀ e, 0 < w e) : IsUnit (groundedMatrix w) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b hab
  let f := a-b
  have hf : (groundedMatrix w).mulVec f = 0 := by
    change (groundedMatrix w).mulVec (a-b)=0
    rw [Matrix.mulVec_sub,hab,sub_self]
  have hrow (i : Fin 46) : ∑ j, groundedMatrix w i j * f j = 0 := congrFun hf i
  have hquad : Exact.Matrix.FiniteQuadraticForm.quad (groundedMatrix w) f = 0 := by
    unfold Exact.Matrix.FiniteQuadraticForm.quad
    apply Finset.sum_eq_zero
    intro i _
    calc
      _ = f i * ∑ j, groundedMatrix w i j * f j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hrow,mul_zero]
  have hg := Exact.Matrix.FiniteQuadraticForm.quad_gram_identity (groundedMatrix w)
    (fun e i => incidence edge e (Fin.natAdd 16 i)) w (fun _ _ => rfl) f
  simp_rw [freeInc_action] at hg
  have hdiff (e : Rod) : zeroExtend f (edge e).1 = zeroExtend f (edge e).2 := by
    have hnon (j : Rod) : 0 ≤ w j*(zeroExtend f (edge j).1-zeroExtend f (edge j).2)^2 :=
      mul_nonneg (hw j).le (sq_nonneg _)
    have hsum := hg.symm.trans hquad
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnon i)).mp hsum e
      (Finset.mem_univ e)
    rcases mul_eq_zero.mp hz with hw0 | hs
    · exact False.elim ((hw e).ne' hw0)
    · nlinarith
  have hground := ground_constants (zeroExtend f) hdiff (by simp [anchorNode,zeroExtend])
  apply sub_eq_zero.mp
  funext i
  simpa [f,zeroExtend] using hground (Fin.natAdd 16 i)

abbrev Extension := Matrix (Fin 46) Anchor ℝ

def canonicalExtension (w : Rod → ℝ) : Extension :=
  Exact.Matrix.HarmonicResponse.response (groundedMatrix w) (boundaryBlock edge w)

def SolvesDirichlet (w : Rod → ℝ) (T : Extension) : Prop :=
  groundedMatrix w * T + boundaryBlock edge w = 0

theorem canonical_solves (w : Rod → ℝ) (hw : ∀ e, 0 < w e) :
    SolvesDirichlet w (canonicalExtension w) :=
  Exact.Matrix.HarmonicResponse.response_equation _ _ (grounded_unit w hw)

end
end DiskCovering.N26.Lower.Candidate
