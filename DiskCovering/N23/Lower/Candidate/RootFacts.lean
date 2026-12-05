module

public import DiskCovering.N23.Lower.Candidate.RootAngles
public import DiskCovering.N23.Lower.Candidate.RootResponse
public import DiskCovering.N23.Lower.Candidate.Continuous

@[expose] public section

open DiskCovering.N23.Internal (radius centers)

/-! The continuous candidate data is instantiated by the unique algebraic
root.  Its harmonic realization is proved equal to the rotated physical
configuration by uniqueness of the actual Dirichlet system, coordinate by
coordinate.  Rounded response rows are absent from this equality. -/

namespace DiskCovering.N23.Candidate.RootFacts
open scoped BigOperators Matrix
open Network DirichletResponse
noncomputable section

def data : Continuous.Data where
  weight := RootResponse.weight
  response := RootResponse.response
  rootSimplex := RootAngles.rootSimplex

private theorem scalar_dirichlet_unique (f g : Fin (15+46) → ℝ)
    (hanchor : ∀ i : Anchor, f (Fin.castAdd 46 i) = g (Fin.castAdd 46 i))
    (hf : ∀ i : Free, (∑ u, laplacian edges RootResponse.weight (Fin.natAdd 15 i) u*f u) = 0)
    (hg : ∀ i : Free, (∑ u, laplacian edges RootResponse.weight (Fin.natAdd 15 i) u*g u) = 0) :
    f = g := by
  have hmul : RootResponse.L.mulVec (fun i : Free => f (Fin.natAdd 15 i)) =
      RootResponse.L.mulVec (fun i : Free => g (Fin.natAdd 15 i)) := by
    funext i
    have hf' := hf i
    have hg' := hg i
    rw [Fin.sum_univ_add] at hf' hg'
    have hb : (∑ j : Anchor,
        laplacian edges RootResponse.weight (Fin.natAdd 15 i) (Fin.castAdd 46 j)*
          f (Fin.castAdd 46 j)) =
        ∑ j : Anchor,
        laplacian edges RootResponse.weight (Fin.natAdd 15 i) (Fin.castAdd 46 j)*
          g (Fin.castAdd 46 j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hanchor j]
    change (∑ j : Free,
        laplacian edges RootResponse.weight (Fin.natAdd 15 i) (Fin.natAdd 15 j)*
          f (Fin.natAdd 15 j)) =
      ∑ j : Free,
        laplacian edges RootResponse.weight (Fin.natAdd 15 i) (Fin.natAdd 15 j)*
          g (Fin.natAdd 15 j)
    linarith only [hf',hg',hb]
  have he := (Matrix.mulVec_injective_iff_isUnit.mpr RootResponse.unit_and_error.1) hmul
  funext v
  refine Fin.addCases ?_ ?_ v
  · intro i
    exact hanchor i
  · intro i
    exact congrFun he i

/-- Positive same-root conductances have a unique extension of the fifteen
fixed anchors.  Invertibility is supplied by the actual rational residual
gate in RootResponse. -/
theorem dirichlet_unique (p q : Fin (15+46) → Point)
    (hanchor : ∀ i : Anchor, p (Fin.castAdd 46 i) = q (Fin.castAdd 46 i))
    (hp : ∀ i : Free, divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges RootResponse.weight p) (Fin.natAdd 15 i) = (0,0))
    (hq : ∀ i : Free, divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges RootResponse.weight q) (Fin.natAdd 15 i) = (0,0)) : p = q := by
  have hx : (fun v => (p v).1) = (fun v => (q v).1) := by
    apply scalar_dirichlet_unique
    · intro i
      exact congrArg Prod.fst (hanchor i)
    · intro i
      rw [laplacian_action]
      exact congrArg Prod.fst (hp i)
    · intro i
      rw [laplacian_action]
      exact congrArg Prod.fst (hq i)
  have hy : (fun v => (p v).2) = (fun v => (q v).2) := by
    apply scalar_dirichlet_unique
    · intro i
      exact congrArg Prod.snd (hanchor i)
    · intro i
      rw [laplacian_action]
      exact congrArg Prod.snd (hp i)
    · intro i
      rw [laplacian_action]
      exact congrArg Prod.snd (hq i)
  funext v
  exact Prod.ext (congrFun hx v) (congrFun hy v)

theorem flow_balance (x : Anchor → ℝ) (i : Free) :
    divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges data.weight (data.flow x)) (Fin.natAdd 15 i) = (0,0) := by
  exact DirichletResponse.response_balance edges RootResponse.weight RootResponse.response
    RootResponse.response_equation (AngleSimplex.angle x) i

theorem flow_eq_root : data.flow data.rootSimplex = RootAngles.rootReindexed := by
  apply dirichlet_unique
  · intro i
    exact (Continuous.flow_anchor data data.rootSimplex i).trans
      (RootAngles.root_reindexed_anchor i).symm
  · exact flow_balance data.rootSimplex
  · exact RootAngles.root_reindexed_free_balance

theorem flow_root_contact (e : Rod) :
    sqDist (data.flow data.rootSimplex (edges e).1)
      (data.flow data.rootSimplex (edges e).2) = radius^2 := by
  rw [flow_eq_root]
  exact RootAngles.root_reindexed_contact e

theorem flow_root_radial (i : Anchor) :
    let F := divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges data.weight (data.flow data.rootSimplex)) (Fin.castAdd 46 i)
    Real.cos (AngleSimplex.angle data.rootSimplex i)*F.2-
      Real.sin (AngleSimplex.angle data.rootSimplex i)*F.1 = 0 := by
  dsimp only
  rw [flow_eq_root]
  have h := RootAngles.root_reindexed_boundary_tangent i
  rw [RootAngles.root_reindexed_anchor] at h
  dsimp only [dot,Stationarity.tangent] at h
  change Real.cos (AngleSimplex.angle RootAngles.rootSimplex i)*
      (divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges RootStress.exactWeight RootAngles.rootReindexed)
          (Fin.castAdd 46 i)).2-
    Real.sin (AngleSimplex.angle RootAngles.rootSimplex i)*
      (divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges RootStress.exactWeight RootAngles.rootReindexed)
          (Fin.castAdd 46 i)).1 = 0
  nlinarith only [h]

/-- Every field is now supplied by the same exact root, contact matrix,
stress and Dirichlet response. -/
theorem facts : Continuous.RootFacts data radius where
  radius_pos := N23.radius_pos
  weight_nonneg := fun e => (RootStress.exactWeight_positive e).le
  weight_sum := RootStress.exactWeight_sum
  balance := RootResponse.response_equation
  simplex := RootAngles.rootSimplex_mem
  contact := flow_root_contact
  radial := flow_root_radial

theorem first_zero (h : Continuous.Direction → ℝ) :
    CosinePolynomial.first Continuous.frequency (Continuous.coefficient data radius)
      (Continuous.theta data.rootSimplex) h = 0 :=
  Continuous.root_first_zero data facts h

end
end DiskCovering.N23.Candidate.RootFacts
