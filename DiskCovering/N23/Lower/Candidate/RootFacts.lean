module

public import DiskCovering.N23.Lower.Candidate.RootAngles
public import DiskCovering.N23.Lower.Candidate.RootResponse
public import DiskCovering.N23.Lower.Candidate.Continuous

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! The continuous candidate data is instantiated by the unique algebraic
root.  Its harmonic realization is proved equal to the rotated physical
configuration by uniqueness of the actual Dirichlet system, coordinate by
coordinate.  Rounded response rows are absent from this equality. -/

namespace DiskCovering.N23.Lower.Candidate.RootFacts
open Root (radius_pos)
open Geometry.Basic (dot)
open Energy.Graph (divergence weightedForce)
open scoped BigOperators Matrix
open DiskCovering.N23.Lower.Candidate.Network Energy.Harmonic.DirichletResponse
noncomputable section

def data : DiskCovering.N23.Lower.Candidate.Continuous.Data where
  weight := DiskCovering.N23.Lower.Candidate.RootResponse.weight
  response := DiskCovering.N23.Lower.Candidate.RootResponse.response
  rootSimplex := DiskCovering.N23.Lower.Candidate.RootAngles.rootSimplex

private theorem scalar_dirichlet_unique (f g : Fin (15+46) → ℝ)
    (hanchor : ∀ i : Anchor, f (Fin.castAdd 46 i) = g (Fin.castAdd 46 i))
    (hf : ∀ i : Free, (∑ u, laplacian edges DiskCovering.N23.Lower.Candidate.RootResponse.weight (Fin.natAdd 15 i) u*f u) = 0)
    (hg : ∀ i : Free, (∑ u, laplacian edges DiskCovering.N23.Lower.Candidate.RootResponse.weight (Fin.natAdd 15 i) u*g u) = 0) :
    f = g := by
  have hmul : DiskCovering.N23.Lower.Candidate.RootResponse.L.mulVec (fun i : Free => f (Fin.natAdd 15 i)) =
      DiskCovering.N23.Lower.Candidate.RootResponse.L.mulVec (fun i : Free => g (Fin.natAdd 15 i)) := by
    funext i
    have hf' := hf i
    have hg' := hg i
    rw [Fin.sum_univ_add] at hf' hg'
    have hb : (∑ j : Anchor,
        laplacian edges DiskCovering.N23.Lower.Candidate.RootResponse.weight (Fin.natAdd 15 i) (Fin.castAdd 46 j)*
          f (Fin.castAdd 46 j)) =
        ∑ j : Anchor,
        laplacian edges DiskCovering.N23.Lower.Candidate.RootResponse.weight (Fin.natAdd 15 i) (Fin.castAdd 46 j)*
          g (Fin.castAdd 46 j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hanchor j]
    change (∑ j : Free,
        laplacian edges DiskCovering.N23.Lower.Candidate.RootResponse.weight (Fin.natAdd 15 i) (Fin.natAdd 15 j)*
          f (Fin.natAdd 15 j)) =
      ∑ j : Free,
        laplacian edges DiskCovering.N23.Lower.Candidate.RootResponse.weight (Fin.natAdd 15 i) (Fin.natAdd 15 j)*
          g (Fin.natAdd 15 j)
    linarith only [hf',hg',hb]
  have he := (Matrix.mulVec_injective_iff_isUnit.mpr DiskCovering.N23.Lower.Candidate.RootResponse.unit_and_error.1) hmul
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
      (weightedForce edges DiskCovering.N23.Lower.Candidate.RootResponse.weight p) (Fin.natAdd 15 i) = (0,0))
    (hq : ∀ i : Free, divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges DiskCovering.N23.Lower.Candidate.RootResponse.weight q) (Fin.natAdd 15 i) = (0,0)) : p = q := by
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
  exact Energy.Harmonic.DirichletResponse.response_balance edges DiskCovering.N23.Lower.Candidate.RootResponse.weight DiskCovering.N23.Lower.Candidate.RootResponse.response
    DiskCovering.N23.Lower.Candidate.RootResponse.response_equation (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle x) i

theorem flow_eq_root : data.flow data.rootSimplex = DiskCovering.N23.Lower.Candidate.RootAngles.rootReindexed := by
  apply dirichlet_unique
  · intro i
    exact (DiskCovering.N23.Lower.Candidate.Continuous.flow_anchor data data.rootSimplex i).trans
      (DiskCovering.N23.Lower.Candidate.RootAngles.root_reindexed_anchor i).symm
  · exact flow_balance data.rootSimplex
  · exact DiskCovering.N23.Lower.Candidate.RootAngles.root_reindexed_free_balance

theorem flow_root_contact (e : Rod) :
    sqDist (data.flow data.rootSimplex (edges e).1)
      (data.flow data.rootSimplex (edges e).2) = radius^2 := by
  rw [flow_eq_root]
  exact DiskCovering.N23.Lower.Candidate.RootAngles.root_reindexed_contact e

theorem flow_root_radial (i : Anchor) :
    let F := divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges data.weight (data.flow data.rootSimplex)) (Fin.castAdd 46 i)
    Real.cos (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle data.rootSimplex i)*F.2-
      Real.sin (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle data.rootSimplex i)*F.1 = 0 := by
  dsimp only
  rw [flow_eq_root]
  have h := DiskCovering.N23.Lower.Candidate.RootAngles.root_reindexed_boundary_tangent i
  rw [DiskCovering.N23.Lower.Candidate.RootAngles.root_reindexed_anchor] at h
  dsimp only [dot,Energy.Graph.Stationarity.tangent] at h
  change Real.cos (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle DiskCovering.N23.Lower.Candidate.RootAngles.rootSimplex i)*
      (divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges DiskCovering.N23.Lower.Candidate.RootStress.exactWeight DiskCovering.N23.Lower.Candidate.RootAngles.rootReindexed)
          (Fin.castAdd 46 i)).2-
    Real.sin (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle DiskCovering.N23.Lower.Candidate.RootAngles.rootSimplex i)*
      (divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges DiskCovering.N23.Lower.Candidate.RootStress.exactWeight DiskCovering.N23.Lower.Candidate.RootAngles.rootReindexed)
          (Fin.castAdd 46 i)).1 = 0
  nlinarith only [h]

/-- Every field is now supplied by the same exact root, contact matrix,
stress and Dirichlet response. -/
theorem facts : DiskCovering.N23.Lower.Candidate.Continuous.RootFacts data radius where
  radius_pos := Root.radius_pos
  weight_nonneg := fun e => (DiskCovering.N23.Lower.Candidate.RootStress.exactWeight_positive e).le
  weight_sum := DiskCovering.N23.Lower.Candidate.RootStress.exactWeight_sum
  balance := DiskCovering.N23.Lower.Candidate.RootResponse.response_equation
  simplex := DiskCovering.N23.Lower.Candidate.RootAngles.rootSimplex_mem
  contact := flow_root_contact
  radial := flow_root_radial

theorem first_zero (h : DiskCovering.N23.Lower.Candidate.Continuous.Direction → ℝ) :
    Energy.Analytic.CosinePolynomial.first DiskCovering.N23.Lower.Candidate.Continuous.frequency (DiskCovering.N23.Lower.Candidate.Continuous.coefficient data radius)
      (DiskCovering.N23.Lower.Candidate.Continuous.theta data.rootSimplex) h = 0 :=
  DiskCovering.N23.Lower.Candidate.Continuous.root_first_zero data facts h

end
end DiskCovering.N23.Lower.Candidate.RootFacts
