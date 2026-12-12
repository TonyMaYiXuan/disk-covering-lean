module

public import DiskCovering.N16.Root.StressSemantics
public import DiskCovering.N16.Root.Interface
public import DiskCovering.N16.Lower.Candidate.FullAngleInterface
public import DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface
public import DiskCovering.N16.Lower.Candidate.QuinticCurvatureBudget
public import DiskCovering.N16.Lower.Candidate.QuinticMatrixBindingTransport
public import DiskCovering.N16.Lower.Candidate.QuinticModeRounding
public import DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis
public import DiskCovering.N16.Lower.Candidate.QuinticScalarResponseBridge
public import DiskCovering.N16.Lower.Candidate.QuinticFourierCompleteBinding
public import DiskCovering.N16.Root.GeometryFacts
public import DiskCovering.Energy.Analytic.CosinePolynomial
public import DiskCovering.Energy.Analytic.CosineGrouping
public import DiskCovering.Energy.Harmonic.TargetVarianceAnalysis
public import DiskCovering.Energy.Harmonic.TargetVarianceDifferential
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.VarianceGap
open Energy.Harmonic (targetVarianceGap targetVarianceGap_deriv_of_contacts_zero targetVarianceGap_zero_of_contacts)
open Energy.Graph (divergence scalarDivergence weightedForce)
open Geometry.Basic (cross dot vsmul vsub)



open DiskCovering.N16.Root

open scoped BigOperators Matrix
open DiskCovering
open Energy.Analytic.CosinePolynomial
open Energy.Harmonic.HarmonicFourier
open Root DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Lower.Candidate.Extension
open DiskCovering.N16.Lower.Candidate.FullAngleInterface
open DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface
open DiskCovering.N16.Lower.Candidate.QuinticCurvatureBudget
open DiskCovering.N16.Lower.Candidate.QuinticMatrixBindingTransport
open DiskCovering.N16.Lower.Candidate.QuinticModeRounding
open DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis
open DiskCovering.N16.Lower.Candidate.QuinticPolarPrelude
open DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics
open DiskCovering.N16.Lower.Candidate.QuinticSemantics
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticFourierCompleteBinding
open DiskCovering.N16.Lower.Candidate.QuinticCanonicalBinding
open DiskCovering.N16.Lower.Candidate.QuinticDirectModeBinding
open DiskCovering.N16.Lower.Candidate.QuinticFourierSemantics
open DiskCovering.N16.Lower.Candidate.QuinticModeIndexBinding
open DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast

noncomputable section

private theorem gap_line_segment (a b : DiskCovering.N16.Lower.Candidate.Angle) (t : ℝ)
    (i : DiskCovering.N16.Lower.Candidate.Anchor) :
    DiskCovering.N16.Lower.Candidate.gap (Energy.Analytic.CosinePolynomial.line a (b-a) t) i =
      (1-t) * DiskCovering.N16.Lower.Candidate.gap a i + t * DiskCovering.N16.Lower.Candidate.gap b i := by
  fin_cases i <;> simp [Energy.Analytic.CosinePolynomial.line, DiskCovering.N16.Lower.Candidate.gap,
    DiskCovering.N16.Lower.Candidate.extendedAngle] <;> ring

private theorem ordered_line_segment {a b : DiskCovering.N16.Lower.Candidate.Angle}
    (ha : DiskCovering.N16.Lower.Candidate.OrderedDomain a) (hb : DiskCovering.N16.Lower.Candidate.OrderedDomain b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    DiskCovering.N16.Lower.Candidate.OrderedDomain (Energy.Analytic.CosinePolynomial.line a (b-a) t) := by
  refine ⟨?_, ?_⟩
  · simp [Energy.Analytic.CosinePolynomial.line, ha.1, hb.1]
  · intro i
    rw [gap_line_segment]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (ha.2 i).1)
        (mul_nonneg ht.1 (hb.2 i).1)
    · have hcap := (ha.2 i).2
      have hcap' := (hb.2 i).2
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hcap),
        mul_nonneg ht.1 (sub_nonneg.mpr hcap')]

private theorem actual_realization_eq_star
    (root : RootFiniteFacts) (balance : RootBalanceFacts) :
    DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles = DiskCovering.N16.Lower.Candidate.star := by
  have hstress := Root.root_stress_goal_of_facts root balance
  have hunit := (DiskCovering.N16.Lower.Candidate.Extension.actual_response_bounds root).1
  have hcoordinate : ∀ (coord : Point → ℝ),
      coord = Prod.fst ∨ coord = Prod.snd →
      (fun v => coord (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles v)) =
        (fun v => coord (DiskCovering.N16.Lower.Candidate.star v)) := by
    intro coord hcoord
    rcases hcoord with rfl | rfl
    · let d : DiskCovering.N16.Lower.Candidate.Node → ℝ := fun v =>
        (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles v).1 -
          (DiskCovering.N16.Lower.Candidate.star v).1
      have hdAnchor (j : DiskCovering.N16.Lower.Candidate.Anchor) : d (DiskCovering.N16.Lower.Candidate.anchorNode j) = 0 := by
        dsimp [d]
        rw [DiskCovering.N16.Lower.Candidate.Extension.realization_anchors,
          DiskCovering.N16.Root.star_geometry_actual.2.2.1 j,
          DiskCovering.N16.Lower.Candidate.star_anchor_index]
        simp
      have hscalarSub (f g : DiskCovering.N16.Lower.Candidate.Edge → ℝ) (v : DiskCovering.N16.Lower.Candidate.Node) :
          scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
              (fun e => f e - g e) v =
            scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2) f v -
            scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2) g v := by
        unfold scalarDivergence
        change
          ((∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then f e - g e else 0) -
            ∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then f e - g e else 0) =
          ((∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then f e else 0) -
            ∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then f e else 0) -
          ((∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then g e else 0) -
            ∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then g e else 0)
        have hs :
            (∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then f e - g e else 0) =
              (∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then f e else 0) -
                ∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then g e else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs <;> ring
        have ht :
            (∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then f e - g e else 0) =
              (∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then f e else 0) -
                ∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then g e else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs <;> ring
        rw [hs, ht]
        ring
      have hforceDiff (e : DiskCovering.N16.Lower.Candidate.Edge) :
          Root.StressModel.weights e *
              (d (DiskCovering.N16.Lower.Candidate.Input.edges e).1 - d (DiskCovering.N16.Lower.Candidate.Input.edges e).2) =
            (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
              (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles) e).1 -
            (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
              DiskCovering.N16.Lower.Candidate.star e).1 := by
        simp [d, weightedForce, vsub, vsmul]
        ring
      have hscalar (v : DiskCovering.N16.Lower.Candidate.Node) (hv : v.val ≥ 12) :
          scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
              (fun e => Root.StressModel.weights e *
                (d (DiskCovering.N16.Lower.Candidate.Input.edges e).1 - d (DiskCovering.N16.Lower.Candidate.Input.edges e).2)) v = 0 := by
        have hvfree : v ∉ DiskCovering.N16.Lower.Candidate.anchorSet := by
          simpa [DiskCovering.N16.Lower.Candidate.mem_anchorSet_iff] using hv
        have hactual := congrArg Prod.fst
          (DiskCovering.N16.Lower.Candidate.Extension.realization_balance root DiskCovering.N16.Lower.Candidate.starAngles v hvfree)
        have hstar := congrArg Prod.fst
          (hstress.2.2.1 v hv)
        have hforce :
            (fun e : DiskCovering.N16.Lower.Candidate.Edge => Root.StressModel.weights e *
                (d (DiskCovering.N16.Lower.Candidate.Input.edges e).1 - d (DiskCovering.N16.Lower.Candidate.Input.edges e).2)) =
              (fun e : DiskCovering.N16.Lower.Candidate.Edge =>
                (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
                  (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles) e).1 -
                (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
                  DiskCovering.N16.Lower.Candidate.star e).1) := by
          funext e
          exact hforceDiff e
        have hzactual : scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
              (fun e =>
                (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
                  (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles) e).1) v = 0 := by
          simpa [divergence] using hactual
        have hzstar : scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
              (fun e => (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
                DiskCovering.N16.Lower.Candidate.star e).1) v = 0 := by
          simpa [divergence] using hstar
        rw [hforce, hscalarSub]
        exact sub_eq_zero.mpr (by rw [hzactual, hzstar])
      let x : Fin 26 → ℝ := fun i => d (DiskCovering.N16.Lower.Candidate.freeNode i)
      have hrow (i : Fin 26) :
          ∑ u : DiskCovering.N16.Lower.Candidate.Node,
            Energy.Harmonic.DirichletResponse.laplacian DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
              (DiskCovering.N16.Lower.Candidate.freeNode i) u * d u = 0 := by
        calc
          _ = scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
                (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
                (fun e => Root.StressModel.weights e *
                  (d (DiskCovering.N16.Lower.Candidate.Input.edges e).1 - d (DiskCovering.N16.Lower.Candidate.Input.edges e).2))
                (DiskCovering.N16.Lower.Candidate.freeNode i) :=
            Energy.Harmonic.DirichletResponse.laplacian_action DiskCovering.N16.Lower.Candidate.Input.edges
              Root.StressModel.weights (fun u => d u) (DiskCovering.N16.Lower.Candidate.freeNode i)
          _ = 0 := hscalar (DiskCovering.N16.Lower.Candidate.freeNode i) (by
            dsimp [DiskCovering.N16.Lower.Candidate.freeNode]
            omega)
      have hfreeRow (i : Fin 26) :
          ∑ j : Fin 26,
            DiskCovering.N16.Lower.Candidate.Extension.freeLaplacian Root.StressModel.weights i j * x j = 0 := by
        have h := hrow i
        rw [Fin.sum_univ_add (a := 12) (b := 26)] at h
        have ha :
            (∑ j : Fin 12,
              Energy.Harmonic.DirichletResponse.laplacian DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
                (DiskCovering.N16.Lower.Candidate.freeNode i) (Fin.castAdd 26 j) * d (Fin.castAdd 26 j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj' : (Fin.castAdd 26 j : DiskCovering.N16.Lower.Candidate.Node) = DiskCovering.N16.Lower.Candidate.anchorNode j := by
            apply Fin.ext
            rfl
          rw [hj', hdAnchor]
          simp
        rw [ha, zero_add] at h
        have hnode (j : Fin 26) : (Fin.natAdd 12 j : DiskCovering.N16.Lower.Candidate.Node) =
            DiskCovering.N16.Lower.Candidate.freeNode j := by
          apply Fin.ext
          rfl
        simp_rw [hnode] at h
        change (∑ j : Fin 26,
          Energy.Harmonic.DirichletResponse.laplacian DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
            (DiskCovering.N16.Lower.Candidate.freeNode i) (DiskCovering.N16.Lower.Candidate.freeNode j) * d (DiskCovering.N16.Lower.Candidate.freeNode j)) = 0
        simpa [DiskCovering.N16.Lower.Candidate.freeNode] using h
      have hx : DiskCovering.N16.Lower.Candidate.Extension.freeLaplacian Root.StressModel.weights *ᵥ x = 0 := by
        ext i
        rw [Matrix.mulVec_apply_eq_sum]
        exact hfreeRow i
      have hinj : Function.Injective
          (fun y : Fin 26 → ℝ => DiskCovering.N16.Lower.Candidate.Extension.freeLaplacian
            Root.StressModel.weights *ᵥ y) :=
        Matrix.mulVec_injective_iff_isUnit.mpr hunit
      have hxzero : x = 0 := hinj (by simp [hx])
      funext v
      by_cases hv : v.val < 12
      · let j : DiskCovering.N16.Lower.Candidate.Anchor := ⟨v.val, hv⟩
        have hvj : v = DiskCovering.N16.Lower.Candidate.anchorNode j := by
          apply Fin.ext
          rfl
        rw [hvj]
        dsimp [d] at *
        linarith [hdAnchor j]
      · let i : Fin 26 := ⟨v.val - 12, by have := v.isLt; omega⟩
        have hvi : v = DiskCovering.N16.Lower.Candidate.freeNode i := by
          apply Fin.ext
          dsimp [i, DiskCovering.N16.Lower.Candidate.freeNode]
          omega
        rw [hvi]
        have hz := congrFun hxzero i
        dsimp [d] at hz ⊢
        linarith
    · let d : DiskCovering.N16.Lower.Candidate.Node → ℝ := fun v =>
        (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles v).2 -
          (DiskCovering.N16.Lower.Candidate.star v).2
      have hdAnchor (j : DiskCovering.N16.Lower.Candidate.Anchor) : d (DiskCovering.N16.Lower.Candidate.anchorNode j) = 0 := by
        dsimp [d]
        rw [DiskCovering.N16.Lower.Candidate.Extension.realization_anchors,
          DiskCovering.N16.Root.star_geometry_actual.2.2.1 j,
          DiskCovering.N16.Lower.Candidate.star_anchor_index]
        simp
      have hscalarSub (f g : DiskCovering.N16.Lower.Candidate.Edge → ℝ) (v : DiskCovering.N16.Lower.Candidate.Node) :
          scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
              (fun e => f e - g e) v =
            scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2) f v -
            scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2) g v := by
        unfold scalarDivergence
        change
          ((∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then f e - g e else 0) -
            ∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then f e - g e else 0) =
          ((∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then f e else 0) -
            ∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then f e else 0) -
          ((∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then g e else 0) -
            ∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then g e else 0)
        have hs :
            (∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then f e - g e else 0) =
              (∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then f e else 0) -
                ∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).1 = v then g e else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs <;> ring
        have ht :
            (∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then f e - g e else 0) =
              (∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then f e else 0) -
                ∑ e, if (DiskCovering.N16.Lower.Candidate.Input.edges e).2 = v then g e else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs <;> ring
        rw [hs, ht]
        ring
      have hforceDiff (e : DiskCovering.N16.Lower.Candidate.Edge) :
          Root.StressModel.weights e *
              (d (DiskCovering.N16.Lower.Candidate.Input.edges e).1 - d (DiskCovering.N16.Lower.Candidate.Input.edges e).2) =
            (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
              (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles) e).2 -
            (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
              DiskCovering.N16.Lower.Candidate.star e).2 := by
        simp [d, weightedForce, vsub, vsmul]
        ring
      have hscalar (v : DiskCovering.N16.Lower.Candidate.Node) (hv : v.val ≥ 12) :
          scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
              (fun e => Root.StressModel.weights e *
                (d (DiskCovering.N16.Lower.Candidate.Input.edges e).1 - d (DiskCovering.N16.Lower.Candidate.Input.edges e).2)) v = 0 := by
        have hvfree : v ∉ DiskCovering.N16.Lower.Candidate.anchorSet := by
          simpa [DiskCovering.N16.Lower.Candidate.mem_anchorSet_iff] using hv
        have hactual := congrArg Prod.snd
          (DiskCovering.N16.Lower.Candidate.Extension.realization_balance root DiskCovering.N16.Lower.Candidate.starAngles v hvfree)
        have hstar := congrArg Prod.snd
          (hstress.2.2.1 v hv)
        have hforce :
            (fun e : DiskCovering.N16.Lower.Candidate.Edge => Root.StressModel.weights e *
                (d (DiskCovering.N16.Lower.Candidate.Input.edges e).1 - d (DiskCovering.N16.Lower.Candidate.Input.edges e).2)) =
              (fun e : DiskCovering.N16.Lower.Candidate.Edge =>
                (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
                  (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles) e).2 -
                (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
                  DiskCovering.N16.Lower.Candidate.star e).2) := by
          funext e
          exact hforceDiff e
        have hzactual : scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
              (fun e =>
                (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
                  (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles) e).2) v = 0 := by
          simpa [divergence] using hactual
        have hzstar : scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
              (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
              (fun e => (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
                DiskCovering.N16.Lower.Candidate.star e).2) v = 0 := by
          simpa [divergence] using hstar
        rw [hforce, hscalarSub]
        exact sub_eq_zero.mpr (by rw [hzactual, hzstar])
      let x : Fin 26 → ℝ := fun i => d (DiskCovering.N16.Lower.Candidate.freeNode i)
      have hrow (i : Fin 26) :
          ∑ u : DiskCovering.N16.Lower.Candidate.Node,
            Energy.Harmonic.DirichletResponse.laplacian DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
              (DiskCovering.N16.Lower.Candidate.freeNode i) u * d u = 0 := by
        calc
          _ = scalarDivergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
                (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
                (fun e => Root.StressModel.weights e *
                  (d (DiskCovering.N16.Lower.Candidate.Input.edges e).1 - d (DiskCovering.N16.Lower.Candidate.Input.edges e).2))
                (DiskCovering.N16.Lower.Candidate.freeNode i) :=
            Energy.Harmonic.DirichletResponse.laplacian_action DiskCovering.N16.Lower.Candidate.Input.edges
              Root.StressModel.weights (fun u => d u) (DiskCovering.N16.Lower.Candidate.freeNode i)
          _ = 0 := hscalar (DiskCovering.N16.Lower.Candidate.freeNode i) (by
            dsimp [DiskCovering.N16.Lower.Candidate.freeNode]
            omega)
      have hfreeRow (i : Fin 26) :
          ∑ j : Fin 26,
            DiskCovering.N16.Lower.Candidate.Extension.freeLaplacian Root.StressModel.weights i j * x j = 0 := by
        have h := hrow i
        rw [Fin.sum_univ_add (a := 12) (b := 26)] at h
        have ha :
            (∑ j : Fin 12,
              Energy.Harmonic.DirichletResponse.laplacian DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
                (DiskCovering.N16.Lower.Candidate.freeNode i) (Fin.castAdd 26 j) * d (Fin.castAdd 26 j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj' : (Fin.castAdd 26 j : DiskCovering.N16.Lower.Candidate.Node) = DiskCovering.N16.Lower.Candidate.anchorNode j := by
            apply Fin.ext
            rfl
          rw [hj', hdAnchor]
          simp
        rw [ha, zero_add] at h
        have hnode (j : Fin 26) : (Fin.natAdd 12 j : DiskCovering.N16.Lower.Candidate.Node) =
            DiskCovering.N16.Lower.Candidate.freeNode j := by
          apply Fin.ext
          rfl
        simp_rw [hnode] at h
        change (∑ j : Fin 26,
          Energy.Harmonic.DirichletResponse.laplacian DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
            (DiskCovering.N16.Lower.Candidate.freeNode i) (DiskCovering.N16.Lower.Candidate.freeNode j) * d (DiskCovering.N16.Lower.Candidate.freeNode j)) = 0
        simpa [DiskCovering.N16.Lower.Candidate.freeNode] using h
      have hx : DiskCovering.N16.Lower.Candidate.Extension.freeLaplacian Root.StressModel.weights *ᵥ x = 0 := by
        ext i
        rw [Matrix.mulVec_apply_eq_sum]
        exact hfreeRow i
      have hinj : Function.Injective
          (fun y : Fin 26 → ℝ => DiskCovering.N16.Lower.Candidate.Extension.freeLaplacian
            Root.StressModel.weights *ᵥ y) :=
        Matrix.mulVec_injective_iff_isUnit.mpr hunit
      have hxzero : x = 0 := hinj (by simp [hx])
      funext v
      by_cases hv : v.val < 12
      · let j : DiskCovering.N16.Lower.Candidate.Anchor := ⟨v.val, hv⟩
        have hvj : v = DiskCovering.N16.Lower.Candidate.anchorNode j := by
          apply Fin.ext
          rfl
        rw [hvj]
        dsimp [d] at *
        linarith [hdAnchor j]
      · let i : Fin 26 := ⟨v.val - 12, by have := v.isLt; omega⟩
        have hvi : v = DiskCovering.N16.Lower.Candidate.freeNode i := by
          apply Fin.ext
          dsimp [i, DiskCovering.N16.Lower.Candidate.freeNode]
          omega
        rw [hvi]
        have hz := congrFun hxzero i
        dsimp [d] at hz ⊢
        linarith
  funext v
  apply Prod.ext
  · exact congrFun (hcoordinate Prod.fst (Or.inl rfl)) v
  · exact congrFun (hcoordinate Prod.snd (Or.inr rfl)) v

private theorem actual_target_deriv_zero
    (root : RootFiniteFacts) (balance : RootBalanceFacts)
    (h : Fin 11 → ℝ) :
    HasDerivAt
      (fun s => targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
        (DiskCovering.N16.Lower.Candidate.Extension.realization
          (Energy.Analytic.CosinePolynomial.line DiskCovering.N16.Lower.Candidate.starAngles
            (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h) s))
        radius (3/20 : ℝ)) 0 0 := by
  let dir : DiskCovering.N16.Lower.Candidate.Angle :=
    DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h
  let φ : ℝ → DiskCovering.N16.Lower.Candidate.Angle := fun s =>
    Energy.Analytic.CosinePolynomial.line DiskCovering.N16.Lower.Candidate.starAngles dir s
  let z : ℝ → DiskCovering.N16.Lower.Candidate.Node → Point := fun s =>
    DiskCovering.N16.Lower.Candidate.Extension.realization (φ s)
  let velocity : DiskCovering.N16.Lower.Candidate.Node → Point := fun v =>
    (∑ j : DiskCovering.N16.Lower.Candidate.Anchor,
      DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse v j *
        (-Real.sin (DiskCovering.N16.Lower.Candidate.starAngles j) * dir j),
     ∑ j : DiskCovering.N16.Lower.Candidate.Anchor,
      DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse v j *
        (Real.cos (DiskCovering.N16.Lower.Candidate.starAngles j) * dir j))
  have hangle (j : DiskCovering.N16.Lower.Candidate.Anchor) :
      HasDerivAt (fun s => φ s j) (dir j) 0 := by
    simpa [φ, Energy.Analytic.CosinePolynomial.line] using
      (((hasDerivAt_id (x := (0 : ℝ))).mul_const (dir j)).const_add
        (DiskCovering.N16.Lower.Candidate.starAngles j))
  have hx (v : DiskCovering.N16.Lower.Candidate.Node) :
      HasDerivAt (fun s => (z s v).1) (velocity v).1 0 := by
    change HasDerivAt
      (fun s => ∑ j : DiskCovering.N16.Lower.Candidate.Anchor,
        DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse v j *
          Real.cos (φ s j)) (velocity v).1 0
    have hs := HasDerivAt.fun_sum
      (fun j (_ : j ∈ (Finset.univ : Finset DiskCovering.N16.Lower.Candidate.Anchor)) =>
        (hangle j).cos.const_mul
          (DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse v j))
    simpa [velocity, φ, Energy.Analytic.CosinePolynomial.line, Energy.Analytic.CosinePolynomial.line_zero] using hs
  have hy (v : DiskCovering.N16.Lower.Candidate.Node) :
      HasDerivAt (fun s => (z s v).2) (velocity v).2 0 := by
    change HasDerivAt
      (fun s => ∑ j : DiskCovering.N16.Lower.Candidate.Anchor,
        DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse v j *
          Real.sin (φ s j)) (velocity v).2 0
    have hs := HasDerivAt.fun_sum
      (fun j (_ : j ∈ (Finset.univ : Finset DiskCovering.N16.Lower.Candidate.Anchor)) =>
        (hangle j).sin.const_mul
          (DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse v j))
    simpa [velocity, φ, Energy.Analytic.CosinePolynomial.line, Energy.Analytic.CosinePolynomial.line_zero] using hs
  have hz0 : z 0 = DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles := by
    funext v
    simp [z, φ, Energy.Analytic.CosinePolynomial.line_zero]
  have hcontact : ∀ e : DiskCovering.N16.Lower.Candidate.Edge,
      sqDist (z 0 (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
          (z 0 (DiskCovering.N16.Lower.Candidate.Input.edges e).2) = radius^2 := by
    rw [hz0, actual_realization_eq_star root balance]
    exact DiskCovering.N16.Root.star_geometry_actual.2.1
  have hstress := Root.root_stress_goal_of_facts root balance
  have hwork : ∀ v : DiskCovering.N16.Lower.Candidate.Node,
      dot (divergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
        (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
        (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights (z 0)) v)
        (velocity v) = 0 := by
    intro v
    rw [hz0]
    rw [actual_realization_eq_star root balance]
    by_cases hv : v.val < 12
    · let j : DiskCovering.N16.Lower.Candidate.Anchor := ⟨v.val, hv⟩
      have hvj : v = DiskCovering.N16.Lower.Candidate.anchorNode j := by
        apply Fin.ext
        rfl
      rw [hvj]
      have hc := hstress.2.2.2.1 j
      have ha := DiskCovering.N16.Root.star_geometry_actual.2.2.1 j
      have hs := DiskCovering.N16.Lower.Candidate.star_anchor_index j
      have hjnode : DiskCovering.N16.Lower.Candidate.anchorNode j = Fin.castAdd 26 j := by
        apply Fin.ext
        rfl
      rw [hjnode]
      have hvel : velocity (Fin.castAdd 26 j) =
          (-(Real.sin (DiskCovering.N16.Lower.Candidate.starAngles j) * dir j),
            Real.cos (DiskCovering.N16.Lower.Candidate.starAngles j) * dir j) := by
        simp [velocity, DiskCovering.N16.Lower.Candidate.Extension.fullResponse,
          Energy.Harmonic.DirichletResponse.fullResponse]
      rw [hvel]
      have hc' := hc
      rw [hjnode] at hc'
      rw [← ha] at hc'
      dsimp [DiskCovering.N16.Lower.Candidate.circlePoint, cross] at hc'
      have hlin :
          -(Real.sin (DiskCovering.N16.Lower.Candidate.starAngles j)) *
              (divergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
                (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
                (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights DiskCovering.N16.Lower.Candidate.star)
                (Fin.castAdd 26 j)).1 +
            Real.cos (DiskCovering.N16.Lower.Candidate.starAngles j) *
              (divergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
                (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
                (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights DiskCovering.N16.Lower.Candidate.star)
                (Fin.castAdd 26 j)).2 = 0 := by
        nlinarith [hc']
      calc
        _ = dir j * (-(Real.sin (DiskCovering.N16.Lower.Candidate.starAngles j)) *
              (divergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
                (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
                (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights DiskCovering.N16.Lower.Candidate.star)
                (Fin.castAdd 26 j)).1 +
            Real.cos (DiskCovering.N16.Lower.Candidate.starAngles j) *
              (divergence (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
                (fun e => (DiskCovering.N16.Lower.Candidate.Input.edges e).2)
                (weightedForce DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights DiskCovering.N16.Lower.Candidate.star)
                (Fin.castAdd 26 j)).2) := by
          simp [dot]
          ring
        _ = 0 := by rw [hlin]; ring
    · have hv12 : v.val ≥ 12 := by omega
      have hz := hstress.2.2.1 v hv12
      rw [hz]
      simp [dot]
  exact targetVarianceGap_deriv_of_contacts_zero
    DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights z velocity 0 radius (3/20 : ℝ)
    hx hy hcontact hwork

private theorem actual_first_zero
    (root : RootFiniteFacts) (balance : RootBalanceFacts)
    (h : Fin 11 → ℝ) :
    Energy.Analytic.CosinePolynomial.first Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
        DiskCovering.N16.Lower.Candidate.starAngles
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h) = 0 := by
  let dir : DiskCovering.N16.Lower.Candidate.Angle :=
    DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h
  let φ : ℝ → DiskCovering.N16.Lower.Candidate.Angle := fun s =>
    Energy.Analytic.CosinePolynomial.line DiskCovering.N16.Lower.Candidate.starAngles dir s
  have htarget := actual_target_deriv_zero root balance h
  have hrealization (θ : DiskCovering.N16.Lower.Candidate.Angle) :
      Energy.Harmonic.HarmonicFourier.realization
          (DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse) θ =
        DiskCovering.N16.Lower.Candidate.Extension.realization θ := by
    funext v
    rfl
  have hrepr (s : ℝ) :
      targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
          (DiskCovering.N16.Lower.Candidate.Extension.realization (φ s)) radius (3/20 : ℝ) =
        Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
          (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
          (φ s) + ((3/20 : ℝ)-1)*radius^2 := by
    have hh := DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.targetVarianceGap_rawRepresentation
      Root.StressModel.weights
      (DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse)
      (φ s) radius (by exact radius_positive.ne')
      (Root.root_weight_sum_of_multiplier_sum balance.multiplier_sum)
    rw [hrealization (φ s)] at hh
    change targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
        (DiskCovering.N16.Lower.Candidate.Extension.realization (φ s)) radius (3/20 : ℝ) =
      Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          (Energy.Harmonic.HarmonicFourier.difference DiskCovering.N16.Lower.Candidate.Input.edges
            (DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse))
          (radius^2)) (φ s) + ((3/20 : ℝ)-1)*radius^2
    exact hh
  have hfun :
      (fun s => targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
        (DiskCovering.N16.Lower.Candidate.Extension.realization (φ s)) radius (3/20 : ℝ)) =
      (fun s => Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
        (φ s) + ((3/20 : ℝ)-1)*radius^2) := by
    funext s
    exact hrepr s
  have htarget' :
      HasDerivAt
        (fun s => Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
          (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
          (φ s) + ((3/20 : ℝ)-1)*radius^2) 0 0 := by
    rw [← hfun]
    exact htarget
  have heval := Energy.Analytic.CosinePolynomial.evaluate_line_deriv
    Energy.Harmonic.HarmonicFourier.rawFrequencyReal
    (fun m => DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
      Root.StressModel.weights
      DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2) m)
    DiskCovering.N16.Lower.Candidate.starAngles dir 0
  have hconst : HasDerivAt (fun _ : ℝ => ((3/20 : ℝ)-1)*radius^2) 0 0 :=
    hasDerivAt_const 0 _
  have hsum := heval.add hconst
  have hu := htarget'.unique hsum
  simpa [dir, φ, Energy.Analytic.CosinePolynomial.line_zero] using hu.symm

private theorem mode_phase_trig (m : DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.ModeIndex)
    (θ : DiskCovering.N16.Lower.Candidate.Angle) (hθ : DiskCovering.N16.Lower.Candidate.OrderedDomain θ) :
    Real.cos (Energy.Analytic.CosinePolynomial.phase
      (fun i => ((DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency i : ℝ)) θ) =
        (DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeParitySign m : ℝ) *
          Real.cos ((DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modePhase m : ℝ) +
            ∑ i, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i *
              DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeVertex m i) ∧
    Real.sin (Energy.Analytic.CosinePolynomial.phase
      (fun i => ((DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency i : ℝ)) θ) =
        (DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeParitySign m : ℝ) *
          Real.sin ((DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modePhase m : ℝ) +
            ∑ i, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i *
              DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeVertex m i) := by
  let n : ℤ := DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeTailMin m +
    DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeTailMax m
  have hdecomp :
      Energy.Analytic.CosinePolynomial.phase
          (fun i => ((DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency i : ℝ)) θ =
        (DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modePhase m : ℝ) +
          ∑ i, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i *
            DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeVertex m i +
          (n : ℝ) * Real.pi := by
    have ha := DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.mode_phase_affine m θ hθ
    have hfreq :
        (∑ i : DiskCovering.N16.Lower.Candidate.Anchor,
          ((DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency i : ℝ) * (i.val : ℝ)) =
          ∑ i : DiskCovering.N16.Lower.Candidate.Anchor, (i.val : ℝ) *
            ((DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hc :
        (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) *
            ∑ i : DiskCovering.N16.Lower.Candidate.Anchor,
              ((DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency i : ℝ) * (i.val : ℝ) -
          DiskCovering.N16.Lower.Candidate.simplexSurplus *
            (DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeCenter m : ℝ) =
          (DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modePhase m : ℝ) +
            (n : ℝ) * Real.pi := by
      dsimp [n, DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modePhase,
        DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeCenter, DiskCovering.N16.Lower.Candidate.simplexSurplus]
      push_cast
      rw [hfreq]
      ring
    change (∑ i : DiskCovering.N16.Lower.Candidate.Anchor,
      ((DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency i : ℝ) * θ i) = _
    rw [ha, hc]
    ring
  have hnreal :
      (DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeParitySign m : ℝ) = (-1 : ℝ)^n := by
    by_cases hpar : n % 2 = 0
    · have he : Even n := Int.not_odd_iff_even.mp
        ((Int.not_odd_iff).mpr hpar)
      have hp : (-1 : ℝ)^n = 1 := by
        rw [← Int.cast_negOnePow ℝ n, Int.negOnePow_even n he]
        norm_num
      have hpar' :
          (DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeTailMin m +
            DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeTailMax m) % 2 = 0 := by
        simpa [n] using hpar
      simp [DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeParitySign, hpar', hp]
    · have hmod : n % 2 = 1 := by omega
      have ho : Odd n := Int.odd_iff.mpr hmod
      have hp : (-1 : ℝ)^n = -1 := by
        rw [← Int.cast_negOnePow ℝ n, Int.negOnePow_odd n ho]
        norm_num
      have hpar' :
          ¬ (DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeTailMin m +
            DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeTailMax m) % 2 = 0 := by
        simpa [n] using hpar
      simp [DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeParitySign, hpar', hp]
  rw [hdecomp]
  constructor
  · rw [Real.cos_add_int_mul_pi _ n, ← hnreal]
  · rw [Real.sin_add_int_mul_pi _ n, ← hnreal]

private def proposalRawCoefficient : Energy.Harmonic.HarmonicFourier.RawMode 12 → ℚ :=
  Sum.elim
    (fun p : DiskCovering.N16.Lower.Candidate.Anchor × DiskCovering.N16.Lower.Candidate.Anchor =>
      (7/10 : ℚ) * rationalPairWork p.1 p.2)
    (fun p : (DiskCovering.N16.Lower.Candidate.Anchor × DiskCovering.N16.Lower.Candidate.Anchor) ×
        (DiskCovering.N16.Lower.Candidate.Anchor × DiskCovering.N16.Lower.Candidate.Anchor) =>
      ((3/20 : ℚ) / rationalTarget) *
        rationalQuarticWork p.1.1 p.1.2 p.2.1 p.2.2)

private theorem signed_of_canonical (raw a : Energy.Harmonic.HarmonicFourier.Frequency 12)
    (h : a = Energy.Harmonic.HarmonicFourier.canonical raw) :
    raw = a ∨ raw = -a := by
  rcases Energy.Harmonic.HarmonicFourier.canonical_eq_or_neg raw with hp | hn
  · exact Or.inl (h.trans hp).symm
  · apply Or.inr
    rw [h, hn]
    simp

private theorem proposal_weight_cast (e : Fin 54) :
    (rationalWeight e : ℝ) = DiskCovering.N16.Lower.Candidate.Extension.proposalWeights e := by
  change
    (((DiskCovering.N16.Lower.Candidate.IntegerInput.weights e : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) : ℚ) : ℝ) =
      (DiskCovering.N16.Lower.Candidate.Input.proposedWeights e : ℝ)
  have h := DiskCovering.N16.Lower.Candidate.IntegerBinding.weights_value_binding e
  exact congrArg (fun q : ℚ => (q : ℝ)) h

private theorem proposal_difference_cast' (e : Fin 54) (i : Fin 12) :
    (rationalDifference e i : ℝ) =
      DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference e i := by
  have hresponse (a : Fin 26) (j : Fin 12) :
      ((DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.runtimeActual.response a j : ℚ) /
          (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) : ℝ) =
        DiskCovering.N16.Lower.Candidate.Extension.proposalResponse a j := by
    have hruntime :
        DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.runtimeActual.response a j =
          DiskCovering.N16.Lower.Candidate.IntegerInput.response a j := by
      rfl
    have h := DiskCovering.N16.Lower.Candidate.IntegerBinding.response_value_binding a j
    rw [hruntime]
    simpa [DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.runtimeActual,
      DiskCovering.N16.Lower.Candidate.Extension.proposalResponse,
      DiskCovering.N16.Lower.Candidate.Certificate.actual,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat,
      DiskCovering.N16.Lower.Candidate.IntegerBinding.scaleNat] using
      congrArg (fun q : ℚ => (q : ℝ)) h
  have hnode (v : DiskCovering.N16.Lower.Candidate.Node) (j : Fin 12) :
      ((DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseAt
          DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.runtimeActual v j : ℚ) /
          (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) : ℝ) =
        DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.proposalResponse v j := by
    by_cases hv : v.val < 12
    · let a : Fin 12 := ⟨v.val, hv⟩
      have hva : v = Fin.castAdd 26 a := by
        apply Fin.ext
        rfl
      rw [hva]
      by_cases haj : a = j
      · subst j
        simp [DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseAt,
          DiskCovering.N16.Lower.Candidate.Extension.fullResponse,
          Energy.Harmonic.DirichletResponse.fullResponse,
          DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt,
          DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
      · have hval : ¬a.val = j.val := by
          intro h
          exact haj (Fin.ext h)
        simp [DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseAt,
          DiskCovering.N16.Lower.Candidate.Extension.fullResponse,
          Energy.Harmonic.DirichletResponse.fullResponse,
          haj, hval, DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
    · let a : Fin 26 := ⟨v.val - 12, by omega⟩
      have hva : v = Fin.natAdd 12 a := by
        apply Fin.ext
        dsimp [a]
        omega
      rw [hva]
      simpa [DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseAt,
        DiskCovering.N16.Lower.Candidate.Extension.fullResponse,
        Energy.Harmonic.DirichletResponse.fullResponse] using hresponse a j
  have he :
      (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.runtimeActual.edges e) =
        DiskCovering.N16.Lower.Candidate.Input.edges e := by
    change DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges e = DiskCovering.N16.Lower.Candidate.Input.edges e
    exact DiskCovering.N16.Lower.Candidate.IntegerTopologyBinding.topology_binding.2.2.1 e
  change
    (((DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseDifference
        DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.runtimeActual e i : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) : ℚ) : ℝ) =
      DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference e i
  rw [show DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference e i =
      DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.proposalResponse
          (DiskCovering.N16.Lower.Candidate.Input.edges e).1 i -
        DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.proposalResponse
          (DiskCovering.N16.Lower.Candidate.Input.edges e).2 i by
        rfl]
  simp only [DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseDifference]
  rw [he]
  calc
    _ =
        ((DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseAt
            DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.runtimeActual
            (DiskCovering.N16.Lower.Candidate.Input.edges e).1 i : ℝ) /
            (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℝ)) -
          ((DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseAt
            DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.runtimeActual
            (DiskCovering.N16.Lower.Candidate.Input.edges e).2 i : ℝ) /
            (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℝ)) := by
          push_cast
          ring
    _ = _ := by
      have hnode_real (v : DiskCovering.N16.Lower.Candidate.Node) (j : Fin 12) :
          (DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseAt
              DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.runtimeActual v j : ℝ) /
              (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℝ) =
            DiskCovering.N16.Lower.Candidate.Extension.fullResponse
              DiskCovering.N16.Lower.Candidate.Extension.proposalResponse v j := by
        simpa [Rat.cast_div, Rat.cast_intCast] using hnode v j
      rw [hnode_real, hnode_real]

private theorem proposal_target_cast :
    (rationalTarget : ℝ) = (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ) := by
  change
    (((DiskCovering.N16.Lower.Candidate.IntegerInput.target : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) : ℚ) : ℝ) =
      (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ)
  exact congrArg (fun q : ℚ => (q : ℝ))
    DiskCovering.N16.Lower.Candidate.IntegerBinding.target_value_binding

private theorem proposal_raw_coefficient_binding
    (r : Energy.Harmonic.HarmonicFourier.RawMode 12) :
    (proposalRawCoefficient r : ℝ) =
      DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
        DiskCovering.N16.Lower.Candidate.Extension.proposalWeights
        DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference
        (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ) r := by
  cases r with
  | inl p =>
      simp only [proposalRawCoefficient,
        DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients,
        Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
        Rat.cast_mul, Energy.Harmonic.HarmonicTensorBounds.quadraticMoment,
        Energy.Harmonic.HarmonicTensorBounds.weighted, Energy.Harmonic.HarmonicTensorBounds.quadratic,
        Energy.Harmonic.HarmonicTensorBounds.tensor]
      have hpair :
          (rationalPairWork p.1 p.2 : ℝ) =
            ∑ e, DiskCovering.N16.Lower.Candidate.Extension.proposalWeights e *
              (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference e p.1 *
                DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference e p.2) := by
        unfold rationalPairWork
        push_cast
        apply Finset.sum_congr rfl
        intro e he
        rw [proposal_weight_cast, proposal_difference_cast',
          proposal_difference_cast']
        ring
      rw [hpair]
      norm_num
  | inr p =>
      simp only [proposalRawCoefficient,
        DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients,
        Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
        Rat.cast_mul, Rat.cast_div, Energy.Harmonic.HarmonicTensorBounds.quarticMoment,
        Energy.Harmonic.HarmonicTensorBounds.weighted, Energy.Harmonic.HarmonicTensorBounds.quartic,
        Energy.Harmonic.HarmonicTensorBounds.quadratic, Energy.Harmonic.HarmonicTensorBounds.tensor]
      have hquartic :
          (rationalQuarticWork p.1.1 p.1.2 p.2.1 p.2.2 : ℝ) =
            ∑ e, DiskCovering.N16.Lower.Candidate.Extension.proposalWeights e *
              (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference e p.1.1 *
                (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference e p.1.2 *
                  (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference e p.2.1 *
                    DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference e p.2.2))) := by
        unfold rationalQuarticWork
        push_cast
        apply Finset.sum_congr rfl
        intro e he
        rw [proposal_weight_cast, proposal_difference_cast',
          proposal_difference_cast', proposal_difference_cast',
          proposal_difference_cast']
        ring
      rw [hquartic, proposal_target_cast]
      have htarget0 :
          (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ) ≠ 0 := by
        norm_num [DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared]
      field_simp [htarget0]
      ring

private def proposalRawIndex : Energy.Harmonic.HarmonicFourier.RawMode 12 →
    DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.ModeIndex :=
  Sum.elim
    (fun p : DiskCovering.N16.Lower.Candidate.Anchor × DiskCovering.N16.Lower.Candidate.Anchor =>
      ⟨modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2),
        pair_mode_index_lt p.1 p.2⟩)
    (fun p : (DiskCovering.N16.Lower.Candidate.Anchor × DiskCovering.N16.Lower.Candidate.Anchor) ×
        (DiskCovering.N16.Lower.Candidate.Anchor × DiskCovering.N16.Lower.Candidate.Anchor) =>
      ⟨modeIndexOf (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2),
        (direct_quartic_mode p.1.1 p.1.2 p.2.1 p.2.2).1⟩)

private theorem proposal_raw_signed (r : Energy.Harmonic.HarmonicFourier.RawMode 12) :
    Energy.Harmonic.HarmonicFourier.rawFrequency r =
        (DiskCovering.N16.Lower.Candidate.QuinticData.modes (proposalRawIndex r)).frequency ∨
      Energy.Harmonic.HarmonicFourier.rawFrequency r =
        -(DiskCovering.N16.Lower.Candidate.QuinticData.modes (proposalRawIndex r)).frequency := by
  cases r with
  | inl p =>
      dsimp [proposalRawIndex, Energy.Harmonic.HarmonicFourier.rawFrequency]
      have hfreq :=
        (pair_mode_index_iff p.1 p.2
          (⟨modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2),
            pair_mode_index_lt p.1 p.2⟩)).mp rfl
      have hcanon := pair_canonical_binding p.1 p.2
      exact signed_of_canonical _ _ (hcanon.trans hfreq).symm
  | inr p =>
      dsimp [proposalRawIndex, Energy.Harmonic.HarmonicFourier.rawFrequency]
      have hfreq :=
        (quartic_mode_index_iff p.1.1 p.1.2 p.2.1 p.2.2
          (⟨modeIndexOf (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2),
            (direct_quartic_mode p.1.1 p.1.2 p.2.1 p.2.2).1⟩)).mp rfl
      have hcanon := quartic_canonical_binding p.1.1 p.1.2 p.2.1 p.2.2
      exact signed_of_canonical _ _ (hcanon.trans hfreq).symm

private theorem proposal_pair_if
    (m : DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.ModeIndex)
    (p : DiskCovering.N16.Lower.Candidate.Anchor × DiskCovering.N16.Lower.Candidate.Anchor) :
    (if proposalRawIndex (Sum.inl p) = m then proposalRawCoefficient (Sum.inl p) else 0) =
      (7/10 : ℚ) *
        (if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2 =
            (DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency then
          rationalPairWork p.1 p.2 else 0) := by
  dsimp [proposalRawIndex, proposalRawCoefficient]
  by_cases h : modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2) = m.val
  · have hf := (pair_mode_index_iff p.1 p.2 m).mp h
    have hb : modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency < 2278 := by
      rw [mode_index_of_mode m]
      exact m.isLt
    have hindex :
        (⟨modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency,
          hb⟩ :
            DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.ModeIndex) = m := by
      apply Fin.ext
      exact mode_index_of_mode m
    simp [hf, hindex]
  · have hm :
        (⟨modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2),
          pair_mode_index_lt p.1 p.2⟩ : DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.ModeIndex) ≠ m := by
      intro hh
      exact h (congrArg Fin.val hh)
    have hf : ¬ DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2 =
        (DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency := by
      intro hh
      exact h ((pair_mode_index_iff p.1 p.2 m).mpr hh)
    simp [hm, hf]

private theorem proposal_quartic_if
    (m : DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.ModeIndex)
    (p : (DiskCovering.N16.Lower.Candidate.Anchor × DiskCovering.N16.Lower.Candidate.Anchor) ×
      (DiskCovering.N16.Lower.Candidate.Anchor × DiskCovering.N16.Lower.Candidate.Anchor)) :
    (if proposalRawIndex (Sum.inr p) = m then proposalRawCoefficient (Sum.inr p) else 0) =
      ((3/20 : ℚ) / rationalTarget) *
        (if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
            p.1.1 p.1.2 p.2.1 p.2.2 =
            (DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency then
          rationalQuarticWork p.1.1 p.1.2 p.2.1 p.2.2 else 0) := by
  dsimp [proposalRawIndex, proposalRawCoefficient]
  by_cases h : modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
      p.1.1 p.1.2 p.2.1 p.2.2) = m.val
  · have hf := (quartic_mode_index_iff p.1.1 p.1.2 p.2.1 p.2.2 m).mp h
    have hb : modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency < 2278 := by
      rw [mode_index_of_mode m]
      exact m.isLt
    have hindex :
        (⟨modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency,
          hb⟩ :
            DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.ModeIndex) = m := by
      apply Fin.ext
      exact mode_index_of_mode m
    simp [hf, hindex]
  · have hm :
        (⟨modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
            p.1.1 p.1.2 p.2.1 p.2.2),
          (direct_quartic_mode p.1.1 p.1.2 p.2.1 p.2.2).1⟩ :
            DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.ModeIndex) ≠ m := by
      intro hh
      exact h (congrArg Fin.val hh)
    have hf : ¬ DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
        p.1.1 p.1.2 p.2.1 p.2.2 =
        (DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency := by
      intro hh
      exact h ((quartic_mode_index_iff p.1.1 p.1.2 p.2.1 p.2.2 m).mpr hh)
    simp [hm, hf]

private theorem proposal_raw_grouped (m : DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.ModeIndex) :
    slowFourierCoefficient m =
      ∑ r : Energy.Harmonic.HarmonicFourier.RawMode 12,
        if proposalRawIndex r = m then proposalRawCoefficient r else 0 := by
  rw [slow_eq_grouped]
  unfold groupedCoefficientCorrect
  rw [Fintype.sum_sum_type]
  simp_rw [proposal_pair_if, proposal_quartic_if]
  simp only [Finset.mul_sum, Fintype.sum_prod_type]

private theorem proposal_second_eq_quintic
    (θ : DiskCovering.N16.Lower.Candidate.Angle) (hθ : DiskCovering.N16.Lower.Candidate.OrderedDomain θ)
    (h : Fin 11 → ℝ) :
    Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          DiskCovering.N16.Lower.Candidate.Extension.proposalWeights
          DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference
          (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ)) θ
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h) =
      Energy.Simplex.SimplexBernstein.quadraticForm
        (Energy.Simplex.QuinticSimplex.quinticCosineMatrix
          DiskCovering.N16.Lower.Candidate.QuinticSemantics.modeFrequency
          DiskCovering.N16.Lower.Candidate.QuinticPolarPrelude.modeAmplitude
          (fun m => (DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modePhase m : ℝ))
          DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.modeVertex
          (DiskCovering.N16.Lower.Candidate.simplexCoordinate θ)) h := by
  have hg := Energy.Analytic.CosinePolynomial.second_grouped
    (fun m i => (DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency i)
    Energy.Harmonic.HarmonicFourier.rawFrequency proposalRawIndex
    slowFourierCoefficient proposalRawCoefficient
    proposal_raw_grouped proposal_raw_signed θ
    (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h)
  have hraw :
      (fun r : Energy.Harmonic.HarmonicFourier.RawMode 12 =>
        (proposalRawCoefficient r : ℝ)) =
        DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          DiskCovering.N16.Lower.Candidate.Extension.proposalWeights
          DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference
          (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ) := by
    funext r
    exact proposal_raw_coefficient_binding r
  rw [hraw] at hg
  have hrawReal : Energy.Harmonic.HarmonicFourier.rawFrequencyReal (n := 12) =
      (fun (r : Energy.Harmonic.HarmonicFourier.RawMode 12) (i : Fin 12) =>
        (Energy.Harmonic.HarmonicFourier.rawFrequency r i : ℝ)) := rfl
  rw [hrawReal]
  rw [← hg]
  unfold Energy.Analytic.CosinePolynomial.second
  unfold Energy.Simplex.QuinticSimplex.quinticCosineMatrix
  rw [Energy.Simplex.QuinticSimplex.quadraticForm_sum_smul_rankOne]
  have hphase (m : DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.ModeIndex) :
      Energy.Analytic.CosinePolynomial.phase
          (fun i => ((DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency i : ℝ))
            (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h) =
        ∑ d : Fin 11,
          (DiskCovering.N16.Lower.Candidate.QuinticSemantics.modeFrequency m d : ℝ) * h d := by
    simp [Energy.Analytic.CosinePolynomial.phase,
      DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection,
      DiskCovering.N16.Lower.Candidate.QuinticSemantics.modeFrequency, Fin.sum_univ_succ]
  apply Finset.sum_congr rfl
  intro m hm
  have htrig := mode_phase_trig m θ hθ
  rw [htrig.1, hphase]
  simp only [DiskCovering.N16.Lower.Candidate.QuinticPolarPrelude.modeAmplitude]
  ring

private theorem actual_second_lower
    (root : RootFiniteFacts) (balance : RootBalanceFacts)
    (θ : DiskCovering.N16.Lower.Candidate.Angle) (hθ : DiskCovering.N16.Lower.Candidate.OrderedDomain θ)
    (h : Fin 11 → ℝ) :
    (1/1000000 : ℝ) * ∑ d, h d^2 ≤
      Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2)) θ
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h) := by
  have houter := DiskCovering.N16.Lower.Candidate.ordered_in_outer hθ
  have hsurplus : 0 < DiskCovering.N16.Lower.Candidate.simplexSurplus := by
    dsimp [DiskCovering.N16.Lower.Candidate.simplexSurplus, DiskCovering.N16.Lower.Candidate.Input.cap]
    nlinarith [Real.pi_lt_d20]
  have hx := DiskCovering.N16.Lower.Candidate.outer_to_simplex hsurplus houter
  have hcurv := DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface.quintic_curvature_with_budget
    DiskCovering.N16.Lower.Candidate.QuinticModeRounding.modeRoundingDelta
    (1/1000000 : ℝ) (1/10^14 : ℝ)
    DiskCovering.N16.Lower.Candidate.QuinticCurvatureBudget.modeRoundingDelta_nonneg
    DiskCovering.N16.Lower.Candidate.QuinticModeRounding.mode_rounding_goal
    DiskCovering.N16.Lower.Candidate.QuinticModeRounding.remainder_goal
    DiskCovering.N16.Lower.Candidate.QuinticMatrixBindingTransport.matrixBindingGoal_proved
    DiskCovering.N16.Lower.Candidate.QuinticCurvatureBudget.curvature_budget_goal
    (DiskCovering.N16.Lower.Candidate.simplexCoordinate θ) h hx.1 hx.2
  have herr := DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualRawSecond_error_anchored
    root balance θ h
  have hproposal := proposal_second_eq_quintic θ hθ h
  have hproposal_lower :
      (1/1000000 : ℝ) * ∑ d, h d^2 ≤
        Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
          (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            DiskCovering.N16.Lower.Candidate.Extension.proposalWeights
            DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.proposalDifference
            (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ)) θ
          (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h) := by
    rw [hproposal]
    have hcoef : (1/1000000 : ℝ) ≤ 1/1000000 + 1/10^14 := by norm_num
    exact le_trans
      (mul_le_mul_of_nonneg_right hcoef
        (Finset.sum_nonneg (fun d _ => sq_nonneg (h d)))) hcurv
  have hnonneg : 0 ≤ ∑ d : Fin 11, h d^2 :=
    Finset.sum_nonneg (fun d _ => sq_nonneg (h d))
  nlinarith [hproposal_lower, (abs_le.mp herr).1, (abs_le.mp herr).2]

theorem varianceGapGoal : VarianceGapGoal := by
  intro root balance θ hθ
  let h : Fin 11 → ℝ := fun d => θ d.succ - DiskCovering.N16.Lower.Candidate.starAngles d.succ
  let dir : DiskCovering.N16.Lower.Candidate.Angle :=
    DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h
  have hdir : dir = fun i => θ i - DiskCovering.N16.Lower.Candidate.starAngles i := by
    dsimp [dir]
    have hq0 : (fun i : DiskCovering.N16.Lower.Candidate.Anchor => θ i - DiskCovering.N16.Lower.Candidate.starAngles i) 0 = 0 := by
      simp [hθ.1, DiskCovering.N16.Lower.Candidate.starAngles]
    have hanch := DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection_eq_of_zero
      (fun i : DiskCovering.N16.Lower.Candidate.Anchor => θ i - DiskCovering.N16.Lower.Candidate.starAngles i) hq0
    simpa [h] using hanch
  have hline1 : Energy.Analytic.CosinePolynomial.line DiskCovering.N16.Lower.Candidate.starAngles dir 1 = θ := by
    funext i
    simp [Energy.Analytic.CosinePolynomial.line, dir, hdir]
  have hsecond : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
        (Energy.Analytic.CosinePolynomial.line DiskCovering.N16.Lower.Candidate.starAngles dir t) dir := by
    intro t ht
    have hθt := ordered_line_segment
      (a := DiskCovering.N16.Lower.Candidate.starAngles) (b := θ)
      DiskCovering.N16.Root.ordered_candidate_domain_actual hθ ht
    have hbound := actual_second_lower root balance _ hθt h
    have hnonneg : 0 ≤ ∑ d : Fin 11, h d^2 :=
      Finset.sum_nonneg (fun d _ => sq_nonneg (h d))
    have hbound' : 0 ≤
        Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
          (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
          (Energy.Analytic.CosinePolynomial.line DiskCovering.N16.Lower.Candidate.starAngles (θ-DiskCovering.N16.Lower.Candidate.starAngles) t)
          (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h) := by
      nlinarith
    have hanch :
        DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h =
          (fun i => θ i - DiskCovering.N16.Lower.Candidate.starAngles i) := by
      simpa [dir] using hdir
    have hsub : θ - DiskCovering.N16.Lower.Candidate.starAngles =
        (fun i => θ i - DiskCovering.N16.Lower.Candidate.starAngles i) := by
      funext i
      rfl
    have hline_dir : Energy.Analytic.CosinePolynomial.line DiskCovering.N16.Lower.Candidate.starAngles dir t =
        Energy.Analytic.CosinePolynomial.line DiskCovering.N16.Lower.Candidate.starAngles (θ-DiskCovering.N16.Lower.Candidate.starAngles) t := by
      rw [hdir]
      rfl
    rw [hline_dir]
    change 0 ≤
      Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
        (Energy.Analytic.CosinePolynomial.line DiskCovering.N16.Lower.Candidate.starAngles (θ-DiskCovering.N16.Lower.Candidate.starAngles) t)
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.anchoredDirection h)
    exact hbound'
  have hfirst := actual_first_zero root balance h
  have hmin := Energy.Analytic.CosinePolynomial.line_minimum
    Energy.Harmonic.HarmonicFourier.rawFrequencyReal
    (fun m => (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
      Root.StressModel.weights
      DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2) m))
    DiskCovering.N16.Lower.Candidate.starAngles dir hsecond hfirst
  have hsum : ∑ e : DiskCovering.N16.Lower.Candidate.Edge, Root.StressModel.weights e = 1 :=
    Root.root_weight_sum_of_multiplier_sum balance.multiplier_sum
  have hcontact : ∀ e : DiskCovering.N16.Lower.Candidate.Edge,
      sqDist (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles
        (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
        (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles
        (DiskCovering.N16.Lower.Candidate.Input.edges e).2) = radius^2 := by
    rw [actual_realization_eq_star root balance]
    exact (DiskCovering.N16.Root.star_geometry_actual.2.1)
  have hzero := targetVarianceGap_zero_of_contacts DiskCovering.N16.Lower.Candidate.Input.edges
    Root.StressModel.weights
    (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles) radius (3/20 : ℝ)
    hsum hcontact
  have hrepr_star := DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.targetVarianceGap_rawRepresentation
    Root.StressModel.weights (DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse)
    DiskCovering.N16.Lower.Candidate.starAngles radius (by exact radius_positive.ne') hsum
  have hrepr_theta := DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.targetVarianceGap_rawRepresentation
    Root.StressModel.weights (DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse)
    θ radius (by exact radius_positive.ne') hsum
  have hrealization (φ : DiskCovering.N16.Lower.Candidate.Angle) :
      Energy.Harmonic.HarmonicFourier.realization
          (DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse) φ =
        Energy.Harmonic.DirichletResponse.realization DiskCovering.N16.Lower.Candidate.Extension.actualResponse φ := by
    funext v
    rfl
  rw [hrealization DiskCovering.N16.Lower.Candidate.starAngles] at hrepr_star
  rw [hrealization θ] at hrepr_theta
  have hrepr_star' :
      targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
        (DiskCovering.N16.Lower.Candidate.Extension.realization DiskCovering.N16.Lower.Candidate.starAngles) radius (3/20 : ℝ) =
        Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
          (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
          DiskCovering.N16.Lower.Candidate.starAngles + ((3/20 : ℝ)-1)*radius^2 := by
    change targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
        (Energy.Harmonic.DirichletResponse.realization DiskCovering.N16.Lower.Candidate.Extension.actualResponse
          DiskCovering.N16.Lower.Candidate.starAngles) radius (3/20 : ℝ) =
      Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          (Energy.Harmonic.HarmonicFourier.difference DiskCovering.N16.Lower.Candidate.Input.edges
            (DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse))
          (radius^2)) DiskCovering.N16.Lower.Candidate.starAngles + ((3/20 : ℝ)-1)*radius^2
    exact hrepr_star
  have hrepr_theta' :
      targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
        (DiskCovering.N16.Lower.Candidate.Extension.realization θ) radius (3/20 : ℝ) =
        Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
          (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2)) θ +
          ((3/20 : ℝ)-1)*radius^2 := by
    change targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
        (Energy.Harmonic.DirichletResponse.realization DiskCovering.N16.Lower.Candidate.Extension.actualResponse θ)
        radius (3/20 : ℝ) =
      Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          (Energy.Harmonic.HarmonicFourier.difference DiskCovering.N16.Lower.Candidate.Input.edges
            (DiskCovering.N16.Lower.Candidate.Extension.fullResponse DiskCovering.N16.Lower.Candidate.Extension.actualResponse))
          (radius^2)) θ + ((3/20 : ℝ)-1)*radius^2
    exact hrepr_theta
  rw [hline1] at hmin
  have hstar_eval :
      Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
          (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
          DiskCovering.N16.Lower.Candidate.starAngles + ((3/20 : ℝ)-1)*radius^2 = 0 := by
    linarith [hzero, hrepr_star']
  have htheta_eval :
      0 ≤ Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
          (DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis.actualDifference (radius^2)) θ +
        ((3/20 : ℝ)-1)*radius^2 := by
    linarith [hmin, hstar_eval]
  rw [hrepr_theta']
  exact htheta_eval

end
end DiskCovering.N16.Lower.Candidate.VarianceGap
