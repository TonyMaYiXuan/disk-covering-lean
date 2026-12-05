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

namespace DiskCovering.N16.Candidate.VarianceGap

open DiskCovering.N16.Classification

open DiskCovering.N16.Root

open scoped BigOperators Matrix
open DiskCovering
open DiskCovering.CosinePolynomial
open DiskCovering.HarmonicFourier
open DiskCovering.N16
open DiskCovering.N16.Candidate
open DiskCovering.N16.Candidate.Extension
open DiskCovering.N16.Candidate.FullAngleInterface
open DiskCovering.N16.Candidate.QuinticAnalysisInterface
open DiskCovering.N16.Candidate.QuinticCurvatureBudget
open DiskCovering.N16.Candidate.QuinticMatrixBindingTransport
open DiskCovering.N16.Candidate.QuinticModeRounding
open DiskCovering.N16.Candidate.QuinticResponseAnalysis
open DiskCovering.N16.Candidate.QuinticPolarPrelude
open DiskCovering.N16.Candidate.QuinticPhaseSemantics
open DiskCovering.N16.Candidate.QuinticSemantics
open DiskCovering.N16.Candidate.QuinticData
open DiskCovering.N16.Candidate.QuinticFourierCompleteBinding
open DiskCovering.N16.Candidate.QuinticCanonicalBinding
open DiskCovering.N16.Candidate.QuinticDirectModeBinding
open DiskCovering.N16.Candidate.QuinticFourierSemantics
open DiskCovering.N16.Candidate.QuinticModeIndexBinding
open DiskCovering.N16.Candidate.QuinticFourierBinding
open DiskCovering.N16.Candidate.QuinticCoefficientFast

noncomputable section

private theorem gap_line_segment (a b : Candidate.Angle) (t : ℝ)
    (i : Candidate.Anchor) :
    Candidate.gap (CosinePolynomial.line a (b-a) t) i =
      (1-t) * Candidate.gap a i + t * Candidate.gap b i := by
  fin_cases i <;> simp [CosinePolynomial.line, Candidate.gap,
    Candidate.extendedAngle] <;> ring

private theorem ordered_line_segment {a b : Candidate.Angle}
    (ha : Candidate.OrderedDomain a) (hb : Candidate.OrderedDomain b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Candidate.OrderedDomain (CosinePolynomial.line a (b-a) t) := by
  refine ⟨?_, ?_⟩
  · simp [CosinePolynomial.line, ha.1, hb.1]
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
    Candidate.Extension.realization Candidate.starAngles = Candidate.star := by
  have hstress := Root.root_stress_goal_of_facts root balance
  have hunit := (Candidate.Extension.actual_response_bounds root).1
  have hcoordinate : ∀ (coord : Point → ℝ),
      coord = Prod.fst ∨ coord = Prod.snd →
      (fun v => coord (Candidate.Extension.realization Candidate.starAngles v)) =
        (fun v => coord (Candidate.star v)) := by
    intro coord hcoord
    rcases hcoord with rfl | rfl
    · let d : Candidate.Node → ℝ := fun v =>
        (Candidate.Extension.realization Candidate.starAngles v).1 -
          (Candidate.star v).1
      have hdAnchor (j : Candidate.Anchor) : d (Candidate.anchorNode j) = 0 := by
        dsimp [d]
        rw [Candidate.Extension.realization_anchors,
          DiskCovering.N16.Root.star_geometry_actual.2.2.1 j,
          Candidate.star_anchor_index]
        simp
      have hscalarSub (f g : Candidate.Edge → ℝ) (v : Candidate.Node) :
          scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2)
              (fun e => f e - g e) v =
            scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2) f v -
            scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2) g v := by
        unfold scalarDivergence
        change
          ((∑ e, if (Candidate.Input.edges e).1 = v then f e - g e else 0) -
            ∑ e, if (Candidate.Input.edges e).2 = v then f e - g e else 0) =
          ((∑ e, if (Candidate.Input.edges e).1 = v then f e else 0) -
            ∑ e, if (Candidate.Input.edges e).2 = v then f e else 0) -
          ((∑ e, if (Candidate.Input.edges e).1 = v then g e else 0) -
            ∑ e, if (Candidate.Input.edges e).2 = v then g e else 0)
        have hs :
            (∑ e, if (Candidate.Input.edges e).1 = v then f e - g e else 0) =
              (∑ e, if (Candidate.Input.edges e).1 = v then f e else 0) -
                ∑ e, if (Candidate.Input.edges e).1 = v then g e else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs <;> ring
        have ht :
            (∑ e, if (Candidate.Input.edges e).2 = v then f e - g e else 0) =
              (∑ e, if (Candidate.Input.edges e).2 = v then f e else 0) -
                ∑ e, if (Candidate.Input.edges e).2 = v then g e else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs <;> ring
        rw [hs, ht]
        ring
      have hforceDiff (e : Candidate.Edge) :
          Root.StressModel.weights e *
              (d (Candidate.Input.edges e).1 - d (Candidate.Input.edges e).2) =
            (weightedForce Candidate.Input.edges Root.StressModel.weights
              (Candidate.Extension.realization Candidate.starAngles) e).1 -
            (weightedForce Candidate.Input.edges Root.StressModel.weights
              Candidate.star e).1 := by
        simp [d, weightedForce, vsub, vsmul]
        ring
      have hscalar (v : Candidate.Node) (hv : v.val ≥ 12) :
          scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2)
              (fun e => Root.StressModel.weights e *
                (d (Candidate.Input.edges e).1 - d (Candidate.Input.edges e).2)) v = 0 := by
        have hvfree : v ∉ Candidate.anchorSet := by
          simpa [Candidate.mem_anchorSet_iff] using hv
        have hactual := congrArg Prod.fst
          (Candidate.Extension.realization_balance root Candidate.starAngles v hvfree)
        have hstar := congrArg Prod.fst
          (hstress.2.2.1 v hv)
        have hforce :
            (fun e : Candidate.Edge => Root.StressModel.weights e *
                (d (Candidate.Input.edges e).1 - d (Candidate.Input.edges e).2)) =
              (fun e : Candidate.Edge =>
                (weightedForce Candidate.Input.edges Root.StressModel.weights
                  (Candidate.Extension.realization Candidate.starAngles) e).1 -
                (weightedForce Candidate.Input.edges Root.StressModel.weights
                  Candidate.star e).1) := by
          funext e
          exact hforceDiff e
        have hzactual : scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2)
              (fun e =>
                (weightedForce Candidate.Input.edges Root.StressModel.weights
                  (Candidate.Extension.realization Candidate.starAngles) e).1) v = 0 := by
          simpa [divergence] using hactual
        have hzstar : scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2)
              (fun e => (weightedForce Candidate.Input.edges Root.StressModel.weights
                Candidate.star e).1) v = 0 := by
          simpa [divergence] using hstar
        rw [hforce, hscalarSub]
        exact sub_eq_zero.mpr (by rw [hzactual, hzstar])
      let x : Fin 26 → ℝ := fun i => d (Candidate.freeNode i)
      have hrow (i : Fin 26) :
          ∑ u : Candidate.Node,
            DirichletResponse.laplacian Candidate.Input.edges Root.StressModel.weights
              (Candidate.freeNode i) u * d u = 0 := by
        calc
          _ = scalarDivergence (fun e => (Candidate.Input.edges e).1)
                (fun e => (Candidate.Input.edges e).2)
                (fun e => Root.StressModel.weights e *
                  (d (Candidate.Input.edges e).1 - d (Candidate.Input.edges e).2))
                (Candidate.freeNode i) :=
            DirichletResponse.laplacian_action Candidate.Input.edges
              Root.StressModel.weights (fun u => d u) (Candidate.freeNode i)
          _ = 0 := hscalar (Candidate.freeNode i) (by
            dsimp [Candidate.freeNode]
            omega)
      have hfreeRow (i : Fin 26) :
          ∑ j : Fin 26,
            Candidate.Extension.freeLaplacian Root.StressModel.weights i j * x j = 0 := by
        have h := hrow i
        rw [Fin.sum_univ_add (a := 12) (b := 26)] at h
        have ha :
            (∑ j : Fin 12,
              DirichletResponse.laplacian Candidate.Input.edges Root.StressModel.weights
                (Candidate.freeNode i) (Fin.castAdd 26 j) * d (Fin.castAdd 26 j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj' : (Fin.castAdd 26 j : Candidate.Node) = Candidate.anchorNode j := by
            apply Fin.ext
            rfl
          rw [hj', hdAnchor]
          simp
        rw [ha, zero_add] at h
        have hnode (j : Fin 26) : (Fin.natAdd 12 j : Candidate.Node) =
            Candidate.freeNode j := by
          apply Fin.ext
          rfl
        simp_rw [hnode] at h
        change (∑ j : Fin 26,
          DirichletResponse.laplacian Candidate.Input.edges Root.StressModel.weights
            (Candidate.freeNode i) (Candidate.freeNode j) * d (Candidate.freeNode j)) = 0
        simpa [Candidate.freeNode] using h
      have hx : Candidate.Extension.freeLaplacian Root.StressModel.weights *ᵥ x = 0 := by
        ext i
        rw [Matrix.mulVec_apply_eq_sum]
        exact hfreeRow i
      have hinj : Function.Injective
          (fun y : Fin 26 → ℝ => Candidate.Extension.freeLaplacian
            Root.StressModel.weights *ᵥ y) :=
        Matrix.mulVec_injective_iff_isUnit.mpr hunit
      have hxzero : x = 0 := hinj (by simp [hx])
      funext v
      by_cases hv : v.val < 12
      · let j : Candidate.Anchor := ⟨v.val, hv⟩
        have hvj : v = Candidate.anchorNode j := by
          apply Fin.ext
          rfl
        rw [hvj]
        dsimp [d] at *
        linarith [hdAnchor j]
      · let i : Fin 26 := ⟨v.val - 12, by have := v.isLt; omega⟩
        have hvi : v = Candidate.freeNode i := by
          apply Fin.ext
          dsimp [i, Candidate.freeNode]
          omega
        rw [hvi]
        have hz := congrFun hxzero i
        dsimp [d] at hz ⊢
        linarith
    · let d : Candidate.Node → ℝ := fun v =>
        (Candidate.Extension.realization Candidate.starAngles v).2 -
          (Candidate.star v).2
      have hdAnchor (j : Candidate.Anchor) : d (Candidate.anchorNode j) = 0 := by
        dsimp [d]
        rw [Candidate.Extension.realization_anchors,
          DiskCovering.N16.Root.star_geometry_actual.2.2.1 j,
          Candidate.star_anchor_index]
        simp
      have hscalarSub (f g : Candidate.Edge → ℝ) (v : Candidate.Node) :
          scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2)
              (fun e => f e - g e) v =
            scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2) f v -
            scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2) g v := by
        unfold scalarDivergence
        change
          ((∑ e, if (Candidate.Input.edges e).1 = v then f e - g e else 0) -
            ∑ e, if (Candidate.Input.edges e).2 = v then f e - g e else 0) =
          ((∑ e, if (Candidate.Input.edges e).1 = v then f e else 0) -
            ∑ e, if (Candidate.Input.edges e).2 = v then f e else 0) -
          ((∑ e, if (Candidate.Input.edges e).1 = v then g e else 0) -
            ∑ e, if (Candidate.Input.edges e).2 = v then g e else 0)
        have hs :
            (∑ e, if (Candidate.Input.edges e).1 = v then f e - g e else 0) =
              (∑ e, if (Candidate.Input.edges e).1 = v then f e else 0) -
                ∑ e, if (Candidate.Input.edges e).1 = v then g e else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs <;> ring
        have ht :
            (∑ e, if (Candidate.Input.edges e).2 = v then f e - g e else 0) =
              (∑ e, if (Candidate.Input.edges e).2 = v then f e else 0) -
                ∑ e, if (Candidate.Input.edges e).2 = v then g e else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs <;> ring
        rw [hs, ht]
        ring
      have hforceDiff (e : Candidate.Edge) :
          Root.StressModel.weights e *
              (d (Candidate.Input.edges e).1 - d (Candidate.Input.edges e).2) =
            (weightedForce Candidate.Input.edges Root.StressModel.weights
              (Candidate.Extension.realization Candidate.starAngles) e).2 -
            (weightedForce Candidate.Input.edges Root.StressModel.weights
              Candidate.star e).2 := by
        simp [d, weightedForce, vsub, vsmul]
        ring
      have hscalar (v : Candidate.Node) (hv : v.val ≥ 12) :
          scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2)
              (fun e => Root.StressModel.weights e *
                (d (Candidate.Input.edges e).1 - d (Candidate.Input.edges e).2)) v = 0 := by
        have hvfree : v ∉ Candidate.anchorSet := by
          simpa [Candidate.mem_anchorSet_iff] using hv
        have hactual := congrArg Prod.snd
          (Candidate.Extension.realization_balance root Candidate.starAngles v hvfree)
        have hstar := congrArg Prod.snd
          (hstress.2.2.1 v hv)
        have hforce :
            (fun e : Candidate.Edge => Root.StressModel.weights e *
                (d (Candidate.Input.edges e).1 - d (Candidate.Input.edges e).2)) =
              (fun e : Candidate.Edge =>
                (weightedForce Candidate.Input.edges Root.StressModel.weights
                  (Candidate.Extension.realization Candidate.starAngles) e).2 -
                (weightedForce Candidate.Input.edges Root.StressModel.weights
                  Candidate.star e).2) := by
          funext e
          exact hforceDiff e
        have hzactual : scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2)
              (fun e =>
                (weightedForce Candidate.Input.edges Root.StressModel.weights
                  (Candidate.Extension.realization Candidate.starAngles) e).2) v = 0 := by
          simpa [divergence] using hactual
        have hzstar : scalarDivergence (fun e => (Candidate.Input.edges e).1)
              (fun e => (Candidate.Input.edges e).2)
              (fun e => (weightedForce Candidate.Input.edges Root.StressModel.weights
                Candidate.star e).2) v = 0 := by
          simpa [divergence] using hstar
        rw [hforce, hscalarSub]
        exact sub_eq_zero.mpr (by rw [hzactual, hzstar])
      let x : Fin 26 → ℝ := fun i => d (Candidate.freeNode i)
      have hrow (i : Fin 26) :
          ∑ u : Candidate.Node,
            DirichletResponse.laplacian Candidate.Input.edges Root.StressModel.weights
              (Candidate.freeNode i) u * d u = 0 := by
        calc
          _ = scalarDivergence (fun e => (Candidate.Input.edges e).1)
                (fun e => (Candidate.Input.edges e).2)
                (fun e => Root.StressModel.weights e *
                  (d (Candidate.Input.edges e).1 - d (Candidate.Input.edges e).2))
                (Candidate.freeNode i) :=
            DirichletResponse.laplacian_action Candidate.Input.edges
              Root.StressModel.weights (fun u => d u) (Candidate.freeNode i)
          _ = 0 := hscalar (Candidate.freeNode i) (by
            dsimp [Candidate.freeNode]
            omega)
      have hfreeRow (i : Fin 26) :
          ∑ j : Fin 26,
            Candidate.Extension.freeLaplacian Root.StressModel.weights i j * x j = 0 := by
        have h := hrow i
        rw [Fin.sum_univ_add (a := 12) (b := 26)] at h
        have ha :
            (∑ j : Fin 12,
              DirichletResponse.laplacian Candidate.Input.edges Root.StressModel.weights
                (Candidate.freeNode i) (Fin.castAdd 26 j) * d (Fin.castAdd 26 j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj' : (Fin.castAdd 26 j : Candidate.Node) = Candidate.anchorNode j := by
            apply Fin.ext
            rfl
          rw [hj', hdAnchor]
          simp
        rw [ha, zero_add] at h
        have hnode (j : Fin 26) : (Fin.natAdd 12 j : Candidate.Node) =
            Candidate.freeNode j := by
          apply Fin.ext
          rfl
        simp_rw [hnode] at h
        change (∑ j : Fin 26,
          DirichletResponse.laplacian Candidate.Input.edges Root.StressModel.weights
            (Candidate.freeNode i) (Candidate.freeNode j) * d (Candidate.freeNode j)) = 0
        simpa [Candidate.freeNode] using h
      have hx : Candidate.Extension.freeLaplacian Root.StressModel.weights *ᵥ x = 0 := by
        ext i
        rw [Matrix.mulVec_apply_eq_sum]
        exact hfreeRow i
      have hinj : Function.Injective
          (fun y : Fin 26 → ℝ => Candidate.Extension.freeLaplacian
            Root.StressModel.weights *ᵥ y) :=
        Matrix.mulVec_injective_iff_isUnit.mpr hunit
      have hxzero : x = 0 := hinj (by simp [hx])
      funext v
      by_cases hv : v.val < 12
      · let j : Candidate.Anchor := ⟨v.val, hv⟩
        have hvj : v = Candidate.anchorNode j := by
          apply Fin.ext
          rfl
        rw [hvj]
        dsimp [d] at *
        linarith [hdAnchor j]
      · let i : Fin 26 := ⟨v.val - 12, by have := v.isLt; omega⟩
        have hvi : v = Candidate.freeNode i := by
          apply Fin.ext
          dsimp [i, Candidate.freeNode]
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
      (fun s => targetVarianceGap Candidate.Input.edges Root.StressModel.weights
        (Candidate.Extension.realization
          (CosinePolynomial.line Candidate.starAngles
            (Candidate.QuinticResponseAnalysis.anchoredDirection h) s))
        radius (3/20 : ℝ)) 0 0 := by
  let dir : Candidate.Angle :=
    Candidate.QuinticResponseAnalysis.anchoredDirection h
  let φ : ℝ → Candidate.Angle := fun s =>
    CosinePolynomial.line Candidate.starAngles dir s
  let z : ℝ → Candidate.Node → Point := fun s =>
    Candidate.Extension.realization (φ s)
  let velocity : Candidate.Node → Point := fun v =>
    (∑ j : Candidate.Anchor,
      Candidate.Extension.fullResponse Candidate.Extension.actualResponse v j *
        (-Real.sin (Candidate.starAngles j) * dir j),
     ∑ j : Candidate.Anchor,
      Candidate.Extension.fullResponse Candidate.Extension.actualResponse v j *
        (Real.cos (Candidate.starAngles j) * dir j))
  have hangle (j : Candidate.Anchor) :
      HasDerivAt (fun s => φ s j) (dir j) 0 := by
    simpa [φ, CosinePolynomial.line] using
      (((hasDerivAt_id (x := (0 : ℝ))).mul_const (dir j)).const_add
        (Candidate.starAngles j))
  have hx (v : Candidate.Node) :
      HasDerivAt (fun s => (z s v).1) (velocity v).1 0 := by
    change HasDerivAt
      (fun s => ∑ j : Candidate.Anchor,
        Candidate.Extension.fullResponse Candidate.Extension.actualResponse v j *
          Real.cos (φ s j)) (velocity v).1 0
    have hs := HasDerivAt.fun_sum
      (fun j (_ : j ∈ (Finset.univ : Finset Candidate.Anchor)) =>
        (hangle j).cos.const_mul
          (Candidate.Extension.fullResponse Candidate.Extension.actualResponse v j))
    simpa [velocity, φ, CosinePolynomial.line, CosinePolynomial.line_zero] using hs
  have hy (v : Candidate.Node) :
      HasDerivAt (fun s => (z s v).2) (velocity v).2 0 := by
    change HasDerivAt
      (fun s => ∑ j : Candidate.Anchor,
        Candidate.Extension.fullResponse Candidate.Extension.actualResponse v j *
          Real.sin (φ s j)) (velocity v).2 0
    have hs := HasDerivAt.fun_sum
      (fun j (_ : j ∈ (Finset.univ : Finset Candidate.Anchor)) =>
        (hangle j).sin.const_mul
          (Candidate.Extension.fullResponse Candidate.Extension.actualResponse v j))
    simpa [velocity, φ, CosinePolynomial.line, CosinePolynomial.line_zero] using hs
  have hz0 : z 0 = Candidate.Extension.realization Candidate.starAngles := by
    funext v
    simp [z, φ, CosinePolynomial.line_zero]
  have hcontact : ∀ e : Candidate.Edge,
      sqDist (z 0 (Candidate.Input.edges e).1)
          (z 0 (Candidate.Input.edges e).2) = radius^2 := by
    rw [hz0, actual_realization_eq_star root balance]
    exact DiskCovering.N16.Root.star_geometry_actual.2.1
  have hstress := Root.root_stress_goal_of_facts root balance
  have hwork : ∀ v : Candidate.Node,
      dot (divergence (fun e => (Candidate.Input.edges e).1)
        (fun e => (Candidate.Input.edges e).2)
        (weightedForce Candidate.Input.edges Root.StressModel.weights (z 0)) v)
        (velocity v) = 0 := by
    intro v
    rw [hz0]
    rw [actual_realization_eq_star root balance]
    by_cases hv : v.val < 12
    · let j : Candidate.Anchor := ⟨v.val, hv⟩
      have hvj : v = Candidate.anchorNode j := by
        apply Fin.ext
        rfl
      rw [hvj]
      have hc := hstress.2.2.2.1 j
      have ha := DiskCovering.N16.Root.star_geometry_actual.2.2.1 j
      have hs := Candidate.star_anchor_index j
      have hjnode : Candidate.anchorNode j = Fin.castAdd 26 j := by
        apply Fin.ext
        rfl
      rw [hjnode]
      have hvel : velocity (Fin.castAdd 26 j) =
          (-(Real.sin (Candidate.starAngles j) * dir j),
            Real.cos (Candidate.starAngles j) * dir j) := by
        simp [velocity, Candidate.Extension.fullResponse,
          DiskCovering.DirichletResponse.fullResponse]
      rw [hvel]
      have hc' := hc
      rw [hjnode] at hc'
      rw [← ha] at hc'
      dsimp [Candidate.circlePoint, cross] at hc'
      have hlin :
          -(Real.sin (Candidate.starAngles j)) *
              (divergence (fun e => (Candidate.Input.edges e).1)
                (fun e => (Candidate.Input.edges e).2)
                (weightedForce Candidate.Input.edges Root.StressModel.weights Candidate.star)
                (Fin.castAdd 26 j)).1 +
            Real.cos (Candidate.starAngles j) *
              (divergence (fun e => (Candidate.Input.edges e).1)
                (fun e => (Candidate.Input.edges e).2)
                (weightedForce Candidate.Input.edges Root.StressModel.weights Candidate.star)
                (Fin.castAdd 26 j)).2 = 0 := by
        nlinarith [hc']
      calc
        _ = dir j * (-(Real.sin (Candidate.starAngles j)) *
              (divergence (fun e => (Candidate.Input.edges e).1)
                (fun e => (Candidate.Input.edges e).2)
                (weightedForce Candidate.Input.edges Root.StressModel.weights Candidate.star)
                (Fin.castAdd 26 j)).1 +
            Real.cos (Candidate.starAngles j) *
              (divergence (fun e => (Candidate.Input.edges e).1)
                (fun e => (Candidate.Input.edges e).2)
                (weightedForce Candidate.Input.edges Root.StressModel.weights Candidate.star)
                (Fin.castAdd 26 j)).2) := by
          simp [dot]
          ring
        _ = 0 := by rw [hlin]; ring
    · have hv12 : v.val ≥ 12 := by omega
      have hz := hstress.2.2.1 v hv12
      rw [hz]
      simp [dot]
  exact targetVarianceGap_deriv_of_contacts_zero
    Candidate.Input.edges Root.StressModel.weights z velocity 0 radius (3/20 : ℝ)
    hx hy hcontact hwork

private theorem actual_first_zero
    (root : RootFiniteFacts) (balance : RootBalanceFacts)
    (h : Fin 11 → ℝ) :
    CosinePolynomial.first HarmonicFourier.rawFrequencyReal
        (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
        Candidate.starAngles
        (Candidate.QuinticResponseAnalysis.anchoredDirection h) = 0 := by
  let dir : Candidate.Angle :=
    Candidate.QuinticResponseAnalysis.anchoredDirection h
  let φ : ℝ → Candidate.Angle := fun s =>
    CosinePolynomial.line Candidate.starAngles dir s
  have htarget := actual_target_deriv_zero root balance h
  have hrealization (θ : Candidate.Angle) :
      HarmonicFourier.realization
          (Candidate.Extension.fullResponse Candidate.Extension.actualResponse) θ =
        Candidate.Extension.realization θ := by
    funext v
    rfl
  have hrepr (s : ℝ) :
      targetVarianceGap Candidate.Input.edges Root.StressModel.weights
          (Candidate.Extension.realization (φ s)) radius (3/20 : ℝ) =
        CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
          (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
          (φ s) + ((3/20 : ℝ)-1)*radius^2 := by
    have hh := Candidate.QuinticResponseAnalysis.targetVarianceGap_rawRepresentation
      Root.StressModel.weights
      (Candidate.Extension.fullResponse Candidate.Extension.actualResponse)
      (φ s) radius (by exact radius_positive.ne')
      (Root.root_weight_sum_of_multiplier_sum balance.multiplier_sum)
    rw [hrealization (φ s)] at hh
    change targetVarianceGap Candidate.Input.edges Root.StressModel.weights
        (Candidate.Extension.realization (φ s)) radius (3/20 : ℝ) =
      CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
        (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          (HarmonicFourier.difference Candidate.Input.edges
            (Candidate.Extension.fullResponse Candidate.Extension.actualResponse))
          (radius^2)) (φ s) + ((3/20 : ℝ)-1)*radius^2
    exact hh
  have hfun :
      (fun s => targetVarianceGap Candidate.Input.edges Root.StressModel.weights
        (Candidate.Extension.realization (φ s)) radius (3/20 : ℝ)) =
      (fun s => CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
        (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
        (φ s) + ((3/20 : ℝ)-1)*radius^2) := by
    funext s
    exact hrepr s
  have htarget' :
      HasDerivAt
        (fun s => CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
          (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
          (φ s) + ((3/20 : ℝ)-1)*radius^2) 0 0 := by
    rw [← hfun]
    exact htarget
  have heval := CosinePolynomial.evaluate_line_deriv
    HarmonicFourier.rawFrequencyReal
    (fun m => Candidate.QuinticResponseAnalysis.candidateRawCoefficients
      Root.StressModel.weights
      Candidate.QuinticResponseAnalysis.actualDifference (radius^2) m)
    Candidate.starAngles dir 0
  have hconst : HasDerivAt (fun _ : ℝ => ((3/20 : ℝ)-1)*radius^2) 0 0 :=
    hasDerivAt_const 0 _
  have hsum := heval.add hconst
  have hu := htarget'.unique hsum
  simpa [dir, φ, CosinePolynomial.line_zero] using hu.symm

private theorem mode_phase_trig (m : Candidate.QuinticAnalysisInterface.ModeIndex)
    (θ : Candidate.Angle) (hθ : Candidate.OrderedDomain θ) :
    Real.cos (CosinePolynomial.phase
      (fun i => ((Candidate.QuinticData.modes m).frequency i : ℝ)) θ) =
        (Candidate.QuinticPhaseSemantics.modeParitySign m : ℝ) *
          Real.cos ((Candidate.QuinticPhaseSemantics.modePhase m : ℝ) +
            ∑ i, Candidate.simplexCoordinate θ i *
              Candidate.QuinticPhaseSemantics.modeVertex m i) ∧
    Real.sin (CosinePolynomial.phase
      (fun i => ((Candidate.QuinticData.modes m).frequency i : ℝ)) θ) =
        (Candidate.QuinticPhaseSemantics.modeParitySign m : ℝ) *
          Real.sin ((Candidate.QuinticPhaseSemantics.modePhase m : ℝ) +
            ∑ i, Candidate.simplexCoordinate θ i *
              Candidate.QuinticPhaseSemantics.modeVertex m i) := by
  let n : ℤ := Candidate.QuinticPhaseSemantics.modeTailMin m +
    Candidate.QuinticPhaseSemantics.modeTailMax m
  have hdecomp :
      CosinePolynomial.phase
          (fun i => ((Candidate.QuinticData.modes m).frequency i : ℝ)) θ =
        (Candidate.QuinticPhaseSemantics.modePhase m : ℝ) +
          ∑ i, Candidate.simplexCoordinate θ i *
            Candidate.QuinticPhaseSemantics.modeVertex m i +
          (n : ℝ) * Real.pi := by
    have ha := Candidate.QuinticPhaseSemantics.mode_phase_affine m θ hθ
    have hfreq :
        (∑ i : Candidate.Anchor,
          ((Candidate.QuinticData.modes m).frequency i : ℝ) * (i.val : ℝ)) =
          ∑ i : Candidate.Anchor, (i.val : ℝ) *
            ((Candidate.QuinticData.modes m).frequency i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hc :
        (Candidate.Input.cap : ℝ) *
            ∑ i : Candidate.Anchor,
              ((Candidate.QuinticData.modes m).frequency i : ℝ) * (i.val : ℝ) -
          Candidate.simplexSurplus *
            (Candidate.QuinticPhaseSemantics.modeCenter m : ℝ) =
          (Candidate.QuinticPhaseSemantics.modePhase m : ℝ) +
            (n : ℝ) * Real.pi := by
      dsimp [n, Candidate.QuinticPhaseSemantics.modePhase,
        Candidate.QuinticPhaseSemantics.modeCenter, Candidate.simplexSurplus]
      push_cast
      rw [hfreq]
      ring
    change (∑ i : Candidate.Anchor,
      ((Candidate.QuinticData.modes m).frequency i : ℝ) * θ i) = _
    rw [ha, hc]
    ring
  have hnreal :
      (Candidate.QuinticPhaseSemantics.modeParitySign m : ℝ) = (-1 : ℝ)^n := by
    by_cases hpar : n % 2 = 0
    · have he : Even n := Int.not_odd_iff_even.mp
        ((Int.not_odd_iff).mpr hpar)
      have hp : (-1 : ℝ)^n = 1 := by
        rw [← Int.cast_negOnePow ℝ n, Int.negOnePow_even n he]
        norm_num
      have hpar' :
          (Candidate.QuinticPhaseSemantics.modeTailMin m +
            Candidate.QuinticPhaseSemantics.modeTailMax m) % 2 = 0 := by
        simpa [n] using hpar
      simp [Candidate.QuinticPhaseSemantics.modeParitySign, hpar', hp]
    · have hmod : n % 2 = 1 := by omega
      have ho : Odd n := Int.odd_iff.mpr hmod
      have hp : (-1 : ℝ)^n = -1 := by
        rw [← Int.cast_negOnePow ℝ n, Int.negOnePow_odd n ho]
        norm_num
      have hpar' :
          ¬ (Candidate.QuinticPhaseSemantics.modeTailMin m +
            Candidate.QuinticPhaseSemantics.modeTailMax m) % 2 = 0 := by
        simpa [n] using hpar
      simp [Candidate.QuinticPhaseSemantics.modeParitySign, hpar', hp]
  rw [hdecomp]
  constructor
  · rw [Real.cos_add_int_mul_pi _ n, ← hnreal]
  · rw [Real.sin_add_int_mul_pi _ n, ← hnreal]

private def proposalRawCoefficient : HarmonicFourier.RawMode 12 → ℚ :=
  Sum.elim
    (fun p : Candidate.Anchor × Candidate.Anchor =>
      (7/10 : ℚ) * rationalPairWork p.1 p.2)
    (fun p : (Candidate.Anchor × Candidate.Anchor) ×
        (Candidate.Anchor × Candidate.Anchor) =>
      ((3/20 : ℚ) / rationalTarget) *
        rationalQuarticWork p.1.1 p.1.2 p.2.1 p.2.2)

private theorem signed_of_canonical (raw a : HarmonicFourier.Frequency 12)
    (h : a = HarmonicFourier.canonical raw) :
    raw = a ∨ raw = -a := by
  rcases HarmonicFourier.canonical_eq_or_neg raw with hp | hn
  · exact Or.inl (h.trans hp).symm
  · apply Or.inr
    rw [h, hn]
    simp

private theorem proposal_weight_cast (e : Fin 54) :
    (rationalWeight e : ℝ) = Candidate.Extension.proposalWeights e := by
  change
    (((Candidate.IntegerInput.weights e : ℚ) /
        (Candidate.IntegerCertificate.scaleNat : ℚ) : ℚ) : ℝ) =
      (Candidate.Input.proposedWeights e : ℝ)
  have h := Candidate.IntegerBinding.weights_value_binding e
  exact congrArg (fun q : ℚ => (q : ℝ)) h

private theorem proposal_difference_cast' (e : Fin 54) (i : Fin 12) :
    (rationalDifference e i : ℝ) =
      Candidate.QuinticResponseAnalysis.proposalDifference e i := by
  have hresponse (a : Fin 26) (j : Fin 12) :
      ((Candidate.QuinticCoefficientFast.runtimeActual.response a j : ℚ) /
          (Candidate.IntegerCertificate.scaleNat : ℚ) : ℝ) =
        Candidate.Extension.proposalResponse a j := by
    have hruntime :
        Candidate.QuinticCoefficientFast.runtimeActual.response a j =
          Candidate.IntegerInput.response a j := by
      rfl
    have h := Candidate.IntegerBinding.response_value_binding a j
    rw [hruntime]
    simpa [Candidate.QuinticCoefficientFast.runtimeActual,
      Candidate.Extension.proposalResponse,
      Candidate.Certificate.actual,
      Candidate.IntegerCertificate.scaleInt,
      Candidate.IntegerCertificate.scaleNat,
      Candidate.IntegerBinding.scaleNat] using
      congrArg (fun q : ℚ => (q : ℝ)) h
  have hnode (v : Candidate.Node) (j : Fin 12) :
      ((Candidate.IntegerCertificate.responseAt
          Candidate.QuinticCoefficientFast.runtimeActual v j : ℚ) /
          (Candidate.IntegerCertificate.scaleNat : ℚ) : ℝ) =
        Candidate.Extension.fullResponse Candidate.Extension.proposalResponse v j := by
    by_cases hv : v.val < 12
    · let a : Fin 12 := ⟨v.val, hv⟩
      have hva : v = Fin.castAdd 26 a := by
        apply Fin.ext
        rfl
      rw [hva]
      by_cases haj : a = j
      · subst j
        simp [Candidate.IntegerCertificate.responseAt,
          Candidate.Extension.fullResponse,
          DiskCovering.DirichletResponse.fullResponse,
          Candidate.IntegerCertificate.scaleInt,
          Candidate.IntegerCertificate.scaleNat]
      · have hval : ¬a.val = j.val := by
          intro h
          exact haj (Fin.ext h)
        simp [Candidate.IntegerCertificate.responseAt,
          Candidate.Extension.fullResponse,
          DiskCovering.DirichletResponse.fullResponse,
          haj, hval, Candidate.IntegerCertificate.scaleNat]
    · let a : Fin 26 := ⟨v.val - 12, by omega⟩
      have hva : v = Fin.natAdd 12 a := by
        apply Fin.ext
        dsimp [a]
        omega
      rw [hva]
      simpa [Candidate.IntegerCertificate.responseAt,
        Candidate.Extension.fullResponse,
        DiskCovering.DirichletResponse.fullResponse] using hresponse a j
  have he :
      (Candidate.QuinticCoefficientFast.runtimeActual.edges e) =
        Candidate.Input.edges e := by
    change Candidate.IntegerTopologyInput.edges e = Candidate.Input.edges e
    exact Candidate.IntegerTopologyBinding.topology_binding.2.2.1 e
  change
    (((Candidate.IntegerCertificate.responseDifference
        Candidate.QuinticCoefficientFast.runtimeActual e i : ℚ) /
        (Candidate.IntegerCertificate.scaleNat : ℚ) : ℚ) : ℝ) =
      Candidate.QuinticResponseAnalysis.proposalDifference e i
  rw [show Candidate.QuinticResponseAnalysis.proposalDifference e i =
      Candidate.Extension.fullResponse Candidate.Extension.proposalResponse
          (Candidate.Input.edges e).1 i -
        Candidate.Extension.fullResponse Candidate.Extension.proposalResponse
          (Candidate.Input.edges e).2 i by
        rfl]
  simp only [Candidate.IntegerCertificate.responseDifference]
  rw [he]
  calc
    _ =
        ((Candidate.IntegerCertificate.responseAt
            Candidate.QuinticCoefficientFast.runtimeActual
            (Candidate.Input.edges e).1 i : ℝ) /
            (Candidate.IntegerCertificate.scaleNat : ℝ)) -
          ((Candidate.IntegerCertificate.responseAt
            Candidate.QuinticCoefficientFast.runtimeActual
            (Candidate.Input.edges e).2 i : ℝ) /
            (Candidate.IntegerCertificate.scaleNat : ℝ)) := by
          push_cast
          ring
    _ = _ := by
      have hnode_real (v : Candidate.Node) (j : Fin 12) :
          (Candidate.IntegerCertificate.responseAt
              Candidate.QuinticCoefficientFast.runtimeActual v j : ℝ) /
              (Candidate.IntegerCertificate.scaleNat : ℝ) =
            Candidate.Extension.fullResponse
              Candidate.Extension.proposalResponse v j := by
        simpa [Rat.cast_div, Rat.cast_intCast] using hnode v j
      rw [hnode_real, hnode_real]

private theorem proposal_target_cast :
    (rationalTarget : ℝ) = (Candidate.Input.proposedRadiusSquared : ℝ) := by
  change
    (((Candidate.IntegerInput.target : ℚ) /
        (Candidate.IntegerCertificate.scaleNat : ℚ) : ℚ) : ℝ) =
      (Candidate.Input.proposedRadiusSquared : ℝ)
  exact congrArg (fun q : ℚ => (q : ℝ))
    Candidate.IntegerBinding.target_value_binding

private theorem proposal_raw_coefficient_binding
    (r : HarmonicFourier.RawMode 12) :
    (proposalRawCoefficient r : ℝ) =
      Candidate.QuinticResponseAnalysis.candidateRawCoefficients
        Candidate.Extension.proposalWeights
        Candidate.QuinticResponseAnalysis.proposalDifference
        (Candidate.Input.proposedRadiusSquared : ℝ) r := by
  cases r with
  | inl p =>
      simp only [proposalRawCoefficient,
        Candidate.QuinticResponseAnalysis.candidateRawCoefficients,
        Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
        Rat.cast_mul, HarmonicTensorBounds.quadraticMoment,
        HarmonicTensorBounds.weighted, HarmonicTensorBounds.quadratic,
        HarmonicTensorBounds.tensor]
      have hpair :
          (rationalPairWork p.1 p.2 : ℝ) =
            ∑ e, Candidate.Extension.proposalWeights e *
              (Candidate.QuinticResponseAnalysis.proposalDifference e p.1 *
                Candidate.QuinticResponseAnalysis.proposalDifference e p.2) := by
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
        Candidate.QuinticResponseAnalysis.candidateRawCoefficients,
        Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
        Rat.cast_mul, Rat.cast_div, HarmonicTensorBounds.quarticMoment,
        HarmonicTensorBounds.weighted, HarmonicTensorBounds.quartic,
        HarmonicTensorBounds.quadratic, HarmonicTensorBounds.tensor]
      have hquartic :
          (rationalQuarticWork p.1.1 p.1.2 p.2.1 p.2.2 : ℝ) =
            ∑ e, Candidate.Extension.proposalWeights e *
              (Candidate.QuinticResponseAnalysis.proposalDifference e p.1.1 *
                (Candidate.QuinticResponseAnalysis.proposalDifference e p.1.2 *
                  (Candidate.QuinticResponseAnalysis.proposalDifference e p.2.1 *
                    Candidate.QuinticResponseAnalysis.proposalDifference e p.2.2))) := by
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
          (Candidate.Input.proposedRadiusSquared : ℝ) ≠ 0 := by
        norm_num [Candidate.Input.proposedRadiusSquared]
      field_simp [htarget0]
      ring

private def proposalRawIndex : HarmonicFourier.RawMode 12 →
    Candidate.QuinticAnalysisInterface.ModeIndex :=
  Sum.elim
    (fun p : Candidate.Anchor × Candidate.Anchor =>
      ⟨modeIndexOf (Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2),
        pair_mode_index_lt p.1 p.2⟩)
    (fun p : (Candidate.Anchor × Candidate.Anchor) ×
        (Candidate.Anchor × Candidate.Anchor) =>
      ⟨modeIndexOf (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2),
        (direct_quartic_mode p.1.1 p.1.2 p.2.1 p.2.2).1⟩)

private theorem proposal_raw_signed (r : HarmonicFourier.RawMode 12) :
    HarmonicFourier.rawFrequency r =
        (Candidate.QuinticData.modes (proposalRawIndex r)).frequency ∨
      HarmonicFourier.rawFrequency r =
        -(Candidate.QuinticData.modes (proposalRawIndex r)).frequency := by
  cases r with
  | inl p =>
      dsimp [proposalRawIndex, HarmonicFourier.rawFrequency]
      have hfreq :=
        (pair_mode_index_iff p.1 p.2
          (⟨modeIndexOf (Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2),
            pair_mode_index_lt p.1 p.2⟩)).mp rfl
      have hcanon := pair_canonical_binding p.1 p.2
      exact signed_of_canonical _ _ (hcanon.trans hfreq).symm
  | inr p =>
      dsimp [proposalRawIndex, HarmonicFourier.rawFrequency]
      have hfreq :=
        (quartic_mode_index_iff p.1.1 p.1.2 p.2.1 p.2.2
          (⟨modeIndexOf (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2),
            (direct_quartic_mode p.1.1 p.1.2 p.2.1 p.2.2).1⟩)).mp rfl
      have hcanon := quartic_canonical_binding p.1.1 p.1.2 p.2.1 p.2.2
      exact signed_of_canonical _ _ (hcanon.trans hfreq).symm

private theorem proposal_pair_if
    (m : Candidate.QuinticAnalysisInterface.ModeIndex)
    (p : Candidate.Anchor × Candidate.Anchor) :
    (if proposalRawIndex (Sum.inl p) = m then proposalRawCoefficient (Sum.inl p) else 0) =
      (7/10 : ℚ) *
        (if Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2 =
            (Candidate.QuinticData.modes m).frequency then
          rationalPairWork p.1 p.2 else 0) := by
  dsimp [proposalRawIndex, proposalRawCoefficient]
  by_cases h : modeIndexOf (Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2) = m.val
  · have hf := (pair_mode_index_iff p.1 p.2 m).mp h
    have hb : modeIndexOf (Candidate.QuinticData.modes m).frequency < 2278 := by
      rw [mode_index_of_mode m]
      exact m.isLt
    have hindex :
        (⟨modeIndexOf (Candidate.QuinticData.modes m).frequency,
          hb⟩ :
            Candidate.QuinticAnalysisInterface.ModeIndex) = m := by
      apply Fin.ext
      exact mode_index_of_mode m
    simp [hf, hindex]
  · have hm :
        (⟨modeIndexOf (Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2),
          pair_mode_index_lt p.1 p.2⟩ : Candidate.QuinticAnalysisInterface.ModeIndex) ≠ m := by
      intro hh
      exact h (congrArg Fin.val hh)
    have hf : ¬ Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2 =
        (Candidate.QuinticData.modes m).frequency := by
      intro hh
      exact h ((pair_mode_index_iff p.1 p.2 m).mpr hh)
    simp [hm, hf]

private theorem proposal_quartic_if
    (m : Candidate.QuinticAnalysisInterface.ModeIndex)
    (p : (Candidate.Anchor × Candidate.Anchor) ×
      (Candidate.Anchor × Candidate.Anchor)) :
    (if proposalRawIndex (Sum.inr p) = m then proposalRawCoefficient (Sum.inr p) else 0) =
      ((3/20 : ℚ) / rationalTarget) *
        (if Candidate.QuinticCoefficientFast.quarticFrequency
            p.1.1 p.1.2 p.2.1 p.2.2 =
            (Candidate.QuinticData.modes m).frequency then
          rationalQuarticWork p.1.1 p.1.2 p.2.1 p.2.2 else 0) := by
  dsimp [proposalRawIndex, proposalRawCoefficient]
  by_cases h : modeIndexOf (Candidate.QuinticCoefficientFast.quarticFrequency
      p.1.1 p.1.2 p.2.1 p.2.2) = m.val
  · have hf := (quartic_mode_index_iff p.1.1 p.1.2 p.2.1 p.2.2 m).mp h
    have hb : modeIndexOf (Candidate.QuinticData.modes m).frequency < 2278 := by
      rw [mode_index_of_mode m]
      exact m.isLt
    have hindex :
        (⟨modeIndexOf (Candidate.QuinticData.modes m).frequency,
          hb⟩ :
            Candidate.QuinticAnalysisInterface.ModeIndex) = m := by
      apply Fin.ext
      exact mode_index_of_mode m
    simp [hf, hindex]
  · have hm :
        (⟨modeIndexOf (Candidate.QuinticCoefficientFast.quarticFrequency
            p.1.1 p.1.2 p.2.1 p.2.2),
          (direct_quartic_mode p.1.1 p.1.2 p.2.1 p.2.2).1⟩ :
            Candidate.QuinticAnalysisInterface.ModeIndex) ≠ m := by
      intro hh
      exact h (congrArg Fin.val hh)
    have hf : ¬ Candidate.QuinticCoefficientFast.quarticFrequency
        p.1.1 p.1.2 p.2.1 p.2.2 =
        (Candidate.QuinticData.modes m).frequency := by
      intro hh
      exact h ((quartic_mode_index_iff p.1.1 p.1.2 p.2.1 p.2.2 m).mpr hh)
    simp [hm, hf]

private theorem proposal_raw_grouped (m : Candidate.QuinticAnalysisInterface.ModeIndex) :
    slowFourierCoefficient m =
      ∑ r : HarmonicFourier.RawMode 12,
        if proposalRawIndex r = m then proposalRawCoefficient r else 0 := by
  rw [slow_eq_grouped]
  unfold groupedCoefficientCorrect
  rw [Fintype.sum_sum_type]
  simp_rw [proposal_pair_if, proposal_quartic_if]
  simp only [Finset.mul_sum, Fintype.sum_prod_type]

private theorem proposal_second_eq_quintic
    (θ : Candidate.Angle) (hθ : Candidate.OrderedDomain θ)
    (h : Fin 11 → ℝ) :
    CosinePolynomial.second HarmonicFourier.rawFrequencyReal
        (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Candidate.Extension.proposalWeights
          Candidate.QuinticResponseAnalysis.proposalDifference
          (Candidate.Input.proposedRadiusSquared : ℝ)) θ
        (Candidate.QuinticResponseAnalysis.anchoredDirection h) =
      SimplexBernstein.quadraticForm
        (DiskCovering.QuinticSimplex.quinticCosineMatrix
          Candidate.QuinticSemantics.modeFrequency
          Candidate.QuinticPolarPrelude.modeAmplitude
          (fun m => (Candidate.QuinticPhaseSemantics.modePhase m : ℝ))
          Candidate.QuinticPhaseSemantics.modeVertex
          (Candidate.simplexCoordinate θ)) h := by
  have hg := CosinePolynomial.second_grouped
    (fun m i => (Candidate.QuinticData.modes m).frequency i)
    HarmonicFourier.rawFrequency proposalRawIndex
    slowFourierCoefficient proposalRawCoefficient
    proposal_raw_grouped proposal_raw_signed θ
    (Candidate.QuinticResponseAnalysis.anchoredDirection h)
  have hraw :
      (fun r : HarmonicFourier.RawMode 12 =>
        (proposalRawCoefficient r : ℝ)) =
        Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Candidate.Extension.proposalWeights
          Candidate.QuinticResponseAnalysis.proposalDifference
          (Candidate.Input.proposedRadiusSquared : ℝ) := by
    funext r
    exact proposal_raw_coefficient_binding r
  rw [hraw] at hg
  have hrawReal : HarmonicFourier.rawFrequencyReal (n := 12) =
      (fun (r : HarmonicFourier.RawMode 12) (i : Fin 12) =>
        (HarmonicFourier.rawFrequency r i : ℝ)) := rfl
  rw [hrawReal]
  rw [← hg]
  unfold CosinePolynomial.second
  unfold DiskCovering.QuinticSimplex.quinticCosineMatrix
  rw [DiskCovering.QuinticSimplex.quadraticForm_sum_smul_rankOne]
  have hphase (m : Candidate.QuinticAnalysisInterface.ModeIndex) :
      CosinePolynomial.phase
          (fun i => ((Candidate.QuinticData.modes m).frequency i : ℝ))
            (Candidate.QuinticResponseAnalysis.anchoredDirection h) =
        ∑ d : Fin 11,
          (Candidate.QuinticSemantics.modeFrequency m d : ℝ) * h d := by
    simp [CosinePolynomial.phase,
      Candidate.QuinticResponseAnalysis.anchoredDirection,
      Candidate.QuinticSemantics.modeFrequency, Fin.sum_univ_succ]
  apply Finset.sum_congr rfl
  intro m hm
  have htrig := mode_phase_trig m θ hθ
  rw [htrig.1, hphase]
  simp only [Candidate.QuinticPolarPrelude.modeAmplitude]
  ring

private theorem actual_second_lower
    (root : RootFiniteFacts) (balance : RootBalanceFacts)
    (θ : Candidate.Angle) (hθ : Candidate.OrderedDomain θ)
    (h : Fin 11 → ℝ) :
    (1/1000000 : ℝ) * ∑ d, h d^2 ≤
      CosinePolynomial.second HarmonicFourier.rawFrequencyReal
        (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          Candidate.QuinticResponseAnalysis.actualDifference (radius^2)) θ
        (Candidate.QuinticResponseAnalysis.anchoredDirection h) := by
  have houter := Candidate.ordered_in_outer hθ
  have hsurplus : 0 < Candidate.simplexSurplus := by
    dsimp [Candidate.simplexSurplus, Candidate.Input.cap]
    nlinarith [Real.pi_lt_d20]
  have hx := Candidate.outer_to_simplex hsurplus houter
  have hcurv := Candidate.QuinticAnalysisInterface.quintic_curvature_with_budget
    Candidate.QuinticModeRounding.modeRoundingDelta
    (1/1000000 : ℝ) (1/10^14 : ℝ)
    Candidate.QuinticCurvatureBudget.modeRoundingDelta_nonneg
    Candidate.QuinticModeRounding.mode_rounding_goal
    Candidate.QuinticModeRounding.remainder_goal
    Candidate.QuinticMatrixBindingTransport.matrixBindingGoal_proved
    Candidate.QuinticCurvatureBudget.curvature_budget_goal
    (Candidate.simplexCoordinate θ) h hx.1 hx.2
  have herr := Candidate.QuinticResponseAnalysis.actualRawSecond_error_anchored
    root balance θ h
  have hproposal := proposal_second_eq_quintic θ hθ h
  have hproposal_lower :
      (1/1000000 : ℝ) * ∑ d, h d^2 ≤
        CosinePolynomial.second HarmonicFourier.rawFrequencyReal
          (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Candidate.Extension.proposalWeights
            Candidate.QuinticResponseAnalysis.proposalDifference
            (Candidate.Input.proposedRadiusSquared : ℝ)) θ
          (Candidate.QuinticResponseAnalysis.anchoredDirection h) := by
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
  let h : Fin 11 → ℝ := fun d => θ d.succ - Candidate.starAngles d.succ
  let dir : Candidate.Angle :=
    Candidate.QuinticResponseAnalysis.anchoredDirection h
  have hdir : dir = fun i => θ i - Candidate.starAngles i := by
    dsimp [dir]
    have hq0 : (fun i : Candidate.Anchor => θ i - Candidate.starAngles i) 0 = 0 := by
      simp [hθ.1, Candidate.starAngles]
    have hanch := Candidate.QuinticResponseAnalysis.anchoredDirection_eq_of_zero
      (fun i : Candidate.Anchor => θ i - Candidate.starAngles i) hq0
    simpa [h] using hanch
  have hline1 : CosinePolynomial.line Candidate.starAngles dir 1 = θ := by
    funext i
    simp [CosinePolynomial.line, dir, hdir]
  have hsecond : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ CosinePolynomial.second HarmonicFourier.rawFrequencyReal
        (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
        (CosinePolynomial.line Candidate.starAngles dir t) dir := by
    intro t ht
    have hθt := ordered_line_segment
      (a := Candidate.starAngles) (b := θ)
      DiskCovering.N16.Root.ordered_candidate_domain_actual hθ ht
    have hbound := actual_second_lower root balance _ hθt h
    have hnonneg : 0 ≤ ∑ d : Fin 11, h d^2 :=
      Finset.sum_nonneg (fun d _ => sq_nonneg (h d))
    have hbound' : 0 ≤
        CosinePolynomial.second HarmonicFourier.rawFrequencyReal
          (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
          (CosinePolynomial.line Candidate.starAngles (θ-Candidate.starAngles) t)
          (Candidate.QuinticResponseAnalysis.anchoredDirection h) := by
      nlinarith
    have hanch :
        Candidate.QuinticResponseAnalysis.anchoredDirection h =
          (fun i => θ i - Candidate.starAngles i) := by
      simpa [dir] using hdir
    have hsub : θ - Candidate.starAngles =
        (fun i => θ i - Candidate.starAngles i) := by
      funext i
      rfl
    have hline_dir : CosinePolynomial.line Candidate.starAngles dir t =
        CosinePolynomial.line Candidate.starAngles (θ-Candidate.starAngles) t := by
      rw [hdir]
      rfl
    rw [hline_dir]
    change 0 ≤
      CosinePolynomial.second HarmonicFourier.rawFrequencyReal
        (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
        (CosinePolynomial.line Candidate.starAngles (θ-Candidate.starAngles) t)
        (Candidate.QuinticResponseAnalysis.anchoredDirection h)
    exact hbound'
  have hfirst := actual_first_zero root balance h
  have hmin := CosinePolynomial.line_minimum
    HarmonicFourier.rawFrequencyReal
    (fun m => (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
      Root.StressModel.weights
      Candidate.QuinticResponseAnalysis.actualDifference (radius^2) m))
    Candidate.starAngles dir hsecond hfirst
  have hsum : ∑ e : Candidate.Edge, Root.StressModel.weights e = 1 :=
    Root.root_weight_sum_of_multiplier_sum balance.multiplier_sum
  have hcontact : ∀ e : Candidate.Edge,
      sqDist (Candidate.Extension.realization Candidate.starAngles
        (Candidate.Input.edges e).1)
        (Candidate.Extension.realization Candidate.starAngles
        (Candidate.Input.edges e).2) = radius^2 := by
    rw [actual_realization_eq_star root balance]
    exact (DiskCovering.N16.Root.star_geometry_actual.2.1)
  have hzero := targetVarianceGap_zero_of_contacts Candidate.Input.edges
    Root.StressModel.weights
    (Candidate.Extension.realization Candidate.starAngles) radius (3/20 : ℝ)
    hsum hcontact
  have hrepr_star := Candidate.QuinticResponseAnalysis.targetVarianceGap_rawRepresentation
    Root.StressModel.weights (Candidate.Extension.fullResponse Candidate.Extension.actualResponse)
    Candidate.starAngles radius (by exact radius_positive.ne') hsum
  have hrepr_theta := Candidate.QuinticResponseAnalysis.targetVarianceGap_rawRepresentation
    Root.StressModel.weights (Candidate.Extension.fullResponse Candidate.Extension.actualResponse)
    θ radius (by exact radius_positive.ne') hsum
  have hrealization (φ : Candidate.Angle) :
      HarmonicFourier.realization
          (Candidate.Extension.fullResponse Candidate.Extension.actualResponse) φ =
        DiskCovering.DirichletResponse.realization Candidate.Extension.actualResponse φ := by
    funext v
    rfl
  rw [hrealization Candidate.starAngles] at hrepr_star
  rw [hrealization θ] at hrepr_theta
  have hrepr_star' :
      targetVarianceGap Candidate.Input.edges Root.StressModel.weights
        (Candidate.Extension.realization Candidate.starAngles) radius (3/20 : ℝ) =
        CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
          (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
          Candidate.starAngles + ((3/20 : ℝ)-1)*radius^2 := by
    change targetVarianceGap Candidate.Input.edges Root.StressModel.weights
        (DiskCovering.DirichletResponse.realization Candidate.Extension.actualResponse
          Candidate.starAngles) radius (3/20 : ℝ) =
      CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
        (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          (HarmonicFourier.difference Candidate.Input.edges
            (Candidate.Extension.fullResponse Candidate.Extension.actualResponse))
          (radius^2)) Candidate.starAngles + ((3/20 : ℝ)-1)*radius^2
    exact hrepr_star
  have hrepr_theta' :
      targetVarianceGap Candidate.Input.edges Root.StressModel.weights
        (Candidate.Extension.realization θ) radius (3/20 : ℝ) =
        CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
          (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            Candidate.QuinticResponseAnalysis.actualDifference (radius^2)) θ +
          ((3/20 : ℝ)-1)*radius^2 := by
    change targetVarianceGap Candidate.Input.edges Root.StressModel.weights
        (DiskCovering.DirichletResponse.realization Candidate.Extension.actualResponse θ)
        radius (3/20 : ℝ) =
      CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
        (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
          Root.StressModel.weights
          (HarmonicFourier.difference Candidate.Input.edges
            (Candidate.Extension.fullResponse Candidate.Extension.actualResponse))
          (radius^2)) θ + ((3/20 : ℝ)-1)*radius^2
    exact hrepr_theta
  rw [hline1] at hmin
  have hstar_eval :
      CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
          (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            Candidate.QuinticResponseAnalysis.actualDifference (radius^2))
          Candidate.starAngles + ((3/20 : ℝ)-1)*radius^2 = 0 := by
    linarith [hzero, hrepr_star']
  have htheta_eval :
      0 ≤ CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
          (Candidate.QuinticResponseAnalysis.candidateRawCoefficients
            Root.StressModel.weights
            Candidate.QuinticResponseAnalysis.actualDifference (radius^2)) θ +
        ((3/20 : ℝ)-1)*radius^2 := by
    linarith [hmin, hstar_eval]
  rw [hrepr_theta']
  exact htheta_eval

end
end DiskCovering.N16.Candidate.VarianceGap
