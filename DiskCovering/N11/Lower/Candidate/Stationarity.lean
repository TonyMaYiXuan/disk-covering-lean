module

public import DiskCovering.N11.Lower.Candidate.BridgeContracts
public import DiskCovering.Energy.Harmonic.TargetVarianceDifferential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Stationarity and root identity for the fixed N11 Dirichlet network.
The only numerical input is the existing response check; root balances,
contacts, and anchor tangencies remain explicit same-root hypotheses. -/

namespace DiskCovering.N11.Lower.Candidate.CandidateStationarity11
open Energy.Harmonic (targetVarianceGap targetVarianceGap_deriv_of_contacts_zero)
open Energy.Graph (divergence scalarDivergence weightedForce)
open Geometry.Basic (dot vsmul vsub)
open scoped BigOperators Matrix
open DiskCovering.N11.Lower.Candidate.CandidateSemantics11 DiskCovering.N11.Lower.Candidate.CandidatePerturbation11 DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11
noncomputable section

private theorem scalarDivergence_sub {E V : Type*} [Fintype E] [DecidableEq V]
    (source target : E → V) (f g : E → ℝ) (v : V) :
    scalarDivergence source target (fun e => f e - g e) v =
      scalarDivergence source target f v - scalarDivergence source target g v := by
  have hsource : (∑ e, if source e = v then f e - g e else 0) =
      (∑ e, if source e = v then f e else 0) -
        ∑ e, if source e = v then g e else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : source e = v <;> simp [he]
  have htarget : (∑ e, if target e = v then f e - g e else 0) =
      (∑ e, if target e = v then f e else 0) -
        ∑ e, if target e = v then g e else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : target e = v <;> simp [he]
  unfold scalarDivergence
  rw [hsource, htarget]
  ring

theorem freeLaplacian_isUnit_of_parts (w : Edge → ℝ) (θstar : Angle)
    (zstar : Node → Point)
    (hroot : RootHypotheses w θstar zstar)
    (hresponse : DiskCovering.N11.Lower.Candidate.CandidateResponse11.checkResponse11 DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual = true) :
    IsUnit (freeLaplacian w) := by
  obtain ⟨hY, hresA, hresT, hprob⟩ := DiskCovering.N11.Lower.Candidate.CandidateResponse11.bounds_of_check hresponse
  rw [← DiskCovering.N11.Lower.Candidate.CandidateSemantics11.free_integer_binding] at hresA
  have hpert := DiskCovering.N11.Lower.Candidate.CandidateSemantics11.freeLaplacian_perturbation w
    (DiskCovering.N11.Lower.Candidate.CandidateResponse11.weights DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual)
    (by norm_num : (0 : ℝ) ≤ 1 / 10^35) hroot.weight_enclosure
  have hres := Exact.Matrix.HarmonicResponse.perturbed_inverse_residual
    (freeLaplacian w)
    (freeLaplacian (DiskCovering.N11.Lower.Candidate.CandidateResponse11.weights DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual))
    (DiskCovering.N11.Lower.Candidate.CandidateResponse11.scaled DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.inverse DiskCovering.N11.Lower.Candidate.CandidateResponse11.q)
    hresA hY hpert
  apply Exact.Matrix.HarmonicResponse.isUnit_of_inverse_residual
    (freeLaplacian w)
    (DiskCovering.N11.Lower.Candidate.CandidateResponse11.scaled DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.inverse DiskCovering.N11.Lower.Candidate.CandidateResponse11.q)
    hres
  norm_num

private theorem harmonic_difference_coordinate_zero
    (w : Edge → ℝ) (θ : Angle) (z a : Node → Point)
    (anchorsZ : AnchorAgreement z θ) (anchorsA : AnchorAgreement a θ)
    (freeZ : ∀ v, v ∉ anchorSet → balancedAt w z v)
    (freeA : ∀ v, v ∉ anchorSet → balancedAt w a v)
    (hunit : IsUnit (freeLaplacian w))
    (coord : Point → ℝ)
    (hcoordDiv : ∀ f v,
      coord (divergence (fun e : Edge => (edges e).1) (fun e => (edges e).2) f v) =
        scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
          (fun e => coord (f e)) v)
    (hcoordSub : ∀ p q, coord (vsub p q) = coord p - coord q)
    (hcoordScale : ∀ t p, coord (vsmul t p) = t * coord p) :
    (fun i : Fin 20 => coord (vsub (z (freeNode i)) (a (freeNode i)))) = 0 := by
  let d : Node → Point := fun v => vsub (z v) (a v)
  have hcoordZero : coord (0, 0) = 0 := by
    simpa [vsub] using hcoordSub (0, 0) (0, 0)
  have hdAnchor (j : Anchor) : d (anchorNode j) = (0, 0) := by
    dsimp [d]
    rw [anchorsZ j, anchorsA j]
    simp [vsub]
  have hforce (e : Edge) : coord (weightedForce edges w d e) =
      w e * (coord (d (edges e).1) - coord (d (edges e).2)) := by
    simp only [weightedForce, hcoordScale, hcoordSub]
  have hscalar (v : Node) (hv : v ∉ anchorSet) :
      scalarDivergence (fun e : Edge => (edges e).1) (fun e => (edges e).2)
        (fun e => w e * (coord (d (edges e).1) - coord (d (edges e).2))) v = 0 := by
    have hz := congrArg coord (freeZ v hv)
    have ha := congrArg coord (freeA v hv)
    rw [hcoordDiv] at hz ha
    have hz' : scalarDivergence (fun e : Edge => (edges e).1) (fun e => (edges e).2)
        (fun e => w e * (coord (z (edges e).1) - coord (z (edges e).2))) v = 0 := by
      simpa [weightedForce, hcoordScale, hcoordSub, hcoordZero] using hz
    have ha' : scalarDivergence (fun e : Edge => (edges e).1) (fun e => (edges e).2)
        (fun e => w e * (coord (a (edges e).1) - coord (a (edges e).2))) v = 0 := by
      simpa [weightedForce, hcoordScale, hcoordSub, hcoordZero] using ha
    have hforceDiff (e : Edge) : w e * (coord (d (edges e).1) - coord (d (edges e).2)) =
        w e * (coord (z (edges e).1) - coord (z (edges e).2)) -
          w e * (coord (a (edges e).1) - coord (a (edges e).2)) := by
      simp [d, hcoordSub]
      ring
    have h := scalarDivergence_sub (fun e : Edge => (edges e).1)
      (fun e => (edges e).2)
      (fun e => w e * (coord (z (edges e).1) - coord (z (edges e).2)))
      (fun e => w e * (coord (a (edges e).1) - coord (a (edges e).2))) v
    have hEq := congrArg (fun f : Edge → ℝ =>
      scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2) f v)
      (funext hforceDiff)
    rw [hEq, h, hz', ha']
    simp
  let x : Fin 20 → ℝ := fun i => coord (d (freeNode i))
  have hrow (i : Fin 20) :
      ∑ u : Node, DiskCovering.N11.Lower.Candidate.CandidateSemantics11.laplacian w (freeNode i) u * coord (d u) = 0 := by
    calc
      _ = scalarDivergence (fun e : Edge => (edges e).1) (fun e => (edges e).2)
          (fun e => w e * (coord (d (edges e).1) - coord (d (edges e).2))) (freeNode i) := by
        exact DiskCovering.N11.Lower.Candidate.CandidateSemantics11.laplacian_action w (fun u => coord (d u)) (freeNode i)
      _ = 0 := hscalar (freeNode i) (by
        simp [DiskCovering.N11.Lower.Candidate.CandidateSemantics11.freeNode, DiskCovering.N11.Lower.Candidate.anchorSet])
  have hfreeRow (i : Fin 20) :
      ∑ j : Fin 20, freeLaplacian w i j * x j = 0 := by
    have h := hrow i
    rw [Fin.sum_univ_add (a := 9) (b := 20)] at h
    have ha : (∑ j : Fin 9, DiskCovering.N11.Lower.Candidate.CandidateSemantics11.laplacian w
        (freeNode i) (Fin.castAdd 20 j) * coord (d (Fin.castAdd 20 j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : Fin.castAdd 20 j = anchorNode j := by
        apply Fin.ext
        rfl
      rw [hj', hdAnchor]
      simp [hcoordZero]
    rw [ha, zero_add] at h
    simpa [x, freeLaplacian, DiskCovering.N11.Lower.Candidate.CandidateSemantics11.laplacian,
      DiskCovering.N11.Lower.Candidate.CandidateSemantics11.freeNode] using h
  have hx : freeLaplacian w *ᵥ x = 0 := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum]
    exact hfreeRow i
  have hinj : Function.Injective (fun y : Fin 20 → ℝ => freeLaplacian w *ᵥ y) :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hA0 : freeLaplacian w *ᵥ x = freeLaplacian w *ᵥ 0 := by
    rw [hx]
    simp
  have hxzero : x = 0 := hinj hA0
  funext i
  simpa [x, d, DiskCovering.N11.Lower.Candidate.CandidateSemantics11.freeNode] using congrFun hxzero i

theorem root_realization_eq_of_response (w : Edge → ℝ) (θstar : Angle)
    (zstar : Node → Point) (hroot : RootHypotheses w θstar zstar)
    (hresponse : DiskCovering.N11.Lower.Candidate.CandidateResponse11.checkResponse11 DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual = true)
    (T : Matrix (Fin 20) Anchor ℝ)
    (hTanchors : AnchorAgreement (realization T θstar) θstar)
    (hTfree : ∀ v, v ∉ anchorSet → balancedAt w (realization T θstar) v) :
    zstar = realization T θstar := by
  have hunit := freeLaplacian_isUnit_of_parts w θstar zstar hroot hresponse
  have hx := harmonic_difference_coordinate_zero w θstar zstar (realization T θstar)
    hroot.anchors hTanchors hroot.free_balance hTfree hunit Prod.fst
    (by intro f v; rfl) (by intros; rfl) (by intros; rfl)
  have hy := harmonic_difference_coordinate_zero w θstar zstar (realization T θstar)
    hroot.anchors hTanchors hroot.free_balance hTfree hunit Prod.snd
    (by intro f v; rfl) (by intros; rfl) (by intros; rfl)
  have hnodes : ∀ v : Node, vsub (zstar v) (realization T θstar v) = (0, 0) := by
    intro v
    refine Fin.addCases (m := 9) (n := 20)
      (fun i => ?_) (fun i => ?_) v
    · have ha : vsub (zstar (anchorNode i)) (realization T θstar (anchorNode i)) = (0,0) := by
        rw [hroot.anchors i, hTanchors i]
        simp [vsub]
      have hiv : anchorNode i = Fin.castAdd 20 i := by
        apply Fin.ext
        rfl
      simpa only [hiv] using ha
    · have hxi : (vsub (zstar (freeNode i)) (realization T θstar (freeNode i))).1 = 0 := by
        have h := congrFun hx i
        simpa [DiskCovering.N11.Lower.Candidate.CandidateSemantics11.freeNode] using h
      have hyi : (vsub (zstar (freeNode i)) (realization T θstar (freeNode i))).2 = 0 := by
        have h := congrFun hy i
        simpa [DiskCovering.N11.Lower.Candidate.CandidateSemantics11.freeNode] using h
      exact Prod.ext hxi hyi
  funext v
  have h := hnodes v
  apply Prod.ext <;> dsimp [vsub] at h ⊢
  · exact sub_eq_zero.mp (congrArg Prod.fst h)
  · exact sub_eq_zero.mp (congrArg Prod.snd h)

def angleLine (θ h : Angle) (s : ℝ) : Angle := fun i => θ i + s * h i

def lineVelocity (T : Matrix (Fin 20) Anchor ℝ) (θ h : Angle) (v : Node) : Point :=
  (∑ i, fullResponse T v i * (-Real.sin (θ i) * h i),
   ∑ i, fullResponse T v i * (Real.cos (θ i) * h i))

theorem realization_line_hasDerivAt (T : Matrix (Fin 20) Anchor ℝ)
    (θ h : Angle) (v : Node) :
    HasDerivAt (fun s => (realization T (angleLine θ h s) v).1)
      (lineVelocity T θ h v).1 0 ∧
    HasDerivAt (fun s => (realization T (angleLine θ h s) v).2)
      (lineVelocity T θ h v).2 0 := by
  have hangle (i : Anchor) : HasDerivAt (fun s => θ i + s * h i) (h i) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (θ i))
  have hcos (i : Anchor) : HasDerivAt
      (fun s => Real.cos (θ i + s * h i)) (-Real.sin (θ i) * h i) 0 := by
    simpa using (hangle i).cos
  have hsin (i : Anchor) : HasDerivAt
      (fun s => Real.sin (θ i + s * h i)) (Real.cos (θ i) * h i) 0 := by
    simpa using (hangle i).sin
  constructor
  · change HasDerivAt (fun s => ∑ i, fullResponse T v i *
      Real.cos (θ i + s * h i)) (∑ i, fullResponse T v i *
      (-Real.sin (θ i) * h i)) 0
    convert HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset Anchor)) =>
      (hcos i).const_mul (fullResponse T v i)) using 1
  · change HasDerivAt (fun s => ∑ i, fullResponse T v i *
      Real.sin (θ i + s * h i)) (∑ i, fullResponse T v i *
      (Real.cos (θ i) * h i)) 0
    convert HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset Anchor)) =>
      (hsin i).const_mul (fullResponse T v i)) using 1

theorem root_velocity_work_zero (w : Edge → ℝ) (θstar : Angle)
    (zstar : Node → Point) (hroot : RootHypotheses w θstar zstar)
    (T : Matrix (Fin 20) Anchor ℝ) (h : Angle) (_hh0 : h 0 = 0) :
    ∀ v, dot
      (divergence (fun e : Edge => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w zstar) v) (lineVelocity T θstar h v) = 0 := by
  intro v
  refine Fin.addCases (m := 9) (n := 20) (fun i => ?_) (fun i => ?_) v
  · have htan := hroot.tangent_balance i
    have hvel : lineVelocity T θstar h (anchorNode i) =
        vsmul (h i) (-Real.sin (θstar i), Real.cos (θstar i)) := by
      apply Prod.ext
      · simp [lineVelocity, DiskCovering.N11.Lower.Candidate.CandidateSemantics11.fullResponse_anchor,
          vsmul]
        ring
      · simp [lineVelocity, DiskCovering.N11.Lower.Candidate.CandidateSemantics11.fullResponse_anchor,
          vsmul]
        ring
    have hiv : anchorNode i = Fin.castAdd 20 i := by
      apply Fin.ext
      rfl
    rw [← hiv, hvel]
    simp only [dot, vsmul]
    calc
      _ = h i * dot
          (divergence (fun e : Edge => (edges e).1) (fun e => (edges e).2)
            (weightedForce edges w zstar) (anchorNode i))
          (-Real.sin (θstar i), Real.cos (θstar i)) := by
            simp only [dot]
            ring
      _ = 0 := by rw [htan]; ring
  · have hv : freeNode i ∉ anchorSet := by
      simp [DiskCovering.N11.Lower.Candidate.CandidateSemantics11.freeNode, DiskCovering.N11.Lower.Candidate.anchorSet]
    have hb := hroot.free_balance (freeNode i) hv
    change divergence _ _ (weightedForce edges w zstar) (freeNode i) = (0,0) at hb
    have hiv : freeNode i = Fin.natAdd 9 i := rfl
    rw [← hiv, hb]
    simp [dot]

theorem targetVarianceGap_stationary_on_line (w : Edge → ℝ) (θstar : Angle)
    (zstar : Node → Point) (hroot : RootHypotheses w θstar zstar)
    (T : Matrix (Fin 20) Anchor ℝ)
    (hidentity : zstar = realization T θstar) (h : Angle) (hh0 : h 0 = 0) :
    HasDerivAt (fun s => targetVarianceGap edges w
      (fun v => realization T (angleLine θstar h s) v) radius varianceCoefficient) 0 0 := by
  have hx : ∀ v, HasDerivAt (fun s =>
      (realization T (angleLine θstar h s) v).1) (lineVelocity T θstar h v).1 0 :=
    fun v => (realization_line_hasDerivAt T θstar h v).1
  have hy : ∀ v, HasDerivAt (fun s =>
      (realization T (angleLine θstar h s) v).2) (lineVelocity T θstar h v).2 0 :=
    fun v => (realization_line_hasDerivAt T θstar h v).2
  apply targetVarianceGap_deriv_of_contacts_zero
    edges w (fun s v => realization T (angleLine θstar h s) v)
    (lineVelocity T θstar h) 0 radius varianceCoefficient
  · intro v
    exact hx v
  · intro v
    exact hy v
  · intro e
    rw [show angleLine θstar h 0 = θstar by
      funext i
      simp [angleLine]]
    rw [← hidentity]
    exact hroot.contacts e
  · intro v
    rw [show angleLine θstar h 0 = θstar by
      funext i
      simp [angleLine]]
    rw [← hidentity]
    exact root_velocity_work_zero w θstar zstar hroot T h hh0 v

end
end DiskCovering.N11.Lower.Candidate.CandidateStationarity11
