module

public import DiskCovering.N21.Lower.Candidate.ResponseGeometry
public import DiskCovering.N21.Lower.Candidate.RootAngles
public import DiskCovering.Energy.Analytic.CosinePolynomial

@[expose] public section

/-! Actual derivatives of the response energy.  The root derivative is obtained
from the full physical force balance and radial anchor forces.  The curvature
is the certified 12 by 12 matrix, with the rotation direction removed by fixing
the zeroth anchor. -/

namespace DiskCovering.N21.Lower.Candidate.AngleEnergy
open Geometry.Basic (dot vsmul vsub)

open scoped BigOperators
open DiskCovering.Energy Energy.Graph DiskCovering.N21.Lower.Candidate.ResponseGeometry DiskCovering.N21.Lower.Candidate.SchurHarmonic

noncomputable def frequency (e : Fin 78) (i : Fin 13) : ℝ :=
  if i ∈ DiskCovering.N21.Lower.Candidate.Hessian.gapSet e then 2*Real.pi else 0

noncomputable def coefficient (e : Fin 78) : ℝ :=
  -2*DiskCovering.N21.Lower.Candidate.Response.conductance (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).1 (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).2

noncomputable def constant : ℝ :=
  ∑ e : Fin 78, 2*DiskCovering.N21.Lower.Candidate.Response.conductance (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).1 (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).2

theorem phase_frequency (x : Fin 13 → ℝ) (e : Fin 78) :
    Energy.Analytic.CosinePolynomial.phase (frequency e) x = 2*Real.pi*DiskCovering.N21.Lower.Candidate.Hessian.span x e := by
  simp [Energy.Analytic.CosinePolynomial.phase, frequency, DiskCovering.N21.Lower.Candidate.Hessian.span, ite_mul, Finset.mul_sum]

theorem energy_decompose (x : Fin 13 → ℝ) :
    energy x = constant + Energy.Analytic.CosinePolynomial.evaluate frequency coefficient x := by
  unfold energy constant Energy.Analytic.CosinePolynomial.evaluate
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [phase_frequency]
  unfold coefficient
  ring

theorem prefix_line (x d : Fin 13 → ℝ) (t : ℝ) (j : Fin 13) :
    gapPrefix (Energy.Analytic.CosinePolynomial.line x d t) j = gapPrefix x j+t*gapPrefix d j := by
  unfold gapPrefix Energy.Analytic.CosinePolynomial.line
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

noncomputable def reducedDirection (d : Fin 13 → ℝ) (i : Fin 12) : ℝ :=
  2*Real.pi*gapPrefix d i.succ

/-- Removing the fixed zeroth coordinate from an incidence-vector sum
preserves its exact endpoint difference, for every pair in the original table. -/
theorem vector_pairing (θ : Fin 13 → ℝ) (hzero : θ 0 = 0) (e : Fin 78) :
    (∑ i : Fin 12, (DiskCovering.N21.Lower.Candidate.Hessian.vector e i : ℝ) * θ i.succ) =
      θ (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).1 - θ (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).2 := by
  have hs (a : Fin 13) :
      (∑ i : Fin 12, if a = i.succ then θ i.succ else 0) = θ a := by
    have hh : (∑ j : Fin 13, if a = j then θ j else 0) = θ a := by simp
    rw [Fin.sum_univ_succ] at hh
    simpa only [hzero, ite_self, zero_add] using hh
  calc
    _ = (∑ i : Fin 12, if (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).1 = i.succ then θ i.succ else 0) -
        (∑ i : Fin 12, if (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).2 = i.succ then θ i.succ else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases ha : (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).1.val = i.val+1 <;>
        by_cases hb : (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).2.val = i.val+1 <;>
        simp [DiskCovering.N21.Lower.Candidate.Hessian.vector, Fin.ext_iff, ha, hb]
    _ = _ := by rw [hs, hs]

/-- The complement choice changes the endpoint difference only by a sign on
the sum-zero tangent space.  Squaring therefore gives the same Gram term. -/
theorem frequency_square (d : Fin 13 → ℝ) (hd : ∑ i, d i = 0) (e : Fin 78) :
    (Energy.Analytic.CosinePolynomial.phase (frequency e) d)^2 =
      (∑ i : Fin 12, (DiskCovering.N21.Lower.Candidate.Hessian.vector e i : ℝ)*reducedDirection d i)^2 := by
  have hv := vector_pairing (fun j => 2*Real.pi*gapPrefix d j)
    (by simp only [prefix_zero, mul_zero]) e
  change (∑ i : Fin 12, (DiskCovering.N21.Lower.Candidate.Hessian.vector e i : ℝ)*reducedDirection d i) =
    2*Real.pi*gapPrefix d (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).1 -
      2*Real.pi*gapPrefix d (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).2 at hv
  rw [phase_frequency, hv, span_prefix, hd]
  split_ifs <;> ring

theorem second_eq_quad (x d : Fin 13 → ℝ) (hd : ∑ i, d i=0) :
    Energy.Analytic.CosinePolynomial.second frequency coefficient x d =
      Energy.Graph.GramDomination.quad (DiskCovering.N21.Lower.Candidate.Hessian.exactMatrix x) (reducedDirection d) := by
  rw [Energy.Graph.GramDomination.quad_gram_identity (DiskCovering.N21.Lower.Candidate.Hessian.exactMatrix x)
    (fun e i => (DiskCovering.N21.Lower.Candidate.Hessian.vector e i : ℝ))
    (fun e => 2*DiskCovering.N21.Lower.Candidate.Response.conductance (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).1 (DiskCovering.N21.Lower.Candidate.Hessian.pairs e).2 *
      Real.cos (2*Real.pi*DiskCovering.N21.Lower.Candidate.Hessian.span x e)) (fun _ _ => rfl)]
  unfold Energy.Analytic.CosinePolynomial.second
  apply Finset.sum_congr rfl
  intro e _
  rw [phase_frequency, frequency_square d hd e]
  unfold coefficient
  ring

theorem second_nonnegative (x d : Fin 13 → ℝ) (hx : DiskCovering.N21.Lower.Candidate.Hessian.Domain x)
    (hd : ∑ i, d i=0) : 0 ≤ Energy.Analytic.CosinePolynomial.second frequency coefficient x d := by
  rw [second_eq_quad x d hd]
  by_cases hz : reducedDirection d=0
  · simp [hz, Energy.Graph.GramDomination.quad]
  · exact (DiskCovering.N21.Lower.Candidate.Hessian.exact_positive_on_domain x hx _ hz).le

theorem networkEnergy_deriv {V : Type*} [Fintype V]
    (W : V → V → ℝ) (z : ℝ → V → Point) (velocity : V → Point) (t₀ : ℝ)
    (hs : ∀ i j, W i j=W j i)
    (hx : ∀ v, HasDerivAt (fun t => (z t v).1) (velocity v).1 t₀)
    (hy : ∀ v, HasDerivAt (fun t => (z t v).2) (velocity v).2 t₀) :
    HasDerivAt (fun t => networkEnergy W (z t))
      (2*∑ v, dot (net W (z t₀) v) (velocity v)) t₀ := by
  have hdist (i j : V) : HasDerivAt (fun t => sqDist (z t i) (z t j))
      (2*dot (vsub (z t₀ i) (z t₀ j)) (vsub (velocity i) (velocity j))) t₀ := by
    convert (((hx i).sub (hx j)).pow 2).add (((hy i).sub (hy j)).pow 2) using 1
    all_goals first | rfl | (dsimp [sqDist, dot, vsub]; ring)
  have hsum := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset V)) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset V)) =>
      (hdist i j).const_mul (W i j)))
  have hfactor : (∑ i, ∑ j, W i j *
      (2 * dot (vsub (z t₀ i) (z t₀ j)) (vsub (velocity i) (velocity j)))) =
      2 * ∑ i, ∑ j, W i j * dot (vsub (z t₀ i) (z t₀ j))
        (vsub (velocity i) (velocity j)) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hder := hsum.const_mul (1/2 : ℝ)
  rw [hfactor, network_work W (z t₀) velocity hs] at hder
  have hscalar : (1 / 2 : ℝ) * (2 * (2 * ∑ i, dot (net W (z t₀) i) (velocity i))) =
      2 * ∑ i, dot (net W (z t₀) i) (velocity i) := by ring
  rw [hscalar] at hder
  exact hder

theorem root_placement : placement DiskCovering.N21.Lower.Candidate.RootAngles.gaps = DiskCovering.N21.Lower.Candidate.Stress.rootRealization := by
  funext v
  by_cases hv : v.val < 13
  · let j : Fin 13 := ⟨v.val,hv⟩
    have he : v=DiskCovering.N21.Lower.Candidate.Data.anchorNode j := by apply Fin.ext; rfl
    rw [he, placement_anchor]
    simpa only [DiskCovering.N21.Lower.Candidate.Stress.rootRealization, DiskCovering.N21.Lower.Candidate.Bridge.realization_anchor, anchor, gapPrefix] using
      (DiskCovering.N21.Lower.Candidate.RootAngles.anchor_representation j).symm
  · simp [placement, hv]

noncomputable def rootVelocity (d : Fin 13 → ℝ) (v : Fin 47) : Point :=
  if h : v.val < 13 then
    let j : Fin 13 := ⟨v.val,h⟩
    (-Real.sin (2*Real.pi*gapPrefix DiskCovering.N21.Lower.Candidate.RootAngles.gaps j)*(2*Real.pi*gapPrefix d j),
      Real.cos (2*Real.pi*gapPrefix DiskCovering.N21.Lower.Candidate.RootAngles.gaps j)*(2*Real.pi*gapPrefix d j))
  else (0,0)

theorem rootVelocity_work (d : Fin 13 → ℝ) (v : Fin 47) :
    dot (net DiskCovering.N21.Lower.Candidate.Response.realResult DiskCovering.N21.Lower.Candidate.Stress.rootRealization v) (rootVelocity d v) = 0 := by
  rw [root_response_force]
  by_cases hv : v.val < 13
  · let j : Fin 13 := ⟨v.val,hv⟩
    have he : v=DiskCovering.N21.Lower.Candidate.Data.anchorNode j := by apply Fin.ext; rfl
    rw [he, DiskCovering.N21.Lower.Candidate.Stationarity.anchor_radial_eq, DiskCovering.N21.Lower.Candidate.RootAngles.anchor_representation]
    dsimp [rootVelocity, DiskCovering.N21.Lower.Candidate.Data.anchorNode, vsmul, dot, gapPrefix]
    simp only [ite_eq_left j.isLt]
    ring
  · simp [rootVelocity, hv, dot]

theorem root_path_deriv (d : Fin 13 → ℝ) (v : Fin 47) :
    HasDerivAt (fun t => (placement (Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t) v).1)
      (rootVelocity d v).1 0 ∧
    HasDerivAt (fun t => (placement (Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t) v).2)
      (rootVelocity d v).2 0 := by
  by_cases hv : v.val < 13
  · let j : Fin 13 := ⟨v.val,hv⟩
    have ht : HasDerivAt
        (fun t => 2*Real.pi*gapPrefix (Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t) j)
        (2*Real.pi*gapPrefix d j) 0 := by
      have hfun : (fun t => 2*Real.pi*gapPrefix (Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t) j) =
          (fun t => 2*Real.pi*(gapPrefix DiskCovering.N21.Lower.Candidate.RootAngles.gaps j + t*gapPrefix d j)) := by
        funext t
        rw [prefix_line]
      rw [hfun]
      simpa only [one_mul, id_eq] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (gapPrefix d j)).const_add
          (gapPrefix DiskCovering.N21.Lower.Candidate.RootAngles.gaps j)).const_mul (2*Real.pi)
    constructor
    · simpa only [placement, rootVelocity, dite_eq_left hv, anchor,
        Energy.Analytic.CosinePolynomial.line_zero] using ht.cos
    · simpa only [placement, rootVelocity, dite_eq_left hv, anchor,
        Energy.Analytic.CosinePolynomial.line_zero] using ht.sin
  · constructor <;> simp only [placement, rootVelocity, dite_eq_right hv]
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _

theorem first_zero (d : Fin 13 → ℝ) (hd : ∑ i, d i = 0) :
    Energy.Analytic.CosinePolynomial.first frequency coefficient DiskCovering.N21.Lower.Candidate.RootAngles.gaps d = 0 := by
  have hsum (t : ℝ) : ∑ i, Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t i = 1 := by
    simp only [Energy.Analytic.CosinePolynomial.line, Finset.sum_add_distrib, ← Finset.mul_sum,
      DiskCovering.N21.Lower.Candidate.RootAngles.gaps_sum, hd, mul_zero, add_zero]
  have hrepr : (fun t => networkEnergy DiskCovering.N21.Lower.Candidate.Response.realResult
      (placement (Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t))) =
      (fun t => energy (Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t)) := by
    funext t
    exact energy_representation _ (hsum t)
  have hn := networkEnergy_deriv DiskCovering.N21.Lower.Candidate.Response.realResult
    (fun t => placement (Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t))
    (rootVelocity d) 0 response_symmetric
    (fun v => (root_path_deriv d v).1) (fun v => (root_path_deriv d v).2)
  have hz : HasDerivAt (fun t => energy (Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t)) 0 0 := by
    rw [hrepr] at hn
    simpa only [Energy.Analytic.CosinePolynomial.line_zero, root_placement, rootVelocity_work,
      Finset.sum_const_zero, mul_zero] using hn
  have hp : HasDerivAt (fun t => energy (Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t))
      (Energy.Analytic.CosinePolynomial.first frequency coefficient DiskCovering.N21.Lower.Candidate.RootAngles.gaps d) 0 := by
    simpa only [← energy_decompose, Energy.Analytic.CosinePolynomial.line_zero] using
      (Energy.Analytic.CosinePolynomial.evaluate_line_deriv frequency coefficient DiskCovering.N21.Lower.Candidate.RootAngles.gaps d 0).const_add constant
  exact hp.unique hz

/-- The same physical root is a global minimizer on the complete closed cap
simplex, including all nonsymmetric gap vectors and all boundary faces. -/
theorem global_minimum (x : Fin 13 → ℝ) (hx : DiskCovering.N21.Lower.Candidate.Hessian.Domain x) :
    energy DiskCovering.N21.Lower.Candidate.RootAngles.gaps ≤ energy x := by
  let d : Fin 13 → ℝ := fun i => x i-DiskCovering.N21.Lower.Candidate.RootAngles.gaps i
  have hd : ∑ i, d i=0 := by
    simp only [d, Finset.sum_sub_distrib, hx.2, DiskCovering.N21.Lower.Candidate.RootAngles.gaps_sum, sub_self]
  have hdom (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      DiskCovering.N21.Lower.Candidate.Hessian.Domain (Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d t) := by
    have hm := DiskCovering.N21.Lower.Candidate.Hessian.domain_mix DiskCovering.N21.Lower.Candidate.RootAngles.gaps x DiskCovering.N21.Lower.Candidate.RootAngles.gaps_domain hx
      (1-t) t (by linarith [ht.2]) ht.1 (by ring)
    convert hm using 1
    funext i
    dsimp [Energy.Analytic.CosinePolynomial.line, d]
    ring
  have h := Energy.Analytic.CosinePolynomial.line_minimum frequency coefficient DiskCovering.N21.Lower.Candidate.RootAngles.gaps d
    (fun t ht => second_nonnegative _ d (hdom t ht) hd) (first_zero d hd)
  have hx1 : Energy.Analytic.CosinePolynomial.line DiskCovering.N21.Lower.Candidate.RootAngles.gaps d 1=x := by
    funext i
    simp [Energy.Analytic.CosinePolynomial.line, d]
  rw [hx1] at h
  simpa only [energy_decompose, add_comm] using add_le_add_left h constant

theorem root_energy : energy DiskCovering.N21.Lower.Candidate.RootAngles.gaps = radius^2 := by
  rw [← energy_representation _ DiskCovering.N21.Lower.Candidate.RootAngles.gaps_sum, root_placement,
    root_response_energy]

theorem radius_sq_le_energy (x : Fin 13 → ℝ) (hx : DiskCovering.N21.Lower.Candidate.Hessian.Domain x) :
    radius^2 ≤ energy x := by
  rw [← root_energy]
  exact global_minimum x hx

end DiskCovering.N21.Lower.Candidate.AngleEnergy
