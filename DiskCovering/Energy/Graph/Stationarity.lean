module

public import DiskCovering.Energy.Graph.LinearResponse
public import DiskCovering.Energy.Harmonic.HarmonicFlow
public import DiskCovering.Energy.Analytic.CosinePolynomial
public import DiskCovering.Geometry.Basic.Rotation

@[expose] public section

/-! First variation of the actual finite weighted-rod function.  The proofs
use ordinary derivatives of the two real coordinates, followed by discrete
integration by parts.  In particular a vanishing expression in a separate
polynomial model is not a stationarity assumption in this file. -/
namespace DiskCovering.Energy.Graph.Stationarity
open DiskCovering.Energy.Harmonic (targetVarianceGap)
open Geometry.Basic (Rotation cross dot vsmul vsub)
open scoped BigOperators
noncomputable section

def tangent (p : Point) : Point := (-p.2,p.1)

theorem dot_tangent (p f : Point) (s : ℝ) :
    dot f (vsmul s (tangent p)) = s*cross p f := by
  dsimp [dot,vsmul,tangent,cross]
  ring

theorem rotation_cross (q : Rotation) (p f : Point) :
    cross (q.apply p) (q.apply f) = cross p f := by
  calc
    _ = (q.c^2+q.s^2)*cross p f := by dsimp [Geometry.Basic.Rotation.apply,cross]; ring
    _ = _ := by rw [q.unit,one_mul]

variable {E V : Type*} [Fintype E] [DecidableEq V]

private theorem scalar_add (tail head : E → V) (f g : E → ℝ) (v : V) :
    scalarDivergence tail head (fun e => f e+g e) v =
      scalarDivergence tail head f v+scalarDivergence tail head g v := by
  have h (P : Prop) [Decidable P] (a b : ℝ) :
      (if P then a+b else 0) = (if P then a else 0)+(if P then b else 0) := by
    split_ifs <;> ring
  simp only [scalarDivergence,h,Finset.sum_add_distrib]
  ring

private theorem scalar_sub (tail head : E → V) (f g : E → ℝ) (v : V) :
    scalarDivergence tail head (fun e => f e-g e) v =
      scalarDivergence tail head f v-scalarDivergence tail head g v := by
  have h (P : Prop) [Decidable P] (a b : ℝ) :
      (if P then a-b else 0) = (if P then a else 0)-(if P then b else 0) := by
    split_ifs <;> ring
  simp only [scalarDivergence,h,Finset.sum_sub_distrib]
  ring

theorem scalar_const_mul (tail head : E → V) (f : E → ℝ) (c : ℝ) (v : V) :
    scalarDivergence tail head (fun e => c*f e) v =
      c*scalarDivergence tail head f v := by
  have h (P : Prop) [Decidable P] (a : ℝ) :
      (if P then c*a else 0) = c*(if P then a else 0) := by
    split_ifs <;> ring
  simp only [scalarDivergence,h,← Finset.mul_sum,mul_sub]

theorem divergence_rotation (q : Rotation) (tail head : E → V)
    (f : E → Point) (v : V) :
    divergence tail head (fun e => q.apply (f e)) v =
      q.apply (divergence tail head f v) := by
  apply Prod.ext
  · change scalarDivergence tail head (fun e => q.c*(f e).1-q.s*(f e).2) v = _
    rw [scalar_sub,scalar_const_mul,scalar_const_mul]; rfl
  · change scalarDivergence tail head (fun e => q.s*(f e).1+q.c*(f e).2) v = _
    rw [scalar_add,scalar_const_mul,scalar_const_mul]; rfl

omit [Fintype E] [DecidableEq V] in
theorem weightedForce_rotation (q : Rotation) (edges : E → V × V)
    (w : E → ℝ) (a : V → Point) (e : E) :
    weightedForce edges w (fun v => q.apply (a v)) e =
      q.apply (weightedForce edges w a e) := by
  apply Prod.ext <;> dsimp [weightedForce,Geometry.Basic.Rotation.apply,vsmul,vsub] <;> ring

theorem weightedDivergence_rotation (q : Rotation) (edges : E → V × V)
    (w : E → ℝ) (a : V → Point) (v : V) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges w (fun u => q.apply (a u))) v =
    q.apply (divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges w a) v) := by
  have hf : weightedForce edges w (fun u => q.apply (a u)) =
      fun e => q.apply (weightedForce edges w a e) := by
    funext e
    exact weightedForce_rotation q edges w a e
  rw [hf,divergence_rotation]

omit [DecidableEq V] in
theorem response_rotation {A : Type*} [Fintype A]
    (q : Rotation) (T : V → A → ℝ) (a : A → Point) (v : V) :
    DiskCovering.Energy.Graph.LinearResponse.realization T (fun j => q.apply (a j)) v =
      q.apply (DiskCovering.Energy.Graph.LinearResponse.realization T a v) := by
  apply Prod.ext
  · dsimp [DiskCovering.Energy.Graph.LinearResponse.realization,Geometry.Basic.Rotation.apply]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · dsimp [DiskCovering.Energy.Graph.LinearResponse.realization,Geometry.Basic.Rotation.apply]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

omit [DecidableEq V] in
theorem sqDist_hasDerivAt (z : ℝ → V → Point) (velocity : V → Point)
    (t : ℝ) (a b : V)
    (hx : ∀ v, HasDerivAt (fun s => (z s v).1) (velocity v).1 t)
    (hy : ∀ v, HasDerivAt (fun s => (z s v).2) (velocity v).2 t) :
    HasDerivAt (fun s => sqDist (z s a) (z s b))
      (2*dot (vsub (z t a) (z t b)) (vsub (velocity a) (velocity b))) t := by
  convert (((hx a).sub (hx b)).pow 2).add
    (((hy a).sub (hy b)).pow 2) using 1 <;>
    first | rfl | (dsimp [dot,vsub]; ring)

theorem weightedEnergy_hasDerivAt [Fintype V]
    (edges : E → V × V) (w : E → ℝ) (z : ℝ → V → Point)
    (velocity : V → Point) (t : ℝ)
    (hx : ∀ v, HasDerivAt (fun s => (z s v).1) (velocity v).1 t)
    (hy : ∀ v, HasDerivAt (fun s => (z s v).2) (velocity v).2 t) :
    HasDerivAt (fun s => weightedEnergy edges w (z s))
      (2*∑ v, dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w (z t)) v) (velocity v)) t := by
  have h := HasDerivAt.fun_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) =>
    (sqDist_hasDerivAt z velocity t (edges e).1 (edges e).2 hx hy).const_mul (w e))
  convert h using 1
  all_goals
    first
    | rfl
    | rw [force_work_identity,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp only [weightedForce,dot,vsmul,vsub]
      ring

omit [DecidableEq V] in
/-- Equal contacts make the first derivative of each variance summand zero,
independently of the motion of that rod. -/
theorem variance_hasDerivAt (edges : E → V × V) (w : E → ℝ)
    (z : ℝ → V → Point) (velocity : V → Point) (t r : ℝ)
    (hx : ∀ v, HasDerivAt (fun s => (z s v).1) (velocity v).1 t)
    (hy : ∀ v, HasDerivAt (fun s => (z s v).2) (velocity v).2 t)
    (hcontact : ∀ e, sqDist (z t (edges e).1) (z t (edges e).2) = r^2) :
    HasDerivAt (fun s => ∑ e, w e*
      (sqDist (z s (edges e).1) (z s (edges e).2)-r^2)^2) 0 t := by
  have h (e : E) : HasDerivAt (fun s => w e*
      (sqDist (z s (edges e).1) (z s (edges e).2)-r^2)^2) 0 t := by
    have hd := (((sqDist_hasDerivAt z velocity t (edges e).1 (edges e).2 hx hy).sub_const (r^2)).pow 2).const_mul (w e)
    simpa [hcontact] using hd
  simpa only [Finset.sum_const_zero] using
    HasDerivAt.fun_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) => h e)

theorem targetVarianceGap_hasDerivAt [Fintype V]
    (edges : E → V × V) (w : E → ℝ) (z : ℝ → V → Point)
    (velocity : V → Point) (t r c : ℝ)
    (hx : ∀ v, HasDerivAt (fun s => (z s v).1) (velocity v).1 t)
    (hy : ∀ v, HasDerivAt (fun s => (z s v).2) (velocity v).2 t)
    (hcontact : ∀ e, sqDist (z t (edges e).1) (z t (edges e).2) = r^2)
    (hstationary : ∑ v, dot (divergence (fun e => (edges e).1)
      (fun e => (edges e).2) (weightedForce edges w (z t)) v) (velocity v) = 0) :
    HasDerivAt (fun s => targetVarianceGap edges w (z s) r c) 0 t := by
  have he := (weightedEnergy_hasDerivAt edges w z velocity t hx hy).sub_const (r^2)
  have hv := (variance_hasDerivAt edges w z velocity t r hx hy hcontact).const_mul (c/r^2)
  convert! he.add hv using 1; simp [hstationary]

def circle {A : Type*} (θ : A → ℝ) (i : A) : Point :=
  (Real.cos (θ i),Real.sin (θ i))

def circleVelocity {A : Type*} (θ h : A → ℝ) (i : A) : Point :=
  vsmul (h i) (tangent (circle θ i))

omit [DecidableEq V] in
theorem response_circle_hasDerivAt {A : Type*} [Fintype A]
    (T : V → A → ℝ) (θ h : A → ℝ) (v : V) :
    HasDerivAt (fun s => (DiskCovering.Energy.Graph.LinearResponse.realization T
      (circle (Analytic.CosinePolynomial.line θ h s)) v).1)
      (DiskCovering.Energy.Graph.LinearResponse.realization T (circleVelocity θ h) v).1 0 ∧
    HasDerivAt (fun s => (DiskCovering.Energy.Graph.LinearResponse.realization T
      (circle (Analytic.CosinePolynomial.line θ h s)) v).2)
      (DiskCovering.Energy.Graph.LinearResponse.realization T (circleVelocity θ h) v).2 0 := by
  have hl (j : A) : HasDerivAt (fun s => θ j+s*h j) (h j) 0 := by
    convert! ((hasDerivAt_id (0:ℝ)).mul_const (h j)).const_add (θ j) using 1; simp
  constructor
  · convert HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset A)) =>
      ((hl j).cos).const_mul (T v j)) using 1
    all_goals
      first
      | rfl
      | dsimp [DiskCovering.Energy.Graph.LinearResponse.realization,circleVelocity,circle,tangent,vsmul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [zero_mul,add_zero]
        ring
  · convert HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset A)) =>
      ((hl j).sin).const_mul (T v j)) using 1
    all_goals
      first
      | rfl
      | dsimp [DiskCovering.Energy.Graph.LinearResponse.realization,circleVelocity,circle,tangent,vsmul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [zero_mul,add_zero]
        ring

end
end DiskCovering.Energy.Graph.Stationarity
