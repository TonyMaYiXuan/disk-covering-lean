module

public import DiskCovering.Energy.Graph.GraphEnergy

@[expose] public section

/-! The anchor-only isolation argument for a quadratic rod system.

This is a uniform theorem about arbitrary real competitors.  The only
locality condition concerns the anchors.  No closeness of the free nodes,
constraint independence, local chart, or competitor symmetry is used.
The finite matrix certificate that supplies strict augmented positivity
is a separate obligation, not a field of the discrete input. -/

namespace DiskCovering.Energy.Graph.AnchorIsolation
open Geometry.Basic (dot sqNorm sqNorm_nonneg vsub)

open scoped BigOperators

theorem sum_squares_le_square_sum {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i ^ 2) ≤ (∑ i, f i)^2 := by
  classical
  have hterm (i : ι) : f i ≤ ∑ j, f j :=
    Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  calc
    (∑ i, f i ^ 2) ≤ ∑ i, f i * (∑ j, f j) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [pow_two] using mul_le_mul_of_nonneg_left (hterm i) (hf i)
    _ = (∑ i, f i)^2 := by rw [← Finset.sum_mul]; ring

/-- Exact scalar core of the isolation argument.  `v` and `s` are rod
displacement energies and rod slacks; `u` contains anchor displacements. -/
theorem exclusion {E A : Type*} [Fintype E] [Fintype A]
    (w v s : E → ℝ) (mu u : A → ℝ) (gamma nu lam R2 : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hv : ∀ e, 0 ≤ v e)
    (hs : ∀ e, 0 ≤ s e) (hu : ∀ i, 0 ≤ u i)
    (hmu : ∀ i, -nu ≤ mu i) (hgamma : 0 ≤ gamma) (_hnu : 0 ≤ nu)
    (hstationarity : (∑ e, w e * (v e+s e)) = ∑ i, -mu i * u i)
    (hball : (∑ i, u i) ≤ R2)
    (hmargin : 2*gamma*nu^2*R2 ≤ lam)
    (hpositive : 0 <
      (∑ e, w e*v e) + (∑ i, mu i*u i) +
        gamma*((∑ e, (w e*(v e+s e))^2) + nu^2*(∑ i, u i^2)) -
        lam*(∑ i, u i)) : False := by
  let a : ℝ := ∑ i, u i
  let b : E → ℝ := fun e => w e*(v e+s e)
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => hu i)
  have hb : ∀ e, 0 ≤ b e := fun e => mul_nonneg (hw e) (add_nonneg (hv e) (hs e))
  have hbsum0 : 0 ≤ ∑ e, b e := Finset.sum_nonneg (fun e _ => hb e)
  have hbsum : (∑ e, b e) ≤ nu*a := by
    change (∑ e, w e*(v e+s e)) ≤ nu*(∑ i, u i)
    rw [hstationarity, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (by linarith [hmu i]) (hu i)
  have hb2 : (∑ e, b e^2) ≤ nu^2*a^2 := by
    calc
      _ ≤ (∑ e, b e)^2 := sum_squares_le_square_sum b hb
      _ ≤ (nu*a)^2 := by
        simpa only [pow_two] using mul_self_le_mul_self hbsum0 hbsum
      _ = nu^2*a^2 := by ring
  have hu2 : (∑ i, u i^2) ≤ a^2 := sum_squares_le_square_sum u hu
  have hnuu := mul_le_mul_of_nonneg_left hu2 (sq_nonneg nu)
  have haug : gamma*((∑ e, b e^2)+nu^2*(∑ i, u i^2)) ≤
      2*gamma*nu^2*a^2 := by
    have ht : (∑ e, b e^2)+nu^2*(∑ i, u i^2) ≤ 2*nu^2*a^2 := by
      linarith
    have hg := mul_le_mul_of_nonneg_left ht hgamma
    nlinarith only [hg]
  have hslack : 0 ≤ ∑ e, w e*s e :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (hw e) (hs e))
  have henergy : (∑ e, w e*v e)+(∑ i, mu i*u i) ≤ 0 := by
    have hh := hstationarity
    simp only [mul_add, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hh
    linarith
  have hsmall : 2*gamma*nu^2*a ≤ lam := by
    have hmul := mul_le_mul_of_nonneg_left hball
      (show 0 ≤ 2*gamma*nu^2 by positivity)
    change 2*gamma*nu^2*a ≤ 2*gamma*nu^2*R2 at hmul
    exact hmul.trans hmargin
  have hend := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hsmall)
  change 0 < (∑ e, w e*v e)+(∑ i, mu i*u i) +
    gamma*((∑ e, b e^2)+nu^2*(∑ i, u i^2))-lam*a at hpositive
  nlinarith only [hpositive, henergy, haug, hend]

theorem rod_expansion (x y a b : Point) :
    sqDist x y = sqDist a b +
      2*dot (vsub a b) (vsub (vsub x a) (vsub y b)) +
      sqDist (vsub x a) (vsub y b) := by
  dsimp [sqDist, dot, vsub]
  ring

theorem unit_expansion (x a : Point) :
    sqNorm x = sqNorm a + 2*dot a (vsub x a) + sqNorm (vsub x a) := by
  dsimp [sqNorm, dot, vsub]
  ring

/-- The actual derivative of a squared rod length, with no synthetic
variables replacing its geometry. -/
def rodLinear {E V : Type*} (edges : E → V × V)
    (ref q : V → Point) (e : E) : ℝ :=
  2*dot (vsub (ref (edges e).1) (ref (edges e).2))
    (vsub (vsub (q (edges e).1) (ref (edges e).1))
      (vsub (q (edges e).2) (ref (edges e).2)))

def rodVariation {E V : Type*} (edges : E → V × V)
    (ref q : V → Point) (e : E) : ℝ :=
  sqDist (vsub (q (edges e).1) (ref (edges e).1))
    (vsub (q (edges e).2) (ref (edges e).2))

def anchorVariation {A V : Type*} (anchor : A → V)
    (ref q : V → Point) (i : A) : ℝ :=
  sqNorm (vsub (q (anchor i)) (ref (anchor i)))

def augmented {E A V : Type*} [Fintype E] [Fintype A]
    (edges : E → V × V) (anchor : A → V) (ref q : V → Point)
    (w : E → ℝ) (mu : A → ℝ) (gamma nu lam : ℝ) : ℝ :=
  (∑ e, w e*rodVariation edges ref q e) +
  (∑ i, mu i*anchorVariation anchor ref q i) +
  gamma*((∑ e, (w e*rodLinear edges ref q e)^2) +
    nu^2*(∑ i, (2*dot (ref (anchor i)) (vsub (q (anchor i)) (ref (anchor i))))^2)) -
  lam*(∑ i, anchorVariation anchor ref q i)

/-- From genuine rod and unit-circle equations to the scalar isolation
theorem.  The stationarity premise is the work of the actual KKT equations
against the competitor displacement.  The strict-positivity premise is
precisely the geometric quadratic form authenticated by the matrix layer. -/
theorem realization_eq_of_augmented_positive
    {E A V : Type*} [Fintype E] [Fintype A]
    (edges : E → V × V) (anchor : A → V) (ref q : V → Point)
    (w : E → ℝ) (mu : A → ℝ) (t gamma nu lam R2 : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hmu : ∀ i, -nu ≤ mu i)
    (hgamma : 0 ≤ gamma) (hnu : 0 ≤ nu)
    (href : ∀ e, sqDist (ref (edges e).1) (ref (edges e).2) = t)
    (hrods : ∀ e, sqDist (q (edges e).1) (q (edges e).2) ≤ t)
    (hrefUnit : ∀ i, sqNorm (ref (anchor i)) = 1)
    (hunit : ∀ i, sqNorm (q (anchor i)) = 1)
    (hwork : (∑ e, w e*rodLinear edges ref q e) +
      (∑ i, mu i*(2*dot (ref (anchor i))
        (vsub (q (anchor i)) (ref (anchor i))))) = 0)
    (hball : (∑ i, anchorVariation anchor ref q i) ≤ R2)
    (hmargin : 2*gamma*nu^2*R2 ≤ lam)
    (hpositive : q ≠ ref → 0 < augmented edges anchor ref q w mu gamma nu lam) :
    q = ref := by
  classical
  by_contra hne
  let v := rodVariation edges ref q
  let s : E → ℝ := fun e => t-sqDist (q (edges e).1) (q (edges e).2)
  let u := anchorVariation anchor ref q
  have hv : ∀ e, 0 ≤ v e := by
    intro e
    dsimp [v, rodVariation, sqDist]
    positivity
  have hs : ∀ e, 0 ≤ s e := fun e => sub_nonneg.mpr (hrods e)
  have hu : ∀ i, 0 ≤ u i := fun i => sqNorm_nonneg _
  have hlin (e : E) : rodLinear edges ref q e = -(v e+s e) := by
    have he := rod_expansion (q (edges e).1) (q (edges e).2)
      (ref (edges e).1) (ref (edges e).2)
    rw [href e] at he
    dsimp [rodLinear, v, rodVariation, s]
    linarith only [he]
  have hunitlin (i : A) : 2*dot (ref (anchor i))
      (vsub (q (anchor i)) (ref (anchor i))) = -u i := by
    have he := unit_expansion (q (anchor i)) (ref (anchor i))
    rw [hunit i, hrefUnit i] at he
    change _ = -sqNorm (vsub (q (anchor i)) (ref (anchor i)))
    linarith only [he]
  have hbalance : (∑ e, w e*(v e+s e)) = ∑ i, -mu i*u i := by
    have he := hwork
    simp only [hlin, hunitlin, mul_neg, Finset.sum_neg_distrib] at he
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith only [he]
  have hpos := hpositive hne
  dsimp only [augmented] at hpos
  simp only [hlin, hunitlin, mul_neg, neg_sq] at hpos
  exact exclusion w v s mu u gamma nu lam R2 hw hv hs hu hmu hgamma hnu
    hbalance hball hmargin hpos

end DiskCovering.Energy.Graph.AnchorIsolation
