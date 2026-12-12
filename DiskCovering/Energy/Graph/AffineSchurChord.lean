module

public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-!
# Exact endpoint Schur certificates for an affine matrix family

The free and retained coordinates are the same at both endpoints and at
every intermediate parameter.  The cross term is `+2*y^T*B*x`; therefore
`D*X=B` gives the remainder `(y+X*x)^T*D*(y+X*x)`.

Only rational entries and finite equalities occur in the executable
checker.  The main semantic theorem reuses positive semidefiniteness
proved elsewhere for the two free endpoint blocks.  `checkWithLDL` is a
standalone alternative which verifies those blocks by exact LDL factors.
No inverse, minimizer, sampled real parameter, or independent choice of
coordinates is part of the certificate.  An auxiliary retained coordinate
may be arbitrary, and may be shared across any number of local pieces.

-/

namespace DiskCovering.Energy.Graph.AffineSchurChord

open scoped BigOperators Matrix

abbrev QMatrix (d k : Nat) := Matrix (Fin d) (Fin k) ℚ
abbrev RMatrix (d k : Nat) := Matrix (Fin d) (Fin k) ℝ

/-- The quadratic expression is `y^T D y + 2 y^T B x + x^T C x`. -/
structure Block (d k : Nat) where
  D : QMatrix d d
  B : QMatrix d k
  C : QMatrix k k

structure Endpoint (d k : Nat) where
  X : QMatrix d k
  R : QMatrix k k

/-- No matrix inversion is trusted: both defining identities are checked. -/
def EndpointConditions {d k : Nat} (a : Block d k) (e : Endpoint d k) : Prop :=
  (∀ i j, a.D i j = a.D j i) ∧
  (∀ i j, (a.D * e.X) i j = a.B i j) ∧
  ∀ i j, e.R i j = (a.C - e.X.transpose * a.D * e.X) i j

instance {d k : Nat} (a : Block d k) (e : Endpoint d k) :
    Decidable (EndpointConditions a e) := by
  letI (i : Fin d) : Decidable (∀ j : Fin d, a.D i j = a.D j i) :=
    Fintype.decidableForallFintype
  letI (i : Fin d) : Decidable (∀ j : Fin k, (a.D * e.X) i j = a.B i j) :=
    Fintype.decidableForallFintype
  letI (i : Fin k) : Decidable
      (∀ j : Fin k, e.R i j = (a.C - e.X.transpose * a.D * e.X) i j) :=
    Fintype.decidableForallFintype
  unfold EndpointConditions
  infer_instance

def checkEndpoint {d k : Nat} (a : Block d k) (e : Endpoint d k) : Bool :=
  decide (EndpointConditions a e)

structure AffineBlock (d k : Nat) where
  base : Block d k
  slope : Block d k

def AffineBlock.at {d k : Nat} (a : AffineBlock d k) (r : ℚ) : Block d k where
  D := fun i j => a.base.D i j + r * a.slope.D i j
  B := fun i j => a.base.B i j + r * a.slope.B i j
  C := fun i j => a.base.C i j + r * a.slope.C i j

structure Certificate (d k : Nat) where
  lo : ℚ
  hi : ℚ
  left : Endpoint d k
  right : Endpoint d k

def check {d k : Nat} (a : AffineBlock d k) (c : Certificate d k) : Bool :=
  decide (c.lo < c.hi ∧ checkEndpoint (a.at c.lo) c.left = true ∧
    checkEndpoint (a.at c.hi) c.right = true)

/-- Optional standalone positivity data.  Existing endpoint proofs can
instead be passed directly to `check_sound`, without duplicating factors. -/
structure LDLCertificate (d k : Nat) where
  chord : Certificate d k
  leftPositive : Exact.Matrix.RationalLDL.State d
  rightPositive : Exact.Matrix.RationalLDL.State d

def checkWithLDL {d k : Nat} (a : AffineBlock d k) (c : LDLCertificate d k) : Bool :=
  decide (check a c.chord = true ∧
    Exact.Matrix.RationalLDL.checkState (a.at c.chord.lo).D c.leftPositive = true ∧
    Exact.Matrix.RationalLDL.checkState (a.at c.chord.hi).D c.rightPositive = true)

noncomputable section

def realMatrix {d k : Nat} (A : QMatrix d k) : RMatrix d k :=
  A.map ((↑) : ℚ → ℝ)

def bilinear {d k : Nat} (A : RMatrix d k) (u : Fin d → ℝ) (v : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * u i * v j

def quadratic {d : Nat} (A : RMatrix d d) (u : Fin d → ℝ) : ℝ :=
  bilinear A u u

def applyMatrix {d k : Nat} (A : RMatrix d k) (v : Fin k → ℝ) : Fin d → ℝ :=
  fun i => ∑ j, A i j * v j

def energy {d k : Nat} (D : RMatrix d d) (B : RMatrix d k) (C : RMatrix k k)
    (y : Fin d → ℝ) (x : Fin k → ℝ) : ℝ :=
  quadratic D y + 2 * bilinear B y x + quadratic C x

def blockEnergy {d k : Nat} (a : Block d k) (y : Fin d → ℝ) (x : Fin k → ℝ) : ℝ :=
  energy (realMatrix a.D) (realMatrix a.B) (realMatrix a.C) y x

def responseEnergy {d k : Nat} (e : Endpoint d k) (x : Fin k → ℝ) : ℝ :=
  quadratic (realMatrix e.R) x

def matrixAt {d k : Nat} (base slope : QMatrix d k) (r : ℝ) : RMatrix d k :=
  fun i j => (base i j : ℝ) + r * (slope i j : ℝ)

def familyEnergy {d k : Nat} (a : AffineBlock d k) (r : ℝ)
    (y : Fin d → ℝ) (x : Fin k → ℝ) : ℝ :=
  energy (matrixAt a.base.D a.slope.D r) (matrixAt a.base.B a.slope.B r)
    (matrixAt a.base.C a.slope.C r) y x

def fraction {d k : Nat} (c : Certificate d k) (r : ℝ) : ℝ :=
  (r - (c.lo : ℝ)) / ((c.hi : ℝ) - (c.lo : ℝ))

theorem realMatrix_mul {d k l : Nat} (A : QMatrix d k) (B : QMatrix k l) :
    realMatrix (A * B) = realMatrix A * realMatrix B := by
  ext i j
  simp [realMatrix, Matrix.mul_apply]

theorem realMatrix_sub {d k : Nat} (A B : QMatrix d k) :
    realMatrix (A - B) = realMatrix A - realMatrix B := by
  ext i j
  simp [realMatrix]

theorem realMatrix_transpose {d k : Nat} (A : QMatrix d k) :
    realMatrix A.transpose = (realMatrix A).transpose := by
  rfl

theorem realMatrix_affine {d k : Nat} (A B : QMatrix d k) (r : ℚ) :
    realMatrix (fun i j => A i j + r * B i j) = matrixAt A B (r : ℝ) := by
  ext i j
  change ((A i j + r * B i j : ℚ) : ℝ) = (A i j : ℝ) + (r : ℝ) * (B i j : ℝ)
  push_cast; rfl

theorem bilinear_eq_dotProduct {d k : Nat} (A : RMatrix d k)
    (u : Fin d → ℝ) (v : Fin k → ℝ) :
    bilinear A u v = u ⬝ᵥ A.mulVec v := by
  simp only [bilinear, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quadratic_nonneg {d : Nat} (D : RMatrix d d) (hD : D.PosSemidef)
    (y : Fin d → ℝ) : 0 ≤ quadratic D y := by
  unfold quadratic
  rw [bilinear_eq_dotProduct]
  simpa using hD.dotProduct_mulVec_nonneg y

theorem bilinear_add_left {d k : Nat} (A : RMatrix d k)
    (u v : Fin d → ℝ) (x : Fin k → ℝ) :
    bilinear A (fun i => u i + v i) x = bilinear A u x + bilinear A v x := by
  simp only [bilinear, mul_add, add_mul, Finset.sum_add_distrib]

theorem bilinear_add_right {d k : Nat} (A : RMatrix d k)
    (u : Fin d → ℝ) (x y : Fin k → ℝ) :
    bilinear A u (fun i => x i + y i) = bilinear A u x + bilinear A u y := by
  simp only [bilinear, mul_add, Finset.sum_add_distrib]

theorem bilinear_transpose {d k : Nat} (A : RMatrix d k)
    (x : Fin k → ℝ) (y : Fin d → ℝ) :
    bilinear A.transpose x y = bilinear A y x := by
  unfold bilinear
  calc
    _ = ∑ i, ∑ j, A.transpose j i * x j * y i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change A i j * x j * y i = A i j * y i * x j
      ring

theorem bilinear_symmetric {d : Nat} (D : RMatrix d d)
    (hD : ∀ i j, D i j = D j i) (x y : Fin d → ℝ) :
    bilinear D x y = bilinear D y x := by
  have ht : D.transpose = D := by
    ext i j
    exact hD j i
  simpa only [ht] using bilinear_transpose D x y

theorem bilinear_mul_right {d k l : Nat} (A : RMatrix d k) (X : RMatrix k l)
    (u : Fin d → ℝ) (v : Fin l → ℝ) :
    bilinear (A * X) u v = bilinear A u (applyMatrix X v) := by
  simp only [bilinear, Matrix.mul_apply, applyMatrix, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ b, ∑ j, (A i b * X b j) * u i * v j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem bilinear_mul_left {d k l : Nat} (X : RMatrix d k) (A : RMatrix d l)
    (u : Fin k → ℝ) (v : Fin l → ℝ) :
    bilinear (X.transpose * A) u v = bilinear A (applyMatrix X u) v := by
  have ht : (X.transpose * A).transpose = A.transpose * X := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b _
    ring
  calc
    _ = bilinear (X.transpose * A).transpose v u :=
      (bilinear_transpose (X.transpose * A) v u).symm
    _ = bilinear (A.transpose * X) v u := by rw [ht]
    _ = bilinear A.transpose v (applyMatrix X u) := bilinear_mul_right _ _ _ _
    _ = _ := bilinear_transpose _ _ _

theorem quadratic_sub {d : Nat} (A B : RMatrix d d) (x : Fin d → ℝ) :
    quadratic (A - B) x = quadratic A x - quadratic B x := by
  simp only [quadratic, bilinear, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem quadratic_add_vector {d : Nat} (D : RMatrix d d)
    (hD : ∀ i j, D i j = D j i) (u v : Fin d → ℝ) :
    quadratic D (fun i => u i + v i) =
      quadratic D u + 2 * bilinear D u v + quadratic D v := by
  unfold quadratic
  simp only [bilinear_add_left, bilinear_add_right]
  rw [bilinear_symmetric D hD v u]
  ring

/-- Exact completion of the square, with the sign of the cross term
fixed explicitly.  Positivity is not needed for this identity. -/
theorem completion_identity {d k : Nat} (D : RMatrix d d) (B : RMatrix d k)
    (C : RMatrix k k) (X : RMatrix d k) (R : RMatrix k k)
    (hD : ∀ i j, D i j = D j i) (hDX : D * X = B)
    (hR : R = C - X.transpose * D * X) (y : Fin d → ℝ) (x : Fin k → ℝ) :
    energy D B C y x - quadratic R x =
      quadratic D (fun i => y i + applyMatrix X x i) := by
  have hcross : bilinear D y (applyMatrix X x) = bilinear B y x := by
    rw [← bilinear_mul_right, hDX]
  have hsquare : quadratic D (applyMatrix X x) =
      quadratic (X.transpose * D * X) x := by
    unfold quadratic
    rw [bilinear_mul_right, bilinear_mul_left]
  rw [quadratic_add_vector D hD, hcross, hsquare, hR, quadratic_sub]
  unfold energy
  ring

theorem checkEndpoint_identity {d k : Nat} (a : Block d k) (e : Endpoint d k)
    (hcheck : checkEndpoint a e = true) (y : Fin d → ℝ) (x : Fin k → ℝ) :
    blockEnergy a y x - responseEnergy e x =
      quadratic (realMatrix a.D) (fun i => y i + applyMatrix (realMatrix e.X) x i) := by
  have hc : EndpointConditions a e := of_decide_eq_true hcheck
  have hD (i j : Fin d) : realMatrix a.D i j = realMatrix a.D j i := by
    change (a.D i j : ℝ) = (a.D j i : ℝ)
    exact_mod_cast hc.1 i j
  have hDXQ : a.D * e.X = a.B := by
    ext i j
    exact hc.2.1 i j
  have hRQ : e.R = a.C - e.X.transpose * a.D * e.X := by
    ext i j
    exact hc.2.2 i j
  have hDX : realMatrix a.D * realMatrix e.X = realMatrix a.B := by
    rw [← realMatrix_mul, hDXQ]
  have hR : realMatrix e.R = realMatrix a.C -
      (realMatrix e.X).transpose * realMatrix a.D * realMatrix e.X := by
    rw [hRQ, realMatrix_sub, realMatrix_mul, realMatrix_mul, realMatrix_transpose]
  exact completion_identity _ _ _ _ _ hD hDX hR y x

theorem checkEndpoint_sound {d k : Nat} (a : Block d k) (e : Endpoint d k)
    (hcheck : checkEndpoint a e = true) (hD : (realMatrix a.D).PosSemidef)
    (y : Fin d → ℝ) (x : Fin k → ℝ) : responseEnergy e x ≤ blockEnergy a y x := by
  have hn := quadratic_nonneg (realMatrix a.D) hD
    (fun i => y i + applyMatrix (realMatrix e.X) x i)
  rw [← checkEndpoint_identity a e hcheck y x] at hn
  exact sub_nonneg.mp hn

theorem bilinear_matrixAt {d k : Nat} (A B : QMatrix d k) (r : ℝ)
    (u : Fin d → ℝ) (v : Fin k → ℝ) :
    bilinear (matrixAt A B r) u v =
      bilinear (realMatrix A) u v + r * bilinear (realMatrix B) u v := by
  unfold bilinear
  calc
    _ = ∑ i, ∑ j, ((A i j : ℝ) * u i * v j +
        r * ((B i j : ℝ) * u i * v j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [matrixAt]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, realMatrix, Matrix.map_apply]

theorem familyEnergy_affine {d k : Nat} (a : AffineBlock d k) (r : ℝ)
    (y : Fin d → ℝ) (x : Fin k → ℝ) :
    familyEnergy a r y x = blockEnergy a.base y x + r * blockEnergy a.slope y x := by
  unfold familyEnergy blockEnergy energy quadratic
  rw [bilinear_matrixAt, bilinear_matrixAt, bilinear_matrixAt]
  ring

theorem blockEnergy_at {d k : Nat} (a : AffineBlock d k) (r : ℚ)
    (y : Fin d → ℝ) (x : Fin k → ℝ) :
    blockEnergy (a.at r) y x = familyEnergy a (r : ℝ) y x := by
  simp only [blockEnergy, familyEnergy, AffineBlock.at, realMatrix_affine]

theorem fraction_bounds {d k : Nat} (c : Certificate d k) (hlohi : c.lo < c.hi)
    {r : ℝ} (hlo : (c.lo : ℝ) ≤ r) (hhi : r ≤ (c.hi : ℝ)) :
    0 ≤ fraction c r ∧ fraction c r ≤ 1 := by
  have hden : 0 < (c.hi : ℝ) - (c.lo : ℝ) := by
    have h : (c.lo : ℝ) < (c.hi : ℝ) := by exact_mod_cast hlohi
    linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hden)
  · exact (div_le_one hden).2 (by linarith)

theorem fraction_parameter {d k : Nat} (c : Certificate d k) (hlohi : c.lo < c.hi)
    (r : ℝ) : (1 - fraction c r) * (c.lo : ℝ) + fraction c r * (c.hi : ℝ) = r := by
  have hne : (c.hi : ℝ) - (c.lo : ℝ) ≠ 0 := by
    have h : (c.lo : ℝ) < (c.hi : ℝ) := by exact_mod_cast hlohi
    linarith
  unfold fraction
  field_simp [hne]; ring

/-- Exact affine interpolation of the unreduced energy, before any
elimination.  The same `y` and `x` occur in all three expressions. -/
theorem energy_interpolation {d k : Nat} (a : AffineBlock d k) (c : Certificate d k)
    (hlohi : c.lo < c.hi) (r : ℝ) (y : Fin d → ℝ) (x : Fin k → ℝ) :
    familyEnergy a r y x = (1 - fraction c r) * blockEnergy (a.at c.lo) y x +
      fraction c r * blockEnergy (a.at c.hi) y x := by
  rw [blockEnergy_at, blockEnergy_at]
  simp only [familyEnergy_affine]
  have hp := fraction_parameter c hlohi r
  calc
    _ = blockEnergy a.base y x +
        ((1 - fraction c r) * (c.lo : ℝ) + fraction c r * (c.hi : ℝ)) *
          blockEnergy a.slope y x := by rw [hp]
    _ = _ := by ring

/-- A finite rational endpoint check plus the two already proved free
block positivity facts gives the whole real interval chord bound. -/
theorem check_sound {d k : Nat} (a : AffineBlock d k) (c : Certificate d k)
    (hcheck : check a c = true)
    (hleft : (realMatrix (a.at c.lo).D).PosSemidef)
    (hright : (realMatrix (a.at c.hi).D).PosSemidef)
    {r : ℝ} (hlo : (c.lo : ℝ) ≤ r) (hhi : r ≤ (c.hi : ℝ))
    (y : Fin d → ℝ) (x : Fin k → ℝ) :
    (1 - fraction c r) * responseEnergy c.left x +
      fraction c r * responseEnergy c.right x ≤ familyEnergy a r y x := by
  have hc : c.lo < c.hi ∧ checkEndpoint (a.at c.lo) c.left = true ∧
      checkEndpoint (a.at c.hi) c.right = true := of_decide_eq_true hcheck
  have ht := fraction_bounds c hc.1 hlo hhi
  have hL := checkEndpoint_sound (a.at c.lo) c.left hc.2.1 hleft y x
  have hR := checkEndpoint_sound (a.at c.hi) c.right hc.2.2 hright y x
  rw [energy_interpolation a c hc.1 r y x]
  exact add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hR ht.1)

/-- Positive scalar normalization can reuse a previously checked block. -/
theorem posDef_div {d : Nat} (D : RMatrix d d) (hD : D.PosDef)
    {s : ℝ} (hs : 0 < s) : (show RMatrix d d from fun i j => D i j / s).PosDef := by
  have heq : (fun i j => D i j / s) = s⁻¹ • D := by
    ext i j
    simp [div_eq_mul_inv, mul_comm]
  rw [heq]
  exact hD.smul (inv_pos.mpr hs)

theorem posSemidef_div {d : Nat} (D : RMatrix d d) (hD : D.PosSemidef)
    {s : ℝ} (hs : 0 < s) : (show RMatrix d d from fun i j => D i j / s).PosSemidef := by
  have heq : (fun i j => D i j / s) = s⁻¹ • D := by
    ext i j
    simp [div_eq_mul_inv, mul_comm]
  rw [heq]
  exact hD.smul (le_of_lt (inv_pos.mpr hs))

def familyPointEnergy {d k : Nat} (a : AffineBlock d k) (r : ℝ)
    (y : Fin d → Point) (x : Fin k → Point) : ℝ :=
  familyEnergy a r (fun i => (y i).1) (fun i => (x i).1) +
    familyEnergy a r (fun i => (y i).2) (fun i => (x i).2)

def responsePointEnergy {d k : Nat} (e : Endpoint d k) (x : Fin k → Point) : ℝ :=
  responseEnergy e (fun i => (x i).1) + responseEnergy e (fun i => (x i).2)

/-- The two coordinates of the same planar assignment are added.  The
retained auxiliary coordinate, if present, is not asserted to be a site. -/
theorem check_sound_point {d k : Nat} (a : AffineBlock d k) (c : Certificate d k)
    (hcheck : check a c = true)
    (hleft : (realMatrix (a.at c.lo).D).PosSemidef)
    (hright : (realMatrix (a.at c.hi).D).PosSemidef)
    {r : ℝ} (hlo : (c.lo : ℝ) ≤ r) (hhi : r ≤ (c.hi : ℝ))
    (y : Fin d → Point) (x : Fin k → Point) :
    (1 - fraction c r) * responsePointEnergy c.left x +
      fraction c r * responsePointEnergy c.right x ≤ familyPointEnergy a r y x := by
  have hx := check_sound a c hcheck hleft hright hlo hhi
    (fun i => (y i).1) (fun i => (x i).1)
  have hy := check_sound a c hcheck hleft hright hlo hhi
    (fun i => (y i).2) (fun i => (x i).2)
  unfold responsePointEnergy familyPointEnergy
  calc
    _ = ((1 - fraction c r) * responseEnergy c.left (fun i => (x i).1) +
          fraction c r * responseEnergy c.right (fun i => (x i).1)) +
        ((1 - fraction c r) * responseEnergy c.left (fun i => (x i).2) +
          fraction c r * responseEnergy c.right (fun i => (x i).2)) := by ring
    _ ≤ _ := add_le_add hx hy

/-- A standalone finite certificate has no remaining positivity premise. -/
theorem checkWithLDL_sound {d k : Nat} (a : AffineBlock d k) (c : LDLCertificate d k)
    (hcheck : checkWithLDL a c = true)
    {r : ℝ} (hlo : (c.chord.lo : ℝ) ≤ r) (hhi : r ≤ (c.chord.hi : ℝ))
    (y : Fin d → ℝ) (x : Fin k → ℝ) :
    (1 - fraction c.chord r) * responseEnergy c.chord.left x +
      fraction c.chord r * responseEnergy c.chord.right x ≤ familyEnergy a r y x := by
  have hc : check a c.chord = true ∧
      Exact.Matrix.RationalLDL.checkState (a.at c.chord.lo).D c.leftPositive = true ∧
      Exact.Matrix.RationalLDL.checkState (a.at c.chord.hi).D c.rightPositive = true :=
    of_decide_eq_true hcheck
  exact check_sound a c.chord hc.1
    (Exact.Matrix.RationalLDL.checkState_sound _ _ hc.2.1).posSemidef
    (Exact.Matrix.RationalLDL.checkState_sound _ _ hc.2.2).posSemidef hlo hhi y x

theorem checkWithLDL_sound_point {d k : Nat} (a : AffineBlock d k)
    (c : LDLCertificate d k) (hcheck : checkWithLDL a c = true)
    {r : ℝ} (hlo : (c.chord.lo : ℝ) ≤ r) (hhi : r ≤ (c.chord.hi : ℝ))
    (y : Fin d → Point) (x : Fin k → Point) :
    (1 - fraction c.chord r) * responsePointEnergy c.chord.left x +
      fraction c.chord r * responsePointEnergy c.chord.right x ≤
        familyPointEnergy a r y x := by
  have hc : check a c.chord = true ∧
      Exact.Matrix.RationalLDL.checkState (a.at c.chord.lo).D c.leftPositive = true ∧
      Exact.Matrix.RationalLDL.checkState (a.at c.chord.hi).D c.rightPositive = true :=
    of_decide_eq_true hcheck
  exact check_sound_point a c.chord hc.1
    (Exact.Matrix.RationalLDL.checkState_sound _ _ hc.2.1).posSemidef
    (Exact.Matrix.RationalLDL.checkState_sound _ _ hc.2.2).posSemidef hlo hhi y x

end
end DiskCovering.Energy.Graph.AffineSchurChord
