module

public import DiskCovering.N29.Lower.Residual.Orbit00Winding
public import DiskCovering.Exact.Matrix.RationalLDL
meta import DiskCovering.N29.Lower.Residual.Orbit00Winding
meta import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

/-! Conditional exclusion of orbit 00. All slots refer to one physical z.
The 17-dimensional Hermitian form is represented on its 34 real coordinates
in the order x₀,…,x₁₆,y₀,…,y₁₆. No independent auxiliary anchor assignment. -/
namespace DiskCovering.N29.Lower.Residual.Receiver00

open scoped BigOperators Matrix
abbrev Coordinate := Fin 34
abbrev QMatrix := Matrix Coordinate Coordinate ℚ

def xIndex (i : Anchor) : Coordinate := ⟨i.val, by omega⟩
def yIndex (i : Anchor) : Coordinate := ⟨17+i.val, by omega⟩

noncomputable def unpack (q : Anchor → Point) (k : Coordinate) : ℝ :=
  if h : k.val < 17 then (q ⟨k.val,h⟩).1 else (q ⟨k.val-17,by omega⟩).2

@[simp] private theorem unpack_x (q : Anchor → Point) (i : Anchor) :
    unpack q (xIndex i) = (q i).1 := by simp [unpack, xIndex, i.isLt]

@[simp] private theorem unpack_y (q : Anchor → Point) (i : Anchor) :
    unpack q (yIndex i) = (q i).2 := by simp [unpack, yIndex]

noncomputable def evalForm (A : QMatrix) (v : Coordinate → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j : ℝ) * v i * v j

@[simp] theorem eval_add (A B : QMatrix) (v : Coordinate → ℝ) :
    evalForm (A+B) v = evalForm A v + evalForm B v := by
  simp only [evalForm, Matrix.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]

@[simp] theorem eval_sub (A B : QMatrix) (v : Coordinate → ℝ) :
    evalForm (A-B) v = evalForm A v - evalForm B v := by
  simp only [evalForm, Matrix.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem eval_scale (w : ℚ) (A : QMatrix) (v : Coordinate → ℝ) :
    evalForm (w • A) v = (w : ℝ) * evalForm A v := by
  simp only [evalForm, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, Finset.mul_sum]

theorem eval_sum {E : Type*} [Fintype E] (a : E → QMatrix) (v : Coordinate → ℝ) :
    evalForm (∑ e, a e) v = ∑ e, evalForm (a e) v := by
  classical
  suffices h : ∀ s : Finset E, evalForm (∑ e ∈ s, a e) v = ∑ e ∈ s, evalForm (a e) v from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [evalForm]
  | insert e s he ih => simp [Finset.sum_insert, he, ih]

def entry (a b : Coordinate) : QMatrix :=
  fun i j => if i = a then (if j = b then 1 else 0) else 0

private theorem eval_entry (a b : Coordinate) (v : Coordinate → ℝ) :
    evalForm (entry a b) v = v a * v b := by
  simp [evalForm, entry, apply_ite, ite_mul]

def productForm (a b : Coordinate) : QMatrix := (1/2 : ℚ) • (entry a b + entry b a)

@[simp] private theorem eval_product (a b : Coordinate) (v : Coordinate → ℝ) :
    evalForm (productForm a b) v = v a * v b := by
  simp only [productForm, eval_scale, eval_add, eval_entry]
  push_cast
  ring

def scalarForm (i j : Anchor) : QMatrix :=
  productForm (xIndex i) (xIndex j) + productForm (yIndex i) (yIndex j)

def orientedForm (i j : Anchor) : QMatrix :=
  productForm (xIndex i) (yIndex j) - productForm (yIndex i) (xIndex j)

def distanceForm (i j : Anchor) : QMatrix :=
  scalarForm i i + scalarForm j j - (2 : ℚ) • scalarForm i j

theorem eval_scalar (i j : Anchor) (q : Anchor → Point) :
    evalForm (scalarForm i j) (unpack q) = scalar (q i) (q j) := by
  simp [scalarForm, scalar]

theorem eval_norm (i : Anchor) (q : Anchor → Point) :
    evalForm (scalarForm i i) (unpack q) = normSq (q i) := by
  simp [scalarForm, normSq, pow_two]

theorem eval_oriented (i j : Anchor) (q : Anchor → Point) :
    evalForm (orientedForm i j) (unpack q) = oriented (q i) (q j) := by
  simp [orientedForm, oriented]

theorem eval_distance (i j : Anchor) (q : Anchor → Point) :
    evalForm (distanceForm i j) (unpack q) = sqDist (q i) (q j) := by
  simp [distanceForm, eval_scalar, scalar, sqDist]; ring

def responseMatrix : QMatrix :=
  ∑ p : PairIndex, ((keptWeight p : ℚ) / graphScale) • distanceForm p.1 p.2

def windingMatrix : QMatrix :=
  ∑ i : Anchor, (debit • scalarForm i i +
      (2 * pairRe) • scalarForm i (next (next i)) -
      (2 * pairIm) • orientedForm i (next (next i)))

def priceMatrix : QMatrix := ∑ i : Anchor, price i • scalarForm i i

def jointMatrix : QMatrix := responseMatrix + windingMatrix + priceMatrix

/-- Materialized integer-star coefficients feed exact rational LDL; positivity
is certified by checking the resulting full factor identity and its pivots. -/
theorem jointMatrix_check : Exact.Matrix.RationalLDL.check jointMatrix = true := by native_decide

private theorem joint_nonneg (v : Coordinate → ℝ) : 0 ≤ evalForm jointMatrix v := by
  have hp := (Exact.Matrix.RationalLDL.check_sound jointMatrix jointMatrix_check).posSemidef
  have h := hp.dotProduct_mulVec_nonneg v
  simpa [evalForm, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum,
    mul_comm, mul_assoc, mul_left_comm] using h

/-- The full Hermitian expression, including its rounded two-step block,
prices, and conservative 68-pivot response on the same anchor vector. -/
theorem physical_joint_nonneg (q : Anchor → Point) (hq : ∀ i, normSq (q i) = 1) :
    0 ≤ response q + winding q + ∑ i : Anchor, (price i : ℝ) := by
  have hr : evalForm responseMatrix (unpack q) = response q := by
    simp only [responseMatrix, eval_sum, eval_scale, eval_distance, response, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_intCast]
  have hw : evalForm windingMatrix (unpack q) = winding q := by
    simp only [windingMatrix, eval_sum, eval_sub, eval_add, eval_scale, eval_norm,
      eval_scalar, eval_oriented, winding, Rat.cast_mul, Rat.cast_ofNat, scalar, normSq, pow_two]
  have hp : evalForm priceMatrix (unpack q) = ∑ i : Anchor, (price i : ℝ) := by
    simp only [priceMatrix, eval_sum, eval_scale, eval_norm, hq, mul_one]
  simpa only [jointMatrix, eval_add, hr, hw, hp] using joint_nonneg (unpack q)

/-- Upstream topology must produce these labelled face/owner incidences,
the actual physical radius and a counterclockwise degree-one anchor sequence.
There are no energy, positivity, budget or contradiction hypotheses. -/
theorem exclude {z : Node → Point} {g : Anchor → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hU : r ≤ (endpoint : ℝ))
    (hg : OrderedAnchors (fun i => z (anchor i)) g)
    (hrods : ∀ e : Rod, sqDist (z (labelledEdge e).1) (z (labelledEdge e).2) ≤ r^2) : False := by
  have h₁ := physical_joint_nonneg _ hg.unit_length
  have h₂ := response_bound hr hU hrods
  have h₃ := winding_nonpos hg
  have h₄ : (rodBudget : ℝ) + (∑ i : Anchor, (price i : ℝ)) < 0 := by
    exact_mod_cast budget_neg
  linarith

end DiskCovering.N29.Lower.Residual.Receiver00

namespace DiskCovering.N29.Lower.Residual.Receiver00

open scoped BigOperators

/-- Pull the physical points of one of (0,0), (3,3), (6,6) back to the checked row.
The anchor order is preserved by a cyclic shift on each of these three fibres. -/
def sourceNode (t : Fin 3) := (nodeImage t).get
def sourceRod (t : Fin 3) := (rodImage t).get
def sourceAnchor (t : Fin 3) (i : Anchor) := i + anchorRotation t

theorem rotation_edges : ∀ t e,
    (sourceNode t (labelledEdge e).1, sourceNode t (labelledEdge e).2) =
      edgeOfFaces (orbitFaces t) (sourceRod t e) := by native_decide

theorem rotation_anchors : ∀ t i, sourceNode t (anchor i) = anchor (sourceAnchor t i) := by
  native_decide

theorem rotation_next : ∀ t i, sourceAnchor t (next i) = next (sourceAnchor t i) := by
  native_decide

/-- In the sorted physical face list, an outer edge of shell j has j as
first center and two distinct owner labels (the latter start at 12). -/
def ownerEdgeCount (t : Fin 3) (j : Fin 9) : Nat :=
  ((orbitFaces t).toArray.toList).countP fun f =>
    decide (f.1.val = j.val ∧ 12 ≤ f.2.1.val ∧ f.2.1.val < f.2.2.val)

theorem actual_surplus_pair : ∀ t j, ownerEdgeCount t j =
    (if j.val % 3 = 0 then 1 else 2) + (if j = shellRotation t then 2 else 0) := by
  native_decide

/-- No original point, rod, or receiver pair is silently identified under the transport. -/
theorem rotation_bijective : ∀ t : Fin 3,
    (∀ i j, sourceNode t i = sourceNode t j → i = j) ∧
    (∀ k, ∃ i, sourceNode t i = k) ∧
    (∀ i j, sourceRod t i = sourceRod t j → i = j) ∧
    (∀ k, ∃ i, sourceRod t i = k) := by native_decide

/-- Transport uses the actual face and handover labels of each geometric realization.
A rotation of labels preserves the cyclic orientation without imposing a symmetry
of the points themselves. -/
theorem exclude_rotations (t : Fin 3) {z : Node → Point} {g : Anchor → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hU : r ≤ (endpoint : ℝ))
    (hg : OrderedAnchors (fun i => z (anchor i)) g)
    (hrods : ∀ e : Rod, let edge := edgeOfFaces (orbitFaces t) e
      sqDist (z edge.1) (z edge.2) ≤ r^2) : False := by
  let z' := fun v => z (sourceNode t v)
  let g' := fun i => g (sourceAnchor t i)
  have hshift : (∑ i, g' i) = ∑ i, g i :=
    Equiv.sum_comp (Equiv.addRight (anchorRotation t)) g
  have hag : OrderedAnchors (fun i => z' (anchor i)) g' := by
    refine ⟨?_,?_,?_,hshift.trans hg.degree_one,?_⟩
    · intro i
      simpa only [z',rotation_anchors] using hg.unit_length (sourceAnchor t i)
    · intro i
      exact hg.nonnegative (sourceAnchor t i)
    · intro i
      exact hg.capped (sourceAnchor t i)
    · intro i
      simpa only [z',g',rotation_anchors,rotation_next] using hg.transport (sourceAnchor t i)
  apply exclude hr hU hag
  intro e
  have h := hrods (sourceRod t e)
  dsimp only at h
  rw [← rotation_edges t e] at h
  exact h

end DiskCovering.N29.Lower.Residual.Receiver00
