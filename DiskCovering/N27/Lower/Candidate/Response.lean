module

public import DiskCovering.N27.Lower.Candidate.FullAngle
public import DiskCovering.Energy.Harmonic.DirichletResponse
public import DiskCovering.Energy.Harmonic.HarmonicEdgeUnique
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-!
The real Dirichlet response of the actual 93 rods.  The original center and
face identities are retained by a proved bijection with Fin 63.  The finite
pair table is the lexicographic list of every unordered anchor pair.  All
response identities below concern exact real weights and an exact solution
of A*T+F=0; rational intervals never replace those equations.
-/
namespace DiskCovering.N27.Candidate.Response
open scoped BigOperators Matrix

abbrev ResponseMatrix := Matrix (Fin 48) (Fin 15) ℝ

/-- The single canonical 105-pair enumeration used by the symbolic bridge. -/
def pairs : Fin 105 → Anchor × Anchor := ![
  (0, 1),
  (0, 2),
  (0, 3),
  (0, 4),
  (0, 5),
  (0, 6),
  (0, 7),
  (0, 8),
  (0, 9),
  (0, 10),
  (0, 11),
  (0, 12),
  (0, 13),
  (0, 14),
  (1, 2),
  (1, 3),
  (1, 4),
  (1, 5),
  (1, 6),
  (1, 7),
  (1, 8),
  (1, 9),
  (1, 10),
  (1, 11),
  (1, 12),
  (1, 13),
  (1, 14),
  (2, 3),
  (2, 4),
  (2, 5),
  (2, 6),
  (2, 7),
  (2, 8),
  (2, 9),
  (2, 10),
  (2, 11),
  (2, 12),
  (2, 13),
  (2, 14),
  (3, 4),
  (3, 5),
  (3, 6),
  (3, 7),
  (3, 8),
  (3, 9),
  (3, 10),
  (3, 11),
  (3, 12),
  (3, 13),
  (3, 14),
  (4, 5),
  (4, 6),
  (4, 7),
  (4, 8),
  (4, 9),
  (4, 10),
  (4, 11),
  (4, 12),
  (4, 13),
  (4, 14),
  (5, 6),
  (5, 7),
  (5, 8),
  (5, 9),
  (5, 10),
  (5, 11),
  (5, 12),
  (5, 13),
  (5, 14),
  (6, 7),
  (6, 8),
  (6, 9),
  (6, 10),
  (6, 11),
  (6, 12),
  (6, 13),
  (6, 14),
  (7, 8),
  (7, 9),
  (7, 10),
  (7, 11),
  (7, 12),
  (7, 13),
  (7, 14),
  (8, 9),
  (8, 10),
  (8, 11),
  (8, 12),
  (8, 13),
  (8, 14),
  (9, 10),
  (9, 11),
  (9, 12),
  (9, 13),
  (9, 14),
  (10, 11),
  (10, 12),
  (10, 13),
  (10, 14),
  (11, 12),
  (11, 13),
  (11, 14),
  (12, 13),
  (12, 14),
  (13, 14)]

/-- This only binds a finite table's endpoints; it imposes no geometric
or analytic hypothesis.  It is directly decidable for the actual table. -/
def Matches (b : Fin 105 → FullAngle.PairBounds) : Prop :=
  ∀ e, (b e).left = (pairs e).1 ∧ (b e).right = (pairs e).2

instance (b : Fin 105 → FullAngle.PairBounds) : Decidable (Matches b) := by
  unfold Matches
  infer_instance


noncomputable section

@[simp] theorem indexedPosition_anchor (p : Realization) (i : Anchor) :
    indexedPosition p (Fin.castAdd 48 i) = p.anchors i := by
  simp [indexedPosition, vertexAtIndex, Realization.position]

def force (p : Realization) (w : Rod → ℝ) (v : Vertex) : Point :=
  divergence (fun e => (endpoints e).1) (fun e => (endpoints e).2)
    (weightedForce endpoints w p.position) v

def indexedForce (p : Fin 63 → Point) (w : Rod → ℝ) (v : Fin 63) : Point :=
  divergence (fun e => (indexedEndpoints e).1) (fun e => (indexedEndpoints e).2)
    (weightedForce indexedEndpoints w p) v

@[simp] theorem indexedForce_reindex (p : Realization) (w : Rod → ℝ) (v : Vertex) :
    indexedForce (indexedPosition p) w (vertexIndex v) = force p w v := by
  apply Prod.ext <;>
    simp [indexedForce, force, divergence, scalarDivergence, weightedForce,
      indexedEndpoints, indexedPosition, vertexIndex_eq]

@[simp] theorem indexed_energy (p : Realization) (w : Rod → ℝ) :
    weightedEnergy indexedEndpoints w (indexedPosition p) = p.energy w := by
  simp [weightedEnergy, indexedEndpoints, indexedPosition, Realization.energy]

def fullResponse (T : ResponseMatrix) : Matrix (Fin 63) Anchor ℝ :=
  DirichletResponse.fullResponse T

def difference (T : ResponseMatrix) (e : Rod) (i : Anchor) : ℝ :=
  fullResponse T (indexedEndpoints e).1 i - fullResponse T (indexedEndpoints e).2 i

def gram (w : Rod → ℝ) (T : ResponseMatrix) (i j : Anchor) : ℝ :=
  ∑ e, w e * difference T e i * difference T e j

def kappa (w : Rod → ℝ) (T : ResponseMatrix) (i j : Anchor) : ℝ :=
  -gram w T i j

def responsePosition (T : ResponseMatrix) (θ : Anchor → ℝ) : Fin 63 → Point :=
  DirichletResponse.realization T θ

def anchorSet : Finset (Fin 63) := Finset.univ.image (Fin.castAdd 48)

def Equation (w : Rod → ℝ) (T : ResponseMatrix) : Prop :=
  DirichletResponse.freeLaplacian (a := 15) (f := 48) indexedEndpoints w * T +
    DirichletResponse.boundaryBlock (a := 15) (f := 48) indexedEndpoints w = 0

def Nonsingular (w : Rod → ℝ) : Prop :=
  IsUnit (DirichletResponse.freeLaplacian (a := 15) (f := 48) indexedEndpoints w)


def pairEnergy (w : Rod → ℝ) (T : ResponseMatrix) (θ : Anchor → ℝ) : ℝ :=
  AnchoredTaylor.pairEnergy (fun e => kappa w T (pairs e).1 (pairs e).2)
    (fun e => θ (pairs e).2 - θ (pairs e).1)

theorem sum_pairs (f : Anchor → Anchor → ℝ) :
    (∑ e, f (pairs e).1 (pairs e).2) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  classical
  have injective : Function.Injective pairs := by decide +kernel
  have image : Finset.univ.image pairs =
      (Finset.univ ×ˢ Finset.univ).filter (fun p : Anchor × Anchor => p.1 < p.2) := by
    decide +kernel
  calc
    _ = ∑ p ∈ Finset.univ.image pairs, f p.1 p.2 := by
      symm
      exact Finset.sum_image (fun a _ b _ h => injective h)
    _ = _ := by rw [image, Finset.sum_filter, Finset.sum_product]

/-- A symmetric diagonal-zero sum counts each listed pair exactly twice. -/
theorem two_sum_pairs (f : Anchor → Anchor → ℝ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    2 * (∑ e, f (pairs e).1 (pairs e).2) = ∑ i, ∑ j, f i j := by
  rw [sum_pairs]
  have ht (i j : Anchor) : f i j =
      (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · subst j; simp [hdiag]
    · simp [h, not_lt_of_ge h.le, hsym]
  have hsum : (∑ i, ∑ j, f i j) =
      (∑ i, ∑ j, if i < j then f i j else 0) +
      (∑ i, ∑ j, if j < i then f j i else 0) := by
    calc
      _ = ∑ i, ∑ j, ((if i < j then f i j else 0) +
          (if j < i then f j i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact ht i j
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hs := Finset.sum_comm (s := (Finset.univ : Finset Anchor))
    (t := (Finset.univ : Finset Anchor))
    (f := fun i j => if j < i then f j i else 0)
  linarith

theorem gram_symmetric (w : Rod → ℝ) (T : ResponseMatrix) (i j : Anchor) :
    gram w T i j = gram w T j i := by
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem kappa_symmetric (w : Rod → ℝ) (T : ResponseMatrix) (i j : Anchor) :
    kappa w T i j = kappa w T j i := by
  simp only [kappa, gram_symmetric w T i j]

theorem fullResponse_row_sum (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (v : Fin 63) :
    ∑ i, fullResponse T v i = 1 := by
  refine Fin.addCases (m := 15) (n := 48) ?_ ?_ v
  · intro i; simp [fullResponse, DirichletResponse.fullResponse]
  · intro k
    unfold Nonsingular at hu
    unfold Equation at hT
    simpa only [fullResponse, DirichletResponse.fullResponse, Fin.addCases_right] using
      DirichletResponse.response_row_sum (a := 15) (f := 48) indexedEndpoints w T hu hT k

theorem difference_row_sum (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (e : Rod) :
    ∑ i, difference T e i = 0 := by
  simp only [difference, Finset.sum_sub_distrib,
    fullResponse_row_sum w T hu hT, sub_self]

theorem gram_row_sum (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (i : Anchor) :
    ∑ j, gram w T i j = 0 := by
  unfold gram
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, difference_row_sum w T hu hT, mul_zero]
  simp

theorem energy_gram (w : Rod → ℝ) (T : ResponseMatrix) (θ : Anchor → ℝ) :
    weightedEnergy indexedEndpoints w (responsePosition T θ) =
      ∑ i, ∑ j, gram w T i j * Real.cos (θ i - θ j) := by
  let rows : Fin 63 → Anchor → ℝ := fun v i => fullResponse T v i
  change weightedEnergy indexedEndpoints w (HarmonicFourier.realization rows θ) = _
  unfold weightedEnergy
  simp_rw [HarmonicFourier.rod_quadratic]
  unfold HarmonicFourier.quadratic
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [gram, difference, HarmonicFourier.difference, rows, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem energy_eq_pairEnergy (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (θ : Anchor → ℝ) :
    weightedEnergy indexedEndpoints w (responsePosition T θ) = pairEnergy w T θ := by
  let f : Anchor → Anchor → ℝ := fun i j =>
    2*kappa w T i j*(1-Real.cos (θ j-θ i))
  have cos_swap (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by
    rw [show a - b = -(b - a) by ring, Real.cos_neg]
  have hf : ∀ i j, f i j = f j i := by
    intro i j
    dsimp [f]
    rw [kappa_symmetric w T i j, cos_swap (θ j) (θ i)]
  have hd : ∀ i, f i i = 0 := by intro i; simp [f]
  have hp := two_sum_pairs f hf hd
  have ht (i j : Anchor) : f i j =
      2*(gram w T i j*Real.cos (θ i-θ j))-2*gram w T i j := by
    dsimp [f, kappa]
    rw [cos_swap (θ j) (θ i)]
    ring
  have hz : (∑ i, ∑ j, gram w T i j) = 0 := by
    simp [gram_row_sum w T hu hT]
  have he : (∑ i, ∑ j, f i j) =
      2*weightedEnergy indexedEndpoints w (responsePosition T θ) := by
    rw [energy_gram]
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hz]
    ring
  change 2*pairEnergy w T θ = ∑ i, ∑ j, f i j at hp
  rw [he] at hp
  linarith

theorem pairEnergy_matches (b : Fin 105 → FullAngle.PairBounds) (hb : Matches b)
    (w : Rod → ℝ) (T : ResponseMatrix) (θ : Anchor → ℝ) :
    pairEnergy w T θ = AnchoredTaylor.pairEnergy
      (fun e => kappa w T (b e).left (b e).right) (FullAngle.pairAngles b θ) := by
  unfold pairEnergy AnchoredTaylor.pairEnergy FullAngle.pairAngles
  apply Finset.sum_congr rfl
  intro e _
  simp only [(hb e).1, (hb e).2]

theorem response_free (w : Rod → ℝ) (T : ResponseMatrix) (hT : Equation w T)
    (θ : Anchor → ℝ) :
    ∀ v ∉ anchorSet, indexedForce (responsePosition T θ) w v = (0,0) := by
  intro v
  refine Fin.addCases (m := 15) (n := 48) ?_ ?_ v
  · intro i hi
    exact False.elim (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · intro i _
    unfold Equation at hT
    exact DirichletResponse.response_balance (a := 15) (f := 48) indexedEndpoints w T hT θ i

theorem original_free (p : Realization) (w : Rod → ℝ)
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0)) :
    ∀ v ∉ anchorSet, indexedForce (indexedPosition p) w v = (0,0) := by
  intro v
  refine Fin.addCases (m := 15) (n := 48) ?_ ?_ v
  · intro i hi
    exact False.elim (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · intro j _
    refine Fin.addCases (m := 27) (n := 21) ?_ ?_ j
    · intro i
      change indexedForce (indexedPosition p) w (vertexIndex (.inr (.inl i))) = _
      rw [indexedForce_reindex]
      exact hfree (.inl i)
    · intro f
      change indexedForce (indexedPosition p) w (vertexIndex (.inr (.inr f))) = _
      rw [indexedForce_reindex]
      exact hfree (.inr f)

theorem response_anchor_matches (p : Realization) (T : ResponseMatrix)
    (θ : Anchor → ℝ) (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i))) :
    ∀ v ∈ anchorSet, responsePosition T θ v = indexedPosition p v := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  rw [indexedPosition_anchor, ha i]
  exact DirichletResponse.realization_anchor T θ i

/-- Exact Schur lower bound for any nonsymmetric physical realization.
The same witnesses and centers are kept at every incident rod. -/
theorem pairEnergy_le_actual (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (hw : ∀ e, 0 ≤ w e)
    (θ : Anchor → ℝ) (p : Realization)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i))) :
    pairEnergy w T θ ≤ p.energy w := by
  have h := weightedEnergy_le_of_harmonic indexedEndpoints w
    (responsePosition T θ) (indexedPosition p) anchorSet hw
    (response_anchor_matches p T θ ha) (response_free w T hT θ)
  rw [energy_eq_pairEnergy w T hu hT, indexed_energy] at h
  exact h

/-- A balanced physical root has exactly the same boundary energy.
This uses both true harmonic equilibria, not overlapping coordinate boxes. -/
theorem pairEnergy_eq_of_balanced (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (hw : ∀ e, 0 ≤ w e)
    (θ : Anchor → ℝ) (p : Realization)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i)))
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0)) :
    pairEnergy w T θ = p.energy w := by
  apply le_antisymm (pairEnergy_le_actual w T hu hT hw θ p ha)
  have h := weightedEnergy_le_of_harmonic indexedEndpoints w
    (indexedPosition p) (responsePosition T θ) anchorSet hw
    (fun v hv => (response_anchor_matches p T θ ha v hv).symm)
    (original_free p w hfree)
  rw [energy_eq_pairEnergy w T hu hT, indexed_energy] at h
  exact h

/-- The scalar force of one response column, with the same orientation and
weights as the physical rods. -/
def columnForce (w : Rod → ℝ) (T : ResponseMatrix) (j : Anchor) (v : Fin 63) : ℝ :=
  scalarDivergence (fun e => (indexedEndpoints e).1) (fun e => (indexedEndpoints e).2)
    (fun e => w e*difference T e j) v

theorem columnForce_eq_laplacian (w : Rod → ℝ) (T : ResponseMatrix)
    (j : Anchor) (v : Fin 63) :
    columnForce w T j v =
      ∑ u, DirichletResponse.laplacian indexedEndpoints w v u*fullResponse T u j := by
  exact (DirichletResponse.laplacian_action indexedEndpoints w
    (fun u => fullResponse T u j) v).symm

theorem columnForce_free (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (j : Anchor) (i : Fin 48) :
    columnForce w T j (Fin.natAdd 15 i) = 0 := by
  rw [columnForce_eq_laplacian]
  let term : Fin (15 + 48) → ℝ := fun u =>
    DirichletResponse.laplacian indexedEndpoints w (Fin.natAdd 15 i) u * fullResponse T u j
  change (∑ u, term u) = 0
  rw [Fin.sum_univ_add]
  dsimp only [term]
  have hh := congrFun (congrFun hT i) j
  simpa [fullResponse, DirichletResponse.fullResponse,
    DirichletResponse.freeLaplacian, DirichletResponse.boundaryBlock,
    Matrix.mul_apply, Matrix.add_apply, Matrix.zero_apply, mul_ite, add_comm] using hh

/-- Discrete integration by parts identifies the response Gram coefficient
with the true force at the corresponding fixed anchor. -/
theorem gram_eq_columnForce (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (i j : Anchor) :
    gram w T i j = columnForce w T j (Fin.castAdd 48 i) := by
  have h := sum_scalarDivergence_mul
    (fun e => (indexedEndpoints e).1) (fun e => (indexedEndpoints e).2)
    (fun e => w e*difference T e j) (fun v => fullResponse T v i)
  have hr : (∑ e, w e*difference T e j*
      (fullResponse T (indexedEndpoints e).1 i -
       fullResponse T (indexedEndpoints e).2 i)) = gram w T i j := by
    apply Finset.sum_congr rfl
    intro e _
    dsimp [difference]
    ring
  let term : Fin (15 + 48) → ℝ := fun v => columnForce w T j v * fullResponse T v i
  change (∑ v, term v) = _ at h
  rw [hr, Fin.sum_univ_add] at h
  dsimp only [term] at h
  simpa [fullResponse, DirichletResponse.fullResponse,
    columnForce_free w T hT, mul_ite] using h.symm

theorem response_force_anchor (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (θ : Anchor → ℝ) (i : Anchor) :
    indexedForce (responsePosition T θ) w (Fin.castAdd 48 i) =
      (∑ j, gram w T i j*Real.cos (θ j), ∑ j, gram w T i j*Real.sin (θ j)) := by
  have hentry (j : Anchor) :
      (∑ u, DirichletResponse.laplacian indexedEndpoints w (Fin.castAdd 48 i) u *
        fullResponse T u j) = gram w T i j := by
    rw [← columnForce_eq_laplacian, ← gram_eq_columnForce w T hT]
  have hcoord (g : Anchor → ℝ) :
      scalarDivergence (fun e => (indexedEndpoints e).1)
        (fun e => (indexedEndpoints e).2)
        (fun e => w e*((∑ j, fullResponse T (indexedEndpoints e).1 j*g j) -
          ∑ j, fullResponse T (indexedEndpoints e).2 j*g j)) (Fin.castAdd 48 i) =
      ∑ j, gram w T i j*g j := by
    rw [← DirichletResponse.laplacian_action indexedEndpoints w
      (fun u => ∑ j, fullResponse T u j*g j) (Fin.castAdd 48 i)]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ u, DirichletResponse.laplacian indexedEndpoints w
          (Fin.castAdd 48 i) u*fullResponse T u j)*g j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by simp_rw [hentry]
  exact Prod.ext (hcoord (fun j => Real.cos (θ j))) (hcoord (fun j => Real.sin (θ j)))

def angularGradient (w : Rod → ℝ) (T : ResponseMatrix) (θ : Anchor → ℝ)
    (i : Anchor) : ℝ :=
  ∑ e, 2*kappa w T (pairs e).1 (pairs e).2*
    Real.sin (θ (pairs e).2-θ (pairs e).1)*
      ((if (pairs e).2 = i then 1 else 0) - (if (pairs e).1 = i then 1 else 0))

private theorem sin_sub_reverse (a b : ℝ) : Real.sin (a-b) = -Real.sin (b-a) := by
  rw [show a-b = -(b-a) by ring, Real.sin_neg]

/-- The derivative identity is proved algebraically for the whole pair
list.  It is not inferred from a floating optimizer's gradient. -/
theorem angularGradient_eq_gram (w : Rod → ℝ) (T : ResponseMatrix)
    (θ : Anchor → ℝ) (i : Anchor) :
    angularGradient w T θ i = 2*∑ j, gram w T i j*Real.sin (θ j-θ i) := by
  let f : Anchor → Anchor → ℝ := fun a b =>
    2*kappa w T a b*Real.sin (θ b-θ a)*
      ((if b = i then 1 else 0) - (if a = i then 1 else 0))
  have hf : ∀ a b, f a b = f b a := by
    intro a b
    dsimp [f]
    rw [kappa_symmetric w T a b, sin_sub_reverse (θ b) (θ a)]
    ring
  have hd : ∀ a, f a a = 0 := by intro a; simp [f]
  have hpair := two_sum_pairs f hf hd
  change 2*angularGradient w T θ i = ∑ a, ∑ b, f a b at hpair
  let h : Anchor → Anchor → ℝ := fun a b =>
    2*gram w T a b*Real.sin (θ b-θ a)
  have ht (a b : Anchor) : f a b =
      h a b*(if a = i then 1 else 0) - h a b*(if b = i then 1 else 0) := by
    dsimp [f, h, kappa]
    ring
  have hfirst : (∑ a, ∑ b, h a b*(if a = i then 1 else 0)) = ∑ b, h i b := by
    simp [mul_ite]
  have hsecond : (∑ a, ∑ b, h a b*(if b = i then 1 else 0)) = ∑ a, h a i := by
    simp [mul_ite]
  have hreverse (a : Anchor) : h a i = -h i a := by
    dsimp [h]
    rw [gram_symmetric w T a i, sin_sub_reverse (θ i) (θ a)]
    ring
  have hsum : (∑ a, ∑ b, f a b) =
      4*∑ j, gram w T i j*Real.sin (θ j-θ i) := by
    simp_rw [ht, Finset.sum_sub_distrib]
    rw [hfirst, hsecond]
    simp_rw [hreverse, Finset.sum_neg_distrib]
    have he : (∑ b, h i b) = 2*∑ j, gram w T i j*Real.sin (θ j-θ i) := by
      dsimp [h]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    ring
  rw [hsum] at hpair
  linarith

/-- The pair gradient equals twice the tangential physical boundary force. -/
theorem angularGradient_eq_force (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (θ : Anchor → ℝ) (i : Anchor) :
    angularGradient w T θ i =
      2*cross (Real.cos (θ i), Real.sin (θ i))
        (indexedForce (responsePosition T θ) w (Fin.castAdd 48 i)) := by
  rw [angularGradient_eq_gram, response_force_anchor w T hT]
  congr 1
  dsimp [cross]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.sin_sub]
  ring

theorem angularGradient_matches (b : Fin 105 → FullAngle.PairBounds) (hb : Matches b)
    (w : Rod → ℝ) (T : ResponseMatrix) (θ : Anchor → ℝ) (i : Anchor) :
    angularGradient w T θ i = FullAngle.angularGradient b
      (fun e => kappa w T (b e).left (b e).right) (FullAngle.pairAngles b θ) i := by
  unfold angularGradient FullAngle.angularGradient FullAngle.pairAngles
  apply Finset.sum_congr rfl
  intro e _
  simp only [(hb e).1, (hb e).2]

/-- Exact positive-weight uniqueness transfers every harmonic edge vector
back to the root's actual common center/face realization. -/
theorem response_edge_eq_of_balanced (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (hw : ∀ e, 0 < w e)
    (θ : Anchor → ℝ) (p : Realization)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i)))
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0)) (e : Rod) :
    vsub (responsePosition T θ (indexedEndpoints e).1)
      (responsePosition T θ (indexedEndpoints e).2) =
    vsub (p.position (endpoints e).1) (p.position (endpoints e).2) := by
  have h := harmonic_edge_difference_unique indexedEndpoints w
    (responsePosition T θ) (indexedPosition p) anchorSet hw
    (response_anchor_matches p T θ ha) (response_free w T hT θ)
    (original_free p w hfree) e
  simpa [indexedPosition, indexedEndpoints] using h

theorem response_force_eq_of_balanced (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (hw : ∀ e, 0 < w e)
    (θ : Anchor → ℝ) (p : Realization)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i)))
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0)) (v : Vertex) :
    indexedForce (responsePosition T θ) w (vertexIndex v) = force p w v := by
  have he : weightedForce indexedEndpoints w (responsePosition T θ) =
      weightedForce indexedEndpoints w (indexedPosition p) := by
    funext e
    change vsmul (w e) (vsub _ _) = vsmul (w e) (vsub _ _)
    rw [response_edge_eq_of_balanced w T hT hw θ p ha hfree]
    simp [indexedPosition, indexedEndpoints]
  change divergence (fun e => (indexedEndpoints e).1) (fun e => (indexedEndpoints e).2)
    (weightedForce indexedEndpoints w (responsePosition T θ)) (vertexIndex v) = _
  rw [he]
  exact indexedForce_reindex p w v

/-- This is the exact stationarity bridge consumed by the full-angle
Taylor theorem.  All 48 free balances and all 15 actual tangential forces
are required at the same physical realization. -/
theorem angularGradient_zero_of_balanced (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (hw : ∀ e, 0 < w e)
    (θ : Anchor → ℝ) (p : Realization)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i)))
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0))
    (htangent : ∀ i, cross (p.anchors i) (force p w (.inl i)) = 0) (i : Anchor) :
    angularGradient w T θ i = 0 := by
  rw [angularGradient_eq_force w T hT]
  have hf := response_force_eq_of_balanced w T hT hw θ p ha hfree (.inl i)
  change indexedForce (responsePosition T θ) w (Fin.castAdd 48 i) = _ at hf
  rw [hf, ← ha i, htangent i, mul_zero]

/-- Both exact root identities, already in the interface of FullAngle.
Only the finite endpoint table agreement remains to be checked for b. -/
theorem root_pair_data (b : Fin 105 → FullAngle.PairBounds) (hb : Matches b)
    (w : Rod → ℝ) (T : ResponseMatrix) (hu : Nonsingular w) (hT : Equation w T)
    (hw : ∀ e, 0 < w e) (θ : Anchor → ℝ) (p : Realization) (r : ℝ)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i)))
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0))
    (htangent : ∀ i, cross (p.anchors i) (force p w (.inl i)) = 0)
    (henergy : p.energy w = r^2) :
    AnchoredTaylor.pairEnergy (fun e => kappa w T (b e).left (b e).right)
        (FullAngle.pairAngles b θ) = r^2 ∧
      ∀ i, FullAngle.angularGradient b (fun e => kappa w T (b e).left (b e).right)
        (FullAngle.pairAngles b θ) i = 0 := by
  constructor
  · rw [← pairEnergy_matches b hb]
    exact (pairEnergy_eq_of_balanced w T hu hT (fun e => (hw e).le) θ p ha hfree).trans henergy
  · intro i
    rw [← angularGradient_matches b hb]
    exact angularGradient_zero_of_balanced w T hT hw θ p ha hfree htangent i



end
end DiskCovering.N27.Candidate.Response
