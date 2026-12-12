module

public import DiskCovering.N27.Lower.Residual.PhaseLeaf
public import DiskCovering.N27.Lower.Classification.NativeKernelBridge

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.PhaseLeaf
open Geometry.Basic (dot)
open scoped BigOperators
open Exact.Interval

structure Correction (n q : ℕ) where
  vector : Fin q → QVec n
  beta : QVec q
  lo : QVec q
  hi : QVec q

namespace Correction

def middle {n q : ℕ} (c : Correction n q) (j : Fin q) : ℚ := (c.lo j+c.hi j)/2

def pointValue {n q : ℕ} (c : Correction n q) (p : QVec n) : ℚ :=
  ∑ j, c.beta j/2*(dotQ (c.vector j) p-c.middle j)^2

def shift {n q : ℕ} (c : Correction n q) (p : QVec n) (i : Fin n) : ℚ :=
  ∑ j, c.beta j*(dotQ (c.vector j) p-c.middle j)*c.vector j i

def penalty {n q : ℕ} (c : Correction n q) : ℚ :=
  ∑ j, c.beta j*(c.hi j-c.lo j)^2/8

noncomputable def value {n q : ℕ} (c : Correction n q) (x : RVec n) : ℝ :=
  ∑ j, (c.beta j : ℝ)/2*(dotR (c.vector j) x-(c.middle j : ℝ))^2

def matrix {n q : ℕ} (c : Correction n q) (i j : Fin n) : ℚ :=
  ∑ k, c.beta k*c.vector k i*c.vector k j

theorem pointValue_cast {n q : ℕ} (c : Correction n q) (p : QVec n) :
    (c.pointValue p : ℝ) = c.value (fun i => (p i : ℝ)) := by
  simp only [pointValue, value, dotR_cast, Rat.cast_sum, Rat.cast_div,
    Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat]

theorem value_le_penalty {n q : ℕ} (c : Correction n q) (x : RVec n)
    (hb : ∀ j, 0 ≤ c.beta j)
    (hx : ∀ j, (c.lo j : ℝ) ≤ dotR (c.vector j) x ∧
      dotR (c.vector j) x ≤ (c.hi j : ℝ)) : c.value x ≤ (c.penalty : ℝ) := by
  have hterm (j : Fin q) :
      (c.beta j : ℝ)/2*(dotR (c.vector j) x-(c.middle j : ℝ))^2 ≤
      (c.beta j : ℝ)*((c.hi j : ℝ)-(c.lo j : ℝ))^2/8 := by
    have h := projection_penalty (hx j).1 (hx j).2 (show (0 : ℝ) ≤ c.beta j by exact_mod_cast hb j)
    simpa only [middle, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] using h
  simpa only [value, penalty, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_ofNat] using
    Finset.sum_le_sum (fun j _ => hterm j)

/-- Exact square expansion; the projection center is the midpoint of the
CURRENT leaf box, so every leaf pays its own full half-width cost. -/
theorem expansion {n q : ℕ} (c : Correction n q) (p : QVec n) (x : RVec n) :
    c.value x = (c.pointValue p : ℝ) +
      Exact.Interval.AffineBound.dot (fun i => (c.shift p i : ℝ)) (fun i => x i-(p i : ℝ)) +
      (1/2 : ℝ)*∑ j, (c.beta j : ℝ)*
        (dotR (c.vector j) (fun i => x i-(p i : ℝ)))^2 := by
  let δ : RVec n := fun i => x i-(p i : ℝ)
  have hlin : Exact.Interval.AffineBound.dot (fun i => (c.shift p i : ℝ)) δ =
      ∑ j, (c.beta j : ℝ)*((dotQ (c.vector j) p : ℝ)-(c.middle j : ℝ))*
        dotR (c.vector j) δ := by
    simp only [Exact.Interval.AffineBound.dot, shift, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_sub, Finset.sum_mul, dotR, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hlin]
  simp only [value, pointValue, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hδ : dotR (c.vector j) δ = dotR (c.vector j) x-(dotQ (c.vector j) p : ℝ) := by
    simp only [δ, dotR_sub, dotR_cast]
  rw [hδ]
  ring

end Correction

namespace CosineData

def hessianMatrix {n e : ℕ} (d : CosineData n e) (i j : Fin n) : ℚ :=
  ∑ k, d.hessianWeight k*d.frequency k i*d.frequency k j

def correctedMatrix {n e q : ℕ} (d : CosineData n e) (c : Correction n q)
    (i j : Fin n) : ℚ := d.hessianMatrix i j+c.matrix i j

noncomputable def correctedGradient {n e q : ℕ} (d : CosineData n e)
    (c : Correction n q) (i : Fin n) : ℝ := d.gradient i+(c.shift d.point i : ℝ)

def correctedGradientBounds {n e q : ℕ} (d : CosineData n e) (c : Correction n q)
    (i : Fin n) : Bounds := addBounds (d.gradientBounds i) (pointBounds (c.shift d.point i))

theorem correctedGradientBounds_sound {n e q : ℕ} (d : CosineData n e)
    (c : Correction n q) (h : d.check = true) (i : Fin n) :
    Contains (d.correctedGradientBounds c i) (d.correctedGradient c i) :=
  addBounds_contains (d.gradientBounds_sound h i) (pointBounds_contains _)

theorem corrected_quad_nonneg {n e q r : ℕ} (d : CosineData n e)
    (c : Correction n q) (factor : Energy.Graph.GramDomination.Certificate n r)
    (h : Energy.Graph.GramDomination.check (d.correctedMatrix c) factor = true) (y : RVec n) :
    0 ≤ (∑ j, (d.hessianWeight j : ℝ)*(dotR (d.frequency j) y)^2) +
      ∑ j, (c.beta j : ℝ)*(dotR (c.vector j) y)^2 := by
  have hM := Energy.Graph.GramDomination.check_sound (d.correctedMatrix c) factor h y
  have hH : Energy.Graph.GramDomination.quad (fun i j => (d.hessianMatrix i j : ℝ)) y =
      ∑ j, (d.hessianWeight j : ℝ)*(dotR (d.frequency j) y)^2 := by
    apply Energy.Graph.GramDomination.quad_gram_identity
    intro i j
    simp only [hessianMatrix, Rat.cast_sum, Rat.cast_mul]
  have hC : Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y =
      ∑ j, (c.beta j : ℝ)*(dotR (c.vector j) y)^2 := by
    apply Energy.Graph.GramDomination.quad_gram_identity
    intro i j
    simp only [DiskCovering.N27.Lower.Residual.PhaseLeaf.Correction.matrix, Rat.cast_sum, Rat.cast_mul]
  have hsplit : Energy.Graph.GramDomination.quad (fun i j => (d.correctedMatrix c i j : ℝ)) y =
      Energy.Graph.GramDomination.quad (fun i j => (d.hessianMatrix i j : ℝ)) y +
      Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y := by
    simp only [correctedMatrix, Rat.cast_add, Energy.Graph.GramDomination.quad,
      add_mul, Finset.sum_add_distrib]
  rwa [hsplit, hH, hC] at hM

/-- Genuine convexified tangent support, derived from the true cosine
curvature and a checked factorization. Singular rotation kernels are
allowed: the Gram certificate may have fewer rows than columns. -/
theorem corrected_tangent {n e q r : ℕ} (d : CosineData n e)
    (c : Correction n q) (factor : Energy.Graph.GramDomination.Certificate n r)
    (hd : d.check = true) (hf : Energy.Graph.GramDomination.check (d.correctedMatrix c) factor = true)
    (x : RVec n) (hx : d.Domain x) :
    d.energy (fun i => (d.point i : ℝ))+(c.pointValue d.point : ℝ) +
      Exact.Interval.AffineBound.dot (d.correctedGradient c) (fun i => x i-(d.point i : ℝ)) ≤
      d.energy x+c.value x := by
  have ht := d.quadratic_tangent hd x hx
  have hq := d.corrected_quad_nonneg c factor hf (fun i => x i-(d.point i : ℝ))
  have he := c.expansion d.point x
  have hg : Exact.Interval.AffineBound.dot (d.correctedGradient c) (fun i => x i-(d.point i : ℝ)) =
      Exact.Interval.AffineBound.dot d.gradient (fun i => x i-(d.point i : ℝ)) +
      Exact.Interval.AffineBound.dot (fun i => (c.shift d.point i : ℝ)) (fun i => x i-(d.point i : ℝ)) := by
    simp only [correctedGradient, Exact.Interval.AffineBound.dot, add_mul, Finset.sum_add_distrib]
  rw [hg]
  linarith

end CosineData

structure Leaf (n e q r m : ℕ) where
  cosine : CosineData n e
  correction : Correction n q
  gram : Energy.Graph.GramDomination.Certificate n r
  system : Exact.Interval.AffineBound.System n m
  lowerProjection : Fin q → Exact.Interval.AffineBound.Certificate n m
  upperProjection : Fin q → Exact.Interval.AffineBound.Certificate n m
  tangentDual : Exact.Interval.AffineBound.Certificate n m

namespace Leaf

def gradientPointBounds {n e q r m : ℕ} (c : Leaf n e q r m) : Bounds :=
  sumBounds fun i => scaleBounds (c.cosine.correctedGradientBounds c.correction i) (c.cosine.point i)

def lowerValue {n e q r m : ℕ} (c : Leaf n e q r m) : ℚ :=
  c.cosine.energyAtBounds.lo+c.correction.pointValue c.cosine.point-
    c.gradientPointBounds.hi+Exact.Interval.AffineBound.value c.system c.tangentDual-c.correction.penalty

def check {n e q r m : ℕ} (c : Leaf n e q r m) (target : ℚ) : Bool :=
  c.cosine.check && Energy.Graph.GramDomination.check (c.cosine.correctedMatrix c.correction) c.gram &&
  decide (∀ j, 0 ≤ c.correction.beta j ∧ c.correction.lo j ≤ c.correction.hi j ∧
    Exact.Interval.AffineBound.check c.system (fun i => pointBounds (c.correction.vector j i))
      (c.lowerProjection j) = true ∧
    Exact.Interval.AffineBound.check c.system (fun i => pointBounds (-c.correction.vector j i))
      (c.upperProjection j) = true ∧
    c.correction.lo j ≤ Exact.Interval.AffineBound.value c.system (c.lowerProjection j) ∧
    -c.correction.hi j ≤ Exact.Interval.AffineBound.value c.system (c.upperProjection j)) &&
  Exact.Interval.AffineBound.check c.system (c.cosine.correctedGradientBounds c.correction) c.tangentDual &&
  decide (target < c.lowerValue)

/-- Every point in the closed continuous leaf domain has energy strictly
above the checked rational target. The proof includes all finite dual
prices, all coordinate residuals, and the complete projection penalty. -/
theorem check_sound {n e q r m : ℕ} (c : Leaf n e q r m) (target : ℚ)
    (h : c.check target = true) (x : RVec n)
    (hphase : c.cosine.Domain x) (hx : c.system.Holds x) :
    (target : ℝ) < c.cosine.energy x := by
  have hc : c.cosine.check = true ∧
      Energy.Graph.GramDomination.check (c.cosine.correctedMatrix c.correction) c.gram = true ∧
      (∀ j, 0 ≤ c.correction.beta j ∧ c.correction.lo j ≤ c.correction.hi j ∧
        Exact.Interval.AffineBound.check c.system (fun i => pointBounds (c.correction.vector j i))
          (c.lowerProjection j) = true ∧
        Exact.Interval.AffineBound.check c.system (fun i => pointBounds (-c.correction.vector j i))
          (c.upperProjection j) = true ∧
        c.correction.lo j ≤ Exact.Interval.AffineBound.value c.system (c.lowerProjection j) ∧
        -c.correction.hi j ≤ Exact.Interval.AffineBound.value c.system (c.upperProjection j)) ∧
      Exact.Interval.AffineBound.check c.system (c.cosine.correctedGradientBounds c.correction) c.tangentDual = true ∧
      target < c.lowerValue := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  have he0 := (c.cosine.energyAtBounds_sound hc.1).1
  have ht := c.cosine.corrected_tangent c.correction c.gram hc.1 hc.2.1 x hphase
  have hproj (j : Fin q) : (c.correction.lo j : ℝ) ≤ dotR (c.correction.vector j) x ∧
      dotR (c.correction.vector j) x ≤ (c.correction.hi j : ℝ) := by
    have hj := hc.2.2.1 j
    exact Exact.Interval.AffineBound.projection_bounds c.system (c.correction.vector j)
      (c.lowerProjection j) (c.upperProjection j) (c.correction.lo j) (c.correction.hi j)
      hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2 hx
  have hpen := c.correction.value_le_penalty x (fun j => (hc.2.2.1 j).1) hproj
  have hdual := Exact.Interval.AffineBound.check_sound c.system (c.cosine.correctedGradientBounds c.correction)
    c.tangentDual hc.2.2.2.1 (c.cosine.correctedGradient c.correction) x
    (c.cosine.correctedGradientBounds_sound c.correction hc.1) hx
  have hgp : Contains c.gradientPointBounds
      (Exact.Interval.AffineBound.dot (c.cosine.correctedGradient c.correction)
        (fun i => (c.cosine.point i : ℝ))) := by
    apply sumBounds_sound
    intro i
    exact scaleBounds_contains
      (c.cosine.correctedGradientBounds_sound c.correction hc.1 i) (c.cosine.point i)
  have hdot : Exact.Interval.AffineBound.dot (c.cosine.correctedGradient c.correction)
      (fun i => x i-(c.cosine.point i : ℝ)) =
      Exact.Interval.AffineBound.dot (c.cosine.correctedGradient c.correction) x -
      Exact.Interval.AffineBound.dot (c.cosine.correctedGradient c.correction)
        (fun i => (c.cosine.point i : ℝ)) := by
    simp only [Exact.Interval.AffineBound.dot, mul_sub, Finset.sum_sub_distrib]
  rw [hdot] at ht
  have hv : (target : ℝ) < c.lowerValue := by exact_mod_cast hc.2.2.2.2
  have hval : (c.lowerValue : ℝ) =
      (c.cosine.energyAtBounds.lo : ℝ)+(c.correction.pointValue c.cosine.point : ℝ)-
        (c.gradientPointBounds.hi : ℝ)+(Exact.Interval.AffineBound.value c.system c.tangentDual : ℝ)-
        (c.correction.penalty : ℝ) := by simp only [lowerValue, Rat.cast_sub, Rat.cast_add]
  rw [hval] at hv
  linarith [hgp.2]

@[no_expose, noinline] def checkFast {n e q r m : ℕ} (c : Leaf n e q r m) (target : ℚ) : Bool :=
  let sysA := Classification.NativeKernelBridge.flatMat c.system.A
  let sysBox := Array.ofFn (fun i => Classification.NativeKernelBridge.toRB (c.system.box i))
  let sysRhs := Array.ofFn c.system.rhs
  let corrMat := DiskCovering.N27.Lower.NativeKernel.correctedMatrixCore n e q
    (Array.ofFn c.cosine.hessianWeight)
    (Classification.NativeKernelBridge.flatMat c.cosine.frequency)
    (Array.ofFn c.correction.beta)
    (Classification.NativeKernelBridge.flatMat c.correction.vector)
  let corrGrad := Array.ofFn (fun i => c.cosine.correctedGradientBounds c.correction i)
  let gradPtHi := (sumBounds fun i => scaleBounds (corrGrad[i.val]'(by rw [Array.size_ofFn]; exact i.isLt)) (c.cosine.point i)).hi
  c.cosine.check &&
  DiskCovering.N27.Lower.NativeKernel.gramCheckCore n r corrMat
    (Classification.NativeKernelBridge.flatMat c.gram.factor)
    (Array.ofFn c.gram.pivot) &&
  decide (∀ j, 0 ≤ c.correction.beta j ∧ c.correction.lo j ≤ c.correction.hi j ∧
    DiskCovering.N27.Lower.NativeKernel.affineBoundCheckCore n m sysA sysBox
      (Array.ofFn (fun i => Classification.NativeKernelBridge.toRB (pointBounds (c.correction.vector j i))))
      (Array.ofFn (c.lowerProjection j).price) (Array.ofFn (c.lowerProjection j).payment) = true ∧
    DiskCovering.N27.Lower.NativeKernel.affineBoundCheckCore n m sysA sysBox
      (Array.ofFn (fun i => Classification.NativeKernelBridge.toRB (pointBounds (-c.correction.vector j i))))
      (Array.ofFn (c.upperProjection j).price) (Array.ofFn (c.upperProjection j).payment) = true ∧
    c.correction.lo j ≤ DiskCovering.N27.Lower.NativeKernel.affineBoundValueCore n m sysRhs
      (Array.ofFn (c.lowerProjection j).price) (Array.ofFn (c.lowerProjection j).payment) ∧
    -c.correction.hi j ≤ DiskCovering.N27.Lower.NativeKernel.affineBoundValueCore n m sysRhs
      (Array.ofFn (c.upperProjection j).price) (Array.ofFn (c.upperProjection j).payment)) &&
  DiskCovering.N27.Lower.NativeKernel.affineBoundCheckCore n m sysA sysBox
    (Array.ofFn (fun i => Classification.NativeKernelBridge.toRB (corrGrad[i.val]'(by rw [Array.size_ofFn]; exact i.isLt))))
    (Array.ofFn c.tangentDual.price) (Array.ofFn c.tangentDual.payment) &&
  decide (target < c.cosine.energyAtBounds.lo + c.correction.pointValue c.cosine.point -
    gradPtHi +
    DiskCovering.N27.Lower.NativeKernel.affineBoundValueCore n m sysRhs
      (Array.ofFn c.tangentDual.price) (Array.ofFn c.tangentDual.payment) -
    c.correction.penalty)

theorem checkFast_eq {n e q r m : ℕ} (c : Leaf n e q r m) (target : ℚ) :
    c.checkFast target = c.check target := by
  unfold checkFast check lowerValue gradientPointBounds
  dsimp only
  simp only [Array.getElem_ofFn]
  have hmat : DiskCovering.N27.Lower.NativeKernel.correctedMatrixCore n e q
      (Array.ofFn c.cosine.hessianWeight)
      (Classification.NativeKernelBridge.flatMat c.cosine.frequency)
      (Array.ofFn c.correction.beta)
      (Classification.NativeKernelBridge.flatMat c.correction.vector) =
      Classification.NativeKernelBridge.flatMat (c.cosine.correctedMatrix c.correction) :=
    Classification.NativeKernelBridge.correctedMatrixCore_eq_flatMat
      c.cosine.hessianWeight c.cosine.frequency c.correction.beta c.correction.vector
  rw [hmat]
  simp only [Classification.NativeKernelBridge.gramCheckCore_eq,
    Classification.NativeKernelBridge.affineBoundCheckCore_eq,
    Classification.NativeKernelBridge.affineBoundValueCore_eq]

@[csimp] theorem check_csimp : @check = @checkFast := by
  funext n e q r m c target
  exact (checkFast_eq c target).symm

end Leaf

end DiskCovering.N27.Lower.Residual.PhaseLeaf
