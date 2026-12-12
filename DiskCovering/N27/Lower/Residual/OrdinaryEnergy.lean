module

public import DiskCovering.N27.Lower.Residual.ScalarRemainder
public import DiskCovering.Exact.Interval.AffineBound
public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.N27.Lower.Residual.PhaseLeaf
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

/-! Full-domain ordinary energy certificates. The affine Taylor term is paid
in full. The second branch checks an entire homogeneous copositive matrix,
represented as a nonnegative-pivot Gram matrix plus an entrywise remainder.
No stationarity, symmetry, local neighborhood, or numerical zero is assumed. -/
namespace DiskCovering.N27.Lower.Residual.OrdinaryEnergy
open scoped BigOperators
open Exact.Interval

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev RVec (n : ℕ) := Fin n → ℝ

def dotQ {n : ℕ} (a b : Vec n) : ℚ := ∑ i, a i*b i
noncomputable def dot {n : ℕ} (a : Vec n) (x : RVec n) : ℝ :=
  ∑ i, (a i : ℝ)*x i

structure Model (n e rows : ℕ) where
  system : Exact.Interval.AffineBound.System n rows
  frequency : Fin e → Vec n
  constant : Vec e
  reference : Vec e
  weight : Vec e
  weightBounds : Fin e → Bounds
  cosine : Fin e → Bounds
  sine : Fin e → Bounds
  shift : Fin e → Bounds
  coefficient : Vec e
  lower : Fin e → Exact.Interval.AffineBound.Certificate n rows
  upper : Fin e → Exact.Interval.AffineBound.Certificate n rows
  scalar : Fin e → Option DiskCovering.N27.Lower.Residual.ScalarRemainder.Certificate := fun _ => none

namespace Model
open Geometry.Basic (dot)

def offset {n e rows : ℕ} (d : Model n e rows) (j : Fin e) : ℚ :=
  d.constant j-d.reference j

def elementaryMinorant {n e rows : ℕ} (d : Model n e rows) (j : Fin e) : ℚ :=
  (d.cosine j).lo-max (d.cosine j).hi 0*(absUpper (d.shift j))^2/12+
    min (-(d.sine j).hi*(d.shift j).hi/3) (-(d.sine j).lo*(d.shift j).lo/3)

def minorant {n e rows : ℕ} (d : Model n e rows) (j : Fin e) : ℚ :=
  match d.scalar j with
  | none => d.elementaryMinorant j
  | some c => c.coefficient

def remainderCheck {n e rows : ℕ} (d : Model n e rows) (j : Fin e) : Bool :=
  match d.scalar j with
  | none => true
  | some c => c.tree.check (d.reference j) c.coefficient (d.cosine j) (d.sine j)
      (d.shift j).lo (d.shift j).hi

def check {n e rows : ℕ} (d : Model n e rows) : Bool := decide (∀ j,
  0 ≤ d.weight j ∧ (d.weightBounds j).lo ≤ d.weight j ∧ d.weight j ≤ (d.weightBounds j).hi ∧
  Exact.Interval.RationalTrig.checkCosRadian (d.reference j) (d.cosine j).lo (d.cosine j).hi = true ∧
  Exact.Interval.RationalTrig.checkSinRadian (d.reference j) (d.sine j).lo (d.sine j).hi = true ∧
  (d.shift j).lo ≤ 0 ∧ 0 ≤ (d.shift j).hi ∧
  Exact.Interval.AffineBound.check d.system (fun i => pointBounds (d.frequency j i)) (d.lower j) = true ∧
  Exact.Interval.AffineBound.check d.system (fun i => pointBounds (-d.frequency j i)) (d.upper j) = true ∧
  (d.shift j).lo ≤ d.offset j+Exact.Interval.AffineBound.value d.system (d.lower j) ∧
  -(d.shift j).hi ≤ -d.offset j+Exact.Interval.AffineBound.value d.system (d.upper j) ∧
  d.coefficient j ≤ (scaleBounds (d.weightBounds j) (d.minorant j)).lo ∧ d.remainderCheck j = true)

noncomputable def phase {n e rows : ℕ} (d : Model n e rows) (j : Fin e) (x : RVec n) : ℝ :=
  (d.constant j : ℝ)+dot (d.frequency j) x

noncomputable def displacement {n e rows : ℕ} (d : Model n e rows) (j : Fin e) (x : RVec n) : ℝ :=
  (d.offset j : ℝ)+dot (d.frequency j) x

noncomputable def energy {n e rows : ℕ} (d : Model n e rows) (x : RVec n) : ℝ :=
  ∑ j, 2*(d.weight j : ℝ)*(1-Real.cos (d.phase j x))

def slopeBounds {n e rows : ℕ} (d : Model n e rows) (j : Fin e) : Bounds :=
  scaleBounds (mulBounds (d.weightBounds j) (d.sine j)) 2

def pairBaseBounds {n e rows : ℕ} (d : Model n e rows) (j : Fin e) : Bounds :=
  addBounds (scaleBounds (mulBounds (d.weightBounds j)
    (subBounds (pointBounds 1) (d.cosine j))) 2)
    (scaleBounds (d.slopeBounds j) (d.offset j))

def baseBounds {n e rows : ℕ} (d : Model n e rows) : Bounds :=
  DiskCovering.N27.Lower.Residual.PhaseLeaf.sumBounds d.pairBaseBounds

def linearBounds {n e rows : ℕ} (d : Model n e rows) (i : Fin n) : Bounds :=
  DiskCovering.N27.Lower.Residual.PhaseLeaf.sumBounds fun j => scaleBounds (d.slopeBounds j) (d.frequency j i)

def negativePayment {n e rows : ℕ} (d : Model n e rows) : ℚ :=
  ∑ j, min (d.coefficient j) 0*(absUpper (d.shift j))^2

noncomputable def slope {n e rows : ℕ} (d : Model n e rows) (j : Fin e) : ℝ :=
  2*(d.weight j : ℝ)*Real.sin (d.reference j)

noncomputable def base {n e rows : ℕ} (d : Model n e rows) : ℝ :=
  ∑ j, (2*(d.weight j : ℝ)*(1-Real.cos (d.reference j))+d.slope j*(d.offset j : ℝ))

noncomputable def linear {n e rows : ℕ} (d : Model n e rows) (i : Fin n) : ℝ :=
  ∑ j, d.slope j*(d.frequency j i : ℝ)

theorem checked {n e rows : ℕ} (d : Model n e rows) (h : d.check = true) (j : Fin e) :
  0 ≤ d.weight j ∧ (d.weightBounds j).lo ≤ d.weight j ∧ d.weight j ≤ (d.weightBounds j).hi ∧
  Exact.Interval.RationalTrig.checkCosRadian (d.reference j) (d.cosine j).lo (d.cosine j).hi = true ∧
  Exact.Interval.RationalTrig.checkSinRadian (d.reference j) (d.sine j).lo (d.sine j).hi = true ∧
  (d.shift j).lo ≤ 0 ∧ 0 ≤ (d.shift j).hi ∧
  Exact.Interval.AffineBound.check d.system (fun i => pointBounds (d.frequency j i)) (d.lower j) = true ∧
  Exact.Interval.AffineBound.check d.system (fun i => pointBounds (-d.frequency j i)) (d.upper j) = true ∧
  (d.shift j).lo ≤ d.offset j+Exact.Interval.AffineBound.value d.system (d.lower j) ∧
  -(d.shift j).hi ≤ -d.offset j+Exact.Interval.AffineBound.value d.system (d.upper j) ∧
  d.coefficient j ≤ (scaleBounds (d.weightBounds j) (d.minorant j)).lo ∧ d.remainderCheck j = true := by
  simp only [check, decide_eq_true_eq] at h
  exact h j

theorem weight_enclosed {n e rows : ℕ} (d : Model n e rows) (h : d.check = true) (j : Fin e) :
    Contains (d.weightBounds j) (d.weight j : ℝ) := by
  have hc := d.checked h j
  exact ⟨by exact_mod_cast hc.2.1, by exact_mod_cast hc.2.2.1⟩

theorem cosine_enclosed {n e rows : ℕ} (d : Model n e rows) (h : d.check = true) (j : Fin e) :
    Contains (d.cosine j) (Real.cos (d.reference j)) :=
  Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ (d.checked h j).2.2.2.1

theorem sine_enclosed {n e rows : ℕ} (d : Model n e rows) (h : d.check = true) (j : Fin e) :
    Contains (d.sine j) (Real.sin (d.reference j)) :=
  Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ (d.checked h j).2.2.2.2.1

theorem shift_enclosed {n e rows : ℕ} (d : Model n e rows) (h : d.check = true)
    (x : RVec n) (hx : d.system.Holds x) (j : Fin e) :
    Contains (d.shift j) (d.displacement j x) := by
  rcases d.checked h j with ⟨_,_,_,_,_,_,_,hl,hu,hlo,hhi,_,_⟩
  have a := Exact.Interval.AffineBound.check_sound d.system _ (d.lower j) hl
    (fun i => (d.frequency j i : ℝ)) x (fun i => pointBounds_contains _) hx
  have b := Exact.Interval.AffineBound.check_sound d.system _ (d.upper j) hu
    (fun i => ((-d.frequency j i : ℚ) : ℝ)) x (fun i => pointBounds_contains _) hx
  have hneg : Exact.Interval.AffineBound.dot (fun i => ((-d.frequency j i : ℚ) : ℝ)) x =
      -dot (d.frequency j) x := by
    simp only [Exact.Interval.AffineBound.dot, dot, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  rw [hneg] at b
  have hloR : ((d.shift j).lo : ℝ) ≤ (d.offset j : ℝ)+Exact.Interval.AffineBound.value d.system (d.lower j) := by exact_mod_cast hlo
  have hhiR : -((d.shift j).hi : ℝ) ≤ -(d.offset j : ℝ)+Exact.Interval.AffineBound.value d.system (d.upper j) := by exact_mod_cast hhi
  change (d.shift j).lo ≤ (d.offset j : ℝ)+dot (d.frequency j) x ∧
    (d.offset j : ℝ)+dot (d.frequency j) x ≤ (d.shift j).hi
  change (Exact.Interval.AffineBound.value d.system (d.lower j) : ℝ) ≤ dot (d.frequency j) x at a
  constructor <;> linarith

theorem pair_lower {n e rows : ℕ} (d : Model n e rows) (h : d.check = true)
    (x : RVec n) (hx : d.system.Holds x) (j : Fin e) :
    2*(d.weight j : ℝ)*(1-Real.cos (d.reference j))+
      d.slope j*d.displacement j x+(d.coefficient j : ℝ)*(d.displacement j x)^2 ≤
      2*(d.weight j : ℝ)*(1-Real.cos (d.phase j x)) := by
  rcases d.checked h j with ⟨hk,_,_,_,_,hl0,hh0,_,_,_,_,hq,hscalar⟩
  have hc := d.cosine_enclosed h j
  have hs := d.sine_enclosed h j
  have ht := d.shift_enclosed h x hx j
  have hT := absUpper_sound ht
  have hl0R : ((d.shift j).lo : ℝ) ≤ 0 := by exact_mod_cast hl0
  have hh0R : (0 : ℝ) ≤ (d.shift j).hi := by exact_mod_cast hh0
  have hm : (d.minorant j : ℝ)*(d.displacement j x)^2 ≤
      Energy.Analytic.AnchoredTaylor.remainder (d.reference j) (d.displacement j x) := by
    cases hcase : d.scalar j with
    | none =>
      have hbound : d.minorant j ≤ DiskCovering.N27.Lower.Residual.ScalarRemainder.elementary (d.cosine j) (d.sine j)
          (d.shift j).lo (d.shift j).hi := by
        simp only [minorant, hcase, elementaryMinorant, DiskCovering.N27.Lower.Residual.ScalarRemainder.elementary, absUpper, le_refl]
      exact DiskCovering.N27.Lower.Residual.ScalarRemainder.elementary_sound (d.cosine j) (d.sine j)
        (d.shift j).lo (d.shift j).hi (d.minorant j) (d.reference j) hc hs hl0 hh0
        hbound (d.displacement j x) ht
    | some cert =>
      have hcheck : cert.tree.check (d.reference j) cert.coefficient
          (d.cosine j) (d.sine j) (d.shift j).lo (d.shift j).hi = true := by
        simpa only [remainderCheck, hcase] using hscalar
      have hh := cert.tree.sound (d.reference j) cert.coefficient (d.cosine j) (d.sine j)
        hc hs (d.shift j).lo (d.shift j).hi hcheck (d.displacement j x) ht
      simpa only [minorant, hcase] using hh
  have hkm := (scaleBounds_contains (d.weight_enclosed h j) (d.minorant j)).1
  have hqR : (d.coefficient j : ℝ) ≤ (scaleBounds (d.weightBounds j) (d.minorant j)).lo := by exact_mod_cast hq
  have hcoeff := mul_le_mul_of_nonneg_right (hqR.trans hkm) (sq_nonneg (d.displacement j x))
  have hw := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ d.weight j by exact_mod_cast hk)
  have harg : (d.reference j : ℝ)+d.displacement j x=d.phase j x := by
    simp only [displacement, phase, offset, Rat.cast_sub]
    ring
  unfold Energy.Analytic.AnchoredTaylor.remainder at hw
  rw [harg] at hw
  dsimp [slope]
  nlinarith

theorem slope_enclosed {n e rows : ℕ} (d : Model n e rows) (h : d.check = true) (j : Fin e) :
    Contains (d.slopeBounds j) (d.slope j) := by
  have hh := scaleBounds_contains (mulBounds_contains (d.weight_enclosed h j) (d.sine_enclosed h j)) 2
  convert hh using 1 <;> simp [slopeBounds, slope] ; ring

theorem base_enclosed {n e rows : ℕ} (d : Model n e rows) (h : d.check = true) :
    Contains d.baseBounds d.base := by
  unfold baseBounds base
  apply DiskCovering.N27.Lower.Residual.PhaseLeaf.sumBounds_sound
  intro j
  have hh := addBounds_contains
    (scaleBounds_contains (mulBounds_contains (d.weight_enclosed h j)
      (subBounds_contains (pointBounds_contains 1) (d.cosine_enclosed h j))) 2)
    (scaleBounds_contains (d.slope_enclosed h j) (d.offset j))
  convert hh using 1 <;> simp [pairBaseBounds] ; ring

theorem linear_enclosed {n e rows : ℕ} (d : Model n e rows) (h : d.check = true) (i : Fin n) :
    Contains (d.linearBounds i) (d.linear i) :=
  DiskCovering.N27.Lower.Residual.PhaseLeaf.sumBounds_sound _ _ (fun j => scaleBounds_contains (d.slope_enclosed h j) (d.frequency j i))

theorem summed_lower {n e rows : ℕ} (d : Model n e rows) (h : d.check = true)
    (x : RVec n) (hx : d.system.Holds x) :
    d.base+Exact.Interval.AffineBound.dot d.linear x+
      (∑ j, (d.coefficient j : ℝ)*(d.displacement j x)^2) ≤ d.energy x := by
  have hp := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin e))) => d.pair_lower h x hx j)
  have hlin : Exact.Interval.AffineBound.dot d.linear x = ∑ j, d.slope j*dot (d.frequency j) x := by
    simp only [Exact.Interval.AffineBound.dot, linear, dot, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hlin]
  have he : d.base+(∑ j, d.slope j*dot (d.frequency j) x)+
      (∑ j, (d.coefficient j : ℝ)*(d.displacement j x)^2) =
      ∑ j, (2*(d.weight j : ℝ)*(1-Real.cos (d.reference j))+
        d.slope j*d.displacement j x+(d.coefficient j : ℝ)*(d.displacement j x)^2) := by
    simp only [base, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [displacement]
    ring
  rw [he]
  exact hp

theorem negativePayment_le {n e rows : ℕ} (d : Model n e rows) (h : d.check = true)
    (x : RVec n) (hx : d.system.Holds x) :
    (d.negativePayment : ℝ) ≤ ∑ j, (d.coefficient j : ℝ)*(d.displacement j x)^2 := by
  have hterm (j : Fin e) : ((min (d.coefficient j) 0 : ℚ) : ℝ)*(absUpper (d.shift j) : ℝ)^2 ≤
      (d.coefficient j : ℝ)*(d.displacement j x)^2 := by
    simp only [Rat.cast_min, Rat.cast_zero]
    have hh := absUpper_sound (d.shift_enclosed h x hx j)
    have ht : (d.displacement j x)^2 ≤ (absUpper (d.shift j) : ℝ)^2 := by
      have ha : (0 : ℝ) ≤ absUpper (d.shift j) := by exact_mod_cast absUpper_nonneg (d.shift j)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ha).2 hh
    by_cases hq : 0 ≤ d.coefficient j
    · have hqR : (0 : ℝ) ≤ d.coefficient j := by exact_mod_cast hq
      rw [min_eq_right hqR]
      exact (by simpa using mul_nonneg hqR (sq_nonneg (d.displacement j x)))
    · have hqR : (d.coefficient j : ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hq).le
      rw [min_eq_left hqR]
      exact mul_le_mul_of_nonpos_left ht hqR
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin e))) => hterm j)
  simpa only [negativePayment, Rat.cast_sum, Rat.cast_mul, Rat.cast_min, Rat.cast_zero, Rat.cast_pow] using hh

def fullBase {n e rows : ℕ} (d : Model n e rows) : ℚ :=
  d.baseBounds.lo+∑ j, d.coefficient j*(d.offset j)^2

def fullLinear {n e rows : ℕ} (d : Model n e rows) (i : Fin n) : ℚ :=
  (d.linearBounds i).lo+∑ j, 2*d.coefficient j*d.offset j*d.frequency j i

def matrix {n e rows : ℕ} (d : Model n e rows) (i k : Fin n) : ℚ :=
  ∑ j, d.coefficient j*d.frequency j i*d.frequency j k

theorem quadratic_lower {n e rows : ℕ} (d : Model n e rows) (h : d.check = true)
    (x : RVec n) (hx : d.system.Holds x) (hx0 : ∀ i, 0 ≤ x i) :
    (d.fullBase : ℝ)+dot d.fullLinear x+
      Energy.Graph.GramDomination.quad (fun i k => (d.matrix i k : ℝ)) x ≤ d.energy x := by
  have hl := d.summed_lower h x hx
  have hb := (d.base_enclosed h).1
  have hg : dot (fun i => (d.linearBounds i).lo) x ≤ Exact.Interval.AffineBound.dot d.linear x := by
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (d.linear_enclosed h i).1 (hx0 i))
  have hM : Energy.Graph.GramDomination.quad (fun i k => (d.matrix i k : ℝ)) x =
      ∑ j, (d.coefficient j : ℝ)*(dot (d.frequency j) x)^2 := by
    apply Energy.Graph.GramDomination.quad_gram_identity
    intro i k
    simp only [matrix, Rat.cast_sum, Rat.cast_mul]
  have hcross : dot d.fullLinear x = dot (fun i => (d.linearBounds i).lo) x+
      ∑ j, 2*(d.coefficient j : ℝ)*(d.offset j : ℝ)*dot (d.frequency j) x := by
    simp only [dot, fullLinear, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_ofNat, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he : (d.fullBase : ℝ)+dot d.fullLinear x+Energy.Graph.GramDomination.quad (fun i k => (d.matrix i k : ℝ)) x =
      (d.baseBounds.lo : ℝ)+dot (fun i => (d.linearBounds i).lo) x+
        ∑ j, (d.coefficient j : ℝ)*(d.displacement j x)^2 := by
    rw [hM, hcross]
    simp only [fullBase, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow]
    have hs : (∑ j, (d.coefficient j : ℝ)*(d.offset j : ℝ)^2)+
        (∑ j, 2*(d.coefficient j : ℝ)*(d.offset j : ℝ)*dot (d.frequency j) x)+
        (∑ j, (d.coefficient j : ℝ)*(dot (d.frequency j) x)^2) =
        ∑ j, (d.coefficient j : ℝ)*(d.displacement j x)^2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [displacement]
      ring
    linarith
  rw [he]
  linarith

private def matrixTerm {n e rows : ℕ} (d : Model n e rows) (i k : Fin n) (j : Fin e) : ℚ :=
  let cj := d.coefficient j
  if cj = 0 then 0
  else
    let fji := d.frequency j i
    if fji = 0 then 0
    else
      let fjk := d.frequency j k
      if fjk = 0 then 0
      else cj * fji * fjk

private theorem matrixTerm_eq {n e rows : ℕ} (d : Model n e rows) (i k : Fin n) (j : Fin e) :
    matrixTerm d i k j = d.coefficient j * d.frequency j i * d.frequency j k := by
  by_cases h1 : d.coefficient j = 0 <;> by_cases h2 : d.frequency j i = 0 <;>
    by_cases h3 : d.frequency j k = 0 <;> simp [matrixTerm, h1, h2, h3]

@[noinline] def fastMatrix {n e rows : ℕ} (d : Model n e rows) :
    Exact.Certificate.FiniteTable.FiniteMatrix ℚ n n :=
  let coeff := Vector.ofFn d.coefficient
  let freq := Exact.Certificate.FiniteTable.materialize d.frequency
  Exact.Certificate.FiniteTable.materialize (fun i k =>
    ((List.finRange e).map (fun j =>
      let cj := coeff.get j
      if cj = 0 then 0
      else
        let fji := freq.get j i
        if fji = 0 then 0
        else
          let fjk := freq.get j k
          if fjk = 0 then 0
          else cj * fji * fjk)).sum)

theorem fastMatrix_get {n e rows : ℕ} (d : Model n e rows) :
    (fastMatrix d).get = d.matrix := by
  unfold fastMatrix matrix
  dsimp only
  rw [Exact.Certificate.FiniteTable.materialize_get]
  funext i k
  have hc : (Vector.ofFn d.coefficient).get = d.coefficient := Exact.Certificate.FiniteTable.vector_get_ofFn _
  have hf : (Exact.Certificate.FiniteTable.materialize d.frequency).get = d.frequency :=
    Exact.Certificate.FiniteTable.materialize_get _
  simp only [hc, hf, ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [matrixTerm] using matrixTerm_eq d i k j

end Model

structure SimplexCertificate (n rows : ℕ) where
  dual : Exact.Interval.AffineBound.Certificate n rows

def SimplexCertificate.check {n e rows : ℕ} (c : SimplexCertificate n rows)
    (d : Model n e rows) (target : ℚ) : Bool :=
  d.check && Exact.Interval.AffineBound.check d.system d.linearBounds c.dual &&
    decide (target < d.baseBounds.lo+Exact.Interval.AffineBound.value d.system c.dual+d.negativePayment)

def SimplexCertificate.checkFast {n e rows : ℕ} (c : SimplexCertificate n rows)
    (d : Model n e rows) (target : ℚ) : Bool :=
  let linear := Vector.ofFn d.linearBounds
  d.check && Exact.Interval.AffineBound.check d.system linear.get c.dual &&
    decide (target < d.baseBounds.lo+Exact.Interval.AffineBound.value d.system c.dual+d.negativePayment)

theorem SimplexCertificate.checkFast_eq {n e rows : ℕ} (c : SimplexCertificate n rows)
    (d : Model n e rows) (target : ℚ) :
    c.checkFast d target = c.check d target := by
  unfold SimplexCertificate.checkFast SimplexCertificate.check
  dsimp only
  rw [Exact.Certificate.FiniteTable.vector_get_ofFn]

@[csimp] theorem SimplexCertificate.check_eq_fast :
    @SimplexCertificate.check = @SimplexCertificate.checkFast := by
  funext n e rows c d target
  exact (c.checkFast_eq d target).symm

theorem SimplexCertificate.sound {n e rows : ℕ} (c : SimplexCertificate n rows)
    (d : Model n e rows) (target : ℚ) (h : c.check d target = true)
    (x : RVec n) (hx : d.system.Holds x) : (target : ℝ) < d.energy x := by
  have hh : d.check = true ∧ Exact.Interval.AffineBound.check d.system d.linearBounds c.dual = true ∧
      target < d.baseBounds.lo+Exact.Interval.AffineBound.value d.system c.dual+d.negativePayment := by
    simpa only [SimplexCertificate.check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  have hl := d.summed_lower hh.1 x hx
  have hb := (d.base_enclosed hh.1).1
  have hd := Exact.Interval.AffineBound.check_sound d.system d.linearBounds c.dual hh.2.1 d.linear x
    (d.linear_enclosed hh.1) hx
  have hq := d.negativePayment_le hh.1 x hx
  have ht : (target : ℝ) < (d.baseBounds.lo : ℝ)+Exact.Interval.AffineBound.value d.system c.dual+d.negativePayment := by exact_mod_cast hh.2.2
  linarith

/-! The homogeneous branch follows in `OrdinaryHomogeneous`. -/



end DiskCovering.N27.Lower.Residual.OrdinaryEnergy
