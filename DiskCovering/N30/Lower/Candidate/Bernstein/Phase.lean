module

public import DiskCovering.N30.Lower.Candidate.Bernstein.Grouping
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N30.Lower.Candidate.Bernstein.Grouping
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Bernstein
open Root (radius)

open DiskCovering.N30.Lower.Candidate.Stress DiskCovering.Exact.Interval
open scoped BigOperators

def phaseRows := phaseCode.decode.getD #[]
def ell (m : Bucket) := phaseRows.getD (2*m.val) 0
def offset (m : Bucket) := phaseRows.getD (2*m.val+1) 0
def modulus (m : Bucket) : Int := (modeAt m).masks.radius
def mark (m : Bucket) (i : Anchor) : Int :=
  if (modeAt m).masks.plus.testBit i.val then 1 else if (modeAt m).masks.minus.testBit i.val then -1 else 0
def tailSum (m : Bucket) (i : Anchor) : Int := ∑ j, if i<j then freqTable.get m j else 0

theorem phase_checks : phaseRows.size=14762 ∧
    (∀ m : Bucket, ∑ j, freqTable.get m j=0) ∧
    (∀ m : Bucket, ∑ j : Anchor, (j.val : Int)*freqTable.get m j = offset m+8*ell m) ∧
    (∀ (m : Bucket) (i : Anchor), 2*tailSum m i = ell m-modulus m*mark m i) ∧
    (∀ m : Bucket, -14 ≤ offset m ∧ offset m ≤ 14 ∧ 0 ≤ modulus m ∧ modulus m ≤ 2) := by
  native_decide

noncomputable def surplus : ℝ := 16*(originalCap : ℝ)-2*Real.pi
noncomputable def thetaAt (base : ℝ) (x : Anchor → ℝ) (j : Anchor) :=
  base + j.val*(originalCap : ℝ) - surplus*(∑ i : Anchor, if i<j then x i else 0)
noncomputable def centerPhase (m : Bucket) : ℝ := ((offset m : ℚ)*originalCap : ℚ) + (ell m : ℝ)*Real.pi
noncomputable def vertexPhase (m : Bucket) (i : Anchor) : ℝ := surplus*(modulus m : ℝ)*(mark m i : ℝ)/2

theorem prefix_sum (m : Bucket) (x : Anchor → ℝ) :
    (∑ j : Anchor, (frequency m j : ℝ)*(∑ i : Anchor, if i<j then x i else 0)) =
      ∑ i : Anchor, x i*(tailSum m i : ℝ) := by
  calc
    _ = ∑ j : Anchor, ∑ i : Anchor, if i<j then x i*(frequency m j : ℝ) else 0 := by
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      split_ifs
      · exact mul_comm _ _
      · rfl
    _ = ∑ i : Anchor, ∑ j : Anchor, if i<j then x i*(frequency m j : ℝ) else 0 := Finset.sum_comm
    _ = _ := by simp [tailSum,freqTable,DiskCovering.Exact.Certificate.FiniteTable.materialize_get,Finset.mul_sum]

theorem simplex_phase (m : Bucket) (base : ℝ) (x : Anchor → ℝ) (hx : ∑ i, x i=1) :
    Energy.Analytic.CosinePolynomial.phase (fun j => (frequency m j : ℝ)) (thetaAt base x) =
    centerPhase m + ∑ i, x i*vertexPhase m i := by
  let a : Anchor → ℝ := fun j => (frequency m j : ℝ)
  have iz : ∑ j, frequency m j=0 := by simpa [freqTable,DiskCovering.Exact.Certificate.FiniteTable.materialize_get] using phase_checks.2.1 m
  have ij : ∑ j : Anchor, (j.val : Int)*frequency m j=offset m+8*ell m := by
    simpa [freqTable,DiskCovering.Exact.Certificate.FiniteTable.materialize_get] using phase_checks.2.2.1 m
  have hz : ∑ j, a j=0 := by
    dsimp only [a]
    exact_mod_cast iz
  have hj : ∑ j : Anchor, (j.val : ℝ)*a j = (offset m : ℝ)+8*(ell m : ℝ) := by
    dsimp only [a]
    exact_mod_cast ij
  have ht (i : Anchor) : 2*(tailSum m i : ℝ) = (ell m : ℝ)-(modulus m : ℝ)*(mark m i : ℝ) := by
    exact_mod_cast phase_checks.2.2.2.1 m i
  have ht' (i : Anchor) : (tailSum m i : ℝ) = (ell m : ℝ)/2 - (modulus m : ℝ)*(mark m i : ℝ)/2 := by
    linarith [ht i]
  calc
    _ = base*(∑ j, a j) + (originalCap : ℝ)*(∑ j : Anchor, (j.val : ℝ)*a j) -
      surplus*(∑ j : Anchor, a j*(∑ i : Anchor, if i<j then x i else 0)) := by
      simp only [Energy.Analytic.CosinePolynomial.phase,thetaAt,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
      dsimp only [a]
      congr 1
      · congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
      · apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _; ring
    _ = (originalCap : ℝ)*((offset m : ℝ)+8*(ell m : ℝ)) -
        surplus*((ell m : ℝ)/2 - ∑ i, x i*((modulus m : ℝ)*(mark m i : ℝ)/2)) := by
      dsimp only [a] at hz hj ⊢
      rw [hz,hj,mul_zero,zero_add,prefix_sum]
      simp only [ht',mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hx,one_mul]
    _ = centerPhase m + ∑ i, x i*vertexPhase m i := by
      have hs : surplus*(∑ i, x i*((modulus m : ℝ)*(mark m i : ℝ)/2)) =
          ∑ i, x i*vertexPhase m i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold vertexPhase
        ring
      simp only [centerPhase,Rat.cast_mul,Rat.cast_intCast]
      rw [← hs]
      unfold surplus
      ring

def trigRows := trigCode.decode.getD #[]
abbrev Sample := Fin 29
def arg (j : Sample) : ℚ := ((j.val : ℚ)-14)*originalCap
def trigBox (j : Sample) (sine : Bool) : Bounds :=
  let base := 4*j.val + (if sine then 2 else 0)
  ⟨(trigRows.getD base 0 : ℚ)/10^18,(trigRows.getD (base+1) 0 : ℚ)/10^18⟩

theorem trig_checks : ∀ j : Sample,
    DiskCovering.Exact.Interval.RationalTrig.checkCosRadian (arg j) (trigBox j false).lo (trigBox j false).hi = true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (arg j) (trigBox j true).lo (trigBox j true).hi = true := by native_decide

def sample (m : Bucket) : Sample := ⟨(offset m+14).toNat%29,Nat.mod_lt _ (by decide)⟩
theorem arg_correct : ∀ m : Bucket, arg (sample m)=(offset m : ℚ)*originalCap := by native_decide
def parity (m : Bucket) : ℚ := (-1 : ℚ)^(ell m)

theorem center_cos (m : Bucket) : Contains (scaleBounds (trigBox (sample m) false) (parity m))
    (Real.cos (centerPhase m)) := by
  rw [centerPhase,← arg_correct,Real.cos_add_int_mul_pi,mul_comm]
  have h := DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ (trig_checks (sample m)).1
  simpa [parity] using scaleBounds_contains h (parity m)

theorem center_sin (m : Bucket) : Contains (scaleBounds (trigBox (sample m) true) (parity m))
    (Real.sin (centerPhase m)) := by
  rw [centerPhase,← arg_correct,Real.sin_add_int_mul_pi,mul_comm]
  have h := DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ (trig_checks (sample m)).2
  simpa [parity] using scaleBounds_contains h (parity m)

end DiskCovering.N30.Lower.Candidate.Bernstein
