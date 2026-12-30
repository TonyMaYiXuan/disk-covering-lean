module

public import DiskCovering.N14.Lower.Candidate.CertificateData
public import DiskCovering.N14.Lower.Candidate.GramCertificate
public import DiskCovering.N14.Lower.Candidate.AngleSimplex
public import DiskCovering.N14.Lower.Energy.AffineCosineCertificate
public import DiskCovering.Exact.Interval.ShiftedTrigBounds
meta import DiskCovering.N14.Lower.Candidate.CertificateData
meta import DiskCovering.N14.Lower.Candidate.GramCertificate
meta import DiskCovering.N14.Lower.Candidate.AngleSimplex
meta import DiskCovering.N14.Lower.Energy.AffineCosineCertificate
meta import DiskCovering.Exact.Interval.ShiftedTrigBounds

@[expose] public section
/-! Actual three-Gram data and all 10,810 affine comparisons. Only the
finite rational data are decided; the theorem below proves the continuous
second-derivative lower bound on the entire closed ten-gap simplex. -/
namespace DiskCovering.N14.Lower.Candidate.ActualCertificate
open scoped BigOperators
open Exact.Interval

abbrev Anchor := Fin 10
abbrev Dimension := Fin 9
abbrev Mode := Fin 1081

def frequency (m : Mode) (j : Anchor) : ℤ := (DiskCovering.N14.Lower.Candidate.CertificateData.modes[m.val]!)[j.val]!
def coefficient (m : Mode) : ℚ :=
  (DiskCovering.N14.Lower.Candidate.CertificateData.numerators[m.val]! : ℚ)/DiskCovering.N14.Lower.Candidate.CertificateData.denominator
def representative (v : Anchor) : Fin 3 := DiskCovering.N14.Lower.Candidate.CertificateData.representatives[v.val]!
def mapIndex (v : Anchor) : Fin 4 := DiskCovering.N14.Lower.Candidate.CertificateData.mapIndices[v.val]!
def lower (v : Anchor) (m : Mode) : ℚ :=
  let row := DiskCovering.N14.Lower.Candidate.CertificateData.lowerRows[(representative v).val]!
  let permutation := DiskCovering.N14.Lower.Candidate.CertificateData.modePermutations[(mapIndex v).val]!
  (row[(permutation[m.val]!).val]! : ℚ) / DiskCovering.N14.Lower.Candidate.CertificateData.lowerScale
def middle (m : Mode) : ℤ := DiskCovering.N14.Lower.Candidate.CertificateData.twiceMid[m.val]!
def radiusClass (m : Mode) : Fin 3 := DiskCovering.N14.Lower.Candidate.CertificateData.radiusClass[m.val]!
def code (m : Mode) (i : Anchor) : ℤ := (DiskCovering.N14.Lower.Candidate.CertificateData.phaseCodes[m.val]!)[i.val]!
def witness (i : ℕ) : DiskCovering.N14.Lower.Candidate.CertificateData.TrigWitness :=
  DiskCovering.N14.Lower.Candidate.CertificateData.trigWitnesses.getD i ⟨0,2,⟨1,1⟩,⟨0,0⟩⟩
def phaseWitness (m : Mode) : DiskCovering.N14.Lower.Candidate.CertificateData.TrigWitness :=
  witness DiskCovering.N14.Lower.Candidate.CertificateData.phaseWitness[m.val]!
def radiusWitness (m : Mode) : DiskCovering.N14.Lower.Candidate.CertificateData.TrigWitness :=
  witness DiskCovering.N14.Lower.Candidate.CertificateData.radiusWitness[(radiusClass m).val]!
def piBox : Bounds := ⟨DiskCovering.Energy.Analytic.GapSimplex.piLower,DiskCovering.Energy.Analytic.GapSimplex.piUpper⟩
def radiusBox (m : Mode) : Bounds :=
  scaleBounds piBox (DiskCovering.N14.Lower.Candidate.AngleSimplex.slack*(radiusClass m).val)
noncomputable def center (m : Mode) : ℝ :=
  2*Real.pi*(DiskCovering.N14.Lower.Candidate.AngleSimplex.centerTurn (frequency m) (middle m) : ℝ)
noncomputable def phaseRadius (m : Mode) : ℝ :=
  Real.pi*(DiskCovering.N14.Lower.Candidate.AngleSimplex.slack : ℝ)*(radiusClass m).val

def certificate : DiskCovering.N14.Lower.Candidate.GramCertificate.Certificate where
  frequency m i := frequency m i.succ
  lower := lower
  representative := representative
  factor r i k := ((DiskCovering.N14.Lower.Candidate.CertificateData.gramFactors[r.val]!)[i.val]!)[k.val]!
  pivot r k := (DiskCovering.N14.Lower.Candidate.CertificateData.gramPivots[r.val]!)[k.val]!
  transport v i j := ((DiskCovering.N14.Lower.Candidate.CertificateData.transportMatrices[(mapIndex v).val]!)[i.val]!)[j.val]!

def witnessCheck (w : DiskCovering.N14.Lower.Candidate.CertificateData.TrigWitness) : Bool :=
  Exact.Interval.ShiftedTrig.checkCosTurn w.turn w.shift w.cosine.lo w.cosine.hi &&
  Exact.Interval.ShiftedTrig.checkSinTurn w.turn w.shift w.sine.lo w.sine.hi

def PhaseConditions : Prop :=
  (∀ m : Mode,
    (phaseWitness m).turn=DiskCovering.N14.Lower.Candidate.AngleSimplex.centerTurn (frequency m) (middle m) ∧
    (radiusWitness m).turn=DiskCovering.N14.Lower.Candidate.AngleSimplex.slack*(radiusClass m).val/2 ∧
    witnessCheck (phaseWitness m)=true ∧ witnessCheck (radiusWitness m)=true ∧
    0 ≤ (radiusBox m).lo ∧
    (∀ i : Anchor, (radiusClass m).val*code m i=middle m-2*DiskCovering.N14.Lower.Candidate.AngleSimplex.tail (frequency m) i) ∧
    (∀ i : Anchor, |code m i| ≤ 1) ∧
    ((radiusClass m).val=0 → frequency m=0)) ∧
  (∀ m : Mode, ∀ i : Anchor,
    if (radiusClass m).val=0 then lower i m ≤ -coefficient m
    else lower i m ≤ DiskCovering.N14.Lower.Energy.AffineCosineCertificate.vertexLower (coefficient m)
      (phaseWitness m).cosine (phaseWitness m).sine (radiusWitness m).cosine
      (radiusBox m) (code m i))

instance : Decidable PhaseConditions := by unfold PhaseConditions; infer_instance

def phaseCheck : Bool := decide PhaseConditions

theorem gram_actual_check : DiskCovering.N14.Lower.Candidate.GramCertificate.check certificate=true := by native_decide
theorem phase_actual_check : phaseCheck=true := by native_decide

private theorem phase_checked : PhaseConditions := of_decide_eq_true phase_actual_check

theorem witness_cos (w : DiskCovering.N14.Lower.Candidate.CertificateData.TrigWitness) (hw : witnessCheck w=true) :
    Contains w.cosine (Real.cos (2*Real.pi*(w.turn : ℝ))) :=
  Exact.Interval.ShiftedTrig.cos_sound _ _ _ _ (Bool.and_eq_true_iff.mp hw).1

theorem witness_sin (w : DiskCovering.N14.Lower.Candidate.CertificateData.TrigWitness) (hw : witnessCheck w=true) :
    Contains w.sine (Real.sin (2*Real.pi*(w.turn : ℝ))) :=
  Exact.Interval.ShiftedTrig.sin_sound _ _ _ _ (Bool.and_eq_true_iff.mp hw).2

theorem radius_contains (m : Mode) : Contains (radiusBox m) (phaseRadius m) := by
  have hp : Contains piBox Real.pi := ⟨DiskCovering.Energy.Analytic.GapSimplex.pi_bounds.1.le,DiskCovering.Energy.Analytic.GapSimplex.pi_bounds.2.le⟩
  convert! scaleBounds_contains hp (DiskCovering.N14.Lower.Candidate.AngleSimplex.slack*(radiusClass m).val) using 1;
    simp only [phaseRadius, Rat.cast_mul, Rat.cast_natCast, mul_assoc]

private theorem radius_range_of_class (k : Fin 3) :
    0 ≤ Real.pi * (DiskCovering.N14.Lower.Candidate.AngleSimplex.slack : ℝ) * k.val ∧
      Real.pi * (DiskCovering.N14.Lower.Candidate.AngleSimplex.slack : ℝ) * k.val ≤ Real.pi := by
  have hn : k.val ≤ 2 := Nat.le_of_lt_succ k.isLt
  have hnR : (k.val : ℝ) ≤ 2 := by exact_mod_cast hn
  have hs : (0:ℝ) ≤ (DiskCovering.N14.Lower.Candidate.AngleSimplex.slack : ℝ) := by norm_num [DiskCovering.N14.Lower.Candidate.AngleSimplex.slack]
  have hp := Real.pi_pos
  constructor
  · exact mul_nonneg (mul_nonneg hp.le hs) (Nat.cast_nonneg _)
  · have hhalf : (DiskCovering.N14.Lower.Candidate.AngleSimplex.slack : ℝ) ≤ 1/2 := by norm_num [DiskCovering.N14.Lower.Candidate.AngleSimplex.slack]
    have hb : (DiskCovering.N14.Lower.Candidate.AngleSimplex.slack : ℝ)*k.val ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg k.val : (0:ℝ) ≤ k.val)
      nlinarith only [hnR, hmul]
    have h := mul_le_mul_of_nonneg_left hb hp.le
    simpa only [mul_assoc, mul_one] using h

theorem radius_range (m : Mode) : 0 ≤ phaseRadius m ∧ phaseRadius m ≤ Real.pi :=
  radius_range_of_class (radiusClass m)

theorem centered (m : Mode) (x : Anchor → ℝ) (hx : DiskCovering.N14.Lower.Candidate.AngleSimplex.Simplex x) :
    DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (frequency m j : ℝ)) (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x) =
      center m+∑ i, x i*(phaseRadius m*(code m i : ℝ)) := by
  simpa only [center,phaseRadius,Int.cast_natCast] using
    DiskCovering.N14.Lower.Candidate.AngleSimplex.centered_phase (frequency m) (middle m)
      (radiusClass m).val (code m) (phase_checked.1 m).2.2.2.2.2.1 x hx.2

/-- Remove only the fixed zero angle. Keeping this identity local to a
single phase avoids unfolding every finite mode sum in its consumers. -/
theorem phase_without_first (a : Anchor → ℤ) (θ : Anchor → ℝ) (hzero : θ 0=0) :
    DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (a j : ℝ)) θ =
      DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun i : Fin 9 => (a i.succ : ℝ))
        (fun i : Fin 9 => θ i.succ) := by
  change (∑ j : Anchor, (a j : ℝ)*θ j) =
    ∑ i : Fin 9, (a i.succ : ℝ)*θ i.succ
  rw [Fin.sum_univ_succ]
  simp only [hzero,mul_zero,zero_add]

theorem mode_envelope (m : Mode) (x : Anchor → ℝ) (hx : DiskCovering.N14.Lower.Candidate.AngleSimplex.Simplex x) :
    (∑ i, x i*(lower i m : ℝ)) ≤
      -(coefficient m : ℝ)*Real.cos
        (DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (frequency m j : ℝ)) (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x)) := by
  have hm := phase_checked.1 m
  by_cases hz : (radiusClass m).val=0
  · have hf : frequency m=0 := hm.2.2.2.2.2.2.2 hz
    have hl (i : Anchor) : (lower i m : ℝ) ≤ -(coefficient m : ℝ) := by
      have h := phase_checked.2 m i
      rw [ite_eq_left hz] at h
      exact_mod_cast h
    calc
      _ ≤ ∑ i, x i*(-(coefficient m : ℝ)) := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_left (hl i) (hx.1 i))
      _ = -(coefficient m : ℝ) := by rw [← Finset.sum_mul,hx.2,one_mul]
      _ = _ := by simp [hf,DiskCovering.Energy.Analytic.CosinePolynomial.phase]
  · have hco : Contains (phaseWitness m).cosine (Real.cos (center m)) := by
      simpa only [hm.1,center] using witness_cos (phaseWitness m) hm.2.2.1
    have hsi : Contains (phaseWitness m).sine (Real.sin (center m)) := by
      simpa only [hm.1,center] using witness_sin (phaseWitness m) hm.2.2.1
    have hcr : Contains (radiusWitness m).cosine (Real.cos (phaseRadius m)) := by
      have h := witness_cos (radiusWitness m) hm.2.2.2.1
      rw [hm.2.1] at h
      convert h using 1; push_cast; dsimp [phaseRadius]; ring_nf
    have hvertex (i : Anchor) : (lower i m : ℝ) ≤
        -(coefficient m : ℝ)*DiskCovering.Energy.Analytic.AffineCosineEnvelope.value (center m) (phaseRadius m)
          (phaseRadius m*(code m i : ℝ))-
          |(coefficient m : ℝ)| *DiskCovering.Energy.Analytic.AffineCosineEnvelope.error (center m) (phaseRadius m) := by
      have h := phase_checked.2 m i
      rw [ite_eq_right hz] at h
      have hc : (lower i m : ℝ) ≤
          (DiskCovering.N14.Lower.Energy.AffineCosineCertificate.vertexLower (coefficient m)
            (phaseWitness m).cosine (phaseWitness m).sine (radiusWitness m).cosine
            (radiusBox m) (code m i) : ℝ) := by exact_mod_cast h
      exact hc.trans (by
        simpa only [Rat.cast_intCast] using
          DiskCovering.N14.Lower.Energy.AffineCosineCertificate.vertexLower_sound (coefficient m) (code m i)
            hco hsi hcr (radius_contains m) hm.2.2.2.2.1)
    rw [centered m x hx]
    apply DiskCovering.Energy.Analytic.AffineCosineEnvelope.lower_of_vertex_bounds x
      (fun i => phaseRadius m*(code m i : ℝ)) (fun i => (lower i m : ℝ))
      hx.1 hx.2 (radius_range m).2 _ hvertex
    intro i
    have hc : |(code m i : ℝ)| ≤ 1 := by exact_mod_cast hm.2.2.2.2.2.2.1 i
    rw [abs_mul,abs_of_nonneg (radius_range m).1]
    simpa using mul_le_mul_of_nonneg_left hc (radius_range m).1

theorem curvature (x : Anchor → ℝ) (hx : DiskCovering.N14.Lower.Candidate.AngleSimplex.Simplex x) (h : Dimension → ℝ) :
    (3/10000:ℝ)*(∑ i, (h i)^2) ≤
      DiskCovering.Energy.Analytic.CosinePolynomial.second
        (fun m i => (frequency m i.succ : ℝ)) (fun m => (coefficient m : ℝ))
        (fun i => DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x i.succ) h := by
  have hg := DiskCovering.N14.Lower.Candidate.GramCertificate.curvature certificate gram_actual_check x hx.1 hx.2
    (fun m => -(coefficient m : ℝ)*Real.cos
      (DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (frequency m j : ℝ)) (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x)))
    h (fun m => mode_envelope m x hx)
  have hp (m : Mode) := phase_without_first (frequency m) (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x)
    (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle_zero x)
  simp_rw [hp] at hg
  simpa only [certificate,DiskCovering.Energy.Analytic.CosinePolynomial.second,DiskCovering.Energy.Analytic.CosinePolynomial.phase] using hg

end DiskCovering.N14.Lower.Candidate.ActualCertificate
