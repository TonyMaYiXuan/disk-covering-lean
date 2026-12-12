module

public import DiskCovering.Energy.Harmonic.HarmonicFlow
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

/-!
The exact inputs are the original rods and two sparse row tables. The
difference rows describe the two components of the test rods in the
anchor frame. The length rows describe squared lengths in an actual
simplex chart. Their continuous identities are explicit at the consumer.
-/
namespace DiskCovering.Energy.Schur.CandidateVarianceFlow
open DiskCovering.Energy.Harmonic (harmonic_variance_lower_bound targetVarianceGap weightedRodLength)
open DiskCovering.Energy.Graph (divergence scalarDivergence weightedEnergy weightedForce)
open Geometry.Basic (length vsmul vsub)

open scoped BigOperators

abbrev SparseRows (m B : ℕ) := Fin m → List (Fin B × ℚ)

def coefficient {m B : ℕ} (D : SparseRows m B) (e : Fin m) (i : Fin B) : ℚ :=
  ((D e).map fun row => if row.1 = i then row.2 else 0).sum

def applyRow {m B : ℕ} (D : SparseRows m B) (e : Fin m) (x : Fin B → ℝ) : ℝ :=
  ∑ i, (coefficient D e i : ℝ) * x i

structure Flow (n B m : ℕ) where
  rods : Fin m → Fin n × Fin n
  anchors : Fin B → Fin n
  weight : Fin m → ℚ
  differences : SparseRows m B

def Flow.anchorSet {n B m : ℕ} (c : Flow n B m) : Finset (Fin n) :=
  Finset.univ.image c.anchors

def Flow.net {n B m : ℕ} (c : Flow n B m) (v : Fin n) (i : Fin B) : ℚ :=
  (∑ e, if (c.rods e).1 = v then c.weight e * coefficient c.differences e i else 0) -
   ∑ e, if (c.rods e).2 = v then c.weight e * coefficient c.differences e i else 0

def Flow.check {n B m : ℕ} (c : Flow n B m) : Bool :=
  decide ((∑ e, c.weight e) = 1) &&
  Finset.univ.checkAll (fun e => decide (0 ≤ c.weight e)) &&
  (Finset.univ \ c.anchorSet).checkAll (fun v =>
    Finset.univ.checkAll (fun i => decide (c.net v i = 0)))

theorem Flow.checked_weights {n B m : ℕ} {c : Flow n B m} (h : c.check = true) :
    (∀ e, (0 : ℝ) ≤ c.weight e) ∧ ∑ e, (c.weight e : ℝ) = 1 := by
  simp only [Flow.check, Bool.and_eq_true] at h
  obtain ⟨⟨hs, hw⟩, _⟩ := h
  refine ⟨fun e => ?_, ?_⟩
  · exact_mod_cast (of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp hw e (Finset.mem_univ e)) :
      (0 : ℚ) ≤ c.weight e)
  · exact_mod_cast (of_decide_eq_true hs : (∑ e, c.weight e) = 1)

private theorem scalar_balance {n B m : ℕ} (c : Flow n B m) (v : Fin n) (x : Fin B → ℝ) :
    scalarDivergence (fun e => (c.rods e).1) (fun e => (c.rods e).2)
      (fun e => (c.weight e : ℝ) * applyRow c.differences e x) v =
      ∑ i, (c.net v i : ℝ) * x i := by
  unfold scalarDivergence Flow.net applyRow
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have distribute (part : Fin m → Fin n) :
      (∑ e, if part e = v then ∑ i, (c.weight e : ℝ) *
          ((coefficient c.differences e i : ℝ) * x i) else 0) =
      ∑ i, ∑ e, (if part e = v then (c.weight e : ℝ) *
          (coefficient c.differences e i : ℝ) else 0) * x i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp [mul_assoc]
  rw [distribute, distribute]
  simp only [apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_zero, Rat.cast_mul]

theorem Flow.balance {n B m : ℕ} {c : Flow n B m} (h : c.check = true)
    (a : Fin n → Point) (x : Fin B → Point)
    (hrod : ∀ e, vsub (a (c.rods e).1) (a (c.rods e).2) =
      (applyRow c.differences e (fun i => (x i).1), applyRow c.differences e (fun i => (x i).2)))
    (v : Fin n) (hv : v ∉ c.anchorSet) :
    divergence (fun e => (c.rods e).1) (fun e => (c.rods e).2)
      (weightedForce c.rods (fun e => (c.weight e : ℝ)) a) v = (0, 0) := by
  have hh := (Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp h).2 v (by simp [hv])
  have hz (i : Fin B) : (c.net v i : ℝ) = 0 := by
    exact_mod_cast (of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp hh i (Finset.mem_univ i)) :
      c.net v i = 0)
  unfold divergence weightedForce
  simp only [hrod, vsmul]
  rw [scalar_balance, scalar_balance]
  simp [hz]

/-- The constant term is homogenized using the same simplex as the rod
length coordinates. An entrywise nonnegative residual is paid by the
nonnegative simplex products; the signed part uses the Hermitian kernel. -/
structure VarianceCertificate (B m : ℕ) where
  radius : ℚ
  strength : ℚ
  squaredLengths : SparseRows m B
  scale : ℕ
  lower : Fin B → Fin B → ℤ

def VarianceCertificate.entry {B m : ℕ} (c : VarianceCertificate B m)
    (w : Fin m → ℚ) (i j : Fin B) : ℚ :=
  ∑ e, let p := coefficient c.squaredLengths e i - c.radius^2
       let q := coefficient c.squaredLengths e j - c.radius^2
       w e * ((p+q)/2 + (c.strength/c.radius^2)*p*q)

def VarianceCertificate.check {B m : ℕ} (c : VarianceCertificate B m) (w : Fin m → ℚ) :
    Bool :=
  decide (0 < c.radius ∧ 0 < c.scale) &&
  DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt c.lower &&
  Finset.univ.checkAll fun i =>
    Finset.univ.checkAll fun j =>
      decide ((c.lower i j : ℚ) ≤ (c.scale : ℚ) * c.entry w i j)

theorem matrix_nonneg_of_lower {B : ℕ} {lower : Fin B → Fin B → ℤ}
    (h : DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt lower = true)
    {M : Fin B → Fin B → ℝ} {scale : ℝ} (hs : 0 < scale)
    (he : ∀ i j, (lower i j : ℝ) ≤ scale * M i j)
    (x : Fin B → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ∑ i, ∑ j, M i j * x i * x j := by
  have hcomp := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) (fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) (fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he i j) (hx i)) (hx j)))
  simp_rw [mul_assoc, ← Finset.mul_sum] at hcomp
  have hp := DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound lower h x
  simp only [mul_assoc] at hp
  have hn := nonneg_of_mul_nonneg_right (hp.trans hcomp) hs
  simpa only [mul_assoc] using hn

theorem VarianceCertificate.simplex_sound {B m : ℕ} {c : VarianceCertificate B m}
    {w : Fin m → ℚ} (h : c.check w = true) (x : Fin B → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ∑ i, ∑ j, (c.entry w i j : ℝ) * x i * x j := by
  simp only [VarianceCertificate.check, Bool.and_eq_true] at h
  obtain ⟨⟨hs, hh⟩, he⟩ := h
  have hsR : (0 : ℝ) < c.scale := by
    exact_mod_cast (of_decide_eq_true hs : 0 < c.radius ∧ 0 < c.scale).2
  have heR (i j : Fin B) : (c.lower i j : ℝ) ≤ (c.scale : ℝ) * (c.entry w i j : ℝ) := by
    exact_mod_cast (of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp
      ((Finset.checkAll_eq_true _ _).mp he i (Finset.mem_univ i)) j (Finset.mem_univ j)) :
      (c.lower i j : ℚ) ≤ (c.scale : ℚ) * c.entry w i j)
  exact matrix_nonneg_of_lower hh hsR heR x hx

private theorem weighted_entry {B : ℕ} (x p : Fin B → ℝ) (h : ∑ i, x i = 1) (k : ℝ) :
    (∑ i, ∑ j, ((p i+p j)/2 + k*p i*p j) * x i * x j) =
      (∑ i, p i*x i) + k*(∑ i, p i*x i)^2 := by
  have hsplit (i j : Fin B) :
      ((p i+p j)/2 + k*p i*p j)*x i*x j =
        (p i*x i/2)*x j + x i*(p j*x j/2) + (k*(p i*x i))*(p j*x j) := by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
    h, mul_one, one_mul]
  have hk : (∑ i, k * (p i * x i)) = k * ∑ i, p i * x i := by
    simp only [Finset.mul_sum]
  rw [hk]
  ring

noncomputable def entryAt {B m : ℕ} (D : SparseRows m B) (w : Fin m → ℚ)
    (r strength : ℝ) (i j : Fin B) : ℝ :=
  ∑ e, let p := (coefficient D e i : ℝ) - r^2
       let q := (coefficient D e j : ℝ) - r^2
       (w e : ℝ) * ((p+q)/2 + (strength/r^2)*p*q)

theorem original_gap_of_matrix {n B m : ℕ} {flow : Flow n B m}
    (hflow : flow.check = true) (D : SparseRows m B) {r strength : ℝ}
    (x : Fin B → ℝ) (hsum : ∑ i, x i = 1)
    (hmat : 0 ≤ ∑ i, ∑ j, entryAt D flow.weight r strength i j * x i * x j)
    (a : Fin n → Point) (hSq : ∀ e, sqDist (a (flow.rods e).1) (a (flow.rods e).2) =
      applyRow D e x) :
    0 ≤ targetVarianceGap flow.rods (fun e => (flow.weight e : ℝ)) a r strength := by
  simp only [entryAt, Finset.sum_mul] at hmat
  rw [Finset.sum_comm] at hmat
  -- Move the rod sum outside both simplex index sums.
  have hexchange :
      (∑ j : Fin B, ∑ i : Fin B, ∑ e : Fin m,
        (flow.weight e : ℝ) *
          (((coefficient D e i : ℝ) - r^2 +
            ((coefficient D e j : ℝ) - r^2))/2 +
            (strength/r^2) *
              ((coefficient D e i : ℝ) - r^2) *
              ((coefficient D e j : ℝ) - r^2)) * x i * x j) =
      ∑ e : Fin m, (flow.weight e : ℝ) *
        ((applyRow D e x - r^2) +
          (strength/r^2) *
            (applyRow D e x - r^2)^2) := by
    have swap (F : Fin B → Fin B → Fin m → ℝ) :
        (∑ j, ∑ i, ∑ e, F j i e) = ∑ e, ∑ i, ∑ j, F j i e := by
      calc
        _ = ∑ j, ∑ e, ∑ i, F j i e :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ e, ∑ j, ∑ i, F j i e := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [swap]
    apply Finset.sum_congr rfl
    intro e _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have he : (∑ i, ((coefficient D e i : ℝ) - r^2) * x i) =
        applyRow D e x - r^2 := by
      simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, applyRow]
    have hh := weighted_entry x
      (fun i => (coefficient D e i : ℝ) - r^2)
      hsum (strength/r^2)
    simpa only [he, mul_assoc] using hh
  rw [hexchange] at hmat
  simp_rw [← hSq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul] at hmat
  have hw := (Flow.checked_weights hflow).2
  rw [hw, one_mul] at hmat
  unfold targetVarianceGap weightedEnergy
  simpa [Finset.mul_sum, mul_left_comm, mul_assoc, mul_comm] using hmat

theorem VarianceCertificate.original_gap {n B m : ℕ} {c : VarianceCertificate B m}
    {flow : Flow n B m} (hflow : flow.check = true) (h : c.check flow.weight = true)
    (x : Fin B → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (a : Fin n → Point) (hSq : ∀ e, sqDist (a (flow.rods e).1) (a (flow.rods e).2) =
      applyRow c.squaredLengths e x) :
    0 ≤ targetVarianceGap flow.rods (fun e => (flow.weight e : ℝ)) a c.radius c.strength := by
  apply original_gap_of_matrix hflow c.squaredLengths x hsum _ a hSq
  have he (i j : Fin B) : (c.entry flow.weight i j : ℝ) =
      entryAt c.squaredLengths flow.weight c.radius c.strength i j := by
    simp [VarianceCertificate.entry, entryAt]
  simpa only [he] using c.simplex_sound h x hx

theorem lower_bound {n B m : ℕ} {flow : Flow n B m} {cert : VarianceCertificate B m}
    (hflow : flow.check = true) (hcert : cert.check flow.weight = true)
    (chart : Fin B → ℝ) (hchart : ∀ i, 0 ≤ chart i) (hsum : ∑ i, chart i = 1)
    (a z : Fin n → Point) (x : Fin B → Point) {ρ : ℝ}
    (hanchor : ∀ v ∈ flow.anchorSet, a v = z v)
    (hdiff : ∀ e, vsub (a (flow.rods e).1) (a (flow.rods e).2) =
      (applyRow flow.differences e (fun i => (x i).1),
        applyRow flow.differences e (fun i => (x i).2)))
    (hsquared : ∀ e, sqDist (a (flow.rods e).1) (a (flow.rods e).2) =
      applyRow cert.squaredLengths e chart)
    (hstrength : ∀ e, (cert.strength : ℝ) *
      (length (vsub (a (flow.rods e).1) (a (flow.rods e).2)) + (cert.radius : ℝ))^2 ≤
      (cert.radius : ℝ)^2)
    (hpositive : 0 < weightedRodLength flow.rods (fun e => (flow.weight e : ℝ)) a)
    (hrods : ∀ e, length (vsub (z (flow.rods e).1) (z (flow.rods e).2)) ≤ ρ) :
    (cert.radius : ℝ) ≤ ρ := by
  obtain ⟨hw, hsumw⟩ := flow.checked_weights hflow
  have hr : (0 : ℝ) < cert.radius := by
    have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcert).1).1
    exact_mod_cast (of_decide_eq_true hn : 0 < cert.radius ∧ 0 < cert.scale).1
  exact harmonic_variance_lower_bound flow.rods _ a z flow.anchorSet hr hw hsumw
    hanchor (flow.balance hflow a x hdiff) hstrength
    (cert.original_gap hflow hcert chart hchart hsum a hsquared) hpositive hrods

/-- The real target radius can be an isolated root. The entrywise bound is
provided by the actual root and chart identities of the consumer. -/
theorem lower_bound_at_radius {n B m : ℕ} {flow : Flow n B m}
    (hflow : flow.check = true) (D : SparseRows m B) {r strength ρ scale : ℝ}
    (hr : 0 < r) {matrix : Fin B → Fin B → ℤ}
    (hform : DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt matrix = true) (hscale : 0 < scale)
    (hentry : ∀ i j, (matrix i j : ℝ) ≤ scale * entryAt D flow.weight r strength i j)
    (chart : Fin B → ℝ) (hchart : ∀ i, 0 ≤ chart i) (hsum : ∑ i, chart i = 1)
    (a z : Fin n → Point) (x : Fin B → Point)
    (hanchor : ∀ v ∈ flow.anchorSet, a v = z v)
    (hdiff : ∀ e, vsub (a (flow.rods e).1) (a (flow.rods e).2) =
      (applyRow flow.differences e (fun i => (x i).1),
        applyRow flow.differences e (fun i => (x i).2)))
    (hsquared : ∀ e, sqDist (a (flow.rods e).1) (a (flow.rods e).2) = applyRow D e chart)
    (hstrength : ∀ e, strength *
      (length (vsub (a (flow.rods e).1) (a (flow.rods e).2)) + r)^2 ≤ r^2)
    (hpositive : 0 < weightedRodLength flow.rods (fun e => (flow.weight e : ℝ)) a)
    (hrods : ∀ e, length (vsub (z (flow.rods e).1) (z (flow.rods e).2)) ≤ ρ) : r ≤ ρ := by
  obtain ⟨hw, hsumw⟩ := flow.checked_weights hflow
  have hg := original_gap_of_matrix hflow D chart hsum
    (matrix_nonneg_of_lower hform hscale hentry chart hchart) a hsquared
  exact harmonic_variance_lower_bound flow.rods _ a z flow.anchorSet hr hw hsumw
    hanchor (flow.balance hflow a x hdiff) hstrength hg hpositive hrods

private def sampleFlow : Flow 2 2 1 :=
  ⟨fun _ => (0,1), id, fun _ => 1, fun _ => [(0,1),(1,-1)]⟩

private def sampleVariance : VarianceCertificate 2 1 :=
  ⟨1, 1/4, fun _ => [(0,1),(1,2)], 8, fun _ _ => 0⟩

example : sampleFlow.check = true := by decide +kernel

example : sampleVariance.check sampleFlow.weight = true := by decide +kernel

end DiskCovering.Energy.Schur.CandidateVarianceFlow
