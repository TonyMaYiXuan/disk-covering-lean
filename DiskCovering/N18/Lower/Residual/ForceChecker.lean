module

public import DiskCovering.N18.Lower.Residual.Cap
public import DiskCovering.N18.Lower.Residual.PartialTransport

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.Forest
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq vsub)
open Energy.Graph (divergence force_work_identity scalarDivergence)
open scoped BigOperators

def qScalarDivergence {E V : Type*} [Fintype E] [DecidableEq V]
    (source target : E → V) (f : E → ℚ) (v : V) : ℚ :=
  (∑ e, if source e = v then f e else 0) -
    ∑ e, if target e = v then f e else 0

def qDivergence {E V : Type*} [Fintype E] [DecidableEq V]
    (source target : E → V) (f : E → QPoint) (v : V) : QPoint :=
  (qScalarDivergence source target (fun e => (f e).1) v,
    qScalarDivergence source target (fun e => (f e).2) v)

theorem qDivergence_real {E V : Type*} [Fintype E] [DecidableEq V]
    (source target : E → V) (f : E → QPoint) (v : V) :
    (qDivergence source target f v).real =
      divergence source target (fun e => (f e).real) v := by
  ext <;> simp [qDivergence, qScalarDivergence, divergence,
    scalarDivergence, QPoint.real, apply_ite]

def normCheck (p : QPoint) (b : ℚ) : Bool :=
  decide (0 ≤ b ∧ p.1^2+p.2^2 ≤ b^2)

theorem normCheck_sound {p : QPoint} {b : ℚ} (hc : normCheck p b = true) :
    length p.real ≤ (b : ℝ) := by
  have hh : 0 ≤ b ∧ p.1^2+p.2^2 ≤ b^2 := by
    simpa only [normCheck, decide_eq_true_eq] using hc
  have h0 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hh.1
  have hs : (p.1 : ℝ)^2+(p.2 : ℝ)^2 ≤ (b : ℝ)^2 := by exact_mod_cast hh.2
  have hn := length_nonneg p.real
  have hsq : length p.real ^ 2 = (p.1 : ℝ)^2 + (p.2 : ℝ)^2 := length_sq p.real
  exact (sq_le_sq₀ hn h0).mp (hsq.le.trans hs)

/-- `anchors` is the number of non-base anchors.  All force and support norms
are upper bounds by squared rational comparisons, never numerical square roots. -/
structure ForceCertificate (anchors edges : ℕ) where
  force : Fin edges → QPoint
  forceNorm : Fin edges → ℚ
  lambda : Fin anchors → ℚ
  normal : Fin anchors → QPoint
  offset : Fin anchors → ℚ
  support : Fin anchors → QPoint
  supportNorm : Fin anchors → ℚ

def ForceCertificate.net {a e : ℕ} (c : ForceCertificate a e) (i : Fin a) : QPoint :=
  (c.lambda i * (c.normal i).1 - (c.support i).1,
    c.lambda i * (c.normal i).2 - (c.support i).2)

def ForceCertificate.lower {a e : ℕ} (c : ForceCertificate a e) (i : Fin a) : ℚ :=
  c.lambda i * (c.offset i-(c.normal i).1) - c.supportNorm i + (c.support i).1

def ForceCertificate.check {a e : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (c : ForceCertificate a e) (source target : Fin e → V)
    (anchor : Fin a → V) (base : V) (upper : ℚ) : Bool :=
  decide (0 ≤ upper) &&
  decide (∀ v, qDivergence source target c.force v =
    qDivergence anchor (fun _ => base) c.net v) &&
  decide (∀ i, 0 ≤ c.lambda i) &&
  decide (∀ i, normCheck (c.force i) (c.forceNorm i) = true) &&
  decide (∀ i, normCheck (c.support i) (c.supportNorm i) = true) &&
  decide (upper * ∑ i, c.forceNorm i < ∑ i, c.lower i)

/-- A complete continuous force exclusion.  In particular, every free center
and every actual three-way witness balances because the full vertex divergence
is compared with the anchor star; checking total force alone would not suffice. -/
theorem ForceCertificate.excludes {a e : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    (c : ForceCertificate a e) (source target : Fin e → V)
    (anchor : Fin a → V) (base : V) (upper : ℚ)
    (hc : c.check source target anchor base upper = true)
    (z : V → Point)
    (hrods : ∀ i, c.force i ≠ (0, 0) →
      length (vsub (z (source i)) (z (target i))) ≤ (upper : ℝ))
    (hbase : z base = (1, 0))
    (hunit : ∀ i, length (z (anchor i)) = 1)
    (hcap : ∀ i, (c.offset i : ℝ) ≤ dot (c.normal i).real (z (anchor i))) : False := by
  have hh : (((((0 ≤ upper ∧
      (∀ v, qDivergence source target c.force v =
        qDivergence anchor (fun _ => base) c.net v)) ∧
      (∀ i, 0 ≤ c.lambda i)) ∧
      (∀ i, normCheck (c.force i) (c.forceNorm i) = true)) ∧
      (∀ i, normCheck (c.support i) (c.supportNorm i) = true)) ∧
      upper * ∑ i, c.forceNorm i < ∑ i, c.lower i) := by
    simpa only [ForceCertificate.check, Bool.and_eq_true, decide_eq_true_eq] using hc
  have hupper : (0 : ℝ) ≤ (upper : ℝ) := by exact_mod_cast hh.1.1.1.1.1
  have hbalance : ∀ v, divergence source target (fun i => (c.force i).real) v =
      divergence anchor (fun _ => base) (fun i => (c.net i).real) v := by
    intro v
    rw [← qDivergence_real, ← qDivergence_real, hh.1.1.1.1.2 v]
  have hforce : ∀ i, length (c.force i).real ≤ (c.forceNorm i : ℝ) :=
    fun i => normCheck_sound (hh.1.1.2 i)
  have hsupp : ∀ i, length (c.support i).real ≤ (c.supportNorm i : ℝ) :=
    fun i => normCheck_sound (hh.1.2 i)
  have hwork := force_work_upper_on_support source target
    (fun i => (c.force i).real) z (r := (upper : ℝ)) (by
      intro i hi
      apply hrods i
      intro hz
      apply hi
      simp [hz, QPoint.real])
  simp_rw [hbalance] at hwork
  rw [force_work_identity] at hwork
  have hlower : ∀ i,
      (c.lower i : ℝ) ≤ dot (c.net i).real (vsub (z (anchor i)) (z base)) := by
    intro i
    have hlam : (0 : ℝ) ≤ (c.lambda i : ℝ) := by exact_mod_cast hh.1.1.1.2 i
    have hcap' := mul_le_mul_of_nonneg_left (hcap i) hlam
    have hd := dot_le_length_mul (c.support i).real (z (anchor i))
    rw [hunit i, mul_one] at hd
    have hd' := hd.trans (hsupp i)
    rw [hbase]
    simp only [ForceCertificate.lower, ForceCertificate.net, QPoint.real,
      dot, vsub, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]
    simp only [dot, QPoint.real] at hcap' hd'
    nlinarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlower i)
  have hn := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hforce i)
  have hu := mul_le_mul_of_nonneg_left hn hupper
  have hgap : (upper : ℝ) * ∑ i, (c.forceNorm i : ℝ) <
      ∑ i, (c.lower i : ℝ) := by exact_mod_cast hh.2
  exact (not_lt_of_ge (hs.trans (hwork.trans hu))) hgap

end DiskCovering.N18.Lower.Residual.Forest
