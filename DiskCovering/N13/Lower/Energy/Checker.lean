module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric

open scoped BigOperators

structure Certificate where
  boundary : Nat
  masks : List Nat
  weights : List Nat

def readCertificate : Exact.Certificate.CompactData.Reader Certificate := fun cur => do
  let (b, cur) ← Exact.Certificate.CompactData.readNat cur
  let (m, cur) ← Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat cur
  let (w, cur) ← Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat cur
  return (⟨b, m, w⟩, cur)

def allMasks (c : Certificate) : List Nat :=
  ((List.range c.boundary).map (fun j => 2 ^ j)) ++ c.masks

def mask (c : Certificate) (k : Fin c.weights.length) : Nat :=
  (allMasks c)[k.val]?.getD 0

def cap (c : Certificate) (k : Fin c.weights.length) : Nat :=
  if k.val < c.boundary then 1127 else 2440

def coeff (c : Certificate) (k : Fin c.weights.length) (j : Fin c.boundary) : Nat :=
  if (mask c k).testBit j.val then 1 else 0

def column (c : Certificate) (j : Fin c.boundary) : Nat :=
  ∑ k : Fin c.weights.length, c.weights[k] * coeff c k j

def cost (c : Certificate) : Nat :=
  ∑ k : Fin c.weights.length, c.weights[k] * cap c k

def check (c : Certificate) : Bool :=
  decide (c.weights.length = c.boundary + c.masks.length ∧
    (∀ j : Fin c.boundary, 10^12 ≤ column c j) ∧ cost c < 10000 * 10^12)

/-- A successful integer dual excludes all real gap vectors satisfying the mask bounds. -/
theorem excludes (c : Certificate) (h : check c = true) (g : Fin c.boundary → ℝ)
    (hpos : ∀ j, 0 ≤ g j) (hsum : ∑ j, g j = 1)
    (hb : ∀ k : Fin c.weights.length,
      (∑ j, (coeff c k j : ℝ) * g j) * 10000 ≤ (cap c k : ℝ)) : False := by
  unfold check at h
  obtain ⟨_, hcol, hcost⟩ := of_decide_eq_true h
  have colR (j : Fin c.boundary) :
      (10^12 : ℝ) ≤ ∑ k : Fin c.weights.length, (c.weights[k] : ℝ) * (coeff c k j : ℝ) := by
    have hh := hcol j
    unfold column at hh
    exact_mod_cast hh
  have obj : (∑ k : Fin c.weights.length, (c.weights[k] : ℝ) * (cap c k : ℝ)) <
      10000 * 10^12 := by
    unfold cost at hcost
    exact_mod_cast hcost
  have lower : (10^12 : ℝ) ≤ ∑ k : Fin c.weights.length,
      (c.weights[k] : ℝ) * (∑ j, (coeff c k j : ℝ) * g j) := by
    calc
      (10^12 : ℝ) = ∑ j, (10^12 : ℝ) * g j := by rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ ∑ j, (∑ k : Fin c.weights.length, (c.weights[k] : ℝ) * (coeff c k j : ℝ)) * g j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (colR j) (hpos j))
      _ = _ := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun (k : Fin c.weights.length) _ =>
    mul_le_mul_of_nonneg_left (hb k) (Nat.cast_nonneg c.weights[k] : (0 : ℝ) ≤ _))
  simp_rw [← mul_assoc] at upper
  rw [← Finset.sum_mul] at upper
  linarith

def decode (p : Exact.Certificate.CompactData.Payload) : Option (List Certificate) :=
  Exact.Certificate.CompactData.parse p (Exact.Certificate.CompactData.readList readCertificate)

def checkCatalog (p : Exact.Certificate.CompactData.Payload) : Bool :=
  match decode p with
  | none => false
  | some rows => decide (rows.length = 704) && rows.all check

theorem checked_member {p : Exact.Certificate.CompactData.Payload} (h : checkCatalog p = true)
    {rows : List Certificate} (hd : decode p = some rows) {c : Certificate} (hm : c ∈ rows) :
    check c = true := by
  unfold checkCatalog at h
  rw [hd] at h
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 c hm

end DiskCovering.N13.Lower.Energy.Metric
