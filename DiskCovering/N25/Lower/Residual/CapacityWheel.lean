module

public import DiskCovering.N25.Lower.Residual.Capacity
public import DiskCovering.N25.Lower.Residual.CapacityWheelData
meta import DiskCovering.N25.Lower.Residual.Capacity
meta import DiskCovering.N25.Lower.Residual.CapacityWheelData

@[expose] public section

/-! The original B14 ten-wheel and B17 seven-wheel scalar exclusions.
The mean arcs, radius U and boundary cap A retain their source identities.
Every numerical premise is discharged by a pure actual Lean check. The
actual geometric resource and capacity-demand inequalities remain explicit. -/
namespace DiskCovering.N25.Residual.CapacityWheel

open SupportCapacity
open scoped BigOperators

def arcCap : ℚ := Classification.AngularCaps.cap 0
def mean14 : ℚ := CapacityWheelData.wheelMean 10 4
def mean17 : ℚ := CapacityWheelData.wheelMean 7 10

theorem source_identity :
    CapacityWheelData.b14.size=10 ∧ CapacityWheelData.b14.anchor=mean14 ∧
    CapacityWheelData.b17.size=7 ∧ CapacityWheelData.b17.anchor=mean17 := by decide +kernel

def check : Bool :=
  WheelCertificate.check Classification.AngularCaps.upper CapacityWheelData.b14 &&
  WheelCertificate.check Classification.AngularCaps.upper CapacityWheelData.b17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_check : check=true := by native_decide

theorem b14_check :
    WheelCertificate.check Classification.AngularCaps.upper CapacityWheelData.b14=true := by
  have h := actual_check
  simp only [check,Bool.and_eq_true] at h
  exact h.1

theorem b17_check :
    WheelCertificate.check Classification.AngularCaps.upper CapacityWheelData.b17=true := by
  have h := actual_check
  simp only [check,Bool.and_eq_true] at h
  exact h.2

noncomputable section

theorem mean14_physical : (mean14 : ℝ) ∈ Set.Ico 0 (maxArc Capacity.upper) := by
  have h := WheelCertificate.anchor_mem b14_check Capacity.upper_sq
  rw [source_identity.2.1] at h
  exact h

theorem mean17_physical : (mean17 : ℝ) ∈ Set.Ico 0 (maxArc Capacity.upper) := by
  have h := WheelCertificate.anchor_mem b17_check Capacity.upper_sq
  rw [source_identity.2.2.2] at h
  exact h

theorem b14_value : (10 : ℝ)*E Capacity.upper mean14 (1/5) < 1 := by
  have h := WheelCertificate.value_strict b14_check Capacity.upper_sq
  rw [source_identity.1,source_identity.2.1] at h
  norm_num at h
  exact h

theorem b17_value : (7 : ℝ)*E Capacity.upper mean17 (2/7) < 1 := by
  have h := WheelCertificate.value_strict b17_check Capacity.upper_sq
  rw [source_identity.2.2.1,source_identity.2.2.2] at h
  exact h

theorem b14_price :
    0 ≤ angularFirst .E (radialT Capacity.upper mean14) (1/5) ∧
      angularFirst .E (radialT Capacity.upper mean14) (1/5) ≤ criticalPrice Capacity.upper := by
  have h := WheelCertificate.price_admissible b14_check Capacity.upper_sq
  rw [source_identity.1,source_identity.2.1] at h
  norm_num at h
  exact h

theorem b17_price :
    0 ≤ angularFirst .E (radialT Capacity.upper mean17) (2/7) ∧
      angularFirst .E (radialT Capacity.upper mean17) (2/7) ≤ criticalPrice Capacity.upper := by
  have h := WheelCertificate.price_admissible b17_check Capacity.upper_sq
  rw [source_identity.2.2.1,source_identity.2.2.2] at h
  exact h

theorem exclude_b14 (a u : Fin 10 → ℝ)
    (ha : ∀ i, a i ∈ physicalDomain Capacity.upper)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) (1/2))
    (harc : 1-4*(arcCap : ℝ) ≤ ∑ i, a i)
    (hchord : (∑ i, u i) ≤ 2)
    (hcoverage : 1 ≤ ∑ i, E Capacity.upper (a i) (u i)) : False := by
  have harc' : (CapacityWheelData.b14.size : ℝ)*(CapacityWheelData.b14.anchor : ℝ) ≤
      ∑ i, a i := by
    rw [source_identity.1,source_identity.2.1]
    have heq : (10 : ℝ)*(mean14 : ℝ)=1-4*(arcCap : ℝ) := by
      unfold mean14 CapacityWheelData.wheelMean arcCap
      push_cast
      ring
    norm_num only [Nat.cast_ofNat]
    rw [heq]
    exact harc
  exact WheelCertificate.sound b14_check Capacity.upper_sq a u ha hu harc' hchord hcoverage

theorem exclude_b17 (a u : Fin 7 → ℝ)
    (ha : ∀ i, a i ∈ physicalDomain Capacity.upper)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) (1/2))
    (harc : 1-10*(arcCap : ℝ) ≤ ∑ i, a i)
    (hchord : (∑ i, u i) ≤ 2)
    (hcoverage : 1 ≤ ∑ i, E Capacity.upper (a i) (u i)) : False := by
  have harc' : (CapacityWheelData.b17.size : ℝ)*(CapacityWheelData.b17.anchor : ℝ) ≤
      ∑ i, a i := by
    rw [source_identity.2.2.1,source_identity.2.2.2]
    have heq : (7 : ℝ)*(mean17 : ℝ)=1-10*(arcCap : ℝ) := by
      unfold mean17 CapacityWheelData.wheelMean arcCap
      push_cast
      ring
    norm_num only [Nat.cast_ofNat]
    rw [heq]
    exact harc
  exact WheelCertificate.sound b17_check Capacity.upper_sq a u ha hu harc' hchord hcoverage

end
end DiskCovering.N25.Residual.CapacityWheel
